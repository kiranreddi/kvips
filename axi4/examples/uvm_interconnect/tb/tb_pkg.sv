//------------------------------------------------------------------------------
// AXI4 interconnect tests.  Positive tests run traffic through the crossbar
// and expect a clean system scoreboard.  Negative tests switch on one crossbar
// fault (+XBAR_FAULT=n) and pass only if the scoreboard counts that class of
// error, and nothing else.
//------------------------------------------------------------------------------
package tb_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  import axi4_types_pkg::*;
  import axi4_uvm_pkg::*;

  localparam int ADDR_W = 32;
  localparam int DATA_W = 64;
  localparam int ID_W   = 4;
  localparam int USER_W = 1;

  localparam longint unsigned S0_BASE = 32'h0000_0000;
  localparam longint unsigned S1_BASE = 32'h0001_0000;
  localparam longint unsigned S_SIZE  = 64'h1_0000;

  typedef axi4_item#(ADDR_W, DATA_W, ID_W, USER_W)      item_t;
  typedef axi4_item_seq#(ADDR_W, DATA_W, ID_W, USER_W)  item_seq_t;
  typedef axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr_t;
  typedef axi4_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W) wr_rd_seq_t;
  typedef virtual axi4_if #(ADDR_W, DATA_W, ID_W, USER_W) vif_t;

  class axi4_ic_objtn_catcher extends uvm_report_catcher;
    function new(string name = "axi4_ic_objtn_catcher"); super.new(name); endfunction
    virtual function action_e catch();
      return (get_id() == "OBJTN_CLEAR") ? CAUGHT : THROW;
    endfunction
  endclass

  class axi4_ic_base_test extends uvm_test;
    `uvm_component_utils(axi4_ic_base_test)

    virtual axi4_ic_ctrl_if ctrl;
    // Crossbar fault for this test (0 = none); see axi4_xbar_2x2.
    int unsigned fault_id = 0;
    vif_t vif_m[2];
    vif_t vif_s[2];
    axi4_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W)          env_cfg;
    axi4_env#(ADDR_W, DATA_W, ID_W, USER_W)              env;
    axi4_sys_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W)   ssb;
    axi4_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W)        m_cfg[2];
    axi4_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W)        s_cfg[2];

    // Negative tests set this to see errors counted but not reported.
    bit expect_errors = 1'b0;

    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    virtual function void post_build_cfg(); endfunction

    function void build_phase(uvm_phase phase);
      super.build_phase(phase);
`ifdef VERILATOR
      begin
        axi4_ic_objtn_catcher c = new();
        uvm_report_cb::add(null, c);
      end
`endif
`ifdef UVM_NO_DPI
      uvm_root::get().set_report_severity_id_action(UVM_WARNING, "UVM/COMP/NAME", UVM_NO_ACTION);
      uvm_root::get().set_report_severity_id_action(UVM_INFO, "UVM/COMP/NAMECHECK", UVM_NO_ACTION);
`endif
      if (!uvm_config_db#(virtual axi4_ic_ctrl_if)::get(this, "", "ctrl", ctrl)) `uvm_fatal("IC", "missing ctrl")
      // Planted fault for triage experiments: +KVIPS_IC_FAULT_AT_SEED=N flips a
      // read-data bit in the crossbar, but only in a run whose
      // +verilator+seed+N is the same N.  Every other seed stays clean, so a
      // regression over many seeds has exactly one known-bad seed.
      begin
        int unsigned plant_seed, run_seed;
        if ($value$plusargs("KVIPS_IC_FAULT_AT_SEED=%d", plant_seed) &&
            $value$plusargs("verilator+seed+%d", run_seed) && (plant_seed == run_seed)) begin
          fault_id = 3;
          `uvm_info("IC", $sformatf("planted fault 3 is armed for seed %0d", run_seed), UVM_LOW)
        end
      end
      ctrl.fault = fault_id;
      if (!uvm_config_db#(vif_t)::get(this, "", "vif_m0", vif_m[0])) `uvm_fatal("IC", "missing vif_m0")
      if (!uvm_config_db#(vif_t)::get(this, "", "vif_m1", vif_m[1])) `uvm_fatal("IC", "missing vif_m1")
      if (!uvm_config_db#(vif_t)::get(this, "", "vif_s0", vif_s[0])) `uvm_fatal("IC", "missing vif_s0")
      if (!uvm_config_db#(vif_t)::get(this, "", "vif_s1", vif_s[1])) `uvm_fatal("IC", "missing vif_s1")

      env_cfg = axi4_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("env_cfg");
      for (int i = 0; i < 2; i++) begin
        m_cfg[i] = axi4_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create($sformatf("m_cfg_%0d", i));
        m_cfg[i].set_role_master();
        m_cfg[i].vif = vif_m[i];
        m_cfg[i].monitor_enable = 1'b1;
        env_cfg.add_agent_cfg(m_cfg[i]);
      end
      for (int j = 0; j < 2; j++) begin
        s_cfg[j] = axi4_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create($sformatf("s_cfg_%0d", j));
        s_cfg[j].set_role_slave();
        s_cfg[j].vif = vif_s[j];
        s_cfg[j].monitor_enable = 1'b1;
        s_cfg[j].slave_mem_enable = 1'b1;
        s_cfg[j].slave_mem_bytes  = 64*1024;
        s_cfg[j].slave_exclusive_enable = 1'b1;
        env_cfg.add_agent_cfg(s_cfg[j]);
      end
      post_build_cfg();

      uvm_config_db#(axi4_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W))::set(this, "env", "cfg", env_cfg);
      uvm_config_db#(bit)::set(this, "ssb", "report_errors", !expect_errors);
      env = axi4_env#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("env", this);
      ssb = axi4_sys_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("ssb", this);
      ssb.num_mgrs = 2;
      ssb.num_subs = 2;
      ssb.add_region(S0_BASE, S_SIZE, 0);
      ssb.add_region(S1_BASE, S_SIZE, 1);
    endfunction

    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      // env.agents: 0,1 managers; 2,3 subordinates.
      for (int i = 0; i < 2; i++) env.agents[i].monitor.ap.connect(ssb.m_in[i].analysis_export);
      for (int j = 0; j < 2; j++) env.agents[2+j].monitor.ap.connect(ssb.s_in[j].analysis_export);
    endfunction

    // Random write/read-back traffic from manager m in the 4 KB page at base.
    task automatic traffic(int unsigned m, logic [ADDR_W-1:0] base, int unsigned n, int unsigned max_len = 7);
      wr_rd_seq_t seq = new($sformatf("seq_m%0d", m));
      seqr_t seqr = env.get_master_sequencer(m);
      seq.num_txns = n;
      seq.max_len  = max_len;
      seq.enable_fixed = 1'b0;
      seq.enable_wrap  = 1'b1;
      seq.enable_random_id = 1'b0;
      seq.base_addr = base;
      seq.start(seqr);
    endtask

    // One item through manager m.
    task automatic send(int unsigned m, item_t it);
      item_seq_t s = new("one");
      s.item = it;
      s.start(env.get_master_sequencer(m));
    endtask

    function item_t mk(bit wr, bit lock, logic [ID_W-1:0] id, logic [ADDR_W-1:0] addr, logic [DATA_W-1:0] data = '0);
      item_t it = new("it");
      it.is_write = wr;
      it.lock = lock;
      it.id = id;
      it.addr = addr;
      it.len = 8'd0;
      it.size = $clog2(DATA_W/8);
      it.burst = AXI4_BURST_INCR;
      it.user = '0;
      it.allocate_payload();
      if (wr) begin it.data[0] = data; it.strb[0] = '1; end
      return it;
    endfunction

    function void expect_class(string what, axi4_sys_err_e c);
      if (ssb.err_cnt[c] == 0) `uvm_error("IC", $sformatf("%s: the scoreboard did not count a %s error", what, c.name()))
      for (int k = 0; k < int'(AXI4_SYS_ERR_NUM); k++) begin
        axi4_sys_err_e e = axi4_sys_err_e'(k);
        if ((e != c) && (ssb.err_cnt[e] != 0) && !(e inside {AXI4_SYS_ERR_LOST}))
          `uvm_error("IC", $sformatf("%s: unexpected %s errors: %0d", what, e.name(), ssb.err_cnt[e]))
      end
    endfunction

    function void check_clean();
      if (ssb.total_errors() != 0) `uvm_error("IC", $sformatf("system scoreboard counted %0d errors", ssb.total_errors()))
      if (ssb.n_paired == 0) `uvm_error("IC", "system scoreboard paired no transactions")
    endfunction
  endclass

  // Each manager works in its own subordinate.
  class axi4_ic_smoke_test extends axi4_ic_base_test;
    `uvm_component_utils(axi4_ic_smoke_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      fork
        traffic(0, 32'h0000_1000, 20);
        traffic(1, 32'h0001_1000, 20);
      join
      repeat (20) @(posedge vif_m[0].aclk);
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      check_clean();
      if (ssb.per_sub[0] == 0 || ssb.per_sub[1] == 0) `uvm_error("IC", "a subordinate saw no traffic")
    endfunction
  endclass

  // Both managers reach both subordinates.
  class axi4_ic_cross_test extends axi4_ic_base_test;
    `uvm_component_utils(axi4_ic_cross_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      fork
        begin traffic(0, 32'h0000_2000, 12); traffic(0, 32'h0001_2000, 12); end
        begin traffic(1, 32'h0001_3000, 12); traffic(1, 32'h0000_3000, 12); end
      join
      repeat (20) @(posedge vif_m[0].aclk);
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      check_clean();
    endfunction
  endclass

  // Both managers hammer one subordinate while it stalls.
  class axi4_ic_contention_test extends axi4_ic_base_test;
    `uvm_component_utils(axi4_ic_contention_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      s_cfg[0].slave_aw_ready_max = 3;
      s_cfg[0].slave_w_ready_max  = 3;
      s_cfg[0].slave_ar_ready_max = 3;
      s_cfg[0].slave_b_resp_max   = 4;
      s_cfg[0].slave_r_resp_max   = 4;
    endfunction
    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      fork
        traffic(0, 32'h0000_4000, 40, 15);
        traffic(1, 32'h0000_5000, 40, 15);
      join
      repeat (20) @(posedge vif_m[0].aclk);
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      check_clean();
      if (ssb.per_sub[1] != 0) `uvm_error("IC", "subordinate 1 saw traffic that belongs to subordinate 0")
    endfunction
  endclass

  // Exclusive access across managers.
  //   1. m0 exclusive load + store on A, nobody in between: EXOKAY.
  //   2. m0 exclusive load on B, m1 writes B, m0 exclusive store: OKAY (fails).
  //   3. m0 exclusive load on C, m1 writes elsewhere, m0 exclusive store: EXOKAY.
  class axi4_ic_exclusive_test extends axi4_ic_base_test;
    `uvm_component_utils(axi4_ic_exclusive_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    task run_phase(uvm_phase phase);
      item_t ld, st, w;
      phase.raise_objection(this);
      // 1
      ld = mk(0, 1, 4'd1, 32'h0000_6000);  send(0, ld);
      st = mk(1, 1, 4'd1, 32'h0000_6000, 64'hA1);  send(0, st);
      if (st.bresp != AXI4_RESP_EXOKAY) `uvm_error("IC", $sformatf("uncontended exclusive store got %0s", st.bresp.name()))
      // 2
      ld = mk(0, 1, 4'd2, 32'h0001_6000);  send(0, ld);
      w  = mk(1, 0, 4'd3, 32'h0001_6000, 64'hB2);  send(1, w);
      st = mk(1, 1, 4'd2, 32'h0001_6000, 64'hC3);  send(0, st);
      if (st.bresp != AXI4_RESP_OKAY) `uvm_error("IC", $sformatf("exclusive store after a write by another manager got %0s", st.bresp.name()))
      // 3
      ld = mk(0, 1, 4'd4, 32'h0000_7000);  send(0, ld);
      w  = mk(1, 0, 4'd3, 32'h0000_7100, 64'hD4);  send(1, w);
      st = mk(1, 1, 4'd4, 32'h0000_7000, 64'hE5);  send(0, st);
      if (st.bresp != AXI4_RESP_EXOKAY) `uvm_error("IC", $sformatf("exclusive store after an unrelated write got %0s", st.bresp.name()))
      // Both managers use the same ID, which only stays apart if the
      // interconnect extends it: m1 takes a reservation too and must not
      // lose it when m0 stores with the same ID.
      ld = mk(0, 1, 4'd5, 32'h0001_7000);  send(1, ld);
      ld = mk(0, 1, 4'd5, 32'h0000_7800);  send(0, ld);
      st = mk(1, 1, 4'd5, 32'h0000_7800, 64'hF6);  send(0, st);
      st = mk(1, 1, 4'd5, 32'h0001_7000, 64'h17);  send(1, st);
      if (st.bresp != AXI4_RESP_EXOKAY) `uvm_error("IC", $sformatf("second manager's exclusive store with the same ID got %0s", st.bresp.name()))
      repeat (20) @(posedge vif_m[0].aclk);
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      check_clean();
      if (ssb.n_excl_ok < 3 || ssb.n_excl_fail < 1)
        `uvm_error("IC", $sformatf("expected at least 3 successful and 1 failed exclusive store, saw %0d/%0d", ssb.n_excl_ok, ssb.n_excl_fail))
    endfunction
  endclass

  // ---- negative tests: one crossbar fault each ----
  class axi4_ic_neg_base_test extends axi4_ic_base_test;
    function new(string name, uvm_component parent); super.new(name, parent); expect_errors = 1'b1; endfunction
    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      fork
        traffic(0, 32'h0000_1000, 10, 3);
        traffic(1, 32'h0001_1000, 10, 3);
      join
      repeat (30) @(posedge vif_m[0].aclk);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_ic_neg_misroute_test extends axi4_ic_neg_base_test;
    `uvm_component_utils(axi4_ic_neg_misroute_test)
    function new(string name, uvm_component parent); super.new(name, parent); fault_id = 1; endfunction
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      expect_class("misrouted write", AXI4_SYS_ERR_ROUTE);
    endfunction
  endclass

  class axi4_ic_neg_wdata_test extends axi4_ic_neg_base_test;
    `uvm_component_utils(axi4_ic_neg_wdata_test)
    function new(string name, uvm_component parent); super.new(name, parent); fault_id = 2; endfunction
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      expect_class("corrupted write data", AXI4_SYS_ERR_PAYLOAD);
    endfunction
  endclass

  class axi4_ic_neg_rdata_test extends axi4_ic_neg_base_test;
    `uvm_component_utils(axi4_ic_neg_rdata_test)
    function new(string name, uvm_component parent); super.new(name, parent); fault_id = 3; endfunction
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      expect_class("corrupted read data", AXI4_SYS_ERR_RESP);
    endfunction
  endclass

  class axi4_ic_neg_id_test extends axi4_ic_neg_base_test;
    `uvm_component_utils(axi4_ic_neg_id_test)
    function new(string name, uvm_component parent); super.new(name, parent); fault_id = 4; endfunction
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      expect_class("ID not extended", AXI4_SYS_ERR_ID);
    endfunction
  endclass

  class axi4_ic_neg_resp_test extends axi4_ic_neg_base_test;
    `uvm_component_utils(axi4_ic_neg_resp_test)
    function new(string name, uvm_component parent); super.new(name, parent); fault_id = 5; endfunction
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      expect_class("OKAY turned into SLVERR", AXI4_SYS_ERR_RESP);
    endfunction
  endclass

  class axi4_ic_neg_swallow_test extends axi4_ic_neg_base_test;
    `uvm_component_utils(axi4_ic_neg_swallow_test)
    function new(string name, uvm_component parent); super.new(name, parent); fault_id = 6; endfunction
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      // The write never reaches the subordinate: the manager's copy is left
      // unmatched.
      if (ssb.err_cnt[AXI4_SYS_ERR_LOST] == 0) `uvm_error("IC", "swallowed writes were not reported as lost")
    endfunction
  endclass

  // The exclusive-access check, tested on its own: a subordinate that
  // answers EXOKAY to a store after another manager wrote the same address
  // is fed to the scoreboard directly (no traffic on the bus).
  class axi4_ic_neg_exclusive_model_test extends axi4_ic_base_test;
    `uvm_component_utils(axi4_ic_neg_exclusive_model_test)
    function new(string name, uvm_component parent); super.new(name, parent); expect_errors = 1'b1; endfunction

    // The manager's item and the subordinate's item for one transaction.
    function void pass_through(int unsigned m, item_t mi, axi4_resp_e resp);
      item_t si = new("s_side");
      si.copy(mi);
      si.id = {m[0], mi.id[2:0]};
      if (mi.is_write) begin mi.bresp = resp; si.bresp = resp; end
      else begin foreach (mi.rresp[i]) begin mi.rresp[i] = resp; si.rresp[i] = resp; end end
      ssb.on_item(1'b1, m, mi);
      ssb.on_item(1'b0, int'(mi.addr[16]), si);
    endfunction

    task run_phase(uvm_phase phase);
      item_t ld, w, st;
      phase.raise_objection(this);
      // m0 loads exclusively; m1 writes the same address; m0 stores and the
      // (faulty) subordinate still says EXOKAY.
      ld = mk(0, 1, 4'd2, 32'h0000_0100);  pass_through(0, ld, AXI4_RESP_EXOKAY);
      w  = mk(1, 0, 4'd3, 32'h0000_0100, 64'h11);  pass_through(1, w, AXI4_RESP_OKAY);
      st = mk(1, 1, 4'd2, 32'h0000_0100, 64'h22);  pass_through(0, st, AXI4_RESP_EXOKAY);
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      expect_class("EXOKAY after another manager's write", AXI4_SYS_ERR_EXCL);
    endfunction
  endclass

  // Burst shapes at the edge of a region, fed to the scoreboard directly.  A
  // WRAP or FIXED burst near the top of a region is inside it even though
  // addr + total bytes is not, and an INCR burst that runs out of the region is
  // not.
  class axi4_ic_decode_edge_test extends axi4_ic_base_test;
    `uvm_component_utils(axi4_ic_decode_edge_test)
    function new(string name, uvm_component parent); super.new(name, parent); expect_errors = 1'b1; endfunction

    function void feed(item_t mi, int unsigned sub);
      item_t si = new("s_side");
      si.copy(mi);
      si.id = {1'b0, mi.id[2:0]};
      ssb.on_item(1'b1, 0, mi);
      ssb.on_item(1'b0, sub, si);
    endfunction

    function item_t shape(axi4_burst_e b, logic [ADDR_W-1:0] a, int unsigned len);
      item_t it = mk(1'b0, 1'b0, 4'd1, a);
      it.burst = b;
      it.len = len[7:0];
      it.allocate_payload();
      return it;
    endfunction

    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      // Subordinate 0 is 0x0000-0xFFFF; 8-byte beats.
      feed(shape(AXI4_BURST_WRAP, 32'h0000_FFF8, 3), 0);    // container 0xFFE0-0xFFFF
      feed(shape(AXI4_BURST_FIXED, 32'h0000_FFF8, 15), 0);  // one beat, at the top
      feed(shape(AXI4_BURST_INCR, 32'h0000_FFE0, 3), 0);    // exactly to the end
      feed(shape(AXI4_BURST_INCR, 32'h0000_FFF8, 3), 0);    // runs out: unmapped
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      if (ssb.err_cnt[AXI4_SYS_ERR_UNMAPPED] != 1)
        `uvm_error("IC", $sformatf("expected exactly the INCR burst to be unmapped, got %0d unmapped errors", ssb.err_cnt[AXI4_SYS_ERR_UNMAPPED]))
      if (ssb.err_cnt[AXI4_SYS_ERR_ROUTE] != 0)
        `uvm_error("IC", $sformatf("a legal burst was routed wrongly (%0d route errors)", ssb.err_cnt[AXI4_SYS_ERR_ROUTE]))
    endfunction
  endclass

endpackage
