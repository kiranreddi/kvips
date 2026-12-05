//------------------------------------------------------------------------------
// AHB master-DUT tests: the KVIPS slave agent answers an RTL AHB-Lite
// requester.  Each test starts the RTL master, waits for it to finish, and
// checks its own counters against what the KVIPS slave was told to do and
// what the KVIPS monitor saw.  The KVIPS assertions in ahb_if check the RTL
// master's pipelining, bursts and BUSY cycles throughout.
//------------------------------------------------------------------------------
package tb_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  import ahb_types_pkg::*;
  import ahb_uvm_pkg::*;

  localparam int ADDR_W  = 16;
  localparam int DATA_W  = 32;
  localparam int HRESP_W = 2;

  class ahb_mdut_objtn_catcher extends uvm_report_catcher;
    function new(string name = "ahb_mdut_objtn_catcher"); super.new(name); endfunction
    virtual function action_e catch();
      return (get_id() == "OBJTN_CLEAR") ? CAUGHT : THROW;
    endfunction
  endclass

  // Counts monitored beats.
  class ahb_mdut_moncb extends ahb_monitor_cb#(ADDR_W, DATA_W, HRESP_W);
    int unsigned n_wr, n_rd, n_err, n_incr4;
    function new(string name = "ahb_mdut_moncb"); super.new(name); endfunction
    virtual function void observed(uvm_component mon, ahb_item#(ADDR_W, DATA_W, HRESP_W) tr);
      if (tr.write) n_wr++; else n_rd++;
      if (tr.resp[0] != AHB_RESP_OKAY) n_err++;
      if (tr.burst == AHB_BURST_INCR4) n_incr4++;
    endfunction
  endclass

  class ahb_mdut_base_test extends uvm_test;
    `uvm_component_utils(ahb_mdut_base_test)

    typedef virtual ahb_if #(.ADDR_W(ADDR_W), .DATA_W(DATA_W), .HRESP_W(HRESP_W)) ahb_vif_t;
    typedef virtual ahb_mdut_ctrl_if #(ADDR_W) ctrl_vif_t;
    ahb_vif_t  vif;
    ctrl_vif_t ctrl;

    ahb_env_cfg#(ADDR_W, DATA_W, HRESP_W) env_cfg;
    ahb_env#(ADDR_W, DATA_W, HRESP_W)     env;
    ahb_cfg#(ADDR_W, DATA_W, HRESP_W)     s_cfg;
    ahb_mdut_moncb                        moncb;
    int unsigned                          busy_cycles;  // accepted BUSY cycles

    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    virtual function void post_build_cfg(); endfunction

    function void build_phase(uvm_phase phase);
      ahb_agent_cfg#(ADDR_W, DATA_W, HRESP_W) a;
      super.build_phase(phase);
`ifdef VERILATOR
      begin
        ahb_mdut_objtn_catcher c = new();
        uvm_report_cb::add(null, c);
      end
`endif
`ifdef UVM_NO_DPI
      uvm_root::get().set_report_severity_id_action(UVM_WARNING, "UVM/COMP/NAME", UVM_NO_ACTION);
      uvm_root::get().set_report_severity_id_action(UVM_INFO, "UVM/COMP/NAMECHECK", UVM_NO_ACTION);
`endif
      if (!uvm_config_db#(virtual interface ahb_if #(.ADDR_W(ADDR_W), .DATA_W(DATA_W), .HRESP_W(HRESP_W)))::get(this, "", "vif", vif))
        `uvm_fatal("MDUT", "missing vif")
      if (!uvm_config_db#(virtual interface ahb_mdut_ctrl_if #(ADDR_W))::get(this, "", "ctrl", ctrl))
        `uvm_fatal("MDUT", "missing ctrl")

      env_cfg = ahb_env_cfg#(ADDR_W, DATA_W, HRESP_W)::type_id::create("env_cfg");
      s_cfg = ahb_cfg#(ADDR_W, DATA_W, HRESP_W)::type_id::create("s_cfg");
      s_cfg.vif = vif;
      s_cfg.apply_plusargs();
      s_cfg.allow_wait_states = 1'b1;
      s_cfg.min_wait = 0;
      s_cfg.max_wait = 0;
      s_cfg.monitor_enable = 1'b1;   // the only agent, so it also monitors
      s_cfg.coverage_enable = 1'b1;
      a = ahb_agent_cfg#(ADDR_W, DATA_W, HRESP_W)::type_id::create("s_agent_cfg");
      a.set_role_slave();
      a.is_active = UVM_ACTIVE;
      a.cfg = s_cfg;
      env_cfg.add_agent_cfg(a);
      post_build_cfg();

      uvm_config_db#(ahb_env_cfg#(ADDR_W, DATA_W, HRESP_W))::set(this, "env", "cfg", env_cfg);
      env = ahb_env#(ADDR_W, DATA_W, HRESP_W)::type_id::create("env", this);
    endfunction

    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      moncb = new();
      uvm_callbacks#(ahb_monitor#(ADDR_W, DATA_W, HRESP_W, 1'b0), ahb_monitor_cb#(ADDR_W, DATA_W, HRESP_W))::add(env.agents[0].monitor, moncb);
    endfunction

    task run_phase(uvm_phase phase);
      fork
        forever begin
          @(posedge vif.HCLK);
          if ((vif.HTRANS === 2'b01) && (vif.HREADY === 1'b1)) busy_cycles++;
        end
      join_none
    endtask

    // Start the RTL master and wait until it reports done.
    task run_dut(logic [ADDR_W-1:0] base, int unsigned count, bit burst, bit busy,
                 int unsigned gap, output int unsigned errs, output int unsigned mism);
      int unsigned guard = 0;
      wait (vif.HRESETn === 1'b1);
      @(posedge vif.HCLK);
      ctrl.base     <= base;
      ctrl.count    <= count[7:0];
      ctrl.burst_en <= burst;
      ctrl.busy_en  <= busy;
      ctrl.idle_gap <= gap[3:0];
      ctrl.start    <= 1'b1;
      @(posedge vif.HCLK);
      ctrl.start <= 1'b0;
      @(posedge vif.HCLK);
      while (ctrl.done !== 1'b1) begin
        @(posedge vif.HCLK);
        if (++guard > 200000) `uvm_fatal("MDUT", "RTL master never finished")
      end
      errs = ctrl.err_cnt;
      mism = ctrl.mismatch_cnt;
      `uvm_info("MDUT", $sformatf("RTL master: base=0x%0h count=%0d burst=%0d busy=%0d gap=%0d -> err_cnt=%0d mismatch_cnt=%0d",
                                  base, count, burst, busy, gap, errs, mism), UVM_LOW)
    endtask

    function void expect_eq(string what, int unsigned got, int unsigned want);
      if (got != want) `uvm_error("MDUT", $sformatf("%s = %0d, want %0d", what, got, want))
    endfunction
  endclass

  // One run, then compare counters.  Derived tests set the knobs.
  class ahb_mdut_run_test extends ahb_mdut_base_test;
    `uvm_component_utils(ahb_mdut_run_test)
    logic [ADDR_W-1:0] base = 16'h0100;
    int unsigned count = 16;
    bit          burst = 1'b0;
    bit          busy  = 1'b0;
    int unsigned gap   = 1;
    int unsigned want_err = 0;
    int unsigned want_mism = 0;
    int unsigned want_busy = 0;
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    task run_phase(uvm_phase phase);
      int unsigned errs, mism;
      phase.raise_objection(this);
      super.run_phase(phase);
      run_dut(base, count, burst, busy, gap, errs, mism);
      repeat (5) @(posedge vif.HCLK);
      expect_eq("RTL err_cnt", errs, want_err);
      expect_eq("RTL mismatch_cnt", mism, want_mism);
      expect_eq("monitored writes", moncb.n_wr, count);
      expect_eq("monitored reads", moncb.n_rd, count);
      expect_eq("monitored ERROR beats", moncb.n_err, want_err);
      expect_eq("accepted BUSY cycles", busy_cycles, want_busy);
      phase.drop_objection(this);
    endtask
  endclass

  // SINGLE transfers, one IDLE cycle between them, zero wait states.
  class ahb_mdut_smoke_test extends ahb_mdut_run_test;
    `uvm_component_utils(ahb_mdut_smoke_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
  endclass

  // Random 0-5 wait states on every beat.
  class ahb_mdut_wait_state_test extends ahb_mdut_run_test;
    `uvm_component_utils(ahb_mdut_wait_state_test)
    function new(string name, uvm_component parent); super.new(name, parent); count = 48; endfunction
    virtual function void post_build_cfg();
      s_cfg.max_wait = 5;
    endfunction
  endclass

  // No IDLE between transfers: every address phase overlaps the previous data
  // phase, including the write-to-read turn at the same addresses.
  class ahb_mdut_back_to_back_test extends ahb_mdut_run_test;
    `uvm_component_utils(ahb_mdut_back_to_back_test)
    int unsigned idle_cycles;
    function new(string name, uvm_component parent); super.new(name, parent); count = 32; gap = 0; endfunction
    virtual function void post_build_cfg();
      s_cfg.max_wait = 2;
    endfunction
    task run_phase(uvm_phase phase);
      fork
        forever begin
          @(posedge vif.HCLK);
          if ((ctrl.busy === 1'b1) && (vif.HTRANS === 2'b00) && (vif.HREADY === 1'b1)) idle_cycles++;
        end
      join_none
      super.run_phase(phase);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      // Accepted IDLE cycles only (a stalled final data phase holds IDLE on
      // the address bus legally): busy rises a cycle before the first NONSEQ
      // and the last data phase completes under IDLE; nothing else.
      if (idle_cycles > 2) `uvm_error("MDUT", $sformatf("HTRANS IDLE for %0d cycles while busy", idle_cycles))
    endfunction
  endclass

  // 16-byte aligned groups go out as INCR4 bursts.
  class ahb_mdut_incr4_test extends ahb_mdut_run_test;
    `uvm_component_utils(ahb_mdut_incr4_test)
    function new(string name, uvm_component parent);
      super.new(name, parent); base = 16'h0200; count = 32; burst = 1'b1; gap = 0;
    endfunction
    virtual function void post_build_cfg();
      s_cfg.max_wait = 2;
    endfunction
    task run_phase(uvm_phase phase);
      super.run_phase(phase);
      expect_eq("monitored INCR4 beats", moncb.n_incr4, 2 * count);
    endtask
  endclass

  // An unaligned base: the first and last words go out as SINGLE, the
  // aligned middle as INCR4.
  class ahb_mdut_mixed_burst_test extends ahb_mdut_run_test;
    `uvm_component_utils(ahb_mdut_mixed_burst_test)
    function new(string name, uvm_component parent);
      super.new(name, parent); base = 16'h0304; count = 14; burst = 1'b1; gap = 0;
    endfunction
    task run_phase(uvm_phase phase);
      super.run_phase(phase);
      // 0x304..0x33C: 0x304-0x30C single, 0x310-0x32F two INCR4, 0x330-0x338 single.
      expect_eq("monitored INCR4 beats", moncb.n_incr4, 2 * 8);
    endtask
  endclass

  // One BUSY cycle inside every INCR4 burst, with wait states.
  class ahb_mdut_busy_test extends ahb_mdut_run_test;
    `uvm_component_utils(ahb_mdut_busy_test)
    function new(string name, uvm_component parent);
      super.new(name, parent); base = 16'h0400; count = 16; burst = 1'b1; busy = 1'b1; gap = 0;
      want_busy = 2 * (16 / 4);   // write bursts + read bursts
    endfunction
    virtual function void post_build_cfg();
      s_cfg.max_wait = 3;
    endfunction
  endclass

  // ERROR on four words: four write errors and four read errors, and the
  // errored reads are not compared.
  class ahb_mdut_error_test extends ahb_mdut_run_test;
    `uvm_component_utils(ahb_mdut_error_test)
    function new(string name, uvm_component parent); super.new(name, parent); want_err = 8; endfunction
    virtual function void post_build_cfg();
      s_cfg.err_enable  = 1'b1;
      s_cfg.err_addr_lo = 16'h0110;
      s_cfg.err_addr_hi = 16'h011F;
      s_cfg.err_pct     = 0;
      s_cfg.max_wait    = 2;
    endfunction
  endclass

  // ERROR in the middle of INCR4 bursts; the master goes on with the burst.
  class ahb_mdut_error_burst_test extends ahb_mdut_error_test;
    `uvm_component_utils(ahb_mdut_error_burst_test)
    function new(string name, uvm_component parent); super.new(name, parent); burst = 1'b1; gap = 0; endfunction
    virtual function void post_build_cfg();
      super.post_build_cfg();
      s_cfg.err_addr_lo = 16'h0114;   // beats 1-3 of the second burst, beat 0 of the third
      s_cfg.err_addr_hi = 16'h0123;
    endfunction
  endclass

  // ERROR chosen by a slave callback on the reads of two words.
  class ahb_mdut_cb_error_cb extends ahb_slave_cb#(ADDR_W, DATA_W, HRESP_W);
    function new(string name = "ahb_mdut_cb_error_cb"); super.new(name); endfunction
    virtual function void beat_seen(uvm_component drv, ahb_item#(ADDR_W, DATA_W, HRESP_W) tr,
                                    inout ahb_resp_e resp, inout int unsigned wait_cycles);
      if (!tr.write && (tr.addr inside {16'h0108, 16'h0134})) begin
        resp = AHB_RESP_ERROR;
        wait_cycles = 1;
      end
    endfunction
  endclass

  class ahb_mdut_cb_error_test extends ahb_mdut_run_test;
    `uvm_component_utils(ahb_mdut_cb_error_test)
    ahb_mdut_cb_error_cb ecb;
    function new(string name, uvm_component parent); super.new(name, parent); want_err = 2; endfunction
    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      ecb = new();
      uvm_callbacks#(ahb_slave_driver#(ADDR_W, DATA_W, HRESP_W, 1'b0), ahb_slave_cb#(ADDR_W, DATA_W, HRESP_W))::add(env.agents[0].s_drv, ecb);
    endfunction
  endclass

  // The slave memory of three words is corrupted after they were written;
  // the RTL master's own checker must count exactly three mismatches.
  class ahb_mdut_corrupt_read_test extends ahb_mdut_run_test;
    `uvm_component_utils(ahb_mdut_corrupt_read_test)
    function new(string name, uvm_component parent); super.new(name, parent); want_mism = 3; endfunction
    virtual function void post_build_cfg();
      uvm_config_db#(bit)::set(this, "env.sb", "enable", 1'b0);  // corrupted on purpose
    endfunction
    task run_phase(uvm_phase phase);
      fork
        begin
          // First read address phase: every write has been accepted, and the
          // corrupted words are read later.
          do @(posedge vif.HCLK); while (!((vif.HTRANS[1] === 1'b1) && (vif.HWRITE === 1'b0)));
          foreach (corrupt_addrs[i]) begin
            longint unsigned a = longint'(corrupt_addrs[i]);
            env.agents[0].s_drv.mem[a] = ~env.agents[0].s_drv.mem[a];
          end
        end
      join_none
      super.run_phase(phase);
    endtask
    logic [ADDR_W-1:0] corrupt_addrs[3] = '{16'h0114, 16'h0128, 16'h013C};
  endclass

  // Several runs with random base, length, bursts, BUSY, gaps and wait states.
  class ahb_mdut_random_test extends ahb_mdut_base_test;
    `uvm_component_utils(ahb_mdut_random_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      s_cfg.max_wait = 3;
    endfunction
    task run_phase(uvm_phase phase);
      int unsigned errs, mism, total = 0;
      phase.raise_objection(this);
      super.run_phase(phase);
      for (int r = 0; r < 10; r++) begin
        logic [ADDR_W-1:0] base = ADDR_W'($urandom_range(0, 255) * 4);
        int unsigned count = $urandom_range(1, 64);
        bit burst = $urandom_range(0, 1);
        bit busy  = $urandom_range(0, 1);
        int unsigned gap = $urandom_range(0, 2);
        run_dut(base, count, burst, busy, gap, errs, mism);
        expect_eq($sformatf("run %0d err_cnt", r), errs, 0);
        expect_eq($sformatf("run %0d mismatch_cnt", r), mism, 0);
        total += 2 * count;
      end
      repeat (5) @(posedge vif.HCLK);
      expect_eq("monitored beats", moncb.n_wr + moncb.n_rd, total);
      phase.drop_objection(this);
    endtask
  endclass

endpackage
