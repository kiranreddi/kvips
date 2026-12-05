//------------------------------------------------------------------------------
// AXI4 master-DUT tests: the KVIPS slave agent answers an RTL AXI4 manager.
// Each test starts the RTL master, waits for it to finish, and checks its own
// counters against what the KVIPS slave was told to do and what the KVIPS
// monitor saw.  The KVIPS assertions in axi4_if and the protocol checker
// check the RTL master's handshakes, bursts and IDs throughout.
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
  localparam int BPB    = DATA_W / 8;

  class axi4_mdut_objtn_catcher extends uvm_report_catcher;
    function new(string name = "axi4_mdut_objtn_catcher"); super.new(name); endfunction
    virtual function action_e catch();
      return (get_id() == "OBJTN_CLEAR") ? CAUGHT : THROW;
    endfunction
  endclass

  // Counts monitored transactions, beats and error responses the way the RTL
  // master counts them: one per write burst, one per read beat.
  class axi4_mdut_moncb extends axi4_monitor_cb#(ADDR_W, DATA_W, ID_W, USER_W);
    int unsigned n_wr, n_rd, wr_beats, rd_beats, n_err, n_4k_cross;
    function new(string name = "axi4_mdut_moncb"); super.new(name); endfunction
    virtual function void observed(uvm_component mon, axi4_item#(ADDR_W, DATA_W, ID_W, USER_W) tr);
      longint unsigned first = longint'(tr.addr);
      longint unsigned last  = first + (longint'(tr.len) + 1) * BPB - 1;
      if ((first >> 12) != (last >> 12)) n_4k_cross++;
      if (tr.is_write) begin
        n_wr++;
        wr_beats += int'(tr.len) + 1;
        if (tr.bresp != AXI4_RESP_OKAY) n_err++;
      end else begin
        n_rd++;
        rd_beats += int'(tr.len) + 1;
        foreach (tr.rresp[i]) if (tr.rresp[i] != AXI4_RESP_OKAY) n_err++;
      end
    endfunction
  endclass

  class axi4_mdut_base_test extends uvm_test;
    `uvm_component_utils(axi4_mdut_base_test)

    typedef virtual axi4_if #(ADDR_W, DATA_W, ID_W, USER_W) axi4_vif_t;
    typedef virtual axi4_mdut_ctrl_if #(ADDR_W)              ctrl_vif_t;
    axi4_vif_t vif;
    ctrl_vif_t ctrl;

    axi4_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W)    env_cfg;
    axi4_env#(ADDR_W, DATA_W, ID_W, USER_W)        env;
    axi4_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W) sb;
    axi4_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W)  s_cfg;
    axi4_mdut_moncb                                moncb;

    // Bus-level measurements made from the interface.
    int unsigned max_wr_out, max_rd_out;   // most bursts in flight at once
    int unsigned r_interleaves;            // R beat of another ID mid-burst
    int unsigned b_out_of_order;           // B not for the oldest AW

    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    virtual function void post_build_cfg(); endfunction

    function void build_phase(uvm_phase phase);
      super.build_phase(phase);
`ifdef VERILATOR
      begin
        axi4_mdut_objtn_catcher c = new();
        uvm_report_cb::add(null, c);
      end
`endif
`ifdef UVM_NO_DPI
      uvm_root::get().set_report_severity_id_action(UVM_WARNING, "UVM/COMP/NAME", UVM_NO_ACTION);
      uvm_root::get().set_report_severity_id_action(UVM_INFO, "UVM/COMP/NAMECHECK", UVM_NO_ACTION);
`endif
      if (!uvm_config_db#(virtual interface axi4_if #(ADDR_W, DATA_W, ID_W, USER_W))::get(this, "", "vif", vif))
        `uvm_fatal("MDUT", "missing vif")
      if (!uvm_config_db#(virtual interface axi4_mdut_ctrl_if #(ADDR_W))::get(this, "", "ctrl", ctrl))
        `uvm_fatal("MDUT", "missing ctrl")

      env_cfg = axi4_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("env_cfg");
      s_cfg = axi4_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("s_cfg");
      s_cfg.set_role_slave();
      s_cfg.vif = vif;
      s_cfg.apply_plusargs();
      s_cfg.monitor_enable = 1'b1;      // the only agent, so it also monitors
      s_cfg.coverage_enable = 1'b1;
      s_cfg.slave_mem_enable = 1'b1;
      env_cfg.add_agent_cfg(s_cfg);
      post_build_cfg();

      uvm_config_db#(axi4_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W))::set(this, "env", "cfg", env_cfg);
      env = axi4_env#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("env", this);
      sb = axi4_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("sb", this);
    endfunction

    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      env.ap.connect(sb.analysis_export);
      moncb = new();
      uvm_callbacks#(axi4_monitor#(ADDR_W, DATA_W, ID_W, USER_W), axi4_monitor_cb#(ADDR_W, DATA_W, ID_W, USER_W))::add(env.agents[0].monitor, moncb);
    endfunction

    task run_phase(uvm_phase phase);
      fork
        begin
          int unsigned wr_out = 0, rd_out = 0;
          logic [ID_W-1:0] aw_ids[$];
          logic [ID_W-1:0] cur_rid;
          bit r_in_burst = 1'b0;
          forever begin
            @(posedge vif.aclk);
            if (vif.awvalid === 1'b1 && vif.awready === 1'b1) begin wr_out++; aw_ids.push_back(vif.awid); end
            if (vif.bvalid === 1'b1 && vif.bready === 1'b1) begin
              if (wr_out != 0) wr_out--;
              if (aw_ids.size() != 0) begin
                if (vif.bid !== aw_ids[0]) b_out_of_order++;
                foreach (aw_ids[i]) if (aw_ids[i] === vif.bid) begin aw_ids.delete(i); break; end
              end
            end
            if (vif.arvalid === 1'b1 && vif.arready === 1'b1) rd_out++;
            if (vif.rvalid === 1'b1 && vif.rready === 1'b1) begin
              if (r_in_burst && (vif.rid !== cur_rid)) r_interleaves++;
              cur_rid = vif.rid;
              r_in_burst = (vif.rlast !== 1'b1);
              if ((vif.rlast === 1'b1) && (rd_out != 0)) rd_out--;
            end
            if (wr_out > max_wr_out) max_wr_out = wr_out;
            if (rd_out > max_rd_out) max_rd_out = rd_out;
          end
        end
      join_none
    endtask

    // Start the RTL master and wait until it reports done.
    task run_dut(logic [ADDR_W-1:0] base, int unsigned count, int unsigned blen, int unsigned max_out,
                 bit throttle, bit wgap, output int unsigned errs, output int unsigned mism);
      int unsigned guard = 0;
      wait (vif.areset_n === 1'b1);
      @(posedge vif.aclk);
      ctrl.base     <= base;
      ctrl.count    <= count[9:0];
      ctrl.blen     <= blen[4:0];
      ctrl.max_out  <= max_out[2:0];
      ctrl.throttle <= throttle;
      ctrl.wgap     <= wgap;
      ctrl.start    <= 1'b1;
      @(posedge vif.aclk);
      ctrl.start <= 1'b0;
      @(posedge vif.aclk);
      while (ctrl.done !== 1'b1) begin
        @(posedge vif.aclk);
        if (++guard > 500000) `uvm_fatal("MDUT", "RTL master never finished")
      end
      errs = ctrl.err_cnt;
      mism = ctrl.mismatch_cnt;
      `uvm_info("MDUT", $sformatf("RTL master: base=0x%0h count=%0d blen=%0d max_out=%0d throttle=%0d wgap=%0d -> err_cnt=%0d mismatch_cnt=%0d",
                                  base, count, blen, max_out, throttle, wgap, errs, mism), UVM_LOW)
    endtask

    function void expect_eq(string what, int unsigned got, int unsigned want);
      if (got != want) `uvm_error("MDUT", $sformatf("%s = %0d, want %0d", what, got, want))
    endfunction

    function void expect_ge(string what, int unsigned got, int unsigned want);
      if (got < want) `uvm_error("MDUT", $sformatf("%s = %0d, want at least %0d", what, got, want))
    endfunction
  endclass

  // One run, then compare counters.  Derived tests set the knobs.
  class axi4_mdut_run_test extends axi4_mdut_base_test;
    `uvm_component_utils(axi4_mdut_run_test)
    logic [ADDR_W-1:0] base = 32'h0000_1000;
    int unsigned count    = 32;
    int unsigned blen     = 4;
    int unsigned max_out  = 1;
    bit          throttle = 1'b0;
    bit          wgap     = 1'b0;
    int unsigned want_err  = 0;
    int unsigned want_mism = 0;
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    task run_phase(uvm_phase phase);
      int unsigned errs, mism;
      phase.raise_objection(this);
      super.run_phase(phase);
      run_dut(base, count, blen, max_out, throttle, wgap, errs, mism);
      repeat (10) @(posedge vif.aclk);
      expect_eq("RTL err_cnt", errs, want_err);
      expect_eq("RTL mismatch_cnt", mism, want_mism);
      expect_eq("monitored write beats", moncb.wr_beats, count);
      expect_eq("monitored read beats", moncb.rd_beats, count);
      expect_eq("monitored error responses", moncb.n_err, want_err);
      expect_eq("monitored bursts crossing 4 KB", moncb.n_4k_cross, 0);
      check_more();
      phase.drop_objection(this);
    endtask
    virtual function void check_more(); endfunction
  endclass

  // INCR4 bursts, one in flight, no back-pressure.
  class axi4_mdut_smoke_test extends axi4_mdut_run_test;
    `uvm_component_utils(axi4_mdut_smoke_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void check_more();
      expect_eq("write bursts", moncb.n_wr, 8);
      expect_eq("read bursts", moncb.n_rd, 8);
    endfunction
  endclass

  // Single-beat bursts.
  class axi4_mdut_single_beat_test extends axi4_mdut_run_test;
    `uvm_component_utils(axi4_mdut_single_beat_test)
    function new(string name, uvm_component parent); super.new(name, parent); blen = 1; count = 24; endfunction
    virtual function void check_more();
      expect_eq("write bursts", moncb.n_wr, 24);
    endfunction
  endclass

  // 16-beat bursts with random ready delays on every slave channel.
  class axi4_mdut_long_burst_test extends axi4_mdut_run_test;
    `uvm_component_utils(axi4_mdut_long_burst_test)
    function new(string name, uvm_component parent); super.new(name, parent); blen = 16; count = 64; endfunction
    virtual function void post_build_cfg();
      s_cfg.slave_aw_ready_max = 3;
      s_cfg.slave_w_ready_max  = 2;
      s_cfg.slave_ar_ready_max = 3;
      s_cfg.slave_b_resp_max   = 4;
      s_cfg.slave_r_resp_max   = 4;
    endfunction
    virtual function void check_more();
      expect_eq("write bursts", moncb.n_wr, 4);
      expect_eq("read bursts", moncb.n_rd, 4);
    endfunction
  endclass

  // Four bursts in flight on four IDs, with slow responses, so the master
  // really overlaps them.
  class axi4_mdut_outstanding_test extends axi4_mdut_run_test;
    `uvm_component_utils(axi4_mdut_outstanding_test)
    function new(string name, uvm_component parent); super.new(name, parent); count = 64; max_out = 4; endfunction
    virtual function void post_build_cfg();
      s_cfg.slave_b_resp_min = 4;
      s_cfg.slave_b_resp_max = 8;
      s_cfg.slave_r_resp_min = 4;
      s_cfg.slave_r_resp_max = 8;
    endfunction
    virtual function void check_more();
      expect_ge("most writes in flight", max_wr_out, 2);
      expect_ge("most reads in flight", max_rd_out, 2);
    endfunction
  endclass

  // The slave returns B out of order and interleaves read data between IDs;
  // the master must route every beat by ID.
  class axi4_mdut_reorder_test extends axi4_mdut_run_test;
    `uvm_component_utils(axi4_mdut_reorder_test)
    // Short bursts and a long accumulation window, so several write
    // responses are waiting when the slave picks one.
    function new(string name, uvm_component parent); super.new(name, parent); count = 96; blen = 2; max_out = 4; endfunction
    virtual function void post_build_cfg();
      s_cfg.slave_reorder_b       = 1'b1;
      s_cfg.slave_b_accum_cycles  = 16;
      s_cfg.slave_reorder_r       = 1'b1;
      s_cfg.slave_r_accum_cycles  = 6;
      s_cfg.slave_interleave_r    = 1'b1;
    endfunction
    virtual function void check_more();
      `uvm_info("MDUT", $sformatf("B out of order %0d times, R interleaved %0d times, most writes in flight %0d",
                                  b_out_of_order, r_interleaves, max_wr_out), UVM_LOW)
      expect_ge("B responses out of AW order", b_out_of_order, 1);
      expect_ge("R beats interleaved between IDs", r_interleaves, 1);
    endfunction
  endclass

  // Back-pressure from both sides: random slave READY, throttled BREADY and
  // RREADY, and WVALID gaps between beats.
  class axi4_mdut_backpressure_test extends axi4_mdut_run_test;
    `uvm_component_utils(axi4_mdut_backpressure_test)
    function new(string name, uvm_component parent);
      super.new(name, parent); count = 48; blen = 8; max_out = 2; throttle = 1'b1; wgap = 1'b1;
    endfunction
    virtual function void post_build_cfg();
      s_cfg.slave_aw_random_ready = 1'b1;
      s_cfg.slave_w_random_ready  = 1'b1;
      s_cfg.slave_ar_random_ready = 1'b1;
      s_cfg.slave_aw_ready_max = 3;
      s_cfg.slave_w_ready_max  = 3;
      s_cfg.slave_ar_ready_max = 3;
    endfunction
  endclass

  // A block that runs over a 4 KB boundary: the master splits the burst there.
  class axi4_mdut_4kb_split_test extends axi4_mdut_run_test;
    `uvm_component_utils(axi4_mdut_4kb_split_test)
    function new(string name, uvm_component parent);
      super.new(name, parent); base = 32'h0000_1FC0; count = 32; blen = 16;
    endfunction
    virtual function void check_more();
      // 0x1FC0-0x1FFF (8 beats) | 0x2000-0x207F (16) | 0x2080-0x20BF (8)
      expect_eq("write bursts", moncb.n_wr, 3);
      expect_eq("read bursts", moncb.n_rd, 3);
    endfunction
  endclass

  // SLVERR on four single-beat words: four write and four read errors.
  class axi4_mdut_error_test extends axi4_mdut_run_test;
    `uvm_component_utils(axi4_mdut_error_test)
    function new(string name, uvm_component parent); super.new(name, parent); blen = 1; count = 16; want_err = 8; endfunction
    virtual function void post_build_cfg();
      s_cfg.slave_err_enable = 1'b1;
      s_cfg.slave_err_start  = 32'h0000_1010;
      s_cfg.slave_err_end    = 32'h0000_102F;
      s_cfg.slave_err_resp   = AXI4_RESP_SLVERR;
    endfunction
  endclass

  // One errored word inside an INCR4: one write response and all four beats
  // of the read burst are errors.
  class axi4_mdut_error_burst_test extends axi4_mdut_run_test;
    `uvm_component_utils(axi4_mdut_error_burst_test)
    function new(string name, uvm_component parent); super.new(name, parent); count = 16; want_err = 1 + 4; endfunction
    virtual function void post_build_cfg();
      s_cfg.slave_err_enable = 1'b1;
      s_cfg.slave_err_start  = 32'h0000_1028;
      s_cfg.slave_err_end    = 32'h0000_102F;
      s_cfg.slave_err_resp   = AXI4_RESP_DECERR;
    endfunction
  endclass

  // A slave callback answers one read burst with SLVERR.
  class axi4_mdut_cb_error_cb extends axi4_slave_cb#(ADDR_W, DATA_W, ID_W, USER_W);
    function new(string name = "axi4_mdut_cb_error_cb"); super.new(name); endfunction
    virtual function void pick_resp(uvm_component drv, axi4_item#(ADDR_W, DATA_W, ID_W, USER_W) tr,
                                    inout axi4_resp_e resp);
      if (!tr.is_write && (tr.addr == 32'h0000_1040)) resp = AXI4_RESP_SLVERR;
    endfunction
  endclass

  class axi4_mdut_cb_error_test extends axi4_mdut_run_test;
    `uvm_component_utils(axi4_mdut_cb_error_test)
    axi4_mdut_cb_error_cb ecb;
    function new(string name, uvm_component parent); super.new(name, parent); want_err = 4; endfunction
    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      ecb = new();
      uvm_callbacks#(axi4_slave_driver#(ADDR_W, DATA_W, ID_W, USER_W), axi4_slave_cb#(ADDR_W, DATA_W, ID_W, USER_W))::add(env.agents[0].s_drv, ecb);
    endfunction
  endclass

  // Three words corrupted in the slave memory after they were written; the
  // RTL master's own checker must count exactly three mismatches.
  class axi4_mdut_corrupt_read_test extends axi4_mdut_run_test;
    `uvm_component_utils(axi4_mdut_corrupt_read_test)
    logic [ADDR_W-1:0] corrupt_addrs[3] = '{32'h0000_1008, 32'h0000_1050, 32'h0000_10F8};
    function new(string name, uvm_component parent); super.new(name, parent); want_mism = 3; endfunction
    virtual function void post_build_cfg();
      uvm_config_db#(bit)::set(this, "sb", "enable", 1'b0);   // corrupted on purpose
    endfunction
    task run_phase(uvm_phase phase);
      fork
        begin
          // First AR: every write has its response, nothing is read yet.
          do @(posedge vif.aclk); while (vif.arvalid !== 1'b1);
          foreach (corrupt_addrs[i]) begin
            longint unsigned a = longint'(corrupt_addrs[i]);
            byte unsigned v = env.agents[0].s_drv.mem.backdoor_read_byte(a);
            env.agents[0].s_drv.mem.backdoor_write_byte(a, ~v);
          end
        end
      join_none
      super.run_phase(phase);
    endtask
  endclass

  // Several runs with random base, length, burst size, IDs in flight,
  // back-pressure and slave timing.
  class axi4_mdut_random_test extends axi4_mdut_base_test;
    `uvm_component_utils(axi4_mdut_random_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      s_cfg.slave_aw_ready_max = 2;
      s_cfg.slave_w_ready_max  = 2;
      s_cfg.slave_ar_ready_max = 2;
      s_cfg.slave_b_resp_max   = 5;
      s_cfg.slave_r_resp_max   = 5;
    endfunction
    task run_phase(uvm_phase phase);
      int unsigned errs, mism, total = 0;
      phase.raise_objection(this);
      super.run_phase(phase);
      for (int r = 0; r < 10; r++) begin
        logic [ADDR_W-1:0] base = ADDR_W'($urandom_range(0, 'h1BFF) * BPB);
        int unsigned count   = $urandom_range(1, 100);
        int unsigned blen    = $urandom_range(1, 16);
        int unsigned max_out = $urandom_range(1, 4);
        bit throttle = $urandom_range(0, 1);
        bit wgap     = $urandom_range(0, 1);
        run_dut(base, count, blen, max_out, throttle, wgap, errs, mism);
        expect_eq($sformatf("run %0d err_cnt", r), errs, 0);
        expect_eq($sformatf("run %0d mismatch_cnt", r), mism, 0);
        total += count;
      end
      repeat (10) @(posedge vif.aclk);
      expect_eq("monitored write beats", moncb.wr_beats, total);
      expect_eq("monitored read beats", moncb.rd_beats, total);
      expect_eq("monitored bursts crossing 4 KB", moncb.n_4k_cross, 0);
      phase.drop_objection(this);
    endtask
  endclass

endpackage
