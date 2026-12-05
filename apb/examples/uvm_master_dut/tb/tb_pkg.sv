//------------------------------------------------------------------------------
// APB master-DUT tests: the KVIPS slave agent answers an RTL APB requester.
// Each test starts the RTL master, waits for it to finish, and checks its own
// counters against what the KVIPS slave was told to do and what the KVIPS
// monitor saw.
//------------------------------------------------------------------------------
package tb_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  import apb_types_pkg::*;
  import apb_uvm_pkg::*;

  localparam int ADDR_W = 16;
  localparam int DATA_W = 32;
  localparam int NSEL   = 1;

  class apb_mdut_objtn_catcher extends uvm_report_catcher;
    function new(string name = "apb_mdut_objtn_catcher"); super.new(name); endfunction
    virtual function action_e catch();
      return (get_id() == "OBJTN_CLEAR") ? CAUGHT : THROW;
    endfunction
  endclass

  // Counts monitored transfers.
  class apb_mdut_moncb extends apb_monitor_cb#(ADDR_W, DATA_W);
    int unsigned n_wr, n_rd, n_err;
    function new(string name = "apb_mdut_moncb"); super.new(name); endfunction
    virtual function void observed(uvm_component mon, apb_item#(ADDR_W, DATA_W) tr);
      if (tr.write) n_wr++; else n_rd++;
      if (tr.slverr) n_err++;
    endfunction
  endclass

  class apb_mdut_base_test extends uvm_test;
    `uvm_component_utils(apb_mdut_base_test)

    typedef virtual apb_if #(ADDR_W, DATA_W, NSEL) apb_vif_t;
    typedef virtual apb_mdut_ctrl_if #(ADDR_W)      ctrl_vif_t;
    apb_vif_t  vif;
    ctrl_vif_t ctrl;

    apb_env_cfg#(ADDR_W, DATA_W, NSEL) env_cfg;
    apb_env#(ADDR_W, DATA_W, NSEL)     env;
    apb_scoreboard#(ADDR_W, DATA_W)    sb;
    apb_cfg#(ADDR_W, DATA_W, NSEL)     s_cfg;
    apb_mdut_moncb                     moncb;

    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    virtual function void post_build_cfg(); endfunction

    function void build_phase(uvm_phase phase);
      apb_agent_cfg#(ADDR_W, DATA_W, NSEL) a;
      super.build_phase(phase);
`ifdef VERILATOR
      begin
        apb_mdut_objtn_catcher c = new();
        uvm_report_cb::add(null, c);
      end
`endif
`ifdef UVM_NO_DPI
      uvm_root::get().set_report_severity_id_action(UVM_WARNING, "UVM/COMP/NAME", UVM_NO_ACTION);
      uvm_root::get().set_report_severity_id_action(UVM_INFO, "UVM/COMP/NAMECHECK", UVM_NO_ACTION);
`endif
      if (!uvm_config_db#(virtual interface apb_if #(ADDR_W, DATA_W, NSEL))::get(this, "", "vif", vif))
        `uvm_fatal("MDUT", "missing vif")
      if (!uvm_config_db#(virtual interface apb_mdut_ctrl_if #(ADDR_W))::get(this, "", "ctrl", ctrl))
        `uvm_fatal("MDUT", "missing ctrl")

      env_cfg = apb_env_cfg#(ADDR_W, DATA_W, NSEL)::type_id::create("env_cfg");
      s_cfg = apb_cfg#(ADDR_W, DATA_W, NSEL)::type_id::create("s_cfg");
      s_cfg.vif = vif;
      s_cfg.protocol = APB_PROTOCOL_APB4;
      s_cfg.allow_wait_states = 1'b1;
      s_cfg.min_wait_cycles = 0;
      s_cfg.max_wait_cycles = 0;
      s_cfg.monitor_enable = 1'b1;      // the only agent, so it also monitors
      s_cfg.coverage_enable = 1'b1;
      a = apb_agent_cfg#(ADDR_W, DATA_W, NSEL)::type_id::create("s_agent_cfg");
      a.set_role_slave();
      a.is_active = UVM_ACTIVE;
      a.cfg = s_cfg;
      env_cfg.add_agent_cfg(a);
      post_build_cfg();

      uvm_config_db#(apb_env_cfg#(ADDR_W, DATA_W, NSEL))::set(this, "env", "cfg", env_cfg);
      env = apb_env#(ADDR_W, DATA_W, NSEL)::type_id::create("env", this);
      sb = apb_scoreboard#(ADDR_W, DATA_W)::type_id::create("sb", this);
    endfunction

    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      env.ap.connect(sb.analysis_export);
      moncb = new();
      uvm_callbacks#(apb_monitor#(ADDR_W, DATA_W, NSEL), apb_monitor_cb#(ADDR_W, DATA_W))::add(env.agents[0].monitor, moncb);
    endfunction

    // Start the RTL master and wait until it reports done.
    task run_dut(logic [ADDR_W-1:0] base, int unsigned count, bit hold,
                 output int unsigned errs, output int unsigned mism);
      int unsigned guard = 0;
      wait (vif.PRESETn === 1'b1);
      @(posedge vif.PCLK);
      ctrl.base <= base;
      ctrl.count <= count[7:0];
      ctrl.hold_psel <= hold;
      ctrl.start <= 1'b1;
      @(posedge vif.PCLK);
      ctrl.start <= 1'b0;
      @(posedge vif.PCLK);
      while (ctrl.done !== 1'b1) begin
        @(posedge vif.PCLK);
        if (++guard > 200000) `uvm_fatal("MDUT", "RTL master never finished")
      end
      errs = ctrl.err_cnt;
      mism = ctrl.mismatch_cnt;
      `uvm_info("MDUT", $sformatf("RTL master: base=0x%0h count=%0d hold_psel=%0d -> err_cnt=%0d mismatch_cnt=%0d",
                                  base, count, hold, errs, mism), UVM_LOW)
    endtask

    function void expect_eq(string what, int unsigned got, int unsigned want);
      if (got != want) `uvm_error("MDUT", $sformatf("%s = %0d, want %0d", what, got, want))
    endfunction
  endclass

  // One run, then compare counters.  Derived tests set the knobs.
  class apb_mdut_run_test extends apb_mdut_base_test;
    `uvm_component_utils(apb_mdut_run_test)
    logic [ADDR_W-1:0] base = 16'h0100;
    int unsigned count = 16;
    bit          hold  = 1'b0;
    int unsigned want_err = 0;
    int unsigned want_mism = 0;
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    task run_phase(uvm_phase phase);
      int unsigned errs, mism;
      phase.raise_objection(this);
      run_dut(base, count, hold, errs, mism);
      repeat (5) @(posedge vif.PCLK);
      expect_eq("RTL err_cnt", errs, want_err);
      expect_eq("RTL mismatch_cnt", mism, want_mism);
      expect_eq("monitored writes", moncb.n_wr, count);
      expect_eq("monitored reads", moncb.n_rd, count);
      expect_eq("monitored PSLVERR", moncb.n_err, want_err);
      phase.drop_objection(this);
    endtask
  endclass

  // Zero wait states, IDLE between transfers.
  class apb_mdut_smoke_test extends apb_mdut_run_test;
    `uvm_component_utils(apb_mdut_smoke_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
  endclass

  // Random 0-6 wait states on every transfer.
  class apb_mdut_wait_state_test extends apb_mdut_run_test;
    `uvm_component_utils(apb_mdut_wait_state_test)
    function new(string name, uvm_component parent); super.new(name, parent); count = 48; endfunction
    virtual function void post_build_cfg();
      s_cfg.min_wait_cycles = 0;
      s_cfg.max_wait_cycles = 6;
    endfunction
  endclass

  // PSEL held between transfers (no IDLE), with some wait states.
  class apb_mdut_back_to_back_test extends apb_mdut_run_test;
    `uvm_component_utils(apb_mdut_back_to_back_test)
    int unsigned idle_cycles;
    function new(string name, uvm_component parent); super.new(name, parent); hold = 1'b1; count = 32; endfunction
    virtual function void post_build_cfg();
      s_cfg.min_wait_cycles = 0;
      s_cfg.max_wait_cycles = 2;
    endfunction
    task run_phase(uvm_phase phase);
      fork
        forever begin
          @(posedge vif.PCLK);
          if ((ctrl.busy === 1'b1) && (vif.PSEL[0] !== 1'b1)) idle_cycles++;
        end
      join_none
      super.run_phase(phase);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      // busy rises one cycle before the first SETUP; nothing else may be idle.
      if (idle_cycles > 1) `uvm_error("MDUT", $sformatf("PSEL dropped for %0d cycles while busy", idle_cycles))
    endfunction
  endclass

  // PSLVERR on four words: four write errors and four read errors, and the
  // errored reads are not compared.
  class apb_mdut_slverr_test extends apb_mdut_run_test;
    `uvm_component_utils(apb_mdut_slverr_test)
    function new(string name, uvm_component parent); super.new(name, parent); want_err = 8; endfunction
    virtual function void post_build_cfg();
      s_cfg.slverr_enable = 1'b1;
      s_cfg.slverr_pct = 100;
      s_cfg.slverr_start = 16'h0110;
      s_cfg.slverr_end   = 16'h011F;
      s_cfg.max_wait_cycles = 2;
    endfunction
  endclass

  // The KVIPS slave corrupts the read data of three words through a callback;
  // the RTL master's own checker must count exactly three mismatches.
  class apb_mdut_corrupt_cb extends apb_slave_cb#(ADDR_W, DATA_W);
    function new(string name = "apb_mdut_corrupt_cb"); super.new(name); endfunction
    virtual function void pre_respond(uvm_component drv, apb_item#(ADDR_W, DATA_W) tr);
      if (!tr.write && (tr.addr inside {16'h0104, 16'h0118, 16'h012C})) tr.rdata = ~tr.rdata;
    endfunction
  endclass

  class apb_mdut_corrupt_read_test extends apb_mdut_run_test;
    `uvm_component_utils(apb_mdut_corrupt_read_test)
    apb_mdut_corrupt_cb ccb;
    function new(string name, uvm_component parent); super.new(name, parent); want_mism = 3; endfunction
    virtual function void post_build_cfg();
      uvm_config_db#(bit)::set(this, "sb", "enable", 1'b0);  // corrupted on purpose
    endfunction
    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      ccb = new();
      uvm_callbacks#(apb_slave_driver#(ADDR_W, DATA_W, NSEL), apb_slave_cb#(ADDR_W, DATA_W))::add(env.agents[0].s_drv, ccb);
    endfunction
  endclass

  // Several runs with random base, length, PSEL mode and wait states.
  class apb_mdut_random_test extends apb_mdut_base_test;
    `uvm_component_utils(apb_mdut_random_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      s_cfg.min_wait_cycles = 0;
      s_cfg.max_wait_cycles = 4;
    endfunction
    task run_phase(uvm_phase phase);
      int unsigned errs, mism, total = 0;
      phase.raise_objection(this);
      for (int r = 0; r < 8; r++) begin
        logic [ADDR_W-1:0] base = ADDR_W'($urandom_range(0, 255) * 4);
        int unsigned count = $urandom_range(1, 64);
        bit hold = $urandom_range(0, 1);
        run_dut(base, count, hold, errs, mism);
        expect_eq($sformatf("run %0d err_cnt", r), errs, 0);
        expect_eq($sformatf("run %0d mismatch_cnt", r), mism, 0);
        total += 2 * count;
      end
      repeat (5) @(posedge vif.PCLK);
      expect_eq("monitored transfers", moncb.n_wr + moncb.n_rd, total);
      phase.drop_objection(this);
    endtask
  endclass

endpackage
