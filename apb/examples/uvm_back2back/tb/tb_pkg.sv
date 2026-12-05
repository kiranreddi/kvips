//------------------------------------------------------------------------------
// APB Demo TB Package
//------------------------------------------------------------------------------

package tb_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  import apb_types_pkg::*;
  import apb_uvm_pkg::*;
  import kvips_ral_example_pkg::*;

  class apb_objtn_clear_catcher extends uvm_report_catcher;
    function new(string name = "apb_objtn_clear_catcher");
      super.new(name);
    endfunction

    virtual function action_e catch();
      if (get_id() == "OBJTN_CLEAR") begin
        return CAUGHT;
      end
      return THROW;
    endfunction
  endclass

  class apb_b2b_base_test extends uvm_test;
    `uvm_component_utils(apb_b2b_base_test)

    localparam int ADDR_W = 16;
    localparam int DATA_W = 32;
    localparam int NSEL   = 1;

    typedef virtual apb_if #(ADDR_W, DATA_W, NSEL) apb_vif_t;
    apb_vif_t vif;

    apb_env_cfg#(ADDR_W, DATA_W, NSEL) env_cfg;
    apb_env#(ADDR_W, DATA_W, NSEL)     env;
    apb_txn_logger#(ADDR_W, DATA_W)    logger;
    apb_scoreboard#(ADDR_W, DATA_W)    sb;

    apb_cfg#(ADDR_W, DATA_W, NSEL) m_cfg;
    apb_cfg#(ADDR_W, DATA_W, NSEL) s_cfg;

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    // Hook for derived tests to tweak cfg after creation.
    virtual function void post_build_cfg();
    endfunction

    function void build_phase(uvm_phase phase);
      super.build_phase(phase);

`ifdef VERILATOR
  uvm_root::get().set_report_severity_id_action(UVM_WARNING, "OBJTN_CLEAR", UVM_NO_ACTION);
  begin
    apb_objtn_clear_catcher c;
    c = new();
    uvm_report_cb::add(null, c);
  end
`endif
`ifdef UVM_NO_DPI
      uvm_root::get().set_report_severity_id_action(UVM_WARNING, "UVM/COMP/NAME", UVM_NO_ACTION);
      uvm_root::get().set_report_severity_id_action(UVM_INFO, "UVM/COMP/NAMECHECK", UVM_NO_ACTION);
`endif

      if (!uvm_config_db#(virtual interface apb_if #(ADDR_W, DATA_W, NSEL))::get(this, "", "vif", vif)) begin
        `uvm_fatal("APB_TB", "Missing vif in config DB (key: vif)")
      end

      env_cfg = apb_env_cfg#(ADDR_W, DATA_W, NSEL)::type_id::create("env_cfg");

      // Master agent
      begin
        apb_agent_cfg#(ADDR_W, DATA_W, NSEL) a;
        m_cfg = apb_cfg#(ADDR_W, DATA_W, NSEL)::type_id::create("m_cfg");
        m_cfg.vif = vif;
        m_cfg.apply_plusargs();
        if ($test$plusargs("VIP_TRACE")) m_cfg.trace_enable = 1'b1;
        if ($test$plusargs("VIP_TR")) m_cfg.tr_record_enable = 1'b1;
        if ($test$plusargs("VIP_COV")) m_cfg.coverage_enable = 1'b1;
        if ($test$plusargs("VIP_DROP_PSEL_OFF")) m_cfg.drop_psel_between = 1'b0;

        a = apb_agent_cfg#(ADDR_W, DATA_W, NSEL)::type_id::create("m_agent_cfg");
        a.set_role_master();
        a.is_active = UVM_ACTIVE;
        a.cfg = m_cfg;
        env_cfg.add_agent_cfg(a);
      end

      // Slave agent
      begin
        apb_agent_cfg#(ADDR_W, DATA_W, NSEL) a;
        s_cfg = apb_cfg#(ADDR_W, DATA_W, NSEL)::type_id::create("s_cfg");
        s_cfg.vif = vif;
        s_cfg.apply_plusargs();
        // Disable to avoid duplicate monitoring when master+slave share a vif.
        s_cfg.monitor_enable = 1'b0;
        if ($test$plusargs("VIP_TRACE")) s_cfg.trace_enable = 1'b1;
        if ($test$plusargs("VIP_TR")) s_cfg.tr_record_enable = 1'b1;

        a = apb_agent_cfg#(ADDR_W, DATA_W, NSEL)::type_id::create("s_agent_cfg");
        a.set_role_slave();
        a.is_active = UVM_ACTIVE;
        a.cfg = s_cfg;
        env_cfg.add_agent_cfg(a);
      end

      post_build_cfg();

      uvm_config_db#(apb_env_cfg#(ADDR_W, DATA_W, NSEL))::set(this, "env", "cfg", env_cfg);
      env = apb_env#(ADDR_W, DATA_W, NSEL)::type_id::create("env", this);
      logger = apb_txn_logger#(ADDR_W, DATA_W)::type_id::create("logger", this);
      if ($test$plusargs("VIP_TRACE")) logger.enable = 1'b1;
      sb = apb_scoreboard#(ADDR_W, DATA_W)::type_id::create("sb", this);
    endfunction

    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      env.ap.connect(logger.analysis_export);
      env.ap.connect(sb.analysis_export);
    endfunction

    function void end_of_elaboration_phase(uvm_phase phase);
      super.end_of_elaboration_phase(phase);
      `uvm_info("APB_TB",
        $sformatf("APB mode=%s (plusarg +APB_PROTOCOL=APB3|APB4)",
          (m_cfg.protocol == APB_PROTOCOL_APB3) ? "APB3" : "APB4"),
        UVM_LOW)
    endfunction
  endclass

  class apb_b2b_reset_sanity_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_b2b_reset_sanity_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      repeat (20) @(posedge vif.PCLK);
      phase.drop_objection(this);
    endtask
  endclass

  class apb_b2b_smoke_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_b2b_smoke_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    task run_phase(uvm_phase phase);
      apb_sequencer#(ADDR_W, DATA_W) seqr;
      apb_smoke_rw_seq#(ADDR_W, DATA_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      seq = new("seq");
      seq.num_txns = 10;
      seq.base_addr = '0;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class apb_b2b_wait_state_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_b2b_wait_state_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      s_cfg.allow_wait_states = 1'b1;
      s_cfg.min_wait_cycles = 0;
      s_cfg.max_wait_cycles = 8;
    endfunction
    task run_phase(uvm_phase phase);
      apb_sequencer#(ADDR_W, DATA_W) seqr;
      apb_random_stress_seq#(ADDR_W, DATA_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      seq = new("seq");
      seq.num_txns = 200;
      seq.enable_apb4 = m_cfg.is_apb4();
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class apb_b2b_back_to_back_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_b2b_back_to_back_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      m_cfg.drop_psel_between = 1'b0;
    endfunction
    task run_phase(uvm_phase phase);
      apb_sequencer#(ADDR_W, DATA_W) seqr;
      apb_random_stress_seq#(ADDR_W, DATA_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      seq = new("seq");
      seq.num_txns = 500;
      seq.wr_pct = 50;
      seq.enable_apb4 = m_cfg.is_apb4();
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class apb_b2b_error_injection_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_b2b_error_injection_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      s_cfg.slverr_enable = 1'b1;
      s_cfg.slverr_pct = 100;
      s_cfg.slverr_start = 16'h0080;
      s_cfg.slverr_end   = 16'h00FF;
      // Disable scoreboard (reads in error region are expected to error).
      uvm_config_db#(bit)::set(this, "sb", "enable", 1'b0);
    endfunction
    task run_phase(uvm_phase phase);
      apb_sequencer#(ADDR_W, DATA_W) seqr;
      apb_random_stress_seq#(ADDR_W, DATA_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      seq = new("seq");
      seq.num_txns = 200;
      seq.base_addr = 16'h0000;
      seq.span_bytes = 256;
      seq.enable_apb4 = m_cfg.is_apb4();
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class apb_b2b_apb4_strobe_mask_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_b2b_apb4_strobe_mask_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      // Keep directed PSTRB/PPROT stable for this test.
      m_cfg.randomize_pstrb = 1'b0;
      m_cfg.randomize_pprot = 1'b0;
    endfunction
    task run_phase(uvm_phase phase);
      apb_sequencer#(ADDR_W, DATA_W) seqr;
      phase.raise_objection(this);
      if (!m_cfg.is_apb4()) begin
        `uvm_info("APB_TB", "Skipping APB4-only test in APB3 mode", UVM_LOW)
        phase.drop_objection(this);
        return;
      end
      seqr = env.get_master_sequencer(0);
      begin
        apb_apb4_strobe_mask_seq#(ADDR_W, DATA_W) seq;
        seq = new("seq");
        seq.addr = 16'h0010;
        seq.full_data = 32'hA5A5_5A5A;
        seq.mask_data = 32'hDEAD_BEEF;
        seq.strb = 4'b0001; // Update byte0 only (little-endian lane 0).
        seq.prot = 3'b000;
        seq.start(seqr);
      end
      phase.drop_objection(this);
    endtask
  endclass

  class apb_b2b_apb4_pprot_variation_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_b2b_apb4_pprot_variation_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      m_cfg.randomize_pprot = 1'b1;
    endfunction
    task run_phase(uvm_phase phase);
      apb_sequencer#(ADDR_W, DATA_W) seqr;
      apb_random_stress_seq#(ADDR_W, DATA_W) seq;
      phase.raise_objection(this);
      if (!m_cfg.is_apb4()) begin
        `uvm_info("APB_TB", "Skipping APB4-only test in APB3 mode", UVM_LOW)
        phase.drop_objection(this);
        return;
      end
      seqr = env.get_master_sequencer(0);
      seq = new("seq");
      seq.num_txns = 500;
      seq.enable_apb4 = 1'b1;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  // Coverage closure: every bin of the portable model.  100% in APB4 mode;
  // APB3 mode declares no PSTRB/PPROT bins, so the same goal applies.
  class apb_b2b_coverage_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_b2b_coverage_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      m_cfg.coverage_enable = 1'b1;
      m_cfg.randomize_pprot = 1'b1;
      m_cfg.randomize_pstrb = 1'b0;
      s_cfg.allow_wait_states = 1'b1;
      s_cfg.min_wait_cycles = 0;
      s_cfg.max_wait_cycles = 10;
      s_cfg.slverr_enable = 1'b1;
      s_cfg.slverr_pct = 100;
      s_cfg.slverr_start = 16'h0F00;
      s_cfg.slverr_end   = 16'h0FFF;
      uvm_config_db#(bit)::set(this, "sb", "enable", 1'b0);
    endfunction
    function void end_of_elaboration_phase(uvm_phase phase);
      super.end_of_elaboration_phase(phase);
      env.agents[0].monitor.kcov.goal = 100.0;
      // All-low PSTRB writes are legal APB4; this test sends some.
      vif.kvips_apb_zero_strb_ok = 1'b1;
    endfunction
    task run_phase(uvm_phase phase);
      apb_sequencer#(ADDR_W, DATA_W) seqr;
      apb_random_stress_seq#(ADDR_W, DATA_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      // Phase 1: wait states and errors, idle cycles between transfers.
      seq = new("cov_waits");
      seq.num_txns = 400;
      seq.span_bytes = 4096;
      seq.enable_apb4 = m_cfg.is_apb4();
      seq.allow_zero_strobes = 1'b1;
      seq.start(seqr);
      // Phase 2: no wait states, PSEL held: back-to-back transfers.
      s_cfg.max_wait_cycles = 0;
      m_cfg.drop_psel_between = 1'b0;
      seq = new("cov_b2b");
      seq.num_txns = 200;
      seq.enable_apb4 = m_cfg.is_apb4();
      seq.allow_zero_strobes = 1'b1;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  //----------------------------------------------------------------------------
  // Negative tests: one deliberate violation each.  A test passes only if its
  // own assertion fires and no other does.
  //----------------------------------------------------------------------------
  class apb_neg_base_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_neg_base_test)
    int unsigned rule;
    apb_fault_e  fault = APB_FAULT_NONE;
    bit          x_fault;     // needs a 4-state simulator
    bit          needs_nsel2; // needs NSEL > 1
    int unsigned min_wait = 2;
    int unsigned max_wait = 4;
    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    function bit not_applicable(output string why);
      why = "";
`ifdef VERILATOR
      if (x_fault) why = "checks X/Z values; Verilator is 2-state, so this fault cannot be seen here. Run on a 4-state simulator.";
`endif
      if (needs_nsel2 && (NSEL < 2)) why = "needs an interface with more than one PSEL (this bench has NSEL=1).";
      return (why != "");
    endfunction

    virtual function void post_build_cfg();
      string why;
      if (!not_applicable(why)) m_cfg.fault = fault;
      s_cfg.allow_wait_states = 1'b1;
      s_cfg.min_wait_cycles = min_wait;
      s_cfg.max_wait_cycles = max_wait;
      uvm_config_db#(bit)::set(this, "sb", "enable", 1'b0);
    endfunction

    function void end_of_elaboration_phase(uvm_phase phase);
      super.end_of_elaboration_phase(phase);
      vif.kvips_apb_expect_rule = rule;
    endfunction

    task run_phase(uvm_phase phase);
      apb_random_stress_seq#(ADDR_W, DATA_W) seq;
      phase.raise_objection(this);
      seq = new("neg");
      seq.num_txns = 20;
      seq.enable_apb4 = m_cfg.is_apb4();
      seq.start(env.get_master_sequencer(0));
      repeat (10) @(posedge vif.PCLK);
      phase.drop_objection(this);
    endtask

    function void check_phase(uvm_phase phase);
      string why;
      super.check_phase(phase);
      if (not_applicable(why)) begin
        `uvm_info("APB_NEG", $sformatf("P%0d %s", rule, why), UVM_LOW)
        return;
      end
      if (vif.kvips_apb_hits[rule] == 0)
        `uvm_error("APB_NEG", $sformatf("%s did not trip assertion P%0d", fault.name(), rule))
      else
        `uvm_info("APB_NEG", $sformatf("%s tripped P%0d %0d time(s), as expected", fault.name(), rule,
                                       vif.kvips_apb_hits[rule]), UVM_LOW)
      for (int i = 0; i < 16; i++)
        if ((i != rule) && (vif.kvips_apb_hits[i] != 0))
          `uvm_error("APB_NEG", $sformatf("%s also tripped P%0d", fault.name(), i))
    endfunction
  endclass

`define APB_NEG_TEST(NAME, RULE, FAULT, XF, NS2) \
  class NAME extends apb_neg_base_test; \
    `uvm_component_utils(NAME) \
    function new(string name, uvm_component parent); \
      super.new(name, parent); \
      rule = RULE; fault = FAULT; x_fault = XF; needs_nsel2 = NS2; \
    endfunction \
  endclass

  `APB_NEG_TEST(apb_neg_p1_penable_no_psel_test,  1,  APB_FAULT_PENABLE_NO_PSEL, 0, 0)
  `APB_NEG_TEST(apb_neg_p2_skip_setup_test,       2,  APB_FAULT_SKIP_SETUP,      0, 0)
  `APB_NEG_TEST(apb_neg_p3_setup_abort_test,      3,  APB_FAULT_SETUP_ABORT,     0, 0)
  `APB_NEG_TEST(apb_neg_p4_wait_change_test,      4,  APB_FAULT_WAIT_CHANGE,     0, 0)
  `APB_NEG_TEST(apb_neg_p5_setup_change_test,     5,  APB_FAULT_SETUP_CHANGE,    0, 0)
  `APB_NEG_TEST(apb_neg_p6_penable_stuck_test,    6,  APB_FAULT_PENABLE_STUCK,   0, 0)
  `APB_NEG_TEST(apb_neg_p7_x_ctrl_test,           7,  APB_FAULT_X_CTRL,          1, 0)
  `APB_NEG_TEST(apb_neg_p8_multi_psel_test,       8,  APB_FAULT_MULTI_PSEL,      0, 1)
  `APB_NEG_TEST(apb_neg_p9_pstrb_on_read_test,    9,  APB_FAULT_PSTRB_ON_READ,   0, 0)
  `APB_NEG_TEST(apb_neg_p10_x_pprot_test,         10, APB_FAULT_X_PPROT,         1, 0)
  `APB_NEG_TEST(apb_neg_p11_zero_strb_write_test, 11, APB_FAULT_ZERO_STRB_WRITE, 0, 0)

  // P12: arm a 3-cycle wait limit, then make the slave wait 5 to 8 cycles.
  class apb_neg_p12_max_wait_test extends apb_neg_base_test;
    `uvm_component_utils(apb_neg_p12_max_wait_test)
    function new(string name, uvm_component parent);
      super.new(name, parent);
      rule = 12; min_wait = 5; max_wait = 8;
    endfunction
    function void end_of_elaboration_phase(uvm_phase phase);
      super.end_of_elaboration_phase(phase);
      vif.kvips_apb_max_wait = 3;
    endfunction
  endclass

  // P12 armed on traffic that meets it stays quiet.
  class apb_b2b_max_wait_pass_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_b2b_max_wait_pass_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      s_cfg.allow_wait_states = 1'b1;
      s_cfg.min_wait_cycles = 0;
      s_cfg.max_wait_cycles = 4;
    endfunction
    function void end_of_elaboration_phase(uvm_phase phase);
      super.end_of_elaboration_phase(phase);
      vif.kvips_apb_max_wait = 4;
    endfunction
    task run_phase(uvm_phase phase);
      apb_random_stress_seq#(ADDR_W, DATA_W) seq;
      phase.raise_objection(this);
      seq = new("maxw");
      seq.num_txns = 200;
      seq.enable_apb4 = m_cfg.is_apb4();
      seq.start(env.get_master_sequencer(0));
      phase.drop_objection(this);
    endtask
  endclass

  class apb_b2b_random_stress_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_b2b_random_stress_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      s_cfg.allow_wait_states = 1'b1;
      s_cfg.min_wait_cycles = 0;
      s_cfg.max_wait_cycles = 8;
      if (m_cfg.is_apb4()) begin
        m_cfg.randomize_pstrb = 1'b1;
        m_cfg.randomize_pprot = 1'b1;
      end
    endfunction
    task run_phase(uvm_phase phase);
      apb_sequencer#(ADDR_W, DATA_W) seqr;
      apb_random_stress_seq#(ADDR_W, DATA_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      seq = new("seq");
      seq.num_txns = 2000;
      seq.enable_apb4 = m_cfg.is_apb4();
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  //--------------------------------------------------------------------------
  // RAL tests: kvips_example_reg_block accessed through apb_reg_adapter.
  // The slave memory model backs the registers.  Prediction is explicit
  // (monitor -> apb_reg_predictor) unless use_auto_predict is set.
  //--------------------------------------------------------------------------
  class apb_ral_base_test extends apb_b2b_base_test;
    `uvm_component_utils(apb_ral_base_test)

    kvips_example_reg_block              regmodel;
    apb_reg_adapter#(ADDR_W, DATA_W)     adapter;
    apb_reg_predictor#(ADDR_W, DATA_W)   predictor;
    bit use_auto_predict = 1'b0;
    uvm_reg_addr_t reg_base = 'h0200;

    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    function void build_phase(uvm_phase phase);
      super.build_phase(phase);
      regmodel = kvips_example_reg_block::type_id::create("regmodel");
      regmodel.build_block(reg_base, DATA_W / 8);
      adapter = apb_reg_adapter#(ADDR_W, DATA_W)::type_id::create("adapter");
      if (!use_auto_predict)
        predictor = apb_reg_predictor#(ADDR_W, DATA_W)::type_id::create("predictor", this);
      // The scoreboard is redundant here; the register layer checks data.
      uvm_config_db#(bit)::set(this, "sb", "enable", 1'b0);
    endfunction

    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      regmodel.bus_map.set_sequencer(env.get_master_sequencer(0), adapter);
      if (use_auto_predict) begin
        regmodel.bus_map.set_auto_predict(1);
      end else begin
        regmodel.bus_map.set_auto_predict(0);
        predictor.map     = regmodel.bus_map;
        predictor.adapter = adapter;
        env.ap.connect(predictor.bus_in);
      end
    endfunction

    // Derived tests put their register work here.
    virtual task ral_body(uvm_phase phase);
    endtask

    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      @(posedge vif.PCLK iff vif.PRESETn === 1'b1);
      repeat (2) @(posedge vif.PCLK);
      ral_body(phase);
      repeat (5) @(posedge vif.PCLK);
      phase.drop_objection(this);
    endtask

    task run_ral_seq(kvips_ral_base_seq seq);
      seq.blk   = regmodel;
      seq.model = regmodel;
      seq.start(null);
      if (seq.errors != 0)
        `uvm_error("APB_RAL", $sformatf("%s finished with %0d errors", seq.get_name(), seq.errors))
    endtask
  endclass

  class apb_ral_hw_reset_test extends apb_ral_base_test;
    `uvm_component_utils(apb_ral_hw_reset_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_reg_hw_reset_seq seq = uvm_reg_hw_reset_seq::type_id::create("hw_reset");
      seq.model = regmodel;
      seq.start(null);
    endtask
  endclass

  class apb_ral_bit_bash_test extends apb_ral_base_test;
    `uvm_component_utils(apb_ral_bit_bash_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_reg_bit_bash_seq seq = uvm_reg_bit_bash_seq::type_id::create("bit_bash");
      seq.model = regmodel;
      seq.start(null);
    endtask
  endclass

  class apb_ral_mem_walk_test extends apb_ral_base_test;
    `uvm_component_utils(apb_ral_mem_walk_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_mem_walk_seq walk = uvm_mem_walk_seq::type_id::create("mem_walk");
      kvips_ral_mem_seq mseq = kvips_ral_mem_seq::type_id::create("mem_rw");
      walk.model = regmodel;
      walk.start(null);
      run_ral_seq(mseq);
    endtask
  endclass

  class apb_ral_mirror_test extends apb_ral_base_test;
    `uvm_component_utils(apb_ral_mirror_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      kvips_ral_mirror_seq seq = kvips_ral_mirror_seq::type_id::create("mirror");
      seq.rounds = 6;
      run_ral_seq(seq);
    endtask
  endclass

  class apb_ral_field_test extends apb_ral_base_test;
    `uvm_component_utils(apb_ral_field_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      kvips_ral_field_seq seq = kvips_ral_field_seq::type_id::create("fields");
      run_ral_seq(seq);
    endtask
  endclass

  // Same mirror traffic, but with the map predicting on its own (no monitor).
  class apb_ral_auto_predict_test extends apb_ral_base_test;
    `uvm_component_utils(apb_ral_auto_predict_test)
    function new(string name, uvm_component parent); super.new(name, parent); use_auto_predict = 1'b1; endfunction
    virtual task ral_body(uvm_phase phase);
      kvips_ral_mirror_seq seq = kvips_ral_mirror_seq::type_id::create("mirror");
      run_ral_seq(seq);
    endtask
  endclass

  // PSLVERR on a register address must come back as UVM_NOT_OK, and wait
  // states must not disturb register data.
  class apb_ral_error_status_test extends apb_ral_base_test;
    `uvm_component_utils(apb_ral_error_status_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      s_cfg.slverr_enable   = 1'b1;
      s_cfg.slverr_pct      = 100;
      s_cfg.slverr_start    = 16'h021C; // DMA_ADDR only
      s_cfg.slverr_end      = 16'h021F;
      s_cfg.allow_wait_states = 1'b1;
      s_cfg.min_wait_cycles = 0;
      s_cfg.max_wait_cycles = 5;
    endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_status_e st;
      uvm_reg_data_t v;
      regmodel.dma_addr.write(st, 32'h1234_5678);
      if (st != UVM_NOT_OK) `uvm_error("APB_RAL", $sformatf("DMA_ADDR write: expected UVM_NOT_OK, got %s", st.name()))
      regmodel.dma_addr.read(st, v);
      if (st != UVM_NOT_OK) `uvm_error("APB_RAL", $sformatf("DMA_ADDR read: expected UVM_NOT_OK, got %s", st.name()))
      regmodel.scratch.write(st, 32'hCAFE_F00D);
      if (st != UVM_IS_OK) `uvm_error("APB_RAL", "SCRATCH write should succeed")
      regmodel.scratch.mirror(st, UVM_CHECK);
      if (st != UVM_IS_OK) `uvm_error("APB_RAL", "SCRATCH mirror should succeed")
    endtask
  endclass

endpackage
