//------------------------------------------------------------------------------
// Demo TB Package
//------------------------------------------------------------------------------

package tb_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  import axi4_types_pkg::*;
  import axi4_uvm_pkg::*;
  import kvips_ral_example_pkg::*;

  class axi4_objtn_clear_catcher extends uvm_report_catcher;
    function new(string name = "axi4_objtn_clear_catcher");
      super.new(name);
    endfunction

    virtual function action_e catch();
      if (get_id() == "OBJTN_CLEAR") begin
        return CAUGHT;
      end
      return THROW;
    endfunction
  endclass

  class axi4_b2b_base_test extends uvm_test;
    `uvm_component_utils(axi4_b2b_base_test)

    localparam int ADDR_W = 32;
    localparam int DATA_W = 64;
    localparam int ID_W   = 4;
    localparam int USER_W = 1;

  `ifdef VERILATOR
      virtual axi4_if #(ADDR_W, DATA_W, ID_W, USER_W) vif;
    `else
      typedef virtual axi4_if #(ADDR_W, DATA_W, ID_W, USER_W) axi4_vif_t;
      axi4_vif_t vif;
    `endif

    axi4_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W) env_cfg;
    axi4_env#(ADDR_W, DATA_W, ID_W, USER_W)     env;
    axi4_txn_logger#(ADDR_W, DATA_W, ID_W, USER_W) logger;
    axi4_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W) sb;

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    // Hook for derived tests to tweak config after creation.
    virtual function void post_build_cfg();
    endfunction

    function void build_phase(uvm_phase phase);
      super.build_phase(phase);

`ifdef VERILATOR
      uvm_root::get().set_report_severity_id_action(UVM_WARNING, "OBJTN_CLEAR", UVM_NO_ACTION);
      uvm_root::get().set_report_id_action("OBJTN_CLEAR", UVM_NO_ACTION);
      begin
        uvm_phase run_phase;
        uvm_objection run_obj;
        run_phase = uvm_run_phase::get();
        run_obj = (run_phase == null) ? null : run_phase.get_objection();
        if (run_obj != null) begin
          run_obj.set_report_severity_id_action(UVM_WARNING, "OBJTN_CLEAR", UVM_NO_ACTION);
          run_obj.set_report_id_action("OBJTN_CLEAR", UVM_NO_ACTION);
        end
      end
      begin
        axi4_objtn_clear_catcher c;
        c = new();
        uvm_report_cb::add(null, c);
      end
`endif
`ifdef UVM_NO_DPI
      uvm_root::get().set_report_severity_id_action(UVM_WARNING, "UVM/COMP/NAME", UVM_NO_ACTION);
      uvm_root::get().set_report_severity_id_action(UVM_INFO, "UVM/COMP/NAMECHECK", UVM_NO_ACTION);
`endif

      if (!uvm_config_db#(virtual interface axi4_if #(ADDR_W, DATA_W, ID_W, USER_W))::get(this, "", "vif", vif)) begin
        `uvm_fatal(get_type_name(), "Missing vif in config DB (key: vif)")
      end

      env_cfg = axi4_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("env_cfg");

      // Agent 0: Master
      begin
        axi4_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) m_cfg;
        int unsigned mo;
        int unsigned win;
        m_cfg = axi4_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("m_cfg");
        m_cfg.set_role_master();
        m_cfg.vif = vif;
        m_cfg.monitor_enable = 1'b1;
        if ($test$plusargs("VIP_TRACE")) m_cfg.trace_enable = 1'b1;
        if ($test$plusargs("VIP_TR")) m_cfg.tr_record_enable = 1'b1;
        if ($test$plusargs("VIP_PIPE")) m_cfg.master_pipelined = 1'b1;
        if ($test$plusargs("VIP_STATS")) m_cfg.stats_enable = 1'b1;
        win = 0;
        if ($value$plusargs("VIP_STATS_WIN=%d", win)) begin
          m_cfg.stats_enable = 1'b1;
          m_cfg.stats_window_cycles = win;
        end
        if ($test$plusargs("VIP_COV")) m_cfg.coverage_enable = 1'b1;
        mo = 0;
        if ($value$plusargs("VIP_MAX_OUTS=%d", mo)) begin
          if (mo != 0) begin
            m_cfg.max_outstanding_reads  = mo;
            m_cfg.max_outstanding_writes = mo;
          end
        end
        env_cfg.add_agent_cfg(m_cfg);
      end

      // Agent 1: Slave (memory model)
      begin
        axi4_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) s_cfg;
        s_cfg = axi4_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("s_cfg");
        s_cfg.set_role_slave();
        s_cfg.vif = vif;
        // Disable to avoid duplicate monitoring when master+slave share a vif.
        s_cfg.monitor_enable = 1'b0;
        s_cfg.slave_mem_enable = 1'b1;
        s_cfg.slave_mem_bytes  = 256*1024;
        if ($test$plusargs("VIP_TRACE")) s_cfg.trace_enable = 1'b1;
        if ($test$plusargs("VIP_TR")) s_cfg.tr_record_enable = 1'b1;
        if ($test$plusargs("VIP_REORDER_B")) s_cfg.slave_reorder_b = 1'b1;
        if ($test$plusargs("VIP_INTERLEAVE_R")) s_cfg.slave_interleave_r = 1'b1;
        env_cfg.add_agent_cfg(s_cfg);
      end

      post_build_cfg();

      uvm_config_db#(axi4_env_cfg#(ADDR_W, DATA_W, ID_W, USER_W))::set(this, "env", "cfg", env_cfg);
      env = axi4_env#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("env", this);
      logger = axi4_txn_logger#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("logger", this);
      if ($test$plusargs("VIP_TRACE")) logger.enable = 1'b1;
      sb = axi4_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("sb", this);
    endfunction

    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      env.ap.connect(logger.analysis_export);
      env.ap.connect(sb.analysis_export);
    endfunction
  endclass

  class axi4_b2b_smoke_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_smoke_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.num_txns = 50;
      seq.max_len  = 7;
      seq.enable_incr  = 1'b1;
      seq.enable_fixed = 1'b0;
      seq.enable_wrap  = 1'b0;
      seq.enable_narrow = 1'b1;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_burst_types_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_burst_types_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.num_txns = 60;
      seq.max_len  = 7;
      seq.enable_incr  = 1'b1;
      seq.enable_fixed = 1'b1;
      seq.enable_wrap  = 1'b1;
      seq.enable_narrow = 1'b0;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_backpressure_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_backpressure_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      // Slave backpressure / latency knobs.
      env_cfg.agent_cfgs[1].ready_min = 0;
      env_cfg.agent_cfgs[1].ready_max = 5;
      env_cfg.agent_cfgs[1].resp_min  = 0;
      env_cfg.agent_cfgs[1].resp_max  = 10;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.num_txns = 100;
      seq.max_len  = 15;
      // Keep narrow off until lane/unaligned corner tests are expanded.
      seq.enable_narrow = 1'b0;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_lane_sweep_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_lane_sweep_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_lane_sweep_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.base_addr = 32'h4000;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_strobe_patterns_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_strobe_patterns_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_strobe_patterns_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.base_addr = 32'h4800;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_unaligned_byte_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_unaligned_byte_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_unaligned_byte_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.base_addr = 32'h5000;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_fixed_narrow_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_fixed_narrow_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.num_txns = 40;
      seq.max_len = 15;
      seq.enable_incr = 1'b0;
      seq.enable_fixed = 1'b1;
      seq.enable_wrap = 1'b0;
      seq.enable_narrow = 1'b1;
      seq.base_addr = 32'h1A000;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_wrap_burst_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_wrap_burst_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.num_txns = 48;
      seq.max_len = 15;
      seq.enable_incr = 1'b0;
      seq.enable_fixed = 1'b0;
      seq.enable_wrap = 1'b1;
      seq.enable_narrow = 1'b0;
      seq.base_addr = 32'h1C000;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_same_id_pipeline_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_same_id_pipeline_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b1;
      env_cfg.agent_cfgs[0].max_outstanding_reads = 8;
      env_cfg.agent_cfgs[0].max_outstanding_writes = 8;
      env_cfg.agent_cfgs[1].slave_reorder_b = 1'b1;
      env_cfg.agent_cfgs[1].slave_reorder_r = 1'b1;
      env_cfg.agent_cfgs[1].slave_interleave_r = 1'b1;
      env_cfg.agent_cfgs[1].slave_b_resp_min = 0;
      env_cfg.agent_cfgs[1].slave_b_resp_max = 5;
      env_cfg.agent_cfgs[1].slave_r_resp_min = 0;
      env_cfg.agent_cfgs[1].slave_r_resp_max = 5;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_same_id_pipeline_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.num_txns = 32;
      seq.base_addr = 32'h1E000;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_per_beat_rresp_delay_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_per_beat_rresp_delay_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[1].slave_r_beat_delays = new[16];
      foreach (env_cfg.agent_cfgs[1].slave_r_beat_delays[i])
        env_cfg.agent_cfgs[1].slave_r_beat_delays[i] = (i % 3);
      env_cfg.agent_cfgs[1].slave_r_resp_min = 0;
      env_cfg.agent_cfgs[1].slave_r_resp_max = 0;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.num_txns = 32;
      seq.max_len = 7;
      seq.enable_narrow = 1'b0;
      seq.enable_incr = 1'b1;
      seq.enable_fixed = 1'b0;
      seq.enable_wrap = 1'b0;
      seq.base_addr = 32'h20000;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_reset_recovery_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_reset_recovery_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b1;
      env_cfg.agent_cfgs[0].master_reset_flush = 1'b1;
      env_cfg.agent_cfgs[0].max_outstanding_reads = 4;
      env_cfg.agent_cfgs[0].max_outstanding_writes = 4;
      env_cfg.agent_cfgs[0].master_w_beat_gap_min = 1;
      env_cfg.agent_cfgs[0].master_w_beat_gap_max = 2;
      env_cfg.agent_cfgs[1].slave_clear_mem_on_reset = 1'b1;
      env_cfg.agent_cfgs[1].ready_min = 0;
      env_cfg.agent_cfgs[1].ready_max = 2;
      env_cfg.agent_cfgs[1].slave_b_resp_min = 0;
      env_cfg.agent_cfgs[1].slave_b_resp_max = 3;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_reset_recovery_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.num_pre_reset = 64;
      seq.num_post_reset = 8;
      seq.pre_base_addr = 32'h22000;
      seq.post_base_addr = 32'h24000;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_nonpipelined_reset_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_nonpipelined_reset_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b0;
      env_cfg.agent_cfgs[0].master_w_beat_gap_min = 1;
      env_cfg.agent_cfgs[0].master_w_beat_gap_max = 2;
      env_cfg.agent_cfgs[1].slave_clear_mem_on_reset = 1'b1;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_nonpipelined_reset_recovery_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_timeout_recovery_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_timeout_recovery_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b0;
      env_cfg.agent_cfgs[0].timeout_recovery_enable = 1'b1;
      env_cfg.agent_cfgs[0].handshake_timeout_cycles = 5;
      env_cfg.agent_cfgs[1].slave_force_aw_stall = 1'b1;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_timeout_recovery_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_sideband_policy_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_sideband_policy_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b0;
      env_cfg.agent_cfgs[0].sideband_policy_enable = 1'b1;
      env_cfg.agent_cfgs[0].sideband_prot_allow_mask = 8'h08;
      env_cfg.agent_cfgs[0].sideband_cache_allow_mask = 16'h0010;
      env_cfg.agent_cfgs[0].sideband_qos_allow_mask = 16'h0002;
      env_cfg.agent_cfgs[0].sideband_region_allow_mask = 16'h0002;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_sideband_policy_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_corner_case_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_corner_case_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_corner_case_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.base_addr = 32'h10000;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_randomized_features_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_randomized_features_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.num_txns = 200;
      seq.max_len  = 15;
      seq.enable_incr  = 1'b1;
      seq.enable_fixed = 1'b1;
      seq.enable_wrap  = 1'b1;
      seq.enable_narrow = 1'b1;
      seq.enable_random_id = 1'b1;
      seq.base_addr = 32'h8000;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_pipelined_outstanding_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_pipelined_outstanding_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      // Enable master pipelining and slave response scheduling to stress
      // outstanding + ID-based association in monitor/scoreboard.
      env_cfg.agent_cfgs[0].master_pipelined = 1'b1;
      env_cfg.agent_cfgs[0].max_outstanding_reads  = 8;
      env_cfg.agent_cfgs[0].max_outstanding_writes = 8;

      env_cfg.agent_cfgs[1].slave_reorder_b    = 1'b1;
      env_cfg.agent_cfgs[1].slave_interleave_r = 1'b1;
      env_cfg.agent_cfgs[1].ready_min = 0;
      env_cfg.agent_cfgs[1].ready_max = 3;
      env_cfg.agent_cfgs[1].resp_min  = 0;
      env_cfg.agent_cfgs[1].resp_max  = 5;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_pipelined_stress_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.num_pairs = 200;
      seq.max_len   = 31;
      seq.enable_narrow = 1'b1;
      seq.enable_wrap   = 1'b1;
      seq.enable_fixed  = 1'b1;
      seq.enable_incr   = 1'b1;
      seq.base_addr     = 32'h10000;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_pipelined_rready_backpressure_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_pipelined_rready_backpressure_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b1;
      env_cfg.agent_cfgs[0].max_outstanding_reads  = 8;
      env_cfg.agent_cfgs[0].max_outstanding_writes = 8;
      env_cfg.agent_cfgs[0].master_rready_random = 1'b1;
      env_cfg.agent_cfgs[0].master_rready_low_min = 1;
      env_cfg.agent_cfgs[0].master_rready_low_max = 5;

      env_cfg.agent_cfgs[1].slave_interleave_r = 1'b1;
      env_cfg.agent_cfgs[1].ready_min = 0;
      env_cfg.agent_cfgs[1].ready_max = 3;
      env_cfg.agent_cfgs[1].resp_min  = 0;
      env_cfg.agent_cfgs[1].resp_max  = 5;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_pipelined_stress_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.num_pairs = 100;
      seq.max_len   = 15;
      seq.enable_narrow = 1'b1;
      seq.enable_wrap   = 1'b1;
      seq.enable_fixed  = 1'b1;
      seq.enable_incr   = 1'b1;
      seq.base_addr     = 32'h18000;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_exclusive_basic_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_exclusive_basic_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      // Keep master in non-pipelined mode to validate immediate response semantics.
      env_cfg.agent_cfgs[0].master_pipelined = 1'b0;
      env_cfg.agent_cfgs[1].slave_exclusive_enable = 1'b1;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_exclusive_basic_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.addr = 32'h2000;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_exclusive_fail_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_exclusive_fail_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b0;
      env_cfg.agent_cfgs[1].slave_exclusive_enable = 1'b1;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_exclusive_fail_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.addr = 32'h3000;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_exclusive_cross_id_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_exclusive_cross_id_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b0;
      env_cfg.agent_cfgs[1].slave_exclusive_enable = 1'b1;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_exclusive_cross_id_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  // Coverage closure on the portable model: every burst type and size,
  // lengths up to 256, exclusive access (EXOKAY), SLVERR and DECERR in both
  // directions, narrow transfers, and random PROT/QOS/CACHE/REGION.
  class axi4_b2b_coverage_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_coverage_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].coverage_enable = 1'b1;
      env_cfg.agent_cfgs[0].master_pipelined = 1'b0;
      env_cfg.agent_cfgs[1].slave_exclusive_enable = 1'b1;
      env_cfg.agent_cfgs[1].slave_err_enable   = 1'b1;
      env_cfg.agent_cfgs[1].slave_err_on_write = 1'b1;
      env_cfg.agent_cfgs[1].slave_err_on_read  = 1'b1;
      env_cfg.agent_cfgs[1].slave_err_start    = 32'h4000;
      env_cfg.agent_cfgs[1].slave_err_end      = 32'h4000;
      env_cfg.agent_cfgs[1].slave_err_resp     = AXI4_RESP_SLVERR;
    endfunction

    function void end_of_elaboration_phase(uvm_phase phase);
      super.end_of_elaboration_phase(phase);
      env.agents[0].monitor.kcov.goal = 100.0;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      // Random shapes and sidebands.
      begin
        axi4_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
        seq = new("cov_shapes");
        seq.num_txns = 300;
        seq.max_len  = 31;
        seq.enable_narrow = 1'b1;
        seq.enable_random_id = 1'b1;
        seq.randomize_sideband = 1'b1;
        seq.base_addr = 32'h8000;
        seq.start(seqr);
      end
      // 256-beat INCR bursts.
      begin
        axi4_incr_256b_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
        seq = new("cov_256");
        seq.num_txns = 2;
        seq.full_length = 1'b1;
        seq.base_addr = 32'h6000;
        seq.start(seqr);
      end
      // Exclusive pair: EXOKAY on the read and the write.
      begin
        axi4_exclusive_basic_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
        seq = new("cov_excl");
        seq.addr = 32'h2000;
        seq.start(seqr);
      end
      // SLVERR, then DECERR, in both directions.
      begin
        axi4_error_write_seq#(ADDR_W, DATA_W, ID_W, USER_W) w;
        axi4_error_read_seq#(ADDR_W, DATA_W, ID_W, USER_W)  r;
        axi4_resp_e errs[2];
        errs[0] = AXI4_RESP_SLVERR;
        errs[1] = AXI4_RESP_DECERR;
        foreach (errs[i]) begin
          env_cfg.agent_cfgs[1].slave_err_resp = errs[i];
          w = new("cov_err_w");
          w.addr = 32'h4000;
          w.expected_bresp = errs[i];
          w.start(seqr);
          r = new("cov_err_r");
          r.addr = 32'h4000;
          r.expected_rresp = errs[i];
          r.start(seqr);
        end
      end
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_error_write_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_error_write_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b0;
      env_cfg.agent_cfgs[1].slave_err_enable   = 1'b1;
      env_cfg.agent_cfgs[1].slave_err_on_write = 1'b1;
      env_cfg.agent_cfgs[1].slave_err_on_read  = 1'b0;
      env_cfg.agent_cfgs[1].slave_err_start    = 32'h4000;
      env_cfg.agent_cfgs[1].slave_err_end      = 32'h4000;
      env_cfg.agent_cfgs[1].slave_err_resp     = AXI4_RESP_DECERR;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_error_write_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.addr = 32'h4000;
      seq.expected_bresp = AXI4_RESP_DECERR;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_error_read_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_error_read_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b0;
      env_cfg.agent_cfgs[1].slave_err_enable   = 1'b1;
      env_cfg.agent_cfgs[1].slave_err_on_write = 1'b0;
      env_cfg.agent_cfgs[1].slave_err_on_read  = 1'b1;
      env_cfg.agent_cfgs[1].slave_err_start    = 32'h5000;
      env_cfg.agent_cfgs[1].slave_err_end      = 32'h5000;
      env_cfg.agent_cfgs[1].slave_err_resp     = AXI4_RESP_DECERR;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_error_read_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.addr = 32'h5000;
      seq.expected_rresp = AXI4_RESP_DECERR;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_incr_256beat_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_incr_256beat_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      // Keep simple (no interleave/reorder) to validate long INCR bursts.
      env_cfg.agent_cfgs[0].master_pipelined = 1'b0;
      env_cfg.agent_cfgs[1].slave_reorder_b = 1'b0;
      env_cfg.agent_cfgs[1].slave_interleave_r = 1'b0;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_incr_256b_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.num_txns = 6;
      seq.base_addr = 32'h6000;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_exclusive_illegal_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_exclusive_illegal_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b0;
      env_cfg.agent_cfgs[1].slave_exclusive_enable = 1'b1;
      // Make exclusives "illegal" via a tighter slave restriction while keeping
      // protocol legality intact (so assertions remain enabled).
      env_cfg.agent_cfgs[1].slave_exclusive_max_bytes = 64;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_exclusive_illegal_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.addr = 32'h7000;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_delay_stress_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_delay_stress_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_aw_delay_min = 0;
      env_cfg.agent_cfgs[0].master_aw_delay_max = 5;
      env_cfg.agent_cfgs[0].master_ar_delay_min = 0;
      env_cfg.agent_cfgs[0].master_ar_delay_max = 5;
      env_cfg.agent_cfgs[0].master_w_beat_gap_min = 0;
      env_cfg.agent_cfgs[0].master_w_beat_gap_max = 3;
      env_cfg.agent_cfgs[0].master_rready_random = 1'b0;

      env_cfg.agent_cfgs[1].ready_min = 0;
      env_cfg.agent_cfgs[1].ready_max = 5;
      env_cfg.agent_cfgs[1].resp_min  = 0;
      env_cfg.agent_cfgs[1].resp_max  = 10;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.num_txns = 80;
      seq.max_len  = 15;
      seq.enable_narrow = 1'b1;
      seq.enable_wrap   = 1'b1;
      seq.enable_fixed  = 1'b1;
      seq.enable_incr   = 1'b1;
      seq.enable_random_id = 1'b1;
      seq.base_addr = 32'h9000;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_concurrent_rw_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_concurrent_rw_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b1;
      env_cfg.agent_cfgs[0].max_outstanding_reads  = 8;
      env_cfg.agent_cfgs[0].max_outstanding_writes = 8;
      env_cfg.agent_cfgs[0].stats_enable = 1'b1;

      env_cfg.agent_cfgs[1].slave_reorder_b    = 1'b1;
      env_cfg.agent_cfgs[1].slave_interleave_r = 1'b1;
      env_cfg.agent_cfgs[1].ready_min = 0;
      env_cfg.agent_cfgs[1].ready_max = 3;
      env_cfg.agent_cfgs[1].resp_min  = 0;
      env_cfg.agent_cfgs[1].resp_max  = 5;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_concurrent_rw_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      seq = new("seq");
      seq.num_prefill = 32;
      seq.num_mixed   = 250;
      seq.num_b_writes = 40;
      seq.base_a = 32'hA000;
      seq.base_b = 32'hB000;
      seq.start(seqr);

      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_reorder_bready_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_reorder_bready_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b1;
      env_cfg.agent_cfgs[0].max_outstanding_reads  = 8;
      env_cfg.agent_cfgs[0].max_outstanding_writes = 8;
      env_cfg.agent_cfgs[0].max_outstanding_total  = 10;
      env_cfg.agent_cfgs[0].master_bready_random = 1'b1;
      env_cfg.agent_cfgs[0].master_bready_low_min = 1;
      env_cfg.agent_cfgs[0].master_bready_low_max = 4;
      env_cfg.agent_cfgs[0].master_rready_random = 1'b1;
      env_cfg.agent_cfgs[0].master_rready_low_min = 1;
      env_cfg.agent_cfgs[0].master_rready_low_max = 4;

      // B/R may move between IDs but must retain order within each ID.
      env_cfg.agent_cfgs[1].slave_reorder_b = 1'b1;
      env_cfg.agent_cfgs[1].slave_reorder_r = 1'b1;
      env_cfg.agent_cfgs[1].slave_aw_ready_min = 0;
      env_cfg.agent_cfgs[1].slave_aw_ready_max = 3;
      env_cfg.agent_cfgs[1].slave_w_ready_min = 0;
      env_cfg.agent_cfgs[1].slave_w_ready_max = 3;
      env_cfg.agent_cfgs[1].slave_ar_ready_min = 0;
      env_cfg.agent_cfgs[1].slave_ar_ready_max = 3;
      env_cfg.agent_cfgs[1].slave_b_resp_min = 0;
      env_cfg.agent_cfgs[1].slave_b_resp_max = 5;
      env_cfg.agent_cfgs[1].slave_r_resp_min = 0;
      env_cfg.agent_cfgs[1].slave_r_resp_max = 5;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_pipelined_stress_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.num_pairs = 100;
      seq.max_len = 15;
      seq.base_addr = 32'hC000;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_region_decode_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_region_decode_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[1].slave_region_decode_enable = 1'b1;
      env_cfg.agent_cfgs[1].add_slave_region(32'hD000, 32'hDFFF);
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_write_expect_resp_seq#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      axi4_read_expect_resp_seq#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      wr = new("mapped_write");
      wr.addr = 32'hD000;
      wr.expected_bresp = AXI4_RESP_OKAY;
      wr.start(seqr);
      rd = new("unmapped_read");
      rd.addr = 32'hE000;
      rd.expected_rresp = AXI4_RESP_DECERR;
      rd.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_error_rate_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_error_rate_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      // 100% makes this deterministic while exercising the rate-based path.
      env_cfg.agent_cfgs[1].slave_wr_slverr_rate_pct = 100;
      env_cfg.agent_cfgs[1].slave_rd_decerr_rate_pct = 100;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_write_expect_resp_seq#(ADDR_W, DATA_W, ID_W, USER_W) wr;
      axi4_read_expect_resp_seq#(ADDR_W, DATA_W, ID_W, USER_W) rd;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      wr = new("rate_write");
      wr.addr = 32'hF000;
      wr.expected_bresp = AXI4_RESP_SLVERR;
      wr.start(seqr);
      rd = new("rate_read");
      rd.addr = 32'hF000;
      rd.expected_rresp = AXI4_RESP_DECERR;
      rd.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_phase_control_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_phase_control_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[1].slave_max_outstanding_wr = 1;
      env_cfg.agent_cfgs[1].slave_max_outstanding_rd = 1;
      env_cfg.agent_cfgs[1].slave_aw_random_ready = 1'b1;
      env_cfg.agent_cfgs[1].slave_w_random_ready = 1'b1;
      env_cfg.agent_cfgs[1].slave_ar_random_ready = 1'b1;
      env_cfg.agent_cfgs[1].slave_aw_ready_min = 0;
      env_cfg.agent_cfgs[1].slave_aw_ready_max = 2;
      env_cfg.agent_cfgs[1].slave_w_ready_min = 0;
      env_cfg.agent_cfgs[1].slave_w_ready_max = 2;
      env_cfg.agent_cfgs[1].slave_ar_ready_min = 0;
      env_cfg.agent_cfgs[1].slave_ar_ready_max = 2;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_phase_api_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.base_addr = 32'h11000;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_ordered_rw_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_ordered_rw_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b1;
      env_cfg.agent_cfgs[0].max_outstanding_reads = 4;
      env_cfg.agent_cfgs[0].max_outstanding_writes = 4;
      env_cfg.agent_cfgs[0].order_overlapping_rw = 1'b0;
      env_cfg.agent_cfgs[1].slave_reorder_b = 1'b1;
      env_cfg.agent_cfgs[1].slave_interleave_r = 1'b1;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_concurrent_rw_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.num_prefill = 8;
      seq.num_mixed = 40;
      seq.num_b_writes = 8;
      seq.base_a = 32'h12000;
      seq.base_b = 32'h13000;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  class axi4_b2b_range_aware_order_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_range_aware_order_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b1;
      env_cfg.agent_cfgs[0].max_outstanding_reads = 4;
      env_cfg.agent_cfgs[0].max_outstanding_writes = 4;
      env_cfg.agent_cfgs[0].rw_order_mode = AXI4_RW_ORDER_RANGE_AWARE;
      env_cfg.agent_cfgs[1].slave_reorder_b = 1'b1;
      env_cfg.agent_cfgs[1].slave_interleave_r = 1'b1;
      env_cfg.agent_cfgs[1].ready_min = 0;
      env_cfg.agent_cfgs[1].ready_max = 2;
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      axi4_concurrent_rw_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
      phase.raise_objection(this);
      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")
      seq = new("seq");
      seq.num_prefill = 8;
      seq.num_mixed = 48;
      seq.num_b_writes = 12;
      seq.base_a = 32'h26000;
      seq.base_b = 32'h27000;
      seq.start(seqr);
      phase.drop_objection(this);
    endtask
  endclass

  // Backward-compatible name (smoke).
  //--------------------------------------------------------------------------
  // Callbacks: master hooks run once per item, the slave hook once per
  // AW/AR, and what the hooks choose is what the monitor sees on the bus.
  // The scoreboard stays on: it already skips error responses.
  //--------------------------------------------------------------------------
  class axi4_tb_mcb extends axi4_master_cb#(32, 64, 4, 1);
    int unsigned n_pre, n_post, bad;
    function new(string name = "axi4_tb_mcb"); super.new(name); endfunction
    virtual function void pre_send(uvm_component drv, axi4_item#(32, 64, 4, 1) tr);
      n_pre++;
      tr.prot = 3'b010;
    endfunction
    virtual function void post_send(uvm_component drv, axi4_item#(32, 64, 4, 1) tr);
      n_post++;
      if (tr.is_write && ((tr.bresp == AXI4_RESP_SLVERR) != tr.addr[8])) bad++;
      if (!tr.is_write) foreach (tr.rresp[i]) if ((tr.rresp[i] == AXI4_RESP_SLVERR) != tr.addr[8]) bad++;
    endfunction
  endclass

  class axi4_tb_scb extends axi4_slave_cb#(32, 64, 4, 1);
    int unsigned n_req;
    function new(string name = "axi4_tb_scb"); super.new(name); endfunction
    virtual function void pick_resp(uvm_component drv, axi4_item#(32, 64, 4, 1) tr, inout axi4_resp_e resp);
      n_req++;
      if (tr.addr[8]) resp = AXI4_RESP_SLVERR;
    endfunction
  endclass

  class axi4_tb_moncb extends axi4_monitor_cb#(32, 64, 4, 1);
    int unsigned n_obs, n_err, bad;
    function new(string name = "axi4_tb_moncb"); super.new(name); endfunction
    virtual function void observed(uvm_component mon, axi4_item#(32, 64, 4, 1) tr);
      bit err;
      n_obs++;
      if (tr.prot != 3'b010) bad++;
      if (tr.is_write) err = (tr.bresp == AXI4_RESP_SLVERR);
      else begin
        err = (tr.rresp.size() != 0) && (tr.rresp[0] == AXI4_RESP_SLVERR);
        foreach (tr.rresp[i]) if ((tr.rresp[i] == AXI4_RESP_SLVERR) != err) bad++;
      end
      if (err != tr.addr[8]) bad++;
      if (err) n_err++;
    endfunction
  endclass

  class axi4_b2b_callback_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_callback_test)
    bit pipelined = 1'b0;
    axi4_tb_mcb   mcb;
    axi4_tb_scb   scb;
    axi4_tb_moncb moncb;
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = pipelined;
      if (pipelined) begin
        env_cfg.agent_cfgs[0].max_outstanding_reads  = 8;
        env_cfg.agent_cfgs[0].max_outstanding_writes = 8;
        env_cfg.agent_cfgs[1].slave_reorder_b    = 1'b1;
        env_cfg.agent_cfgs[1].slave_interleave_r = 1'b1;
      end
    endfunction
    function void connect_phase(uvm_phase phase);
      super.connect_phase(phase);
      mcb = new(); scb = new(); moncb = new();
      uvm_callbacks#(axi4_master_driver#(32, 64, 4, 1), axi4_master_cb#(32, 64, 4, 1))::add(env.agents[0].m_drv, mcb);
      uvm_callbacks#(axi4_slave_driver#(32, 64, 4, 1), axi4_slave_cb#(32, 64, 4, 1))::add(env.agents[1].s_drv, scb);
      uvm_callbacks#(axi4_monitor#(32, 64, 4, 1), axi4_monitor_cb#(32, 64, 4, 1))::add(env.agents[0].monitor, moncb);
    endfunction
    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      if (pipelined) begin
        // Collects responses through the pipelined master's put_response().
        axi4_pipelined_stress_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
        seq = new("cb");
        seq.num_pairs = 100;
        seq.max_len   = 15;
        seq.base_addr = 32'h10000;
        seq.start(env.get_master_sequencer(0));
      end else begin
        axi4_write_readback_seq#(ADDR_W, DATA_W, ID_W, USER_W) seq;
        seq = new("cb");
        seq.num_txns = 100;
        seq.max_len  = 15;
        seq.enable_narrow = 1'b1;
        seq.start(env.get_master_sequencer(0));
      end
      repeat (200) @(posedge vif.aclk);
      phase.drop_objection(this);
    endtask
    function void check_phase(uvm_phase phase);
      super.check_phase(phase);
      if ((mcb.n_pre == 0) || (mcb.n_pre != mcb.n_post) || (mcb.n_pre != scb.n_req) || (mcb.n_pre != moncb.n_obs))
        `uvm_error("AXI4_CB", $sformatf("hook counts pre=%0d post=%0d slave=%0d monitor=%0d",
                   mcb.n_pre, mcb.n_post, scb.n_req, moncb.n_obs))
      if ((moncb.n_err == 0) || (moncb.n_err == moncb.n_obs))
        `uvm_error("AXI4_CB", $sformatf("want a mix of OKAY and SLVERR, got %0d of %0d", moncb.n_err, moncb.n_obs))
      if (mcb.bad || moncb.bad)
        `uvm_error("AXI4_CB", $sformatf("%0d master / %0d monitor mismatches", mcb.bad, moncb.bad))
      else
        `uvm_info("AXI4_CB", $sformatf("%0d transactions (%0d SLVERR) matched the hooks", moncb.n_obs, moncb.n_err), UVM_LOW)
    endfunction
  endclass

  class axi4_b2b_callback_pipelined_test extends axi4_b2b_callback_test;
    `uvm_component_utils(axi4_b2b_callback_pipelined_test)
    function new(string name, uvm_component parent); super.new(name, parent); pipelined = 1'b1; endfunction
  endclass

  class axi4_b2b_test extends axi4_b2b_smoke_test;
    `uvm_component_utils(axi4_b2b_test)
    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction
  endclass

  // Debug/reference: manual item driving (kept as a known-good fallback).
  class axi4_b2b_manual_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_b2b_manual_test)

    function new(string name, uvm_component parent);
      super.new(name, parent);
    endfunction

    task run_phase(uvm_phase phase);
      axi4_sequencer#(ADDR_W, DATA_W, ID_W, USER_W) seqr;
      phase.raise_objection(this);

      seqr = env.get_master_sequencer(0);
      if (seqr == null) `uvm_fatal(get_type_name(), "Master sequencer not found at index 0")

      for (int unsigned t = 0; t < 10; t++) begin
        axi4_item#(ADDR_W, DATA_W, ID_W, USER_W) wr;
        axi4_item#(ADDR_W, DATA_W, ID_W, USER_W) rd;
        axi4_item_seq#(ADDR_W, DATA_W, ID_W, USER_W) wr_seq;
        axi4_item_seq#(ADDR_W, DATA_W, ID_W, USER_W) rd_seq;

        wr = new($sformatf("wr_%0d", t));
        rd = new($sformatf("rd_%0d", t));

        wr.is_write = 1;
        wr.id       = '0;
        wr.addr     = 32'h1000 + t*(DATA_W/8);
      `ifdef VERILATOR
        /* verilator lint_off WIDTHTRUNC */
        /* verilator lint_off WIDTHEXPAND */
      `endif
        wr.len      = $urandom_range(0, 7);
        wr.size     = $clog2(DATA_W/8);
        wr.burst    = AXI4_BURST_INCR;
        wr.user     = '0;
        wr.allocate_payload();
        for (int unsigned i = 0; i < wr.num_beats(); i++) begin
          wr.data[i] = {$urandom(), $urandom()};
          if (DATA_W <= 32) wr.data[i] = $urandom();
          wr.strb[i] = '1;
        end
      `ifdef VERILATOR
        /* verilator lint_on WIDTHEXPAND */
        /* verilator lint_on WIDTHTRUNC */
      `endif

        wr_seq = new($sformatf("wr_seq_%0d", t));
        wr_seq.item = wr;
        wr_seq.start(seqr);

        rd.is_write = 0;
        rd.id       = wr.id;
        rd.addr     = wr.addr;
        rd.len      = wr.len;
        rd.size     = wr.size;
        rd.burst    = wr.burst;
        rd.user     = wr.user;
        rd.allocate_payload();

        rd_seq = new($sformatf("rd_seq_%0d", t));
        rd_seq.item = rd;
        rd_seq.start(seqr);
      end

      phase.drop_objection(this);
    endtask
  endclass

  //--------------------------------------------------------------------------
  // RAL tests: kvips_example_reg_block accessed through axi4_reg_adapter.
  // The slave memory model backs the registers.  Prediction is explicit
  // (monitor -> axi4_reg_predictor) unless use_auto_predict is set.
  //--------------------------------------------------------------------------
  class axi4_ral_base_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_ral_base_test)

    kvips_example_reg_block regmodel;
    axi4_reg_adapter#(ADDR_W, DATA_W, ID_W, USER_W)   adapter;
    axi4_reg_predictor#(ADDR_W, DATA_W, ID_W, USER_W) predictor;
    bit use_auto_predict = 1'b0;
    uvm_reg_addr_t reg_base = 'h0200;

    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    function void build_phase(uvm_phase phase);
      super.build_phase(phase);
      regmodel = kvips_example_reg_block::type_id::create("regmodel");
      regmodel.build_block(reg_base, 4);
      adapter = axi4_reg_adapter#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("adapter");
      if (!use_auto_predict)
        predictor = axi4_reg_predictor#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("predictor", this);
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

    virtual task ral_body(uvm_phase phase);
    endtask

    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      @(posedge vif.aclk iff vif.areset_n === 1'b1);
      repeat (2) @(posedge vif.aclk);
      ral_body(phase);
      repeat (5) @(posedge vif.aclk);
      phase.drop_objection(this);
    endtask

    task run_ral_seq(kvips_ral_base_seq seq);
      seq.blk   = regmodel;
      seq.model = regmodel;
      seq.start(null);
      if (seq.errors != 0)
        `uvm_error("AXI4_RAL", $sformatf("%s finished with %0d errors", seq.get_name(), seq.errors))
    endtask
  endclass

  class axi4_ral_hw_reset_test extends axi4_ral_base_test;
    `uvm_component_utils(axi4_ral_hw_reset_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_reg_hw_reset_seq seq = uvm_reg_hw_reset_seq::type_id::create("hw_reset");
      seq.model = regmodel;
      seq.start(null);
    endtask
  endclass

  class axi4_ral_bit_bash_test extends axi4_ral_base_test;
    `uvm_component_utils(axi4_ral_bit_bash_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_reg_bit_bash_seq seq = uvm_reg_bit_bash_seq::type_id::create("bit_bash");
      seq.model = regmodel;
      seq.start(null);
    endtask
  endclass

  class axi4_ral_mem_walk_test extends axi4_ral_base_test;
    `uvm_component_utils(axi4_ral_mem_walk_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_mem_walk_seq walk = uvm_mem_walk_seq::type_id::create("mem_walk");
      kvips_ral_mem_seq mseq = kvips_ral_mem_seq::type_id::create("mem_rw");
      walk.model = regmodel;
      walk.start(null);
      run_ral_seq(mseq);
    endtask
  endclass

  class axi4_ral_mirror_test extends axi4_ral_base_test;
    `uvm_component_utils(axi4_ral_mirror_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      kvips_ral_mirror_seq seq = kvips_ral_mirror_seq::type_id::create("mirror");
      seq.rounds = 6;
      run_ral_seq(seq);
    endtask
  endclass

  class axi4_ral_field_test extends axi4_ral_base_test;
    `uvm_component_utils(axi4_ral_field_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual task ral_body(uvm_phase phase);
      kvips_ral_field_seq seq = kvips_ral_field_seq::type_id::create("fields");
      run_ral_seq(seq);
    endtask
  endclass

  // Same mirror traffic, but the map predicts on its own (no monitor).
  class axi4_ral_auto_predict_test extends axi4_ral_base_test;
    `uvm_component_utils(axi4_ral_auto_predict_test)
    function new(string name, uvm_component parent); super.new(name, parent); use_auto_predict = 1'b1; endfunction
    virtual task ral_body(uvm_phase phase);
      kvips_ral_mirror_seq seq = kvips_ral_mirror_seq::type_id::create("mirror");
      run_ral_seq(seq);
    endtask
  endclass

  // An error response on one register address must come back as UVM_NOT_OK,
  // while neighbouring registers keep working.
  class axi4_ral_error_status_test extends axi4_ral_base_test;
    `uvm_component_utils(axi4_ral_error_status_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[1].slave_err_enable   = 1'b1;
      env_cfg.agent_cfgs[1].slave_err_on_write = 1'b1;
      env_cfg.agent_cfgs[1].slave_err_on_read  = 1'b1;
      env_cfg.agent_cfgs[1].slave_err_start    = 32'h021C;
      env_cfg.agent_cfgs[1].slave_err_end      = 32'h021F;
      env_cfg.agent_cfgs[1].slave_err_resp     = AXI4_RESP_SLVERR;
    endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_status_e st;
      uvm_reg_data_t v;
      regmodel.dma_addr.write(st, 32'h1234_5678);
      if (st != UVM_NOT_OK) `uvm_error("AXI4_RAL", $sformatf("DMA_ADDR write: expected UVM_NOT_OK, got %s", st.name()))
      regmodel.dma_addr.read(st, v);
      if (st != UVM_NOT_OK) `uvm_error("AXI4_RAL", $sformatf("DMA_ADDR read: expected UVM_NOT_OK, got %s", st.name()))
      regmodel.scratch.write(st, 32'hCAFE_F00D);
      if (st != UVM_IS_OK) `uvm_error("AXI4_RAL", "SCRATCH write should succeed")
      regmodel.scratch.mirror(st, UVM_CHECK);
      if (st != UVM_IS_OK) `uvm_error("AXI4_RAL", "SCRATCH mirror should succeed")
    endtask
  endclass

  // Register traffic with the master in pipelined mode: responses arrive
  // through put_response(), so the adapter must say it provides responses.
  class axi4_ral_pipelined_test extends axi4_ral_base_test;
    `uvm_component_utils(axi4_ral_pipelined_test)
    function new(string name, uvm_component parent); super.new(name, parent); endfunction
    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].master_pipelined = 1'b1;
    endfunction
    function void connect_phase(uvm_phase phase);
      adapter.provides_responses = 1'b1;
      super.connect_phase(phase);
    endfunction
    virtual task ral_body(uvm_phase phase);
      kvips_ral_mirror_seq m = kvips_ral_mirror_seq::type_id::create("mirror");
      kvips_ral_field_seq  f = kvips_ral_field_seq::type_id::create("fields");
      run_ral_seq(m);
      run_ral_seq(f);
    endtask
  endclass

  // Registers placed in the upper 32-bit lane of the 64-bit bus (base +4):
  // checks the adapter's lane shifting for both halves of a beat.
  class axi4_ral_upper_lane_test extends axi4_ral_base_test;
    `uvm_component_utils(axi4_ral_upper_lane_test)
    function new(string name, uvm_component parent); super.new(name, parent); reg_base = 'h0304; endfunction
    virtual task ral_body(uvm_phase phase);
      uvm_reg_bit_bash_seq bb = uvm_reg_bit_bash_seq::type_id::create("bit_bash");
      kvips_ral_mirror_seq m = kvips_ral_mirror_seq::type_id::create("mirror");
      bb.model = regmodel;
      bb.start(null);
      run_ral_seq(m);
    endtask
  endclass


  //----------------------------------------------------------------------------
  // Negative tests for the AXI4 assertion catalogue (A1-A22, axi4/docs/vplan.yaml).
  //
  // The KVIPS agents are switched to monitor-only and the test drives every
  // AXI4 signal itself (a scripted bus), so each test can break exactly one
  // rule.  A test passes only if its own rule fires and no other does.
  //----------------------------------------------------------------------------
  class axi4_neg_base_test extends axi4_b2b_base_test;
    `uvm_component_utils(axi4_neg_base_test)
    int unsigned rule;
    bit          x_fault;
    string       na_reason;   // set when the fault cannot be shown on this bench
    function new(string name, uvm_component parent); super.new(name, parent); endfunction

    virtual function void post_build_cfg();
      env_cfg.agent_cfgs[0].is_master = 1'b0;   // monitor only
      env_cfg.agent_cfgs[1].is_slave  = 1'b0;   // monitor only
      env_cfg.agent_cfgs[0].monitor_enable = 1'b0;
      uvm_config_db#(bit)::set(this, "sb", "enable", 1'b0);
    endfunction

    function bit not_applicable(output string why);
      why = na_reason;
`ifdef VERILATOR
      if (x_fault) why = "checks X/Z values; Verilator is 2-state, so this fault cannot be seen here. Run on a 4-state simulator.";
`endif
      return (why != "");
    endfunction

    function void end_of_elaboration_phase(uvm_phase phase);
      super.end_of_elaboration_phase(phase);
      vif.kvips_axi4_expect_rule = rule;
    endfunction

    // ---- scripted bus ------------------------------------------------------
    task automatic nedge(); @(negedge vif.aclk); endtask

    task automatic bus_idle();
      vif.awvalid <= 0; vif.wvalid <= 0; vif.arvalid <= 0;
      vif.bvalid  <= 0; vif.rvalid <= 0;
      vif.awready <= 1; vif.wready <= 1; vif.arready <= 1;
      vif.bready  <= 1; vif.rready <= 1;
      vif.wlast <= 0; vif.rlast <= 0;
      vif.awlock <= 0; vif.arlock <= 0;
      vif.awcache <= 0; vif.arcache <= 0; vif.awprot <= 0; vif.arprot <= 0;
      vif.awqos <= 0; vif.arqos <= 0; vif.awregion <= 0; vif.arregion <= 0;
      vif.awuser <= 0; vif.aruser <= 0; vif.wuser <= 0; vif.buser <= 0; vif.ruser <= 0;
      vif.wstrb <= '1; vif.bresp <= 0; vif.rresp <= 0;
    endtask

    // AW handshake (awready is high unless wait > 0).
    task automatic aw(logic [ID_W-1:0] id, logic [ADDR_W-1:0] addr, logic [7:0] len, logic [2:0] size,
                      logic [1:0] burst, bit lock = 0, int unsigned wait_c = 0, bit change = 0);
      nedge();
      vif.awid <= id; vif.awaddr <= addr; vif.awlen <= len; vif.awsize <= size;
      vif.awburst <= burst; vif.awlock <= lock; vif.awprot <= 3'b000; vif.awvalid <= 1;
      vif.awready <= (wait_c == 0);
      for (int unsigned i = 0; i < wait_c; i++) begin
        nedge();
        if (change && (i == 0)) vif.awprot <= 3'b001;
        if (i == wait_c - 1) vif.awready <= 1;
      end
      nedge(); vif.awvalid <= 0;
    endtask

    task automatic w_beat(logic [DATA_W-1:0] data, bit last, int unsigned wait_c = 0, bit change = 0);
      nedge();
      vif.wdata <= data; vif.wlast <= last; vif.wvalid <= 1; vif.wready <= (wait_c == 0);
      for (int unsigned i = 0; i < wait_c; i++) begin
        nedge();
        if (change && (i == 0)) vif.wdata <= ~data;
        if (i == wait_c - 1) vif.wready <= 1;
      end
      nedge(); vif.wvalid <= 0; vif.wlast <= 0;
    endtask

    task automatic w_burst(int unsigned beats, bit drop_last = 0);
      for (int unsigned i = 0; i < beats; i++)
        w_beat(64'h1000 + i, (i == beats - 1) && !drop_last);
    endtask

    task automatic b(logic [ID_W-1:0] id, logic [1:0] resp = 2'b00, int unsigned wait_c = 0, bit change = 0);
      nedge();
      vif.bid <= id; vif.bresp <= resp; vif.bvalid <= 1; vif.bready <= (wait_c == 0);
      for (int unsigned i = 0; i < wait_c; i++) begin
        nedge();
        if (change && (i == 0)) vif.bresp <= 2'b10;
        if (i == wait_c - 1) vif.bready <= 1;
      end
      nedge(); vif.bvalid <= 0;
    endtask

    task automatic ar(logic [ID_W-1:0] id, logic [ADDR_W-1:0] addr, logic [7:0] len, logic [2:0] size,
                      logic [1:0] burst, bit lock = 0, int unsigned wait_c = 0, bit change = 0);
      nedge();
      vif.arid <= id; vif.araddr <= addr; vif.arlen <= len; vif.arsize <= size;
      vif.arburst <= burst; vif.arlock <= lock; vif.arprot <= 3'b000; vif.arvalid <= 1;
      vif.arready <= (wait_c == 0);
      for (int unsigned i = 0; i < wait_c; i++) begin
        nedge();
        if (change && (i == 0)) vif.arprot <= 3'b001;
        if (i == wait_c - 1) vif.arready <= 1;
      end
      nedge(); vif.arvalid <= 0;
    endtask

    task automatic r_beat(logic [ID_W-1:0] id, logic [DATA_W-1:0] data, bit last, logic [1:0] resp = 2'b00,
                          int unsigned wait_c = 0, bit change = 0);
      nedge();
      vif.rid <= id; vif.rdata <= data; vif.rresp <= resp; vif.rlast <= last; vif.rvalid <= 1;
      vif.rready <= (wait_c == 0);
      for (int unsigned i = 0; i < wait_c; i++) begin
        nedge();
        if (change && (i == 0)) vif.rdata <= ~data;
        if (i == wait_c - 1) vif.rready <= 1;
      end
      nedge(); vif.rvalid <= 0; vif.rlast <= 0;
    endtask

    task automatic r_burst(logic [ID_W-1:0] id, int unsigned beats, bit drop_last = 0);
      for (int unsigned i = 0; i < beats; i++)
        r_beat(id, 64'h2000 + i, (i == beats - 1) && !drop_last);
    endtask

    // A legal write and read, so every test also shows clean traffic passes.
    task automatic legal_traffic();
      aw(1, 32'h100, 8'd3, 3'd3, 2'b01);
      w_burst(4);
      b(1);
      ar(2, 32'h100, 8'd3, 3'd3, 2'b01);
      r_burst(2, 4);
    endtask

    virtual task scenario();
    endtask

    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      bus_idle();
      @(posedge vif.areset_n);
      repeat (2) nedge();
      legal_traffic();
      if (!not_applicable(na_reason)) scenario();
      repeat (5) nedge();
      phase.drop_objection(this);
    endtask

    function void check_phase(uvm_phase phase);
      string why;
      super.check_phase(phase);
      if (not_applicable(why)) begin
        `uvm_info("AXI4_NEG", $sformatf("A%0d %s", rule, why), UVM_LOW)
        for (int i = 0; i < 32; i++)
          if (vif.kvips_axi4_hits[i] != 0) `uvm_error("AXI4_NEG", $sformatf("legal traffic tripped A%0d", i))
        return;
      end
      if (vif.kvips_axi4_hits[rule] == 0)
        `uvm_error("AXI4_NEG", $sformatf("%s did not trip assertion A%0d", get_type_name(), rule))
      else
        `uvm_info("AXI4_NEG", $sformatf("A%0d fired %0d time(s), as expected", rule, vif.kvips_axi4_hits[rule]), UVM_LOW)
      for (int i = 0; i < 32; i++)
        if ((i != rule) && (vif.kvips_axi4_hits[i] != 0))
          `uvm_error("AXI4_NEG", $sformatf("%s also tripped A%0d", get_type_name(), i))
    endfunction
  endclass

`define AXI4_NEG_TEST(NAME, RULE, BODY) \
  class NAME extends axi4_neg_base_test; \
    `uvm_component_utils(NAME) \
    function new(string name, uvm_component parent); super.new(name, parent); rule = RULE; endfunction \
    virtual task scenario(); BODY endtask \
  endclass

  `AXI4_NEG_TEST(axi4_neg_a1_aw_change_test, 1,
    aw(3, 32'h200, 8'd0, 3'd3, 2'b01, 0, 3, 1); w_burst(1); b(3);)
  `AXI4_NEG_TEST(axi4_neg_a2_w_change_test, 2,
    aw(3, 32'h200, 8'd0, 3'd3, 2'b01); w_beat(64'h55, 1, 3, 1); b(3);)
  `AXI4_NEG_TEST(axi4_neg_a3_b_change_test, 3,
    aw(3, 32'h200, 8'd0, 3'd3, 2'b01); w_burst(1); b(3, 2'b00, 3, 1);)
  `AXI4_NEG_TEST(axi4_neg_a4_ar_change_test, 4,
    ar(3, 32'h200, 8'd0, 3'd3, 2'b01, 0, 3, 1); r_burst(3, 1);)
  `AXI4_NEG_TEST(axi4_neg_a5_r_change_test, 5,
    ar(3, 32'h200, 8'd0, 3'd3, 2'b01); r_beat(3, 64'h77, 1, 2'b00, 3, 1);)
  `AXI4_NEG_TEST(axi4_neg_a6_size_wider_than_bus_test, 6,
    ar(3, 32'h200, 8'd0, 3'd4, 2'b01); r_burst(3, 1);)
  `AXI4_NEG_TEST(axi4_neg_a7_reserved_burst_test, 7,
    ar(3, 32'h200, 8'd0, 3'd3, 2'b11); r_burst(3, 1);)
  `AXI4_NEG_TEST(axi4_neg_a8_fixed_too_long_test, 8,
    ar(3, 32'h200, 8'd16, 3'd3, 2'b00); r_burst(3, 17);)
  `AXI4_NEG_TEST(axi4_neg_a10_wrap_len_test, 10,
    ar(3, 32'h200, 8'd2, 3'd3, 2'b10); r_burst(3, 3);)
  `AXI4_NEG_TEST(axi4_neg_a11_wrap_unaligned_test, 11,
    ar(3, 32'h201, 8'd3, 3'd3, 2'b10); r_burst(3, 4);)
  `AXI4_NEG_TEST(axi4_neg_a12_cross_4kb_test, 12,
    ar(3, 32'hFF8, 8'd1, 3'd3, 2'b01); r_burst(3, 2);)
  `AXI4_NEG_TEST(axi4_neg_a13_exclusive_too_long_test, 13,
    ar(3, 32'h200, 8'd16, 3'd2, 2'b01, 1); r_burst(3, 17);)
  `AXI4_NEG_TEST(axi4_neg_a15_w_without_aw_test, 15,
    w_beat(64'h99, 1);)
  `AXI4_NEG_TEST(axi4_neg_a16_wlast_missing_test, 16,
    aw(3, 32'h200, 8'd1, 3'd3, 2'b01); w_burst(2, 1); b(3);)
  `AXI4_NEG_TEST(axi4_neg_a17_b_before_data_test, 17,
    aw(3, 32'h200, 8'd0, 3'd3, 2'b01); b(3); w_burst(1);)
  `AXI4_NEG_TEST(axi4_neg_a18_exokay_not_exclusive_test, 18,
    aw(3, 32'h200, 8'd0, 3'd3, 2'b01); w_burst(1); b(3, 2'b01);)
  `AXI4_NEG_TEST(axi4_neg_a19_r_without_ar_test, 19,
    r_beat(5, 64'h11, 1);)
  `AXI4_NEG_TEST(axi4_neg_a20_rlast_missing_test, 20,
    ar(3, 32'h200, 8'd1, 3'd3, 2'b01); r_burst(3, 2, 1);)

  // A9 (burst larger than 4KB) needs 256 beats wider than 16 bytes; this
  // bench has a 64-bit bus, so the largest legal burst is 2KB.
  class axi4_neg_a9_over_4kb_test extends axi4_neg_base_test;
    `uvm_component_utils(axi4_neg_a9_over_4kb_test)
    function new(string name, uvm_component parent);
      super.new(name, parent); rule = 9;
      if ((DATA_W / 8) * 256 <= 4096)
        na_reason = "needs a data bus wider than 128 bits (a 256-beat burst of the widest legal size is at most 4KB here).";
    endfunction
    virtual task scenario();
      ar(3, 32'h0, 8'd255, 3'($clog2(DATA_W/8)), 2'b01);
      r_burst(3, 256);
    endtask
  endclass

  // A14: X/Z checks need a 4-state simulator.
  class axi4_neg_a14_x_ctrl_test extends axi4_neg_base_test;
    `uvm_component_utils(axi4_neg_a14_x_ctrl_test)
    function new(string name, uvm_component parent); super.new(name, parent); rule = 14; x_fault = 1; endfunction
    function void end_of_elaboration_phase(uvm_phase phase);
      super.end_of_elaboration_phase(phase);
      vif.kvips_axi4_known_checks_on = 1'b1;
    endfunction
    virtual task scenario();
      nedge(); vif.awaddr <= 'x; vif.awid <= 3; vif.awlen <= 0; vif.awsize <= 3; vif.awburst <= 2'b01; vif.awvalid <= 1;
      nedge(); vif.awvalid <= 0;
      w_burst(1); b(3);
    endtask
  endclass

  // A21 is a profile rule: with at most one outstanding write allowed, a
  // second AW before the first B trips it.
  class axi4_neg_a21_outstanding_test extends axi4_neg_base_test;
    `uvm_component_utils(axi4_neg_a21_outstanding_test)
    function new(string name, uvm_component parent); super.new(name, parent); rule = 21; endfunction
    function void end_of_elaboration_phase(uvm_phase phase);
      super.end_of_elaboration_phase(phase);
      vif.kvips_axi4_max_outs_w = 1;
    endfunction
    virtual task scenario();
      aw(3, 32'h200, 8'd0, 3'd3, 2'b01);
      aw(4, 32'h300, 8'd0, 3'd3, 2'b01);
      w_burst(1); w_burst(1);
      b(3); b(4);
    endtask
  endclass

  // A22: AWVALID high while reset is held.
  class axi4_neg_a22_valid_in_reset_test extends axi4_neg_base_test;
    `uvm_component_utils(axi4_neg_a22_valid_in_reset_test)
    function new(string name, uvm_component parent); super.new(name, parent); rule = 22; endfunction
    task run_phase(uvm_phase phase);
      phase.raise_objection(this);
      bus_idle();
      repeat (3) nedge();          // reset is held for 10 cycles in top
      vif.awvalid <= 1;
      nedge();
      vif.awvalid <= 0;
      @(posedge vif.areset_n);
      repeat (2) nedge();
      legal_traffic();
      repeat (5) nedge();
      phase.drop_objection(this);
    endtask
  endclass

endpackage
