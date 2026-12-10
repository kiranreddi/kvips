//------------------------------------------------------------------------------
// AXI5 Agent
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_AGENT_SVH
`define KVIPS_AXI5_AGENT_SVH

class axi5_agent #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_agent;

  localparam string RID = "AXI5_AGENT";

  axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W) cfg;

  axi5_sequencer#(ADDR_W, DATA_W, ID_W, USER_W)   sequencer;
  axi5_master_driver#(ADDR_W, DATA_W, ID_W, USER_W) m_drv;
  axi5_slave_driver#(ADDR_W, DATA_W, ID_W, USER_W)  s_drv;
  axi5_monitor#(ADDR_W, DATA_W, ID_W, USER_W)      monitor;
  axi5_protocol_checker#(ADDR_W, DATA_W, ID_W, USER_W) protocol_checker;

  `uvm_component_param_utils(axi5_agent#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W))::get(this, "", "cfg", cfg)) begin
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    end
    cfg.apply_plusargs();

    if (cfg.monitor_enable) begin
      monitor = axi5_monitor#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("monitor", this);
      uvm_config_db#(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W))::set(this, "monitor", "cfg", cfg);
      if (cfg.protocol_checker_enable) begin
        protocol_checker = axi5_protocol_checker#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("protocol_checker", this);
        uvm_config_db#(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W))::set(this, "protocol_checker", "cfg", cfg);
      end
    end

    if (cfg.is_master) begin
      sequencer = axi5_sequencer#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("sequencer", this);
      m_drv     = axi5_master_driver#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("m_drv", this);
      uvm_config_db#(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W))::set(this, "m_drv", "cfg", cfg);
    end
    if (cfg.is_slave) begin
      s_drv = axi5_slave_driver#(ADDR_W, DATA_W, ID_W, USER_W)::type_id::create("s_drv", this);
      uvm_config_db#(axi5_agent_cfg#(ADDR_W, DATA_W, ID_W, USER_W))::set(this, "s_drv", "cfg", cfg);
    end
  endfunction

  function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
    if (cfg.is_master) begin
      m_drv.seq_item_port.connect(sequencer.seq_item_export);
    end
    if (cfg.loop_w_width > 8) `uvm_fatal(RID, $sformatf("loop_w_width=%0d; LOOP_W_WIDTH is 0..8 (A12.4)", cfg.loop_w_width))
    if (cfg.loop_r_width > 8) `uvm_fatal(RID, $sformatf("loop_r_width=%0d; LOOP_R_WIDTH is 0..8 (A12.4)", cfg.loop_r_width))
    // Odd_Parity_Byte_All covers WDATA and RDATA too.
    if (cfg.parity_all) cfg.data_check = 1'b1;
    if (cfg.mec_support && !cfg.rme_support) `uvm_fatal(RID, "mec_support needs rme_support (A4.6.1)")
    if (cfg.subsysid_width > 8) `uvm_fatal(RID, $sformatf("subsysid_width=%0d; SUBSYSID_WIDTH is 0..8 (A10.3)", cfg.subsysid_width))
    if (!(cfg.mpam_support inside {0, 9, 12})) `uvm_fatal(RID, $sformatf("mpam_support=%0d; use 0, 9 (MPAM_9_1) or 12 (MPAM_12_1)", cfg.mpam_support))
    if (cfg.untranslated > 4) `uvm_fatal(RID, $sformatf("untranslated=%0d; use 0 (False) or 1..4 (v1..v4)", cfg.untranslated))
    if (cfg.sid_width > 32) `uvm_fatal(RID, $sformatf("sid_width=%0d; SID_WIDTH is 0..32 (A13.4.2)", cfg.sid_width))
    if (cfg.ssid_width > 20) `uvm_fatal(RID, $sformatf("ssid_width=%0d; SSID_WIDTH is 0..20 (A13.4.3)", cfg.ssid_width))
    if ((cfg.untranslated == 0) && (cfg.sid_width || cfg.ssid_width || cfg.mmuflow_present))
      `uvm_fatal(RID, "sid_width, ssid_width and mmuflow_present need untranslated transactions (A13.4, A13.6)")
    push_props();
  endfunction

  // Copy the AXI5 link properties into the interface's assertion switches.
  function void push_props();
`ifndef KVIPS_AXI5_NO_ASSERTIONS
    if (!cfg.push_props_to_vif) return;
`ifndef VERILATOR
    if (cfg.vif == null) return;
`endif
    cfg.vif.kvips_axi5_atomic_en    = cfg.atomic_transactions;
    cfg.vif.kvips_axi5_unq_en       = cfg.unique_id_support;
    cfg.vif.kvips_axi5_datachk_en   = cfg.data_check;
    cfg.vif.kvips_axi5_wakeup_en    = cfg.wakeup_signals;
    cfg.vif.kvips_axi5_loop_w_width = cfg.loop_w_width;
    cfg.vif.kvips_axi5_loop_r_width = cfg.loop_r_width;
    cfg.vif.kvips_axi5_rme_en       = cfg.rme_support;
    cfg.vif.kvips_axi5_mec_en       = cfg.mec_support;
    cfg.vif.kvips_axi5_nsaid_en     = cfg.nsaid_support;
    cfg.vif.kvips_axi5_pbha_en      = cfg.pbha_support;
    cfg.vif.kvips_axi5_subsysid_w   = cfg.subsysid_width;
    cfg.vif.kvips_axi5_mpam_w       = cfg.mpam_width();
    cfg.vif.kvips_axi5_untr_ver     = cfg.untranslated;
    cfg.vif.kvips_axi5_sid_w        = cfg.sid_width;
    cfg.vif.kvips_axi5_ssid_w       = cfg.ssid_width;
    cfg.vif.kvips_axi5_mmuflow_en   = cfg.mmuflow_present;
    cfg.vif.kvips_axi5_busy_en      = cfg.busy_support;
    cfg.vif.kvips_axi5_qosacc_en    = cfg.qos_accept;
    cfg.vif.kvips_axi5_parity_all   = cfg.parity_all;
    cfg.vif.kvips_axi5_poison_en    = cfg.poison;
    cfg.vif.kvips_axi5_trace_en     = cfg.trace_signals;
`endif
  endfunction

endclass

`endif // KVIPS_AXI5_AGENT_SVH
