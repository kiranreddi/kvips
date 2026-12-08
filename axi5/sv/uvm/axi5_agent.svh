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
`endif
  endfunction

endclass

`endif // KVIPS_AXI5_AGENT_SVH
