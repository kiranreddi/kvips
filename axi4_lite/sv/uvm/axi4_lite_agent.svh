//------------------------------------------------------------------------------
// AXI4-Lite agent and environment
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_AGENT_SVH
`define KVIPS_AXI4_LITE_AGENT_SVH

class axi4_lite_agent #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_agent;

  localparam string RID = "AXI4L_AGENT";

  axi4_lite_agent_cfg#(ADDR_W, DATA_W) a_cfg;

  axi4_lite_sequencer#(ADDR_W, DATA_W)     sequencer;
  axi4_lite_master_driver#(ADDR_W, DATA_W) m_drv;
  axi4_lite_slave_driver#(ADDR_W, DATA_W)  s_drv;
  axi4_lite_monitor#(ADDR_W, DATA_W)       monitor;

  `uvm_component_param_utils(axi4_lite_agent#(ADDR_W, DATA_W))

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(axi4_lite_agent_cfg#(ADDR_W, DATA_W))::get(this, "", "cfg", a_cfg))
      `uvm_fatal(RID, "Missing agent cfg in config DB (key: cfg)")
    if (a_cfg.cfg == null) `uvm_fatal(RID, "a_cfg.cfg is null")

    monitor = axi4_lite_monitor#(ADDR_W, DATA_W)::type_id::create("monitor", this);
    uvm_config_db#(axi4_lite_cfg#(ADDR_W, DATA_W))::set(this, "monitor", "cfg", a_cfg.cfg);

    if (a_cfg.is_active == UVM_ACTIVE) begin
      if (a_cfg.is_master) begin
        sequencer = axi4_lite_sequencer#(ADDR_W, DATA_W)::type_id::create("sequencer", this);
        m_drv     = axi4_lite_master_driver#(ADDR_W, DATA_W)::type_id::create("m_drv", this);
        uvm_config_db#(axi4_lite_cfg#(ADDR_W, DATA_W))::set(this, "m_drv", "cfg", a_cfg.cfg);
      end else begin
        s_drv = axi4_lite_slave_driver#(ADDR_W, DATA_W)::type_id::create("s_drv", this);
        uvm_config_db#(axi4_lite_cfg#(ADDR_W, DATA_W))::set(this, "s_drv", "cfg", a_cfg.cfg);
      end
    end
  endfunction

  function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
    if (m_drv != null) m_drv.seq_item_port.connect(sequencer.seq_item_export);
  endfunction

endclass

class axi4_lite_env #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_env;

  localparam string RID = "AXI4L_ENV";

  axi4_lite_env_cfg#(ADDR_W, DATA_W) cfg;
  axi4_lite_agent#(ADDR_W, DATA_W)   agents[$];
  uvm_analysis_port #(axi4_lite_item#(ADDR_W, DATA_W)) ap;

  `uvm_component_param_utils(axi4_lite_env#(ADDR_W, DATA_W))

  function new(string name, uvm_component parent);
    super.new(name, parent);
    ap = new("ap", this);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(axi4_lite_env_cfg#(ADDR_W, DATA_W))::get(this, "", "cfg", cfg))
      `uvm_fatal(RID, "Missing env cfg in config DB (key: cfg)")
    foreach (cfg.agent_cfgs[i]) begin
      string an;
      axi4_lite_agent#(ADDR_W, DATA_W) a;
      an = $sformatf("agent_%0d", i);
      a = axi4_lite_agent#(ADDR_W, DATA_W)::type_id::create(an, this);
      uvm_config_db#(axi4_lite_agent_cfg#(ADDR_W, DATA_W))::set(this, an, "cfg", cfg.agent_cfgs[i]);
      agents.push_back(a);
    end
  endfunction

  function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
    foreach (agents[i]) agents[i].monitor.ap.connect(ap);
  endfunction

  function axi4_lite_sequencer#(ADDR_W, DATA_W) get_master_sequencer(int idx = 0);
    if (idx >= agents.size()) return null;
    return agents[idx].sequencer;
  endfunction

  function axi4_lite_slave_driver#(ADDR_W, DATA_W) get_slave_driver();
    foreach (agents[i]) if (agents[i].s_drv != null) return agents[i].s_drv;
    return null;
  endfunction

endclass

`endif // KVIPS_AXI4_LITE_AGENT_SVH
