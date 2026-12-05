//------------------------------------------------------------------------------
// AXI4-Stream agent and environment
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_STREAM_AGENT_SVH
`define KVIPS_AXI4_STREAM_AGENT_SVH

class axi4_stream_agent #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_agent;

  localparam string RID = "AXIS_AGENT";
  typedef axi4_stream_cfg#(DATA_W, ID_W, DEST_W, USER_W) cfg_t;

  axi4_stream_agent_cfg#(DATA_W, ID_W, DEST_W, USER_W)     a_cfg;
  axi4_stream_sequencer#(DATA_W, ID_W, DEST_W, USER_W)     sequencer;
  axi4_stream_master_driver#(DATA_W, ID_W, DEST_W, USER_W) m_drv;
  axi4_stream_slave_driver#(DATA_W, ID_W, DEST_W, USER_W)  s_drv;
  axi4_stream_monitor#(DATA_W, ID_W, DEST_W, USER_W)       monitor;

  `uvm_component_param_utils(axi4_stream_agent#(DATA_W, ID_W, DEST_W, USER_W))

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(axi4_stream_agent_cfg#(DATA_W, ID_W, DEST_W, USER_W))::get(this, "", "cfg", a_cfg))
      `uvm_fatal(RID, "Missing agent cfg in config DB (key: cfg)")
    if (a_cfg.cfg == null) `uvm_fatal(RID, "a_cfg.cfg is null")
    monitor = axi4_stream_monitor#(DATA_W, ID_W, DEST_W, USER_W)::type_id::create("monitor", this);
    uvm_config_db#(cfg_t)::set(this, "monitor", "cfg", a_cfg.cfg);
    if (a_cfg.is_active == UVM_ACTIVE) begin
      if (a_cfg.is_master) begin
        sequencer = axi4_stream_sequencer#(DATA_W, ID_W, DEST_W, USER_W)::type_id::create("sequencer", this);
        m_drv = axi4_stream_master_driver#(DATA_W, ID_W, DEST_W, USER_W)::type_id::create("m_drv", this);
        uvm_config_db#(cfg_t)::set(this, "m_drv", "cfg", a_cfg.cfg);
      end else begin
        s_drv = axi4_stream_slave_driver#(DATA_W, ID_W, DEST_W, USER_W)::type_id::create("s_drv", this);
        uvm_config_db#(cfg_t)::set(this, "s_drv", "cfg", a_cfg.cfg);
      end
    end
  endfunction

  function void connect_phase(uvm_phase phase);
    super.connect_phase(phase);
    if (m_drv != null) m_drv.seq_item_port.connect(sequencer.seq_item_export);
  endfunction

endclass

class axi4_stream_env #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_env;

  localparam string RID = "AXIS_ENV";

  axi4_stream_env_cfg#(DATA_W, ID_W, DEST_W, USER_W) cfg;
  axi4_stream_agent#(DATA_W, ID_W, DEST_W, USER_W)   agents[$];

  `uvm_component_param_utils(axi4_stream_env#(DATA_W, ID_W, DEST_W, USER_W))

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(axi4_stream_env_cfg#(DATA_W, ID_W, DEST_W, USER_W))::get(this, "", "cfg", cfg))
      `uvm_fatal(RID, "Missing env cfg in config DB (key: cfg)")
    foreach (cfg.agent_cfgs[i]) begin
      string an;
      axi4_stream_agent#(DATA_W, ID_W, DEST_W, USER_W) a;
      an = $sformatf("agent_%0d", i);
      a = axi4_stream_agent#(DATA_W, ID_W, DEST_W, USER_W)::type_id::create(an, this);
      uvm_config_db#(axi4_stream_agent_cfg#(DATA_W, ID_W, DEST_W, USER_W))::set(this, an, "cfg", cfg.agent_cfgs[i]);
      agents.push_back(a);
    end
  endfunction

  function axi4_stream_sequencer#(DATA_W, ID_W, DEST_W, USER_W) get_master_sequencer(int idx = 0);
    foreach (agents[i]) if (agents[i].sequencer != null) begin
      if (idx == 0) return agents[i].sequencer;
      idx--;
    end
    return null;
  endfunction

endclass

`endif // KVIPS_AXI4_STREAM_AGENT_SVH
