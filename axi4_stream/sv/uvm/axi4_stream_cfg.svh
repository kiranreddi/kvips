//------------------------------------------------------------------------------
// AXI4-Stream configuration
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_STREAM_CFG_SVH
`define KVIPS_AXI4_STREAM_CFG_SVH

class axi4_stream_cfg #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_object;

  typedef virtual axi4_stream_if #(DATA_W, ID_W, DEST_W, USER_W) vif_t;
  vif_t vif;

  //--------------------------------------------------------------------------
  // Master (transmitter)
  //--------------------------------------------------------------------------
  // Idle cycles before each transfer, uniform in [min_gap, max_gap].
  int unsigned min_gap = 0;
  int unsigned max_gap = 0;
  // Packets whose transfers may be interleaved on the wire (needs distinct
  // TID/TDEST).  1 = one packet at a time, item_done after the last transfer.
  int unsigned interleave_depth = 1;
  // Chance, in percent, that a byte lane is left as a null byte (TKEEP low)
  // while packing.  0 = packed stream.
  int unsigned null_pct = 0;
  int unsigned handshake_timeout = 10000; // cycles, 0 = never

  //--------------------------------------------------------------------------
  // Slave (receiver)
  //--------------------------------------------------------------------------
  // max_ready_delay = 0: TREADY high on ready_pct% of cycles (100 = always).
  // Otherwise TREADY rises [min,max] cycles after TVALID, for one transfer.
  int unsigned ready_pct       = 100;
  int unsigned min_ready_delay = 0;
  int unsigned max_ready_delay = 0;

  //--------------------------------------------------------------------------
  // Negative testing
  //--------------------------------------------------------------------------
  axi4_stream_fault_e fault = AXIS_FAULT_NONE;

  //--------------------------------------------------------------------------
  // Monitor
  //--------------------------------------------------------------------------
  bit monitor_enable  = 1'b1;
  bit coverage_enable = 1'b0;
  bit trace_enable    = 1'b0;
  // Without TLAST every transfer is a packet.
  bit has_tlast       = 1'b1;

  function new(string name = "axi4_stream_cfg");
    super.new(name);
  endfunction

  function void apply_plusargs();
    int unsigned v;
    if ($value$plusargs("KVIPS_AXIS_COV=%d", v)) coverage_enable = (v != 0);
    if ($value$plusargs("KVIPS_COV=%d", v)) coverage_enable = (v != 0);
    if ($test$plusargs("KVIPS_FCOV")) coverage_enable = 1'b1;
    if ($test$plusargs("KVIPS_AXIS_TRACE")) trace_enable = 1'b1;
  endfunction

  `uvm_object_param_utils(axi4_stream_cfg#(DATA_W, ID_W, DEST_W, USER_W))
endclass

class axi4_stream_agent_cfg #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_object;
  axi4_stream_cfg#(DATA_W, ID_W, DEST_W, USER_W) cfg;
  bit is_master = 1'b1;
  uvm_active_passive_enum is_active = UVM_ACTIVE;
  function new(string name = "axi4_stream_agent_cfg");
    super.new(name);
  endfunction
  function void set_role_master(); is_master = 1'b1; endfunction
  function void set_role_slave();  is_master = 1'b0; endfunction
  `uvm_object_param_utils(axi4_stream_agent_cfg#(DATA_W, ID_W, DEST_W, USER_W))
endclass

class axi4_stream_env_cfg #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_object;
  axi4_stream_agent_cfg#(DATA_W, ID_W, DEST_W, USER_W) agent_cfgs[$];
  function new(string name = "axi4_stream_env_cfg");
    super.new(name);
  endfunction
  function void add_agent_cfg(axi4_stream_agent_cfg#(DATA_W, ID_W, DEST_W, USER_W) c);
    agent_cfgs.push_back(c);
  endfunction
  `uvm_object_param_utils(axi4_stream_env_cfg#(DATA_W, ID_W, DEST_W, USER_W))
endclass

`endif // KVIPS_AXI4_STREAM_CFG_SVH
