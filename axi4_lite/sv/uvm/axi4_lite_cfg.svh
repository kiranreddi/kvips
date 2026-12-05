//------------------------------------------------------------------------------
// AXI4-Lite configuration
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_CFG_SVH
`define KVIPS_AXI4_LITE_CFG_SVH

class axi4_lite_cfg #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_object;

  localparam int STRB_W = DATA_W / 8;

  typedef virtual axi4_lite_if #(ADDR_W, DATA_W) vif_t;
  vif_t vif;

  //--------------------------------------------------------------------------
  // Master
  //--------------------------------------------------------------------------
  // How AW and W are presented for each write.
  axi4_lite_aw_w_order_e aw_w_order = AXI4L_AW_W_SIMULTANEOUS;
  // Idle cycles inserted before each AWVALID, WVALID and ARVALID, picked
  // uniformly from [min_valid_delay, max_valid_delay] for every transfer.
  int unsigned min_valid_delay = 0;
  int unsigned max_valid_delay = 0;
  // Percentage of cycles BREADY and RREADY are high (100 = always ready).
  int unsigned resp_ready_pct  = 100;
  // Blocking mode (pipelined = 0): one transaction at a time; item_done comes
  // after the response.  Pipelined mode: item_done comes as soon as the item
  // is queued, up to max_outstanding writes and max_outstanding reads are in
  // flight, and completed items are returned with put_response when
  // put_responses is set.
  bit          pipelined       = 1'b0;
  int unsigned max_outstanding = 4;
  bit          put_responses   = 1'b0;
  // Cycles to wait for a handshake or a response before giving up with
  // UVM_ERROR (0 = wait forever).
  int unsigned handshake_timeout = 10000;
  logic [2:0]  default_prot = 3'b000;

  //--------------------------------------------------------------------------
  // Slave
  //--------------------------------------------------------------------------
  // max_ready_delay = 0 keeps AWREADY/WREADY/ARREADY high whenever the slave
  // has room.  Otherwise each READY rises a random [min,max] cycles after
  // VALID and drops after the handshake.
  int unsigned min_ready_delay = 0;
  int unsigned max_ready_delay = 0;
  // Cycles between a request being complete and BVALID/RVALID rising.
  int unsigned min_resp_delay  = 0;
  int unsigned max_resp_delay  = 0;
  // Requests the slave buffers before it drops READY.
  int unsigned slave_queue_depth = 8;
  // Address windows that answer SLVERR or DECERR (inclusive, off by default).
  bit                slverr_enable = 1'b0;
  logic [ADDR_W-1:0] slverr_lo     = '0;
  logic [ADDR_W-1:0] slverr_hi     = '0;
  bit                decerr_enable = 1'b0;
  logic [ADDR_W-1:0] decerr_lo     = '0;
  logic [ADDR_W-1:0] decerr_hi     = '0;
  // Random SLVERR on any address, in percent.
  int unsigned       slverr_pct    = 0;
  // Data returned for a read of a word that was never written.
  logic [DATA_W-1:0] mem_default   = '0;

  //--------------------------------------------------------------------------
  // Negative testing: one deliberate violation (see axi4_lite_types_pkg).
  //--------------------------------------------------------------------------
  axi4_lite_fault_e fault = AXI4L_FAULT_NONE;
  // Cycles after reset before an unsolicited response fault fires.
  int unsigned      fault_delay = 20;

  //--------------------------------------------------------------------------
  // Monitor
  //--------------------------------------------------------------------------
  bit monitor_enable  = 1'b1;
  bit coverage_enable = 1'b0;
  bit trace_enable    = 1'b0;

  function new(string name = "axi4_lite_cfg");
    super.new(name);
  endfunction

  function void apply_plusargs();
    int unsigned v;
    if ($value$plusargs("KVIPS_AXI4L_COV=%d", v)) coverage_enable = (v != 0);
    if ($value$plusargs("KVIPS_COV=%d", v)) coverage_enable = (v != 0);
    if ($test$plusargs("KVIPS_FCOV")) coverage_enable = 1'b1;
    if ($test$plusargs("KVIPS_AXI4L_TRACE")) trace_enable = 1'b1;
  endfunction

  function bit in_window(logic [ADDR_W-1:0] a, logic [ADDR_W-1:0] lo, logic [ADDR_W-1:0] hi);
    return (a >= lo) && (a <= hi);
  endfunction

  `uvm_object_param_utils(axi4_lite_cfg#(ADDR_W, DATA_W))
endclass

class axi4_lite_agent_cfg #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_object;

  axi4_lite_cfg#(ADDR_W, DATA_W) cfg;
  bit is_master = 1'b1;
  uvm_active_passive_enum is_active = UVM_ACTIVE;

  function new(string name = "axi4_lite_agent_cfg");
    super.new(name);
  endfunction

  function void set_role_master(); is_master = 1'b1; endfunction
  function void set_role_slave();  is_master = 1'b0; endfunction

  `uvm_object_param_utils(axi4_lite_agent_cfg#(ADDR_W, DATA_W))
endclass

class axi4_lite_env_cfg #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_object;

  axi4_lite_agent_cfg#(ADDR_W, DATA_W) agent_cfgs[$];

  function new(string name = "axi4_lite_env_cfg");
    super.new(name);
  endfunction

  function void add_agent_cfg(axi4_lite_agent_cfg#(ADDR_W, DATA_W) c);
    agent_cfgs.push_back(c);
  endfunction

  `uvm_object_param_utils(axi4_lite_env_cfg#(ADDR_W, DATA_W))
endclass

`endif // KVIPS_AXI4_LITE_CFG_SVH
