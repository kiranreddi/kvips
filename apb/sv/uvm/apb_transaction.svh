//------------------------------------------------------------------------------
// APB Transaction
//------------------------------------------------------------------------------
`ifndef KVIPS_APB_TRANSACTION_SVH
`define KVIPS_APB_TRANSACTION_SVH

class apb_item #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_sequence_item;

  localparam int STRB_W = (DATA_W/8);

  rand bit               write;
  rand logic [ADDR_W-1:0] addr;
  rand logic [DATA_W-1:0] wdata;
       logic [DATA_W-1:0] rdata;
  rand logic [STRB_W-1:0] strb;
  rand logic [2:0]        prot;

  bit        slverr;
  apb_resp_e resp = APB_RESP_OK;

  // APB5 user signals (used only in APB5 mode).
  rand logic [`KVIPS_APB_USER_W-1:0] auser;   // PAUSER, with the request
  rand logic [`KVIPS_APB_USER_W-1:0] wuser;   // PWUSER, with write data
       logic [`KVIPS_APB_USER_W-1:0] ruser;   // PRUSER, with read data
       logic [`KVIPS_APB_USER_W-1:0] buser;   // PBUSER, with the response

  int unsigned wait_cycles;
  time         start_t;
  time         end_t;

  function new(string name = "apb_item");
    super.new(name);
  endfunction

`ifdef VERILATOR
  /* verilator lint_off WIDTHEXPAND */
  /* verilator lint_off WIDTHTRUNC */
`endif
  `uvm_object_param_utils_begin(apb_item#(ADDR_W, DATA_W))
    `uvm_field_int(write, UVM_DEFAULT)
    `uvm_field_int(addr,  UVM_DEFAULT)
    `uvm_field_int(wdata, UVM_DEFAULT)
    `uvm_field_int(rdata, UVM_DEFAULT | UVM_NOCOMPARE)
    `uvm_field_int(strb,  UVM_DEFAULT)
    `uvm_field_int(prot,  UVM_DEFAULT)
    `uvm_field_int(slverr, UVM_DEFAULT)
    `uvm_field_enum(apb_resp_e, resp, UVM_DEFAULT)
    `uvm_field_int(wait_cycles, UVM_DEFAULT)
    `uvm_field_int(auser, UVM_DEFAULT)
    `uvm_field_int(wuser, UVM_DEFAULT)
    `uvm_field_int(ruser, UVM_DEFAULT | UVM_NOCOMPARE)
    `uvm_field_int(buser, UVM_DEFAULT | UVM_NOCOMPARE)
  `uvm_object_utils_end
`ifdef VERILATOR
  /* verilator lint_on WIDTHTRUNC */
  /* verilator lint_on WIDTHEXPAND */
`endif

endclass

// Callback hooks (defaults do nothing).
class apb_master_cb #(int ADDR_W = 32, int DATA_W = 32) extends uvm_callback;
  `uvm_object_param_utils(apb_master_cb#(ADDR_W, DATA_W))
  function new(string name = "apb_master_cb"); super.new(name); endfunction
  // Before the SETUP phase; may edit the item (addr, data, strb, prot).
  virtual function void pre_send(uvm_component drv, apb_item#(ADDR_W, DATA_W) tr); endfunction
  // After completion; rdata, slverr and wait_cycles are filled in.
  virtual function void post_send(uvm_component drv, apb_item#(ADDR_W, DATA_W) tr); endfunction
endclass

class apb_slave_cb #(int ADDR_W = 32, int DATA_W = 32) extends uvm_callback;
  `uvm_object_param_utils(apb_slave_cb#(ADDR_W, DATA_W))
  function new(string name = "apb_slave_cb"); super.new(name); endfunction
  // SETUP seen: addr/write/wdata/strb/prot are the request; wait_cycles and
  // slverr hold the slave's choice and may be changed.
  virtual function void setup_seen(uvm_component drv, apb_item#(ADDR_W, DATA_W) tr); endfunction
  // Just before the response is driven: slverr, buser and (reads) rdata and
  // ruser may be changed.
  virtual function void pre_respond(uvm_component drv, apb_item#(ADDR_W, DATA_W) tr); endfunction
endclass

class apb_monitor_cb #(int ADDR_W = 32, int DATA_W = 32) extends uvm_callback;
  `uvm_object_param_utils(apb_monitor_cb#(ADDR_W, DATA_W))
  function new(string name = "apb_monitor_cb"); super.new(name); endfunction
  // Each completed transfer, before it is written to the analysis port.
  virtual function void observed(uvm_component mon, apb_item#(ADDR_W, DATA_W) tr); endfunction
endclass

`endif // KVIPS_APB_TRANSACTION_SVH

