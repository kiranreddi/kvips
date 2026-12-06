//------------------------------------------------------------------------------
// APB register adapter (uvm_reg <-> apb_item)
//------------------------------------------------------------------------------
// Use with a uvm_reg_map whose n_bytes equals DATA_W/8.  Partial-register
// writes are turned into PSTRB lanes (APB4); APB3 slaves ignore PSTRB.
// PSLVERR maps to UVM_NOT_OK.
//
// Prediction: either let the map auto-predict, or connect the agent monitor's
// analysis port to a uvm_reg_predictor parameterized on apb_item and set
// map.set_auto_predict(0).  See apb_reg_predictor below.
//------------------------------------------------------------------------------
`ifndef KVIPS_APB_REG_ADAPTER_SVH
`define KVIPS_APB_REG_ADAPTER_SVH

class apb_reg_adapter #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_reg_adapter;

  localparam int STRB_W = DATA_W / 8;

  typedef apb_item#(ADDR_W, DATA_W) item_t;

  // PPROT driven on register accesses.
  logic [2:0] prot = 3'b000;

  `uvm_object_param_utils(apb_reg_adapter#(ADDR_W, DATA_W))

  function new(string name = "apb_reg_adapter");
    super.new(name);
    supports_byte_enable = 1'b1;
    provides_responses   = 1'b0;
  endfunction

  virtual function uvm_sequence_item reg2bus(const ref uvm_reg_bus_op rw);
    item_t tr;
    tr = item_t::type_id::create("apb_reg_tr");
    tr.write = (rw.kind == UVM_WRITE);
    tr.addr  = rw.addr[ADDR_W-1:0];
    tr.wdata = tr.write ? rw.data[DATA_W-1:0] : '0;
    tr.prot  = prot;
    tr.strb  = '0;
    for (int b = 0; b < STRB_W; b++) begin
      tr.strb[b] = (rw.n_bits >= ((b + 1) * 8)) ? rw.byte_en[b] : 1'b0;
    end
    if (tr.strb == '0) tr.strb = '1;
    return tr;
  endfunction

  virtual function void bus2reg(uvm_sequence_item bus_item, ref uvm_reg_bus_op rw);
    item_t tr;
    if (!$cast(tr, bus_item)) begin
      `uvm_fatal("APB_REG_ADAPTER", "bus2reg: item is not an apb_item of the expected parameters")
      return;
    end
    rw.kind    = tr.write ? UVM_WRITE : UVM_READ;
    rw.addr    = tr.addr;
    rw.data    = tr.write ? tr.wdata : tr.rdata;
    rw.n_bits  = DATA_W;
    rw.byte_en = tr.strb;
    rw.status  = tr.slverr ? UVM_NOT_OK : UVM_IS_OK;
  endfunction

endclass

// Explicit predictor fed from the APB monitor.
class apb_reg_predictor #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_reg_predictor #(apb_item#(ADDR_W, DATA_W));
  `uvm_component_param_utils(apb_reg_predictor#(ADDR_W, DATA_W))
  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction
endclass

`endif // KVIPS_APB_REG_ADAPTER_SVH
