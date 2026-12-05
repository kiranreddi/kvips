//------------------------------------------------------------------------------
// AXI4-Lite register adapter (uvm_reg <-> axi4_lite_item)
//------------------------------------------------------------------------------
// One register access is one AXI4-Lite transfer.  Registers narrower than the
// bus sit on the byte lanes their address selects; WSTRB carries the uvm_reg
// byte enables.  OKAY maps to UVM_IS_OK, anything else (or an aborted item)
// to UVM_NOT_OK.
//
// With a pipelined master (cfg.pipelined = 1, cfg.put_responses = 1) set
// provides_responses = 1.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_REG_ADAPTER_SVH
`define KVIPS_AXI4_LITE_REG_ADAPTER_SVH

class axi4_lite_reg_adapter #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_reg_adapter;

  localparam int BUS_BYTES = DATA_W / 8;
  typedef axi4_lite_item#(ADDR_W, DATA_W) item_t;

  logic [2:0] prot = 3'b000;

  `uvm_object_param_utils(axi4_lite_reg_adapter#(ADDR_W, DATA_W))

  function new(string name = "axi4_lite_reg_adapter");
    super.new(name);
    supports_byte_enable = 1'b1;
    provides_responses   = 1'b0;
  endfunction

  static function int unsigned access_bytes(int unsigned n_bits);
    int unsigned b = (n_bits + 7) / 8;
    int unsigned p = 1;
    while (p < b) p = p * 2;
    if (p > BUS_BYTES) p = BUS_BYTES;
    return p;
  endfunction

  virtual function uvm_sequence_item reg2bus(const ref uvm_reg_bus_op rw);
    item_t tr;
    int unsigned nbytes;
    int unsigned lane;
    tr = item_t::type_id::create("axi4l_reg_tr");
    nbytes = access_bytes(rw.n_bits == 0 ? DATA_W : rw.n_bits);
    lane   = int'(rw.addr % BUS_BYTES);
    lane   = lane - (lane % nbytes);
    tr.write = (rw.kind == UVM_WRITE);
    tr.addr  = rw.addr[ADDR_W-1:0];
    tr.prot  = prot;
    tr.wdata = '0;
    tr.strb  = '0;
    tr.aw_delay = 0;
    tr.w_delay  = 0;
    tr.ar_delay = 0;
    for (int b = 0; b < nbytes; b++) begin
      tr.wdata[(lane + b) * 8 +: 8] = rw.data[b * 8 +: 8];
      tr.strb[lane + b] = (rw.byte_en[b] !== 1'b0);
    end
    if (!tr.write) tr.strb = '1;
    return tr;
  endfunction

  virtual function void bus2reg(uvm_sequence_item bus_item, ref uvm_reg_bus_op rw);
    item_t tr;
    int unsigned lane;
    if (!$cast(tr, bus_item)) begin
      `uvm_fatal("AXI4L_REG_ADAPTER", "bus2reg: item is not an axi4_lite_item of the expected parameters")
      return;
    end
    // The register sits at the lane its address selects; shift it down.
    lane = int'(tr.addr % BUS_BYTES);
    rw.kind    = tr.write ? UVM_WRITE : UVM_READ;
    rw.addr    = tr.addr;
    rw.n_bits  = (BUS_BYTES - lane) * 8;
    rw.byte_en = '0;
    rw.data    = '0;
    for (int b = 0; b < BUS_BYTES - lane; b++) begin
      rw.byte_en[b] = tr.write ? tr.strb[lane + b] : 1'b1;
      rw.data[b * 8 +: 8] = tr.write ? tr.wdata[(lane + b) * 8 +: 8] : tr.rdata[(lane + b) * 8 +: 8];
    end
    rw.status = tr.is_ok() ? UVM_IS_OK : UVM_NOT_OK;
  endfunction

endclass

class axi4_lite_reg_predictor #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_reg_predictor #(axi4_lite_item#(ADDR_W, DATA_W));
  `uvm_component_param_utils(axi4_lite_reg_predictor#(ADDR_W, DATA_W))
  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction
endclass

`endif // KVIPS_AXI4_LITE_REG_ADAPTER_SVH
