//------------------------------------------------------------------------------
// AHB register adapter (uvm_reg <-> ahb_item)
//------------------------------------------------------------------------------
// Every register access becomes one SINGLE transfer.  AHB-Lite has no write
// strobes, so a register access always moves the full register width
// (HSIZE = register width, capped at the bus width) and byte enables are not
// supported.  Registers narrower than the bus are placed on the byte lanes the
// address selects (little-endian lane order).
//
// HRESP mapping: OKAY -> UVM_IS_OK, ERROR/RETRY/SPLIT -> UVM_NOT_OK.
//------------------------------------------------------------------------------
`ifndef KVIPS_AHB_REG_ADAPTER_SVH
`define KVIPS_AHB_REG_ADAPTER_SVH

class ahb_reg_adapter #(
  int ADDR_W  = 32,
  int DATA_W  = 32,
  int HRESP_W = 2
) extends uvm_reg_adapter;

  localparam int BUS_BYTES = DATA_W / 8;

  typedef ahb_item#(ADDR_W, DATA_W, HRESP_W) item_t;

  logic [3:0] prot   = 4'b0011; // data, privileged
  bit         nonsec = 1'b0;

  `uvm_object_param_utils(ahb_reg_adapter#(ADDR_W, DATA_W, HRESP_W))

  function new(string name = "ahb_reg_adapter");
    super.new(name);
    supports_byte_enable = 1'b0;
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
    tr = item_t::type_id::create("ahb_reg_tr");
    nbytes = access_bytes(rw.n_bits == 0 ? DATA_W : rw.n_bits);
    lane   = int'(rw.addr % BUS_BYTES);
    lane   = lane - (lane % nbytes);

    tr.write  = (rw.kind == UVM_WRITE);
    tr.addr   = rw.addr[ADDR_W-1:0];
    tr.size   = ahb_size_e'($clog2(nbytes));
    tr.burst  = AHB_BURST_SINGLE;
    tr.len    = 1;
    tr.beats  = 1;
    tr.prot   = prot;
    tr.nonsec = nonsec;
    tr.lock   = 1'b0;
    tr.wdata       = new[1];
    tr.rdata       = new[1];
    tr.resp        = new[1];
    tr.wait_cycles = new[1];
    tr.wdata[0] = '0;
    if (tr.write) begin
      for (int b = 0; b < nbytes; b++) tr.wdata[0][(lane + b) * 8 +: 8] = rw.data[b * 8 +: 8];
    end
    return tr;
  endfunction

  virtual function void bus2reg(uvm_sequence_item bus_item, ref uvm_reg_bus_op rw);
    item_t tr;
    int unsigned nbytes;
    int unsigned lane;
    logic [DATA_W-1:0] d;
    if (!$cast(tr, bus_item)) begin
      `uvm_fatal("AHB_REG_ADAPTER", "bus2reg: item is not an ahb_item of the expected parameters")
      return;
    end
    nbytes = 1 << int'(tr.size);
    if (nbytes > BUS_BYTES) nbytes = BUS_BYTES;
    lane   = int'(tr.addr % BUS_BYTES);
    lane   = lane - (lane % nbytes);

    rw.kind    = tr.write ? UVM_WRITE : UVM_READ;
    rw.addr    = tr.addr;
    rw.n_bits  = nbytes * 8;
    rw.byte_en = '1;
    rw.data    = '0;
    d = '0;
    if (tr.write && (tr.wdata.size() > 0)) d = tr.wdata[0];
    if (!tr.write && (tr.rdata.size() > 0)) d = tr.rdata[0];
    for (int b = 0; b < nbytes; b++) rw.data[b * 8 +: 8] = d[(lane + b) * 8 +: 8];

    rw.status = UVM_IS_OK;
    foreach (tr.resp[i]) begin
      if (tr.resp[i] !== '0) rw.status = UVM_NOT_OK;
    end
  endfunction

endclass

// Explicit predictor fed from the AHB monitor.
class ahb_reg_predictor #(
  int ADDR_W  = 32,
  int DATA_W  = 32,
  int HRESP_W = 2
) extends uvm_reg_predictor #(ahb_item#(ADDR_W, DATA_W, HRESP_W));
  `uvm_component_param_utils(ahb_reg_predictor#(ADDR_W, DATA_W, HRESP_W))
  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction
endclass

`endif // KVIPS_AHB_REG_ADAPTER_SVH
