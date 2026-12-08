//------------------------------------------------------------------------------
// AXI5 register adapter (uvm_reg <-> axi5_item)
//------------------------------------------------------------------------------
// Every register access becomes one single-beat INCR transfer.  Registers may
// be narrower than the data bus: the adapter issues a narrow transfer
// (AxSIZE = register width) and places data and WSTRB on the byte lanes that
// the address selects, then shifts read data back down.
//
// Response mapping: OKAY/EXOKAY -> UVM_IS_OK, SLVERR/DECERR -> UVM_NOT_OK.
//
// Pipelined masters complete items through put_response(); set
// provides_responses = 1 when the master agent runs with master_pipelined=1.
// The non-pipelined master fills the request item in place (default).
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI5_REG_ADAPTER_SVH
`define KVIPS_AXI5_REG_ADAPTER_SVH

class axi5_reg_adapter #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_reg_adapter;

  localparam int STRB_W = DATA_W / 8;

  typedef axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) item_t;

  // Attributes driven on register accesses.
  logic [ID_W-1:0] id    = '0;
  logic [2:0]      prot  = 3'b000;
  logic [3:0]      cache = 4'b0000;
  logic [3:0]      qos   = 4'b0000;
  logic [3:0]      region = 4'b0000;

  `uvm_object_param_utils(axi5_reg_adapter#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name = "axi5_reg_adapter");
    super.new(name);
    supports_byte_enable = 1'b1;
    provides_responses   = 1'b0;
  endfunction

  // Bytes moved by one register access, rounded up to a power of two and
  // capped at the bus width.
  static function int unsigned access_bytes(int unsigned n_bits);
    int unsigned b = (n_bits + 7) / 8;
    int unsigned p = 1;
    while (p < b) p = p * 2;
    if (p > STRB_W) p = STRB_W;
    return p;
  endfunction

  virtual function uvm_sequence_item reg2bus(const ref uvm_reg_bus_op rw);
    item_t tr;
    int unsigned nbytes;
    int unsigned lane;
    tr = item_t::type_id::create("axi5_reg_tr");
    nbytes = access_bytes(rw.n_bits == 0 ? DATA_W : rw.n_bits);
    lane   = int'(rw.addr % STRB_W);
    lane   = lane - (lane % nbytes);

    tr.is_write = (rw.kind == UVM_WRITE);
    tr.addr     = rw.addr[ADDR_W-1:0];
    tr.id       = id;
    tr.len      = 8'd0;
    tr.size     = 3'($clog2(nbytes));
    tr.burst    = AXI5_BURST_INCR;
    tr.lock     = 1'b0;
    tr.cache    = cache;
    tr.prot     = prot;
    tr.qos      = qos;
    tr.region   = region;
    tr.user     = '0;
    tr.allocate_payload();
    tr.data[0] = '0;
    tr.strb[0] = '0;
    if (tr.is_write) begin
      for (int b = 0; b < nbytes; b++) begin
        tr.data[0][(lane + b) * 8 +: 8] = rw.data[b * 8 +: 8];
        tr.strb[0][lane + b] = rw.byte_en[b];
      end
      if (tr.strb[0] == '0) begin
        for (int b = 0; b < nbytes; b++) tr.strb[0][lane + b] = 1'b1;
      end
    end
    return tr;
  endfunction

  virtual function void bus2reg(uvm_sequence_item bus_item, ref uvm_reg_bus_op rw);
    item_t tr;
    int unsigned nbytes;
    int unsigned lane;
    axi5_resp_e r;
    if (!$cast(tr, bus_item)) begin
      `uvm_fatal("AXI5_REG_ADAPTER", "bus2reg: item is not an axi5_item of the expected parameters")
      return;
    end
    nbytes = 1 << int'(tr.size);
    lane   = int'(tr.addr % STRB_W);
    lane   = lane - (lane % nbytes);

    rw.kind    = tr.is_write ? UVM_WRITE : UVM_READ;
    rw.addr    = tr.addr;
    rw.n_bits  = nbytes * 8;
    rw.data    = '0;
    rw.byte_en = '0;
    if (tr.data.size() > 0) begin
      for (int b = 0; b < nbytes; b++) begin
        rw.data[b * 8 +: 8] = tr.data[0][(lane + b) * 8 +: 8];
      end
    end
    if (tr.is_write && (tr.strb.size() > 0)) begin
      for (int b = 0; b < nbytes; b++) rw.byte_en[b] = tr.strb[0][lane + b];
    end else begin
      for (int b = 0; b < nbytes; b++) rw.byte_en[b] = 1'b1;
    end

    if (tr.is_write) r = tr.bresp;
    else             r = (tr.rresp.size() > 0) ? tr.rresp[0] : AXI5_RESP_OKAY;
    rw.status = (r inside {AXI5_RESP_OKAY, AXI5_RESP_EXOKAY}) && !tr.reset_aborted && !tr.timeout_aborted
                ? UVM_IS_OK : UVM_NOT_OK;
  endfunction

endclass

// Explicit predictor fed from the AXI5 monitor.
class axi5_reg_predictor #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_reg_predictor #(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W));
  `uvm_component_param_utils(axi5_reg_predictor#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction
endclass

`endif // KVIPS_AXI5_REG_ADAPTER_SVH
