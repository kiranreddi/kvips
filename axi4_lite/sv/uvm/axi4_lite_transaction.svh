//------------------------------------------------------------------------------
// AXI4-Lite transaction
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_TRANSACTION_SVH
`define KVIPS_AXI4_LITE_TRANSACTION_SVH

class axi4_lite_item #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_sequence_item;

  localparam int STRB_W = DATA_W / 8;

  rand bit                write;
  rand logic [ADDR_W-1:0] addr;
  rand logic [DATA_W-1:0] wdata;
  rand logic [STRB_W-1:0] strb;
  rand logic [2:0]        prot;
       logic [DATA_W-1:0] rdata;
       axi4_lite_resp_e   resp = AXI4L_RESP_OKAY;

  // Extra idle cycles before each VALID, on top of the cfg delay.
  rand int unsigned aw_delay;
  rand int unsigned w_delay;
  rand int unsigned ar_delay;

  // Filled in by the driver or the monitor.
  int unsigned aw_wait;   // cycles AWVALID waited for AWREADY
  int unsigned w_wait;
  int unsigned ar_wait;
  int unsigned resp_wait; // cycles BVALID/RVALID waited for READY
  int          aw_w_skew; // W handshake cycle minus AW handshake cycle
  int unsigned outstanding; // same-direction transactions in flight at issue
  time         start_t;
  time         end_t;
  bit          reset_aborted;
  bit          timeout_aborted;

  // Driver bookkeeping (not part of the transaction's value).
  bit          aw_done;
  bit          w_done;
  bit          done;
  axi4_lite_aw_w_order_e order;

  constraint c_align   { soft addr % STRB_W == 0; }
  constraint c_strb    { soft strb == '1; }
  constraint c_prot    { soft prot == 3'b000; }
  constraint c_delays  { soft aw_delay == 0; soft w_delay == 0; soft ar_delay == 0;
                         aw_delay <= 64; w_delay <= 64; ar_delay <= 64; }

  function new(string name = "axi4_lite_item");
    super.new(name);
  endfunction

  function bit is_ok();
    return (resp == AXI4L_RESP_OKAY) && !reset_aborted && !timeout_aborted;
  endfunction

  function string convert2string();
    if (write)
      return $sformatf("WR addr=0x%0h data=0x%0h strb=0x%0h prot=%0d resp=%s",
                       addr, wdata, strb, prot, resp.name());
    return $sformatf("RD addr=0x%0h data=0x%0h prot=%0d resp=%s", addr, rdata, prot, resp.name());
  endfunction

  function void do_copy(uvm_object rhs);
    axi4_lite_item#(ADDR_W, DATA_W) r;
    super.do_copy(rhs);
    if (!$cast(r, rhs)) return;
    write = r.write; addr = r.addr; wdata = r.wdata; strb = r.strb; prot = r.prot;
    rdata = r.rdata; resp = r.resp;
    aw_delay = r.aw_delay; w_delay = r.w_delay; ar_delay = r.ar_delay;
    aw_wait = r.aw_wait; w_wait = r.w_wait; ar_wait = r.ar_wait; resp_wait = r.resp_wait;
    aw_w_skew = r.aw_w_skew; outstanding = r.outstanding;
    start_t = r.start_t; end_t = r.end_t;
    reset_aborted = r.reset_aborted; timeout_aborted = r.timeout_aborted;
  endfunction

  function bit do_compare(uvm_object rhs, uvm_comparer comparer);
    axi4_lite_item#(ADDR_W, DATA_W) r;
    if (!$cast(r, rhs)) return 0;
    if ((write != r.write) || (addr != r.addr) || (resp != r.resp)) return 0;
    if (write) return (wdata == r.wdata) && (strb == r.strb);
    return (rdata == r.rdata);
  endfunction

  `uvm_object_param_utils(axi4_lite_item#(ADDR_W, DATA_W))
endclass

class axi4_lite_sequencer #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_sequencer #(axi4_lite_item#(ADDR_W, DATA_W));
  `uvm_component_param_utils(axi4_lite_sequencer#(ADDR_W, DATA_W))
  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction
endclass

`endif // KVIPS_AXI4_LITE_TRANSACTION_SVH
