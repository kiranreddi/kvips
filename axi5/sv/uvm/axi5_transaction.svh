//------------------------------------------------------------------------------
// AXI5 Transaction
//------------------------------------------------------------------------------
// Sequence item representing a single AXI5 read or write burst.
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_TRANSACTION_SVH
`define KVIPS_AXI5_TRANSACTION_SVH

class axi5_item #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_sequence_item;

  localparam int STRB_W   = DATA_W/8;
  localparam int POISON_W = (DATA_W + 63) / 64;

  rand bit                 is_write;
  // AXI5: AxLOCK is 1-bit. When set, the transfer is an exclusive access.
  rand bit                 lock;
  rand logic [ID_W-1:0]     id;
  rand logic [ADDR_W-1:0]   addr;
  rand logic [7:0]          len;     // AXI: beats-1
  rand logic [2:0]          size;    // AXI: bytes/beat = 2**size
  rand axi5_burst_e         burst;

  // AXI5 sideband attributes (address phase)
  rand logic [3:0]          cache;
  rand logic [2:0]          prot;
  rand logic [3:0]          qos;
  rand logic [3:0]          region;

  // Per-transaction timing controls (optional overrides; -1 means "use cfg randomization").
  int aw_delay_cycles = -1;
  int ar_delay_cycles = -1;
  int w_beat_gap_cycles = -1;

  rand logic [DATA_W-1:0]   data[];  // one entry per beat
  rand logic [STRB_W-1:0]   strb[];  // one entry per beat (writes)

  axi5_resp_e               bresp;
  axi5_resp_e               rresp[];
  // Set by a pipelined master when reset flushes an in-flight request.  This
  // is a UVM-side completion marker; AXI has no response encoding for reset.
  bit                        reset_aborted = 1'b0;
  // Set when an enabled driver timeout-recovery policy terminates a request
  // without an AXI response.  This is also a UVM-side completion marker.
  bit                        timeout_aborted = 1'b0;

  rand logic [USER_W-1:0]   user;

  // ---------------------------------------------------------------------------
  // AXI5 request fields
  // ---------------------------------------------------------------------------
  // AWATOP (writes only).  Build atomics with set_atomic(); see A6.4.
  rand logic [5:0]          atop;
  // AWIDUNQ / ARIDUNQ: this ID is unique in flight (A5.2).
  rand bit                  idunq;
  // AWTRACE + WTRACE, or ARTRACE (A12.3).
  rand bit                  trace;
  // AWLOOP / ARLOOP.  Only the low LOOP_x_WIDTH bits are driven (A12.4).
  rand logic [7:0]          loop;
  // WPOISON per write beat, RPOISON per read beat as observed (A16.1).
  logic [POISON_W-1:0]      poison[];
  // Negative testing: drive WDATACHK with even parity on this request.
  bit                       bad_datachk = 1'b0;
  // RME, MEC, NSAID, PBHA, SUBSYSID, MPAM and untranslated-transaction
  // attributes (axi5_types_pkg::axi5_req_ext_t).  The master clears the fields
  // the link does not have (axi5_agent_cfg::mask_ext).  axi5_rand_ext() in
  // axi5_sequences.svh picks a legal set.
  rand axi5_req_ext_t       ext;

  // ---------------------------------------------------------------------------
  // AXI5 response fields, as observed
  // ---------------------------------------------------------------------------
  // BIDUNQ / RIDUNQ, BTRACE / RTRACE and BLOOP / RLOOP of the response.  For
  // a read or an atomic with read data these are the values of the last R beat.
  bit                       resp_idunq;
  bit                       resp_trace;
  logic [7:0]               resp_loop;
  // BBUSY, or RBUSY of the last R beat (A3.3.3).
  logic [1:0]               resp_busy;
  // Read data of an AtomicLoad, AtomicSwap or AtomicCompare.
  logic [DATA_W-1:0]        atomic_rdata[];
  axi5_resp_e               atomic_rresp[];
  logic [POISON_W-1:0]      atomic_rpoison[];

  // Constraint escape hatches (for negative testing / corner stimulus)
  rand bit allow_4kb_cross;
  rand bit allow_wrap_misalign;

  // AXI5 burst legality (AMBA4):
  // - INCR supports 1..256 beats (LEN 0..255)
  // - FIXED/WRAP support 1..16 beats (LEN 0..15)
  // - WRAP length must be 2/4/8/16 beats (LEN 1/3/7/15)
  constraint c_len_axi5 {
    if (burst == AXI5_BURST_INCR) len inside {[0:255]};
    else                         len inside {[0:15]};
    if (burst == AXI5_BURST_WRAP) len inside {1,3,7,15};
  }
  constraint c_burst_default { burst == AXI5_BURST_INCR; }
  constraint c_lock_default { lock == 1'b0; }
  constraint c_size_legal { (1<<size) <= STRB_W; }
  constraint c_sideband_defaults {
    // Default all sideband attributes to 0, but allow sequences/tests to
    // override (e.g. for functional coverage closure).
    soft cache  == '0;
    soft prot   == '0;
    soft qos    == '0;
    soft region == '0;
  }
  constraint c_axi5_defaults {
    soft atop  == '0;
    soft ext   == '0;
    soft idunq == 1'b0;
    soft trace == 1'b0;
    soft loop  == '0;
  }
  constraint c_allow_defaults {
    allow_4kb_cross     == 1'b0;
    allow_wrap_misalign == 1'b0;
  }

  // Prevent generating bursts that cross a 4KB boundary (AMBA AXI5 rule).
  // FIXED does not increment address and is exempt.
  constraint c_no_4kb_cross {
    if (!allow_4kb_cross) {
      // AXI5 also caps the total transaction size at 4KB.  Keep this
      // separate from address-crossing so FIXED bursts are not exempt from
      // the size limit merely because their address does not advance.
      axi5_total_bytes(int'(size), int'(len)) <= 4096;
      if (burst != AXI5_BURST_FIXED) !axi5_crosses_4kb({1'b0, addr}, int'(size), int'(len));
    }
  }

  // Enforce WRAP start-address alignment to the wrap container.
  constraint c_wrap_align {
    if (!allow_wrap_misalign && (burst == AXI5_BURST_WRAP)) axi5_wrap_addr_aligned({1'b0, addr}, int'(size), int'(len));
  }

  function new(string name = "axi5_item");
    super.new(name);
    lock = 1'b0;
    cache  = '0;
    prot   = '0;
    qos    = '0;
    region = '0;
    aw_delay_cycles = -1;
    ar_delay_cycles = -1;
    w_beat_gap_cycles = -1;
    allow_4kb_cross     = 1'b0;
    allow_wrap_misalign = 1'b0;
    atop  = '0;
    idunq = 1'b0;
    trace = 1'b0;
    loop  = '0;
  endfunction

  function automatic int unsigned num_beats();
    return int'(len) + 1;
  endfunction

  function automatic bit is_atomic();
    return is_write && (atop != '0);
  endfunction

  // R transfers this request receives: AxLEN+1 for a read, the atomic count
  // for an atomic with read data, zero otherwise.
  function automatic int unsigned num_r_beats();
    if (!is_write) return num_beats();
    return axi5_atomic_r_beats(atop, int'(len));
  endfunction

  // Make this item an atomic write (A6.4.3).  out_bytes is the outbound data
  // size: 1, 2, 4 or 8 for AtomicStore/Load/Swap, 2..32 for AtomicCompare
  // (compare and swap values together).  For AtomicCompare, addr is the
  // location compared and must be aligned to out_bytes/2; an address in the
  // upper half of the out_bytes container makes the burst WRAP.  Sets size,
  // len, burst and the strobes; the data comes from set_atomic_operands().
  function void set_atomic(logic [5:0] atop_v, logic [ADDR_W-1:0] addr_v, int unsigned out_bytes);
    int unsigned bus;
    bus = STRB_W;
    is_write = 1'b1;
    lock = 1'b0;
    atop = atop_v;
    addr = addr_v;
    if (out_bytes <= bus) begin
      len  = 8'd0;
      size = 3'($clog2(out_bytes));
    end else begin
      len  = 8'(out_bytes / bus - 1);
      size = 3'($clog2(bus));
    end
    if ((axi5_atop_kind(atop_v) == AXI5_ATOMIC_COMPARE) && ((longint'(addr_v) % out_bytes) != 0))
      burst = AXI5_BURST_WRAP;
    else
      burst = AXI5_BURST_INCR;
    allocate_payload();
    foreach (strb[i]) strb[i] = '0;
    foreach (data[i]) data[i] = '0;
    foreach (poison[i]) poison[i] = '0;
    // Strobes cover exactly the data window (A6.4.3).
    for (int unsigned j = 0; j < out_bytes; j++) begin
      int unsigned beat, lane;
      atomic_lane(j, beat, lane);
      strb[beat][lane] = 1'b1;
    end
  endfunction

  // Outbound byte j of an atomic (j counts up through the out_bytes window,
  // lowest address first) travels on this beat and byte lane.  The window is
  // the out_bytes container that holds AWADDR, sent lowest address first: for
  // an AtomicCompare WRAP this puts the swap value first (A6.4.3, Fig. A6.2).
  function automatic void atomic_lane(int unsigned j, output int unsigned beat, output int unsigned lane);
    longint unsigned total, base;
    total = axi5_atomic_out_bytes(int'(size), int'(len));
    base  = (longint'(addr) / total) * total;
    if (len == 0) begin
      beat = 0;
      lane = int'((base % STRB_W) + j);
    end else begin
      beat = j / STRB_W;
      lane = j % STRB_W;
    end
  endfunction

  // Place the operands.  For AtomicStore/Load/Swap, value is the operand and
  // compare is ignored.  For AtomicCompare, compare is the compare value and
  // value is the swap value.  The value's byte order follows AWATOP[3] for
  // AtomicStore/Load (big-endian puts the most significant byte at the lowest
  // address); swap and compare values are byte strings, written little-endian.
  function void set_atomic_operands(logic [255:0] value, logic [255:0] compare = '0);
    longint unsigned total, half, base, off;
    int unsigned n;
    bit be;
    total = axi5_atomic_out_bytes(int'(size), int'(len));
    base  = (longint'(addr) / total) * total;
    be    = (axi5_atop_kind(atop) inside {AXI5_ATOMIC_STORE, AXI5_ATOMIC_LOAD}) && atop[3];
    if (axi5_atop_kind(atop) == AXI5_ATOMIC_COMPARE) begin
      half = total / 2;
      off  = longint'(addr) - base;          // 0: compare in the lower half, half: upper
      for (int unsigned j = 0; j < half; j++) begin
        put_atomic_byte(int'(off + j), compare[8*j +: 8]);
        put_atomic_byte(int'((off + half + j) % total), value[8*j +: 8]);
      end
    end else begin
      n = int'(total);
      for (int unsigned j = 0; j < n; j++)
        put_atomic_byte(j, be ? value[8*(n-1-j) +: 8] : value[8*j +: 8]);
    end
  endfunction

  function automatic void put_atomic_byte(int unsigned j, logic [7:0] b);
    int unsigned beat, lane;
    atomic_lane(j, beat, lane);
    data[beat][8*lane +: 8] = b;
  endfunction

  // The original value an atomic returned, read from atomic_rdata (the
  // inverse of set_atomic_operands for the inbound data, A6.4.1).
  function automatic logic [255:0] atomic_original();
    longint unsigned in_b;
    logic [255:0] v;
    bit be;
    v = '0;
    in_b = axi5_atomic_in_bytes(atop, int'(size), int'(len));
    be = (axi5_atop_kind(atop) == AXI5_ATOMIC_LOAD) && atop[3];
    for (int unsigned j = 0; j < in_b; j++) begin
      longint unsigned a;
      int unsigned beat, lane;
      a = longint'(addr) + j;
      beat = (in_b <= STRB_W) ? 0 : (j / STRB_W);
      lane = int'(a % STRB_W);
      if (beat < atomic_rdata.size()) begin
        if (be) v[8*(in_b-1-j) +: 8] = atomic_rdata[beat][8*lane +: 8];
        else    v[8*j +: 8]          = atomic_rdata[beat][8*lane +: 8];
      end
    end
    return v;
  endfunction

  function automatic void allocate_payload();
    int unsigned beats = num_beats();
    int unsigned rbeats;
    if (data.size() != beats) data = new[beats];
    if (rresp.size() != beats) rresp = new[beats];
    if (poison.size() != beats) begin
      poison = new[beats](poison);
    end
    if (is_write) begin
      if (strb.size() != beats) strb = new[beats];
    end else begin
      strb = new[0];
    end
    rbeats = is_write ? axi5_atomic_r_beats(atop, int'(len)) : 0;
    if (atomic_rdata.size() != rbeats) begin
      atomic_rdata   = new[rbeats];
      atomic_rresp   = new[rbeats];
      atomic_rpoison = new[rbeats];
    end
  endfunction

  function void post_randomize();
    allocate_payload();
  endfunction

`ifdef VERILATOR
  /* verilator lint_off WIDTHEXPAND */
  /* verilator lint_off WIDTHTRUNC */
`endif
  `uvm_object_param_utils_begin(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W))
    `uvm_field_int(is_write, UVM_DEFAULT)
    `uvm_field_int(lock,     UVM_DEFAULT)
    `uvm_field_int(id,       UVM_DEFAULT)
    `uvm_field_int(addr,     UVM_DEFAULT)
    `uvm_field_int(len,      UVM_DEFAULT)
    `uvm_field_int(size,     UVM_DEFAULT)
    `uvm_field_enum(axi5_burst_e, burst, UVM_DEFAULT)
    `uvm_field_int(cache,    UVM_DEFAULT)
    `uvm_field_int(prot,     UVM_DEFAULT)
    `uvm_field_int(qos,      UVM_DEFAULT)
    `uvm_field_int(region,   UVM_DEFAULT)
    `uvm_field_int(aw_delay_cycles, UVM_DEFAULT)
    `uvm_field_int(ar_delay_cycles, UVM_DEFAULT)
    `uvm_field_int(w_beat_gap_cycles, UVM_DEFAULT)
    `uvm_field_array_int(data, UVM_DEFAULT)
    `uvm_field_array_int(strb, UVM_DEFAULT)
    `uvm_field_enum(axi5_resp_e, bresp, UVM_DEFAULT)
    `uvm_field_array_enum(axi5_resp_e, rresp, UVM_DEFAULT)
    `uvm_field_int(reset_aborted, UVM_DEFAULT)
    `uvm_field_int(timeout_aborted, UVM_DEFAULT)
    `uvm_field_int(user, UVM_DEFAULT)
    `uvm_field_int(allow_4kb_cross, UVM_DEFAULT)
    `uvm_field_int(allow_wrap_misalign, UVM_DEFAULT)
    `uvm_field_int(atop,  UVM_DEFAULT)
    `uvm_field_int(idunq, UVM_DEFAULT)
    `uvm_field_int(trace, UVM_DEFAULT)
    `uvm_field_int(loop,  UVM_DEFAULT)
    `uvm_field_array_int(poison, UVM_DEFAULT)
    `uvm_field_int(bad_datachk, UVM_DEFAULT)
    `uvm_field_int(ext, UVM_DEFAULT)
    `uvm_field_int(resp_idunq, UVM_DEFAULT)
    `uvm_field_int(resp_trace, UVM_DEFAULT)
    `uvm_field_int(resp_loop,  UVM_DEFAULT)
    `uvm_field_int(resp_busy,  UVM_DEFAULT)
    `uvm_field_array_int(atomic_rdata, UVM_DEFAULT)
    `uvm_field_array_enum(axi5_resp_e, atomic_rresp, UVM_DEFAULT)
    `uvm_field_array_int(atomic_rpoison, UVM_DEFAULT)
  `uvm_object_utils_end
`ifdef VERILATOR
  /* verilator lint_on WIDTHTRUNC */
  /* verilator lint_on WIDTHEXPAND */
`endif

endclass

// Public phase-level helpers.  They adapt to the reusable transaction item
// instead of exposing driver-private implementation state.
class axi5_addr_phase_item #(
  int ADDR_W = 32, int DATA_W = 64, int ID_W = 4, int USER_W = 1
) extends uvm_sequence_item;
  rand bit                is_write;
  rand logic [ID_W-1:0]   id;
  rand logic [ADDR_W-1:0] addr;
  rand logic [7:0]        len;
  rand logic [2:0]        size;
  rand axi5_burst_e       burst;
  rand bit                lock;
  rand logic [3:0]        cache;
  rand logic [2:0]        prot;
  rand logic [3:0]        qos;
  rand logic [3:0]        region;
  rand logic [USER_W-1:0] user;
  `uvm_object_param_utils(axi5_addr_phase_item#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_addr_phase_item"); super.new(name); endfunction
  function void apply_to(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) txn);
    txn.is_write = is_write; txn.id = id; txn.addr = addr; txn.len = len;
    txn.size = size; txn.burst = burst; txn.lock = lock; txn.cache = cache;
    txn.prot = prot; txn.qos = qos; txn.region = region; txn.user = user;
    txn.allocate_payload();
  endfunction
endclass

class axi5_wdata_beat_item #(
  int ADDR_W = 32, int DATA_W = 64, int ID_W = 4, int USER_W = 1
) extends uvm_sequence_item;
  localparam int STRB_W = DATA_W/8;
  rand int unsigned          beat_index;
  rand logic [DATA_W-1:0]    data;
  rand logic [STRB_W-1:0]    strb;
  `uvm_object_param_utils(axi5_wdata_beat_item#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_wdata_beat_item"); super.new(name); strb = '1; endfunction
  function void apply_to(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) txn);
    txn.allocate_payload();
    if (!txn.is_write || (beat_index >= txn.num_beats())) begin
      `uvm_error("AXI5_PHASE", "Invalid write-data beat application")
      return;
    end
    txn.data[beat_index] = data;
    txn.strb[beat_index] = strb;
  endfunction
endclass

class axi5_rdata_beat_item #(
  int ADDR_W = 32, int DATA_W = 64, int ID_W = 4, int USER_W = 1
) extends uvm_sequence_item;
  rand int unsigned          beat_index;
  rand logic [DATA_W-1:0]    data;
  rand axi5_resp_e           resp;
  rand bit                   last;
  `uvm_object_param_utils(axi5_rdata_beat_item#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_rdata_beat_item"); super.new(name); resp = AXI5_RESP_OKAY; endfunction
  function void apply_to(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) txn);
    txn.allocate_payload();
    if (txn.is_write || (beat_index >= txn.num_beats())) begin
      `uvm_error("AXI5_PHASE", "Invalid read-data beat application")
      return;
    end
    txn.data[beat_index] = data;
    txn.rresp[beat_index] = resp;
  endfunction
endclass

class axi5_resp_phase_item #(
  int ADDR_W = 32, int DATA_W = 64, int ID_W = 4, int USER_W = 1
) extends uvm_sequence_item;
  rand bit                is_write;
  rand logic [ID_W-1:0]   id;
  rand axi5_resp_e        resp;
  rand logic [USER_W-1:0] user;
  rand bit                last;
  `uvm_object_param_utils(axi5_resp_phase_item#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_resp_phase_item"); super.new(name); resp = AXI5_RESP_OKAY; last = 1'b1; endfunction
  function void apply_to(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) txn, int unsigned beat_index = 0);
    txn.user = user;
    if (is_write) txn.bresp = resp;
    else begin
      txn.allocate_payload();
      if (beat_index >= txn.num_beats()) `uvm_error("AXI5_PHASE", "Invalid read-response beat application")
      else txn.rresp[beat_index] = resp;
    end
  endfunction
endclass

// Callback hooks (defaults do nothing).
class axi5_master_cb #(int ADDR_W = 32, int DATA_W = 64, int ID_W = 4, int USER_W = 1) extends uvm_callback;
  `uvm_object_param_utils(axi5_master_cb#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_master_cb"); super.new(name); endfunction
  // Before the address is issued; may edit the item (addr, data, cache, prot...).
  virtual function void pre_send(uvm_component drv, axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) tr); endfunction
  // On the B response (writes) or the last R beat (reads).
  virtual function void post_send(uvm_component drv, axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) tr); endfunction
endclass

class axi5_slave_cb #(int ADDR_W = 32, int DATA_W = 64, int ID_W = 4, int USER_W = 1) extends uvm_callback;
  `uvm_object_param_utils(axi5_slave_cb#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_slave_cb"); super.new(name); endfunction
  // An AW or AR was accepted (tr carries is_write, id, addr, len, size, burst,
  // lock).  resp holds the slave's choice and may be changed.  For writes a
  // non-OKAY response leaves memory untouched; EXOKAY is ignored for writes.
  virtual function void pick_resp(uvm_component drv, axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) tr,
                                  inout axi5_resp_e resp); endfunction
endclass

class axi5_monitor_cb #(int ADDR_W = 32, int DATA_W = 64, int ID_W = 4, int USER_W = 1) extends uvm_callback;
  `uvm_object_param_utils(axi5_monitor_cb#(ADDR_W, DATA_W, ID_W, USER_W))
  function new(string name = "axi5_monitor_cb"); super.new(name); endfunction
  // Each completed transaction, before it is written to the analysis port.
  virtual function void observed(uvm_component mon, axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) tr); endfunction
endclass

`endif // KVIPS_AXI5_TRANSACTION_SVH
