//------------------------------------------------------------------------------
// AXI5 Types Package
//------------------------------------------------------------------------------
// Common, simulator-agnostic types/enums for AXI5 (full).
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_TYPES_PKG_SV
`define KVIPS_AXI5_TYPES_PKG_SV

package axi5_types_pkg;

  typedef enum logic [1:0] {
    AXI5_BURST_FIXED = 2'b00,
    AXI5_BURST_INCR  = 2'b01,
    AXI5_BURST_WRAP  = 2'b10
  } axi5_burst_e;

  typedef enum logic [1:0] {
    AXI5_RESP_OKAY   = 2'b00,
    AXI5_RESP_EXOKAY = 2'b01,
    AXI5_RESP_SLVERR = 2'b10,
    AXI5_RESP_DECERR = 2'b11
  } axi5_resp_e;

  // Policy for bytes that have not yet been written in the built-in slave
  // memory.  The default preserves the historical KVIPS behavior (zeros).
  typedef enum int unsigned {
    AXI5_UNINIT_ZERO   = 0,
    AXI5_UNINIT_FILL   = 1,
    AXI5_UNINIT_RANDOM = 2,
    AXI5_UNINIT_X      = 3
  } axi5_uninit_read_policy_e;

  typedef enum int unsigned {
    AXI5_READY_AW = 0,
    AXI5_READY_W  = 1,
    AXI5_READY_B  = 2,
    AXI5_READY_AR = 3,
    AXI5_READY_R  = 4
  } axi5_ready_channel_e;

  typedef enum int unsigned {
    AXI5_RW_ORDER_ALLOW       = 0,
    AXI5_RW_ORDER_SERIALIZE   = 1,
    AXI5_RW_ORDER_RANGE_AWARE = 2
  } axi5_rw_order_mode_e;

  // Utility helpers (protocol-level)
  function automatic int unsigned axi5_size_to_bytes(input int unsigned size);
    return (1 << size);
  endfunction

  function automatic longint unsigned axi5_len_to_beats(input int unsigned len);
    return longint'(len) + 1;
  endfunction

  function automatic longint unsigned axi5_total_bytes(input int unsigned size, input int unsigned len);
    return axi5_len_to_beats(len) * longint'(axi5_size_to_bytes(size));
  endfunction

  function automatic bit axi5_wrap_len_legal(input int unsigned len);
    // AXI5: WRAP burst length must be 2,4,8,16 beats => LEN = 1,3,7,15.
    return (len == 1) || (len == 3) || (len == 7) || (len == 15);
  endfunction

  function automatic bit axi5_wrap_addr_aligned(
    input longint unsigned start_addr,
    input int unsigned     size,
    input int unsigned     len
  );
    longint unsigned container;
    container = axi5_total_bytes(size, len);
    if (container == 0) return 1'b0;
    return ((start_addr % container) == 0);
  endfunction

  function automatic bit axi5_crosses_4kb(
    input longint unsigned start_addr,
    input int unsigned     size,
    input int unsigned     len
  );
    return ((start_addr & longint'(12'hFFF)) + axi5_total_bytes(size, len)) > 4096;
  endfunction

  function automatic int unsigned axi5_bytes_per_beat(input int unsigned data_w);
    return (data_w / 8);
  endfunction

  // Beat address calculation for AXI bursts (FIXED/INCR/WRAP).
  // - start_addr: byte address
  // - size:       AXI size encoding (bytes/beat = 2**size)
  // - len:        AXI len encoding (beats-1)
  // - beat:       0..len
  function automatic longint unsigned axi5_beat_addr(
    input longint unsigned start_addr,
    input int unsigned     size,
    input int unsigned     len,
    input axi5_burst_e     burst,
    input int unsigned     beat
  );
    longint unsigned bytes_per_beat;
    longint unsigned burst_bytes;
    longint unsigned base;
    longint unsigned offset;
    bytes_per_beat = longint'(1) << size;
    burst_bytes    = bytes_per_beat * (longint'(len) + 1);

    case (burst)
      AXI5_BURST_FIXED: axi5_beat_addr = start_addr;
      AXI5_BURST_INCR:  axi5_beat_addr = start_addr + longint'(beat) * bytes_per_beat;
      AXI5_BURST_WRAP: begin
        if (burst_bytes == 0) begin
          axi5_beat_addr = start_addr;
        end else begin
          base   = (start_addr / burst_bytes) * burst_bytes;
          offset = (start_addr - base) + longint'(beat) * bytes_per_beat;
          offset = offset % burst_bytes;
          axi5_beat_addr = base + offset;
        end
      end
      default: axi5_beat_addr = start_addr + longint'(beat) * bytes_per_beat;
    endcase
  endfunction

  //----------------------------------------------------------------------------
  // AXI5 additions (AMBA AXI Issue L, ARM IHI 0022).  Section numbers below
  // refer to that issue.
  //----------------------------------------------------------------------------

  // A6.4.6, Table A6.8: what kind of atomic an AWATOP value encodes.
  typedef enum int unsigned {
    AXI5_ATOMIC_NONE     = 0,
    AXI5_ATOMIC_STORE    = 1,
    AXI5_ATOMIC_LOAD     = 2,
    AXI5_ATOMIC_SWAP     = 3,
    AXI5_ATOMIC_COMPARE  = 4,
    AXI5_ATOMIC_RESERVED = 5
  } axi5_atomic_kind_e;

  // A6.4.6, Table A6.9: the operation in AWATOP[2:0] for AtomicStore and
  // AtomicLoad.
  typedef enum logic [2:0] {
    AXI5_AOP_ADD  = 3'b000,
    AXI5_AOP_CLR  = 3'b001,
    AXI5_AOP_EOR  = 3'b010,
    AXI5_AOP_SET  = 3'b011,
    AXI5_AOP_SMAX = 3'b100,
    AXI5_AOP_SMIN = 3'b101,
    AXI5_AOP_UMAX = 3'b110,
    AXI5_AOP_UMIN = 3'b111
  } axi5_atomic_op_e;

  localparam logic [5:0] AXI5_ATOP_NONE    = 6'b000000;
  localparam logic [5:0] AXI5_ATOP_SWAP    = 6'b110000;
  localparam logic [5:0] AXI5_ATOP_COMPARE = 6'b110001;

  // AWATOP for AtomicStore / AtomicLoad.  big_endian sets AWATOP[3]; it only
  // matters for the arithmetic operations (ADD, SMAX, SMIN, UMAX, UMIN).
  function automatic logic [5:0] axi5_atop_store(input axi5_atomic_op_e op, input bit big_endian = 1'b0);
    return {2'b01, big_endian, op};
  endfunction

  function automatic logic [5:0] axi5_atop_load(input axi5_atomic_op_e op, input bit big_endian = 1'b0);
    return {2'b10, big_endian, op};
  endfunction

  function automatic axi5_atomic_kind_e axi5_atop_kind(input logic [5:0] atop);
    if (atop == AXI5_ATOP_NONE)    return AXI5_ATOMIC_NONE;
    if (atop[5:4] == 2'b01)        return AXI5_ATOMIC_STORE;
    if (atop[5:4] == 2'b10)        return AXI5_ATOMIC_LOAD;
    if (atop == AXI5_ATOP_SWAP)    return AXI5_ATOMIC_SWAP;
    if (atop == AXI5_ATOP_COMPARE) return AXI5_ATOMIC_COMPARE;
    return AXI5_ATOMIC_RESERVED;   // 0b00xxxx other than zero, 0b11xxxx other than the two above
  endfunction

  // AtomicLoad, AtomicSwap and AtomicCompare return the original data on R.
  function automatic bit axi5_atop_has_rdata(input logic [5:0] atop);
    axi5_atomic_kind_e k;
    k = axi5_atop_kind(atop);
    return (k == AXI5_ATOMIC_LOAD) || (k == AXI5_ATOMIC_SWAP) || (k == AXI5_ATOMIC_COMPARE);
  endfunction

  function automatic bit axi5_atop_is_arith(input logic [5:0] atop);
    axi5_atomic_kind_e k;
    k = axi5_atop_kind(atop);
    if ((k != AXI5_ATOMIC_STORE) && (k != AXI5_ATOMIC_LOAD)) return 1'b0;
    return !(atop[2:0] inside {AXI5_AOP_CLR, AXI5_AOP_EOR, AXI5_AOP_SET});
  endfunction

  function automatic string axi5_atop_name(input logic [5:0] atop);
    string ops[8];
    ops = '{"ADD", "CLR", "EOR", "SET", "SMAX", "SMIN", "UMAX", "UMIN"};
    case (axi5_atop_kind(atop))
      AXI5_ATOMIC_NONE:    return "NONE";
      AXI5_ATOMIC_STORE:   return {"AtomicStore.", ops[atop[2:0]], atop[3] ? ".BE" : ""};
      AXI5_ATOMIC_LOAD:    return {"AtomicLoad.", ops[atop[2:0]], atop[3] ? ".BE" : ""};
      AXI5_ATOMIC_SWAP:    return "AtomicSwap";
      AXI5_ATOMIC_COMPARE: return "AtomicCompare";
      default:             return $sformatf("reserved(0x%02h)", atop);
    endcase
  endfunction

  // Outbound (write) bytes: AWLEN and AWSIZE give the whole write data size,
  // which for AtomicCompare holds both the compare and the swap value (A6.4.3).
  function automatic longint unsigned axi5_atomic_out_bytes(input int unsigned size, input int unsigned len);
    return axi5_total_bytes(size, len);
  endfunction

  // Inbound (read) bytes: the same as outbound, half of it for AtomicCompare.
  function automatic longint unsigned axi5_atomic_in_bytes(input logic [5:0] atop, input int unsigned size,
                                                           input int unsigned len);
    longint unsigned out_b;
    out_b = axi5_atomic_out_bytes(size, len);
    if (!axi5_atop_has_rdata(atop)) return 0;
    return (axi5_atop_kind(atop) == AXI5_ATOMIC_COMPARE) ? (out_b / 2) : out_b;
  endfunction

  // Number of R transfers for an atomic (A6.4.7): AWLEN+1, halved for an
  // AtomicCompare of more than one transfer.  Zero for AtomicStore.
  function automatic int unsigned axi5_atomic_r_beats(input logic [5:0] atop, input int unsigned len);
    if (!axi5_atop_has_rdata(atop)) return 0;
    if ((axi5_atop_kind(atop) == AXI5_ATOMIC_COMPARE) && (len > 0)) return (len + 1) / 2;
    return len + 1;
  endfunction

  // Why an atomic request breaks A6.4.3 / A6.4.5, or "" if it does not.
  // bus_bytes is DATA_WIDTH/8.  lock is AWLOCK.
  function automatic string axi5_atomic_shape_error(
    input logic [5:0]      atop,
    input longint unsigned addr,
    input int unsigned     len,
    input int unsigned     size,
    input logic [1:0]      burst,
    input bit              lock,
    input int unsigned     bus_bytes
  );
    axi5_atomic_kind_e k;
    longint unsigned total;
    int unsigned beats;
    k = axi5_atop_kind(atop);
    if (k == AXI5_ATOMIC_NONE) return "";
    if (k == AXI5_ATOMIC_RESERVED) return $sformatf("reserved AWATOP encoding 0x%02h", atop);
    if (lock) return "AWLOCK set on an atomic transaction";
    total = axi5_atomic_out_bytes(size, len);
    beats = len + 1;
    if ((beats > 1) && ((1 << size) != bus_bytes))
      return "multi-transfer atomic with AWSIZE narrower than the data bus";
    if (!(beats inside {1, 2, 4, 8, 16})) return "atomic length is not 1, 2, 4, 8 or 16 transfers";
    if (k == AXI5_ATOMIC_COMPARE) begin
      if (!(total inside {2, 4, 8, 16, 32})) return $sformatf("AtomicCompare of %0d bytes (2, 4, 8, 16 or 32)", total);
      if ((addr % (total / 2)) != 0) return "AtomicCompare address not aligned to half the write size";
      if ((addr % total) == 0) begin
        if (burst != 2'b01) return "AtomicCompare to the lower half must be INCR";
      end else begin
        if (burst != 2'b10) return "AtomicCompare to the upper half must be WRAP";
      end
    end else begin
      if (!(total inside {1, 2, 4, 8})) return $sformatf("atomic of %0d bytes (1, 2, 4 or 8)", total);
      if ((addr % total) != 0) return "atomic address not aligned to the write size";
      if (burst != 2'b01) return "AtomicStore/Load/Swap must be INCR";
    end
    return "";
  endfunction

  // Odd parity for one byte (A16.2.3): the check bit makes the count of ones
  // in {check, byte} odd.
  function automatic logic axi5_odd_parity8(input logic [7:0] b);
    return ~(^b);
  endfunction

endpackage

`endif // KVIPS_AXI5_TYPES_PKG_SV
