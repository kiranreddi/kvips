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

  // BRESP and RRESP are 3 bits here (A3.3).  A link with BRESP_WIDTH or
  // RRESP_WIDTH 2 keeps the top bit low.  Codes 4, 6 and 7 mean different
  // things on B and R (Tables A3.28 and A3.31); KVIPS uses none of them and the
  // assertions reject them, so they get neutral names.
  typedef enum logic [2:0] {
    AXI5_RESP_OKAY       = 3'b000,
    AXI5_RESP_EXOKAY     = 3'b001,
    AXI5_RESP_SLVERR     = 3'b010,
    AXI5_RESP_DECERR     = 3'b011,
    AXI5_RESP_CODE4      = 3'b100,   // B: DEFER        R: PREFETCHED
    AXI5_RESP_TRANSFAULT = 3'b101,   // translation fault, PRI flow only (A13.6.4)
    AXI5_RESP_CODE6      = 3'b110,   // B: reserved     R: OKAYDIRTY
    AXI5_RESP_CODE7      = 3'b111    // B: UNSUPPORTED  R: reserved
  } axi5_resp_e;

  // A response that leaves memory untouched and read data invalid.
  function automatic bit axi5_resp_is_error(input axi5_resp_e r);
    return (r inside {AXI5_RESP_SLVERR, AXI5_RESP_DECERR, AXI5_RESP_TRANSFAULT});
  endfunction

  // Request attributes added by the AXI5 extensions KVIPS supports.  The
  // interface carries each as its own signal (AWNSE, AWMMUSID, ...); this is
  // the same set packed in the order of axi5_if's aw_ext and ar_ext.
  //   nse        AxNSE, Realm Management Extension (A4.5.4)
  //   mmu*       untranslated transactions (A13): MMUVALID, SECSID, SID,
  //              SSIDV, SSID, ATST, FLOW
  //   pbha       AxPBHA (A10.2)
  //   mecid      AxMECID, Memory Encryption Contexts (A4.6)
  //   nsaid      AxNSAID (A10.1)
  //   subsysid   AxSUBSYSID (A10.3)
  //   mpam       AxMPAM (A12.1)
  typedef struct packed {
    logic        nse;
    logic        mmuvalid;
    logic [1:0]  mmusecsid;
    logic [31:0] mmusid;
    logic        mmussidv;
    logic [19:0] mmussid;
    logic        mmuatst;
    logic [1:0]  mmuflow;
    logic [3:0]  pbha;
    logic [15:0] mecid;
    logic [3:0]  nsaid;
    logic [7:0]  subsysid;
    logic [14:0] mpam;
  } axi5_req_ext_t;

  localparam int AXI5_SID_MAX      = 32;   // SID_WIDTH 0..32
  localparam int AXI5_SSID_MAX     = 20;   // SSID_WIDTH 0..20
  localparam int AXI5_SUBSYSID_MAX = 8;    // SUBSYSID_WIDTH 0..8
  localparam int AXI5_MPAM_MAX     = 15;   // MPAM_WIDTH 11, 12, 14 or 15

  // AxMMUSECSID (Table A13.4) and AxMMUFLOW (Table A13.13) encodings.
  localparam logic [1:0] AXI5_SECSID_NS     = 2'b00;
  localparam logic [1:0] AXI5_SECSID_SECURE = 2'b01;
  localparam logic [1:0] AXI5_SECSID_REALM  = 2'b10;
  localparam logic [1:0] AXI5_FLOW_STALL    = 2'b00;
  localparam logic [1:0] AXI5_FLOW_ATST     = 2'b01;
  localparam logic [1:0] AXI5_FLOW_NOSTALL  = 2'b10;
  localparam logic [1:0] AXI5_FLOW_PRI      = 2'b11;

  // Physical address space from AxPROT[1] and AxNSE (Table A4.7).
  typedef enum logic [1:0] {
    AXI5_PAS_SECURE = 2'b00,
    AXI5_PAS_NS     = 2'b01,
    AXI5_PAS_ROOT   = 2'b10,
    AXI5_PAS_REALM  = 2'b11
  } axi5_pas_e;

  function automatic axi5_pas_e axi5_pas(input logic [2:0] prot, input logic nse);
    return axi5_pas_e'({nse, prot[1]});
  endfunction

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
  // Odd parity for Check_Type = Odd_Parity_Byte_All (A16.2.3).  A value is
  // zero-extended, which does not change its parity.
  //   axi5_par1: one check bit over the whole value.
  //   axi5_par8: one check bit per byte, bit n over bits [8n+7:8n].
  function automatic logic axi5_par1(input logic [255:0] v);
    return ~(^v);
  endfunction

  function automatic logic [31:0] axi5_par8(input logic [255:0] v);
    logic [31:0] p;
    for (int n = 0; n < 32; n++) p[n] = ~(^v[8*n +: 8]);
    return p;
  endfunction

  function automatic logic axi5_odd_parity8(input logic [7:0] b);
    return ~(^b);
  endfunction

endpackage

`endif // KVIPS_AXI5_TYPES_PKG_SV
