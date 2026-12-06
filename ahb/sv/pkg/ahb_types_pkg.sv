//------------------------------------------------------------------------------
// AHB Types Package
//------------------------------------------------------------------------------
`ifndef KVIPS_AHB_TYPES_PKG_SV
`define KVIPS_AHB_TYPES_PKG_SV

package ahb_types_pkg;

  typedef enum int unsigned {
    AHB_MODE_LITE = 0,
    AHB_MODE_FULL = 1
  } ahb_mode_e;

  // Byte-lane convention used by the reference memory model.  AHB itself
  // transports byte lanes; the endianness choice belongs to the connected
  // system, so keep it explicit instead of silently assuming little-endian.
  typedef enum bit {
    AHB_ENDIAN_LITTLE = 1'b0,
    AHB_ENDIAN_BIG    = 1'b1
  } ahb_endian_e;

  typedef enum logic [1:0] {
    AHB_TRANS_IDLE   = 2'b00,
    AHB_TRANS_BUSY   = 2'b01,
    AHB_TRANS_NONSEQ = 2'b10,
    AHB_TRANS_SEQ    = 2'b11
  } ahb_trans_e;

  typedef enum logic [2:0] {
    AHB_SIZE_8    = 3'b000,
    AHB_SIZE_16   = 3'b001,
    AHB_SIZE_32   = 3'b010,
    AHB_SIZE_64   = 3'b011,
    AHB_SIZE_128  = 3'b100,
    AHB_SIZE_256  = 3'b101,
    AHB_SIZE_512  = 3'b110,
    AHB_SIZE_1024 = 3'b111
  } ahb_size_e;

  typedef enum logic [2:0] {
    AHB_BURST_SINGLE = 3'b000,
    AHB_BURST_INCR   = 3'b001,
    AHB_BURST_WRAP4  = 3'b010,
    AHB_BURST_INCR4  = 3'b011,
    AHB_BURST_WRAP8  = 3'b100,
    AHB_BURST_INCR8  = 3'b101,
    AHB_BURST_WRAP16 = 3'b110,
    AHB_BURST_INCR16 = 3'b111
  } ahb_burst_e;

  // HRESP encoding: AHB-Lite uses 1-bit (OKAY/ERROR). AHB full has 2-bit.
  typedef enum int unsigned {
    AHB_RESP_OKAY  = 0,
    AHB_RESP_ERROR = 1,
    AHB_RESP_RETRY = 2,
    AHB_RESP_SPLIT = 3
  } ahb_resp_e;

  // Protocol faults for negative tests (each fires once).  The number is the
  // assertion rule (Hn in ahb/docs/vplan.yaml) the fault must trip.
  typedef enum int unsigned {
    AHB_FAULT_NONE                 = 0,
    AHB_FAULT_TRANS_CHANGE_IN_WAIT = 1,   // master: SEQ becomes BUSY during a wait state
    AHB_FAULT_WDATA_CHANGE_IN_WAIT = 2,   // master: HWDATA changes during a wait state
    AHB_FAULT_ERR_FIRST_EXTEND     = 3,   // slave: first error cycle lasts two cycles
    AHB_FAULT_ERR_SINGLE_CYCLE     = 4,   // slave: error with HREADY high in its first cycle
    AHB_FAULT_IDLE_WAIT            = 5,   // slave: wait state with no transfer in its data phase
    AHB_FAULT_SEQ_AFTER_IDLE       = 6,   // master: IDLE inside an INCR burst, then SEQ
    AHB_FAULT_SEQ_CTRL_CHANGE      = 7,   // master: HPROT changes on a SEQ beat
    AHB_FAULT_SEQ_ADDR_JUMP        = 8,   // master: SEQ repeats the previous address
    AHB_FAULT_RETRY_IN_LITE        = 11,  // slave: RETRY response in AHB-Lite mode
    AHB_FAULT_X_CTRL               = 12,  // master: X on HWRITE (needs a 4-state simulator)
    AHB_FAULT_BURST_TRUNCATE       = 14   // master: fixed-length burst stops after two beats
  } ahb_fault_e;

endpackage

`endif // KVIPS_AHB_TYPES_PKG_SV
