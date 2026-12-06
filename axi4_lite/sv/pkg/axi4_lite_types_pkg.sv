//------------------------------------------------------------------------------
// AXI4-Lite types
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_TYPES_PKG_SV
`define KVIPS_AXI4_LITE_TYPES_PKG_SV

package axi4_lite_types_pkg;

  typedef enum logic [1:0] {
    AXI4L_RESP_OKAY   = 2'b00,
    AXI4L_RESP_EXOKAY = 2'b01, // not legal in AXI4-Lite; the checkers flag it
    AXI4L_RESP_SLVERR = 2'b10,
    AXI4L_RESP_DECERR = 2'b11
  } axi4_lite_resp_e;

  // Order in which the master presents AW and W for a write.
  typedef enum int unsigned {
    AXI4L_AW_W_SIMULTANEOUS = 0,
    AXI4L_AW_FIRST          = 1,
    AXI4L_W_FIRST           = 2,
    AXI4L_AW_W_RANDOM       = 3
  } axi4_lite_aw_w_order_e;

  // Deliberate protocol violations for negative tests.  Each fault breaks
  // exactly one rule of axi4_lite/docs/vplan.yaml (rule number in brackets),
  // once, and then lets the bus carry on.  Default: none.
  typedef enum int unsigned {
    AXI4L_FAULT_NONE           = 0,
    AXI4L_FAULT_AW_DROP        = 1,  // master drops AWVALID before AWREADY     [L1]
    AXI4L_FAULT_W_CHANGE       = 2,  // master changes WDATA while stalled      [L2]
    AXI4L_FAULT_B_DROP         = 3,  // slave drops BVALID before BREADY        [L3]
    AXI4L_FAULT_AR_CHANGE      = 4,  // master changes ARADDR while stalled     [L4]
    AXI4L_FAULT_R_CHANGE       = 5,  // slave changes RDATA while stalled       [L5]
    AXI4L_FAULT_VALID_IN_RESET = 6,  // master drives AWVALID during reset      [L6]
    AXI4L_FAULT_X_READY        = 7,  // slave drives X on WREADY                [L7]
    AXI4L_FAULT_X_RDATA        = 8,  // slave drives X on RDATA with RVALID     [L8]
    AXI4L_FAULT_EXOKAY         = 9,  // slave answers a write with EXOKAY       [L9]
    AXI4L_FAULT_B_UNSOLICITED  = 10, // slave raises BVALID with no write       [L10]
    AXI4L_FAULT_R_UNSOLICITED  = 11  // slave raises RVALID with no read        [L11]
  } axi4_lite_fault_e;

  function automatic bit axi4_lite_fault_is_master(axi4_lite_fault_e f);
    return (f == AXI4L_FAULT_AW_DROP) || (f == AXI4L_FAULT_W_CHANGE) ||
           (f == AXI4L_FAULT_AR_CHANGE) || (f == AXI4L_FAULT_VALID_IN_RESET);
  endfunction

endpackage

`endif // KVIPS_AXI4_LITE_TYPES_PKG_SV
