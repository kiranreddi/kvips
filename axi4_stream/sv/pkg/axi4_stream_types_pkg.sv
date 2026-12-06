//------------------------------------------------------------------------------
// AXI4-Stream types
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_STREAM_TYPES_PKG_SV
`define KVIPS_AXI4_STREAM_TYPES_PKG_SV

package axi4_stream_types_pkg;

  // Deliberate violations for negative tests.  Rule numbers in brackets refer
  // to axi4_stream/docs/vplan.yaml.  Each fires once.
  typedef enum int unsigned {
    AXIS_FAULT_NONE           = 0,
    AXIS_FAULT_DATA_CHANGE    = 1, // master changes TDATA while stalled   [S1]
    AXIS_FAULT_VALID_DROP     = 2, // master drops TVALID before TREADY    [S1]
    AXIS_FAULT_VALID_IN_RESET = 3, // master drives TVALID during reset    [S2]
    AXIS_FAULT_X_READY        = 4, // slave drives X on TREADY             [S3]
    AXIS_FAULT_X_DATA         = 5, // master drives X on a data byte       [S4]
    AXIS_FAULT_STRB_NO_KEEP   = 6  // master sets TSTRB on a null byte     [S5]
  } axi4_stream_fault_e;

  function automatic bit axi4_stream_fault_is_master(axi4_stream_fault_e f);
    return (f != AXIS_FAULT_NONE) && (f != AXIS_FAULT_X_READY);
  endfunction

endpackage

`endif // KVIPS_AXI4_STREAM_TYPES_PKG_SV
