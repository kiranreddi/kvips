//------------------------------------------------------------------------------
// APB Types Package
//------------------------------------------------------------------------------
`ifndef KVIPS_APB_TYPES_PKG_SV
`define KVIPS_APB_TYPES_PKG_SV

package apb_types_pkg;

  typedef enum int unsigned {
    APB_PROTOCOL_APB3 = 3,
    APB_PROTOCOL_APB4 = 4,
    APB_PROTOCOL_APB5 = 5   // APB4 plus PWAKEUP and the user signals
  } apb_protocol_e;

  typedef enum int unsigned {
    APB_RESP_OK  = 0,
    APB_RESP_ERR = 1
  } apb_resp_e;

  // Deliberate violations for negative tests.  Rule numbers refer to
  // apb/docs/vplan.yaml.  Each fires once.
  typedef enum int unsigned {
    APB_FAULT_NONE            = 0,
    APB_FAULT_PENABLE_NO_PSEL = 1,  // PENABLE high with PSEL low          [P1]
    APB_FAULT_SKIP_SETUP      = 2,  // straight to ACCESS                  [P2]
    APB_FAULT_SETUP_ABORT     = 3,  // PSEL dropped after SETUP            [P3]
    APB_FAULT_WAIT_CHANGE     = 4,  // PADDR changes in a wait state       [P4]
    APB_FAULT_SETUP_CHANGE    = 5,  // PWDATA changes SETUP -> ACCESS      [P5]
    APB_FAULT_PENABLE_STUCK   = 6,  // PENABLE held after completion       [P6]
    APB_FAULT_X_CTRL          = 7,  // X on PWRITE while selected          [P7]
    APB_FAULT_MULTI_PSEL      = 8,  // two PSEL bits (needs NSEL > 1)      [P8]
    APB_FAULT_PSTRB_ON_READ   = 9,  // PSTRB active on a read              [P9]
    APB_FAULT_X_PPROT         = 10, // X on PPROT while selected           [P10]
    APB_FAULT_ZERO_STRB_WRITE = 11, // write with PSTRB all low            [P11]
    APB_FAULT_WAKEUP_LOW      = 13, // APB5: PWAKEUP low during a transfer [P13]
    APB_FAULT_AUSER_CHANGE    = 14  // APB5: PAUSER changes SETUP -> ACCESS [P14]
  } apb_fault_e;

endpackage

`endif // KVIPS_APB_TYPES_PKG_SV

