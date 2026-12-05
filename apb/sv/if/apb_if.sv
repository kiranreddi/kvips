//------------------------------------------------------------------------------
// APB3/APB4 Interface
//------------------------------------------------------------------------------
// Notes:
// - Includes APB4 signals (PPROT/PSTRB) unconditionally for single-image builds.
// - Protocol mode is selected at runtime via +APB_PROTOCOL=APB3|APB4|APB5 and/or cfg.
// - APB5 signals (PWAKEUP, PAUSER, PWUSER, PRUSER, PBUSER) are always present;
//   the VIP drives them only in APB5 mode and holds them low otherwise.  The
//   user-signal width is `KVIPS_APB_USER_W (default 8), shared with the item.
//------------------------------------------------------------------------------
`ifndef KVIPS_APB_USER_W
`define KVIPS_APB_USER_W 8
`endif
`timescale 1ns/1ps

`ifndef KVIPS_APB_IF_SV
`define KVIPS_APB_IF_SV

interface apb_if #(
  int ADDR_W = 32,
  int DATA_W = 32,
  int NSEL   = 1
) (
  input  logic PCLK,
  input  logic PRESETn
);

  localparam int STRB_W = (DATA_W/8);

  logic [ADDR_W-1:0] PADDR;
  logic [NSEL-1:0]   PSEL;
  logic              PENABLE;
  logic              PWRITE;
  logic [DATA_W-1:0] PWDATA;
  logic [DATA_W-1:0] PRDATA;
  logic              PREADY;
  logic              PSLVERR;

  // APB4 extras (still present in APB3 mode; ignored/forced by VIP)
  logic [2:0]        PPROT;
  logic [STRB_W-1:0] PSTRB;

  // APB5 extras (present in every mode; driven only in APB5 mode)
  logic                         PWAKEUP;
  logic [`KVIPS_APB_USER_W-1:0] PAUSER;
  logic [`KVIPS_APB_USER_W-1:0] PWUSER;
  logic [`KVIPS_APB_USER_W-1:0] PRUSER;
  logic [`KVIPS_APB_USER_W-1:0] PBUSER;

  // Clocking blocks (all sampled on posedge PCLK)
`ifndef VERILATOR
  clocking cb_m @(posedge PCLK);
    // Sample-only clocking block (drivers write via vif.*).
    default input #1step;
    input PADDR, PSEL, PENABLE, PWRITE, PWDATA, PRDATA, PREADY, PSLVERR, PPROT, PSTRB,
          PWAKEUP, PAUSER, PWUSER, PRUSER, PBUSER;
  endclocking

  clocking cb_s @(posedge PCLK);
    default input #1step;
    input PADDR, PSEL, PENABLE, PWRITE, PWDATA, PRDATA, PREADY, PSLVERR, PPROT, PSTRB,
          PWAKEUP, PAUSER, PWUSER, PRUSER, PBUSER;
  endclocking

  clocking cb_mon @(posedge PCLK);
    default input #1step;
    input PADDR, PSEL, PENABLE, PWRITE, PWDATA, PRDATA, PREADY, PSLVERR, PPROT, PSTRB,
          PWAKEUP, PAUSER, PWUSER, PRUSER, PBUSER;
  endclocking
`endif

`ifndef VERILATOR
  modport master (clocking cb_m, input PCLK, input PRESETn);
  modport slave  (clocking cb_s, input PCLK, input PRESETn);
  modport mon    (clocking cb_mon, input PCLK, input PRESETn);
`endif

  // Assertions run on every simulator, Verilator included (with --assert).
  // Define KVIPS_APB_NO_ASSERTIONS to leave them out.
`ifndef KVIPS_APB_NO_ASSERTIONS
  `include "apb_if_sva.svh"
`endif

endinterface

`endif // KVIPS_APB_IF_SV
