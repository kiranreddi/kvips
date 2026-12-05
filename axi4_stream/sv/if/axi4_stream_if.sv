//------------------------------------------------------------------------------
// AXI4-Stream interface
//------------------------------------------------------------------------------
// TID, TDEST and TUSER are always present (minimum width 1).  An integration
// that does not use one ties it to zero.  TUSER is per transfer.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_STREAM_IF_SV
`define KVIPS_AXI4_STREAM_IF_SV

interface axi4_stream_if #(
  parameter int DATA_W = 32,
  parameter int ID_W   = 4,
  parameter int DEST_W = 4,
  parameter int USER_W = 4
) (
  input logic aclk,
  input logic areset_n
);
  localparam int BYTES = DATA_W / 8;

  logic              tvalid;
  logic              tready;
  logic [DATA_W-1:0] tdata;
  logic [BYTES-1:0]  tstrb;
  logic [BYTES-1:0]  tkeep;
  logic              tlast;
  logic [ID_W-1:0]   tid;
  logic [DEST_W-1:0] tdest;
  logic [USER_W-1:0] tuser;

  // Assertions run on every simulator, Verilator included (with --assert).
  // Define KVIPS_AXI4_STREAM_NO_ASSERTIONS to leave them out.
`ifndef KVIPS_AXI4_STREAM_NO_ASSERTIONS
  `include "axi4_stream_if_sva.svh"
`endif
endinterface

`endif
