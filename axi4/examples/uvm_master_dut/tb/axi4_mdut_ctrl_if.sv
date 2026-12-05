//------------------------------------------------------------------------------
// Control/status of the RTL AXI4 master, so tests can start it and read back
// its own pass/fail counters.
//------------------------------------------------------------------------------
`timescale 1ns/1ps
interface axi4_mdut_ctrl_if #(parameter int ADDR_W = 32) (input logic clk);
  logic              start    = 1'b0;
  logic [ADDR_W-1:0] base     = '0;
  logic [9:0]        count    = '0;
  logic [4:0]        blen     = 5'd1;
  logic [2:0]        max_out  = 3'd1;
  logic              throttle = 1'b0;
  logic              wgap     = 1'b0;
  logic              busy;
  logic              done;
  logic [15:0]       err_cnt;
  logic [15:0]       mismatch_cnt;
endinterface
