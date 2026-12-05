//------------------------------------------------------------------------------
// Control/status of the RTL AHB master, so tests can start it and read back
// its own pass/fail counters.
//------------------------------------------------------------------------------
`timescale 1ns/1ps
interface ahb_mdut_ctrl_if #(parameter int ADDR_W = 16) (input logic clk);
  logic              start    = 1'b0;
  logic [ADDR_W-1:0] base     = '0;
  logic [7:0]        count    = '0;
  logic              burst_en = 1'b0;
  logic              busy_en  = 1'b0;
  logic [3:0]        idle_gap = '0;
  logic              busy;
  logic              done;
  logic [15:0]       err_cnt;
  logic [15:0]       mismatch_cnt;
endinterface
