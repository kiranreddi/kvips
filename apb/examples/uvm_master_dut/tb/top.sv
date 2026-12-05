//------------------------------------------------------------------------------
// APB master-DUT example: an RTL APB requester (apb_seq_master) answered by
// the KVIPS slave agent.  The KVIPS monitor, scoreboard and assertions check
// the RTL master's side of the protocol.
//------------------------------------------------------------------------------
`timescale 1ns/1ps

module tb_top;
  import uvm_pkg::*;
  import tb_pkg::*;

  localparam int ADDR_W = 16;
  localparam int DATA_W = 32;
  localparam int NSEL   = 1;

  logic PCLK;
  logic PRESETn;

  apb_if #(ADDR_W, DATA_W, NSEL) apb (.*);
  apb_mdut_ctrl_if #(ADDR_W) ctrl (.clk(PCLK));

  apb_seq_master #(.ADDR_W(ADDR_W), .DATA_W(DATA_W)) dut (
    .PCLK(PCLK), .PRESETn(PRESETn),
    .start(ctrl.start), .base(ctrl.base), .count(ctrl.count), .hold_psel(ctrl.hold_psel),
    .busy(ctrl.busy), .done(ctrl.done), .err_cnt(ctrl.err_cnt), .mismatch_cnt(ctrl.mismatch_cnt),
    .PADDR(apb.PADDR), .PSEL(apb.PSEL[0]), .PENABLE(apb.PENABLE), .PWRITE(apb.PWRITE),
    .PWDATA(apb.PWDATA), .PSTRB(apb.PSTRB), .PPROT(apb.PPROT),
    .PRDATA(apb.PRDATA), .PREADY(apb.PREADY), .PSLVERR(apb.PSLVERR)
  );

  // The RTL master has no APB5 signals.
  assign apb.PWAKEUP = 1'b0;
  assign apb.PAUSER  = '0;
  assign apb.PWUSER  = '0;

  initial begin
    PCLK = 0;
    forever #5ns PCLK = ~PCLK;
  end

  initial begin
    PRESETn = 1'b0;
    repeat (5) @(posedge PCLK);
    PRESETn = 1'b1;
  end

  initial begin
    `include "kvips_wave_dump.svh"
    `KVIPS_MAYBE_ENABLE_WAVES("kvips_apb_master_dut")
  end

  initial begin
    uvm_config_db#(virtual interface apb_if #(ADDR_W, DATA_W, NSEL))::set(null, "*", "vif", apb);
    uvm_config_db#(virtual interface apb_mdut_ctrl_if #(ADDR_W))::set(null, "*", "ctrl", ctrl);
    run_test();
  end
endmodule
