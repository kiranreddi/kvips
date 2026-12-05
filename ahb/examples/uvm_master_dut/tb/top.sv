//------------------------------------------------------------------------------
// AHB master-DUT example: an RTL AHB-Lite requester (ahb_seq_master) answered
// by the KVIPS slave agent.  The KVIPS monitor, scoreboard and assertions
// check the RTL master's side of the protocol.
//------------------------------------------------------------------------------
`timescale 1ns/1ps

module tb_top;
  import uvm_pkg::*;
  import tb_pkg::*;

  localparam int ADDR_W  = 16;
  localparam int DATA_W  = 32;
  localparam int HRESP_W = 2;

  logic HCLK;
  logic HRESETn;

  // Default interface parameters, so it matches the KVIPS config's virtual
  // interface type.  HSEL stays at its initial 1 (single slave).
  ahb_if #(.ADDR_W(ADDR_W), .DATA_W(DATA_W), .HRESP_W(HRESP_W)) ahb (.HCLK(HCLK), .HRESETn(HRESETn));

  logic [ADDR_W-1:0] m_haddr;
  logic [1:0]        m_htrans;
  logic              m_hwrite;
  logic [2:0]        m_hsize;
  logic [2:0]        m_hburst;
  logic [3:0]        m_hprot;
  logic [DATA_W-1:0] m_hwdata;
  ahb_mdut_ctrl_if #(ADDR_W) ctrl (.clk(HCLK));

  ahb_seq_master #(.ADDR_W(ADDR_W), .DATA_W(DATA_W)) dut (
    .HCLK(HCLK), .HRESETn(HRESETn),
    .start(ctrl.start), .base(ctrl.base), .count(ctrl.count),
    .burst_en(ctrl.burst_en), .busy_en(ctrl.busy_en), .idle_gap(ctrl.idle_gap),
    .busy(ctrl.busy), .done(ctrl.done), .err_cnt(ctrl.err_cnt), .mismatch_cnt(ctrl.mismatch_cnt),
    .HADDR(m_haddr), .HTRANS(m_htrans), .HWRITE(m_hwrite), .HSIZE(m_hsize),
    .HBURST(m_hburst), .HPROT(m_hprot), .HWDATA(m_hwdata),
    .HRDATA(ahb.HRDATA), .HREADY(ahb.HREADY), .HRESP(ahb.HRESP)
  );

  // The interface gives its requester signals idle values in an initial
  // block, so the RTL master's outputs are copied in procedurally rather than
  // connected as ports.
  always @* begin
    ahb.HADDR  = m_haddr;
    ahb.HTRANS = m_htrans;
    ahb.HWRITE = m_hwrite;
    ahb.HSIZE  = m_hsize;
    ahb.HBURST = m_hburst;
    ahb.HPROT  = m_hprot;
    ahb.HWDATA = m_hwdata;
  end

  // Single-slave fabric: the responder's ready is the bus ready.
  assign ahb.HREADY = ahb.HREADYOUT;

  initial begin
    HCLK = 1'b0;
    forever #5ns HCLK = ~HCLK;
  end

  initial begin
    HRESETn = 1'b0;
    repeat (5) @(posedge HCLK);
    HRESETn = 1'b1;
  end

  initial begin
    `include "kvips_wave_dump.svh"
    `KVIPS_MAYBE_ENABLE_WAVES("kvips_ahb_master_dut")
  end

  initial begin
    uvm_config_db#(virtual interface ahb_if #(.ADDR_W(ADDR_W), .DATA_W(DATA_W), .HRESP_W(HRESP_W)))::set(null, "*", "vif", ahb);
    uvm_config_db#(virtual interface ahb_mdut_ctrl_if #(ADDR_W))::set(null, "*", "ctrl", ctrl);
    run_test();
  end
endmodule
