//------------------------------------------------------------------------------
// AXI4 master-DUT example: an RTL AXI4 manager (axi4_seq_master) answered by
// the KVIPS slave agent.  The KVIPS monitor, protocol checker, scoreboard and
// assertions check the RTL master's side of the protocol.
//------------------------------------------------------------------------------
`timescale 1ns/1ps

module tb_top;
  import uvm_pkg::*;
  import tb_pkg::*;

  localparam int ADDR_W = 32;
  localparam int DATA_W = 64;
  localparam int ID_W   = 4;
  localparam int USER_W = 1;

  logic aclk;
  logic areset_n;

  axi4_if #(ADDR_W, DATA_W, ID_W, USER_W) axi (.*);
  axi4_mdut_ctrl_if #(ADDR_W) ctrl (.clk(aclk));

  axi4_seq_master #(.ADDR_W(ADDR_W), .DATA_W(DATA_W), .ID_W(ID_W), .USER_W(USER_W)) dut (
    .aclk(aclk), .areset_n(areset_n),
    .start(ctrl.start), .base(ctrl.base), .count(ctrl.count), .blen(ctrl.blen),
    .max_out(ctrl.max_out), .throttle(ctrl.throttle), .wgap(ctrl.wgap),
    .busy(ctrl.busy), .done(ctrl.done), .err_cnt(ctrl.err_cnt), .mismatch_cnt(ctrl.mismatch_cnt),
    .awid(axi.awid), .awaddr(axi.awaddr), .awlen(axi.awlen), .awsize(axi.awsize), .awburst(axi.awburst),
    .awlock(axi.awlock), .awcache(axi.awcache), .awprot(axi.awprot), .awqos(axi.awqos),
    .awregion(axi.awregion), .awuser(axi.awuser), .awvalid(axi.awvalid), .awready(axi.awready),
    .wdata(axi.wdata), .wstrb(axi.wstrb), .wlast(axi.wlast), .wuser(axi.wuser),
    .wvalid(axi.wvalid), .wready(axi.wready),
    .bid(axi.bid), .bresp(axi.bresp), .bready(axi.bready), .bvalid(axi.bvalid),
    .arid(axi.arid), .araddr(axi.araddr), .arlen(axi.arlen), .arsize(axi.arsize), .arburst(axi.arburst),
    .arlock(axi.arlock), .arcache(axi.arcache), .arprot(axi.arprot), .arqos(axi.arqos),
    .arregion(axi.arregion), .aruser(axi.aruser), .arvalid(axi.arvalid), .arready(axi.arready),
    .rid(axi.rid), .rdata(axi.rdata), .rresp(axi.rresp), .rlast(axi.rlast),
    .rready(axi.rready), .rvalid(axi.rvalid)
  );

  initial begin
    aclk = 1'b0;
    forever #5ns aclk = ~aclk;
  end

  initial begin
    areset_n = 1'b0;
    repeat (10) @(posedge aclk);
    areset_n = 1'b1;
  end

  initial begin
    `include "kvips_wave_dump.svh"
    `KVIPS_MAYBE_ENABLE_WAVES("kvips_axi4_master_dut")
  end

  initial begin
    uvm_config_db#(virtual interface axi4_if #(ADDR_W, DATA_W, ID_W, USER_W))::set(null, "*", "vif", axi);
    uvm_config_db#(virtual interface axi4_mdut_ctrl_if #(ADDR_W))::set(null, "*", "ctrl", ctrl);
    run_test();
  end
endmodule
