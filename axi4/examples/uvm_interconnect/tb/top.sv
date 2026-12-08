//------------------------------------------------------------------------------
// AXI4 interconnect example: two KVIPS manager agents, an RTL crossbar
// (axi4_xbar_2x2) and two KVIPS subordinate agents.  Each of the four
// interfaces carries its own monitor, protocol checker and SVA rules, and the
// system scoreboard pairs what the managers issued with what the
// subordinates saw.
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

  axi4_if #(ADDR_W, DATA_W, ID_W, USER_W) m0 (.aclk(aclk), .areset_n(areset_n));
  axi4_if #(ADDR_W, DATA_W, ID_W, USER_W) m1 (.aclk(aclk), .areset_n(areset_n));
  axi4_if #(ADDR_W, DATA_W, ID_W, USER_W) s0 (.aclk(aclk), .areset_n(areset_n));
  axi4_if #(ADDR_W, DATA_W, ID_W, USER_W) s1 (.aclk(aclk), .areset_n(areset_n));

  axi4_ic_ctrl_if ctrl ();

  axi4_xbar_2x2 #(.ADDR_BIT(16)) dut (
    .aclk(aclk), .areset_n(areset_n), .fault(ctrl.fault), .m0(m0), .m1(m1), .s0(s0), .s1(s1)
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
    `KVIPS_MAYBE_ENABLE_WAVES("kvips_axi4_interconnect")
  end

  initial begin
    uvm_config_db#(virtual interface axi4_if #(ADDR_W, DATA_W, ID_W, USER_W))::set(null, "*", "vif_m0", m0);
    uvm_config_db#(virtual interface axi4_if #(ADDR_W, DATA_W, ID_W, USER_W))::set(null, "*", "vif_m1", m1);
    uvm_config_db#(virtual interface axi4_if #(ADDR_W, DATA_W, ID_W, USER_W))::set(null, "*", "vif_s0", s0);
    uvm_config_db#(virtual interface axi4_if #(ADDR_W, DATA_W, ID_W, USER_W))::set(null, "*", "vif_s1", s1);
    uvm_config_db#(virtual interface axi4_ic_ctrl_if)::set(null, "*", "ctrl", ctrl);
    run_test();
  end
endmodule
