//------------------------------------------------------------------------------
// AXI4-Lite UVM top: KVIPS master -> axi4_lite_loopback RTL (512 bytes)
//------------------------------------------------------------------------------
`timescale 1ns/1ps

module tb_top;

  import uvm_pkg::*;
  import tb_pkg::*;

  logic aclk;
  logic areset_n;

  axi4_lite_if #(tb_pkg::ADDR_W, tb_pkg::DATA_W) axi (.aclk(aclk), .areset_n(areset_n));

  axi4_lite_loopback #(.DEPTH(128)) dut (.axi(axi));

  initial begin
    aclk = 1'b0;
    forever #5ns aclk = ~aclk;
  end

  // Power-on reset, plus a pulse whenever a test asks for one.
  initial begin
    areset_n = 1'b0;
    repeat (5) @(posedge aclk);
    areset_n = 1'b1;
    forever begin
      @(posedge aclk);
      if (tb_ctrl::reset_req) begin
        tb_ctrl::reset_req = 1'b0;
        @(negedge aclk);
        areset_n = 1'b0;
        repeat (tb_ctrl::reset_cycles) @(posedge aclk);
        @(negedge aclk);
        areset_n = 1'b1;
      end
    end
  end

  initial begin
    `include "kvips_wave_dump.svh"
    `KVIPS_MAYBE_ENABLE_WAVES("kvips_axi4l_dut")
  end

  initial begin
    uvm_config_db#(virtual axi4_lite_if #(tb_pkg::ADDR_W, tb_pkg::DATA_W))::set(null, "*", "vif", axi);
    uvm_config_db#(bit)::set(null, "*", "use_dut", 1'b1);
    run_test();
  end

endmodule
