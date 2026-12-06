//------------------------------------------------------------------------------
// AXI4-Stream UVM top: KVIPS master -> axi4_stream_fifo RTL -> KVIPS slave
//------------------------------------------------------------------------------
`timescale 1ns/1ps

module tb_top;

  import uvm_pkg::*;
  import tb_pkg::*;

  typedef virtual axi4_stream_if #(tb_pkg::DATA_W, tb_pkg::ID_W, tb_pkg::DEST_W, tb_pkg::USER_W) vif_t;

  logic aclk;
  logic areset_n;

  axi4_stream_if #(tb_pkg::DATA_W, tb_pkg::ID_W, tb_pkg::DEST_W, tb_pkg::USER_W) axis_in  (.aclk(aclk), .areset_n(areset_n));
  axi4_stream_if #(tb_pkg::DATA_W, tb_pkg::ID_W, tb_pkg::DEST_W, tb_pkg::USER_W) axis_out (.aclk(aclk), .areset_n(areset_n));

  axi4_stream_fifo #(.DEPTH(8), .DATA_W(tb_pkg::DATA_W), .ID_W(tb_pkg::ID_W),
                     .DEST_W(tb_pkg::DEST_W), .USER_W(tb_pkg::USER_W))
    dut (.s_axis(axis_in), .m_axis(axis_out));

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
    `KVIPS_MAYBE_ENABLE_WAVES("kvips_axis_dut")
  end

  initial begin
    uvm_config_db#(vif_t)::set(null, "*", "vif_in", axis_in);
    uvm_config_db#(vif_t)::set(null, "*", "vif_out", axis_out);
    uvm_config_db#(bit)::set(null, "*", "use_dut", 1'b1);
    run_test();
  end

endmodule
