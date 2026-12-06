//------------------------------------------------------------------------------
// AXI4-Stream lint top (for Verilator lint-only runs), with the interface SVA
//------------------------------------------------------------------------------

`include "axi4_stream_if.sv"

module axi4_stream_lint_top;
  logic aclk;
  logic areset_n;

  initial begin
    aclk = 1'b0;
    areset_n = 1'b1;
  end

  axi4_stream_if #(
    .DATA_W(32),
    .ID_W(4),
    .DEST_W(4),
    .USER_W(4)
  ) axi4_stream_lint_if (
    .aclk(aclk),
    .areset_n(areset_n)
  );

endmodule
