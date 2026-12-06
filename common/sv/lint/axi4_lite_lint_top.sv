//------------------------------------------------------------------------------
// AXI4-Lite lint top (for Verilator lint-only runs), with the interface SVA
//------------------------------------------------------------------------------

`include "axi4_lite_if.sv"

module axi4_lite_lint_top;
  logic aclk;
  logic areset_n;

  initial begin
    aclk = 1'b0;
    areset_n = 1'b1;
  end

  axi4_lite_if #(
    .ADDR_W(32),
    .DATA_W(32)
  ) axi4_lite_lint_if (
    .aclk(aclk),
    .areset_n(areset_n)
  );

endmodule
