//------------------------------------------------------------------------------
// AXI5 lint top (for Verilator lint-only runs)
//------------------------------------------------------------------------------

`include "axi5_types_pkg.sv"
`include "axi5_if.sv"

module axi5_lint_top;
  logic aclk;
  logic areset_n;

  initial begin
    aclk = 1'b0;
    areset_n = 1'b1;
  end

  axi5_if #(
    .ADDR_W(32),
    .DATA_W(64),
    .ID_W(4),
    .USER_W(1)
  ) axi5_lint_if (
    .aclk(aclk),
    .areset_n(areset_n)
  );

endmodule
