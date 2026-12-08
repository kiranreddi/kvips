//------------------------------------------------------------------------------
// AXI5 Base Test
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_BASE_TEST_SVH
`define KVIPS_AXI5_BASE_TEST_SVH

class axi5_base_test extends uvm_test;
  `uvm_component_utils(axi5_base_test)

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction
endclass

`endif // KVIPS_AXI5_BASE_TEST_SVH

