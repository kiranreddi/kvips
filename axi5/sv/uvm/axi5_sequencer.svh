//------------------------------------------------------------------------------
// AXI5 Sequencer
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_SEQUENCER_SVH
`define KVIPS_AXI5_SEQUENCER_SVH

class axi5_sequencer #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_sequencer #(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W));

  `uvm_component_param_utils(axi5_sequencer#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

endclass

`endif // KVIPS_AXI5_SEQUENCER_SVH

