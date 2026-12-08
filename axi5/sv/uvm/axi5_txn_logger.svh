//------------------------------------------------------------------------------
// AXI5 Transaction Logger (Debug Utility)
//------------------------------------------------------------------------------
// Simple subscriber that prints transactions from a monitor/env analysis port.
//
// Enable via:
// - Set `enable = 1` from your test, or
// - Plusarg `+KVIPS_AXI5_LOG_TXNS`
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_TXN_LOGGER_SVH
`define KVIPS_AXI5_TXN_LOGGER_SVH

class axi5_txn_logger #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_subscriber #(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W));

  localparam string RID = "AXI5_LOG";

  bit enable = 1'b0;

  `uvm_component_param_utils(axi5_txn_logger#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if ($test$plusargs("KVIPS_AXI5_LOG_TXNS")) enable = 1'b1;
  endfunction

  virtual function void write(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) t);
    if (!enable) return;
    `uvm_info(RID, {"AXI5 txn:\n", t.sprint()}, UVM_LOW)
  endfunction

endclass

`endif // KVIPS_AXI5_TXN_LOGGER_SVH
