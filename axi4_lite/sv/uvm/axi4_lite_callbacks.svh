//------------------------------------------------------------------------------
// AXI4-Lite callback hooks
//------------------------------------------------------------------------------
// Register with uvm_callbacks#(<component>, <cb class>)::add(comp, cb).  The
// defaults do nothing.  Typical uses: corrupt a transaction before it is
// driven, delay a response, or collect custom statistics without editing the
// VIP.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_CALLBACKS_SVH
`define KVIPS_AXI4_LITE_CALLBACKS_SVH

// Master driver: called when an item is accepted from the sequencer (before
// any signal is driven) and when its response has arrived.
class axi4_lite_master_cb #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_callback;
  `uvm_object_param_utils(axi4_lite_master_cb#(ADDR_W, DATA_W))
  function new(string name = "axi4_lite_master_cb");
    super.new(name);
  endfunction
  virtual function void pre_drive(uvm_component drv, axi4_lite_item#(ADDR_W, DATA_W) tr);
  endfunction
  virtual function void post_drive(uvm_component drv, axi4_lite_item#(ADDR_W, DATA_W) tr);
  endfunction
endclass

// Slave driver: called once the request is complete (address, and data for a
// write) and before the response is driven.  The callback may change
// tr.resp, tr.rdata or extra_delay.
class axi4_lite_slave_cb #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_callback;
  `uvm_object_param_utils(axi4_lite_slave_cb#(ADDR_W, DATA_W))
  function new(string name = "axi4_lite_slave_cb");
    super.new(name);
  endfunction
  virtual function void pre_respond(uvm_component drv, axi4_lite_item#(ADDR_W, DATA_W) tr,
                                    ref int unsigned extra_delay);
  endfunction
endclass

// Monitor: called for every completed transaction before it is written to
// the analysis port.
class axi4_lite_monitor_cb #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_callback;
  `uvm_object_param_utils(axi4_lite_monitor_cb#(ADDR_W, DATA_W))
  function new(string name = "axi4_lite_monitor_cb");
    super.new(name);
  endfunction
  virtual function void observed(uvm_component mon, axi4_lite_item#(ADDR_W, DATA_W) tr);
  endfunction
endclass

`endif // KVIPS_AXI4_LITE_CALLBACKS_SVH
