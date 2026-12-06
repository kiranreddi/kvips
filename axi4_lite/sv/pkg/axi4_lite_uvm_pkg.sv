//------------------------------------------------------------------------------
// AXI4-Lite UVM package
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_UVM_PKG_SV
`define KVIPS_AXI4_LITE_UVM_PKG_SV

package axi4_lite_uvm_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  import axi4_lite_types_pkg::*;

  `include "axi4_lite_cfg.svh"
  `include "axi4_lite_transaction.svh"
  `include "axi4_lite_callbacks.svh"
  `include "axi4_lite_master_driver.svh"
  `include "axi4_lite_slave_driver.svh"
  `include "axi4_lite_monitor.svh"
  `include "axi4_lite_scoreboard.svh"
  `include "axi4_lite_agent.svh"
  `include "axi4_lite_sequences.svh"
  `include "axi4_lite_reg_adapter.svh"

endpackage

`endif // KVIPS_AXI4_LITE_UVM_PKG_SV
