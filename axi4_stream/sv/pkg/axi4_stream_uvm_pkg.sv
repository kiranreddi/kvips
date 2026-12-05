//------------------------------------------------------------------------------
// AXI4-Stream UVM package
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_STREAM_UVM_PKG_SV
`define KVIPS_AXI4_STREAM_UVM_PKG_SV

package axi4_stream_uvm_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  import axi4_stream_types_pkg::*;

  `include "axi4_stream_cfg.svh"
  `include "axi4_stream_transaction.svh"
  `include "axi4_stream_master_driver.svh"
  `include "axi4_stream_slave_driver.svh"
  `include "axi4_stream_monitor.svh"
  `include "axi4_stream_scoreboard.svh"
  `include "axi4_stream_agent.svh"
  `include "axi4_stream_sequences.svh"

endpackage

`endif // KVIPS_AXI4_STREAM_UVM_PKG_SV
