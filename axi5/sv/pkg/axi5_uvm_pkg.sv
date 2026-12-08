//------------------------------------------------------------------------------
// AXI5 UVM Package
//------------------------------------------------------------------------------
// Accellera UVM components for AXI5 (full) VIP.
//
// Compile order:
// - kvips/common/sv on +incdir
// - kvips/axi5/sv/uvm on +incdir
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_UVM_PKG_SV
`define KVIPS_AXI5_UVM_PKG_SV

`timescale 1ns/1ps

package axi5_uvm_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  import axi5_types_pkg::*;

  `include "kvips_macros.svh"

  `include "axi5_transaction.svh"
  `include "axi5_cfg.svh"
  `include "axi5_sequencer.svh"
  `include "axi5_master_driver.svh"
  `include "axi5_slave_driver.svh"
  `include "axi5_monitor.svh"
  `include "axi5_protocol_checker.svh"
  `include "axi5_txn_logger.svh"
  `include "axi5_scoreboard.svh"
  `include "axi5_agent.svh"
  `include "axi5_env.svh"
  `include "axi5_sequences.svh"
  `include "axi5_reg_adapter.svh"
  `include "axi5_base_test.svh"

endpackage

`endif // KVIPS_AXI5_UVM_PKG_SV
