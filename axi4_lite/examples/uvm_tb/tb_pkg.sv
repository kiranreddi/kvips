//------------------------------------------------------------------------------
// AXI4-Lite UVM test package
//------------------------------------------------------------------------------
// Shared by two tops:
//   top_b2b: KVIPS master <-> KVIPS slave on one interface
//   top_dut: KVIPS master  -> axi4_lite_loopback RTL
// The top tells the tests which one it is through config_db ("use_dut").
//------------------------------------------------------------------------------
package tb_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  import axi4_lite_types_pkg::*;
  import axi4_lite_uvm_pkg::*;
  import kvips_ral_example_pkg::*;

  localparam int ADDR_W = 32;
  localparam int DATA_W = 32;
  localparam int STRB_W = DATA_W / 8;

  // Lets a test pulse ARESETn in the middle of a run.
  class tb_ctrl;
    static bit reset_req;
    static int unsigned reset_cycles = 4;
  endclass

  `include "tb_tests.svh"

endpackage
