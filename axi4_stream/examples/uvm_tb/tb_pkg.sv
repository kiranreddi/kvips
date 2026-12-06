//------------------------------------------------------------------------------
// AXI4-Stream UVM test package
//------------------------------------------------------------------------------
// Shared by two tops:
//   top_b2b: KVIPS master -> KVIPS slave on one interface
//   top_dut: KVIPS master -> axi4_stream_fifo RTL -> KVIPS slave
// The top passes "vif_in" (master side) and "vif_out" (slave side); on the
// back-to-back top both are the same interface.
//------------------------------------------------------------------------------
package tb_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  import axi4_stream_types_pkg::*;
  import axi4_stream_uvm_pkg::*;

  localparam int DATA_W = 32;
  localparam int ID_W   = 4;
  localparam int DEST_W = 4;
  localparam int USER_W = 4;
  localparam int BYTES  = DATA_W / 8;

  // Lets a test pulse ARESETn in the middle of a run.
  class tb_ctrl;
    static bit reset_req;
    static int unsigned reset_cycles = 4;
  endclass

  `include "tb_tests.svh"

endpackage
