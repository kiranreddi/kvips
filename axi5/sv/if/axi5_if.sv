//------------------------------------------------------------------------------
// AXI5 Interface
//------------------------------------------------------------------------------
// IEEE 1800 SystemVerilog interface for an AXI5 manager/subordinate link
// (AMBA AXI Issue L, ARM IHI 0022).  It carries every AXI4 signal plus the
// signals of the AXI5 features KVIPS supports:
//
//   Atomic_Transactions  AWATOP                         (A6.4)
//   Unique_ID_Support    AWIDUNQ BIDUNQ ARIDUNQ RIDUNQ  (A5.2)
//   Poison               WPOISON RPOISON                (A16.1)
//   Check_Type           WDATACHK RDATACHK              (A16.2, Odd_Parity_Byte_Data)
//   Wakeup_Signals       AWAKEUP                        (A14.1)
//   Trace_Signals        AWTRACE WTRACE BTRACE ARTRACE RTRACE (A12.3)
//   Loopback_Signals     AWLOOP BLOOP ARLOOP RLOOP      (A12.4)
//
// All signals are always present here.  Whether a feature is in use is a
// property of the link, set in the agent configuration (axi5_agent_cfg) and
// copied into the kvips_axi5_* variables below for the assertions.  A DUT
// that lacks a feature leaves its inputs unconnected and its outputs tied to
// the spec default (zero).  The loopback signals are 8 bits, the recommended
// maximum; a narrower LOOP_W_WIDTH uses the low bits.
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_IF_SV
`define KVIPS_AXI5_IF_SV

interface axi5_if #(
  parameter int ADDR_W = 32,
  parameter int DATA_W = 64,
  parameter int ID_W   = 4,
  parameter int USER_W = 1
) (
  input  logic aclk,
  input  logic areset_n
);

  localparam int STRB_W   = DATA_W / 8;
  localparam int POISON_W = (DATA_W + 63) / 64;   // one bit per 64 data bits
  localparam int LOOP_MAX = 8;                     // A12.4: LOOP_x_WIDTH is 0..8

  // AXI5: wake-up (manager output, A14.1)
  logic                   awakeup;

  // -------------------------
  // Write address channel (AW)
  // -------------------------
  logic [ID_W-1:0]        awid;
  logic [ADDR_W-1:0]      awaddr;
  logic [7:0]             awlen;
  logic [2:0]             awsize;
  logic [1:0]             awburst;
  logic                   awlock;
  logic [3:0]             awcache;
  logic [2:0]             awprot;
  logic [3:0]             awqos;
  logic [3:0]             awregion;
  logic [USER_W-1:0]      awuser;
  logic [5:0]             awatop;
  logic                   awidunq;
  logic                   awtrace;
  logic [LOOP_MAX-1:0]    awloop;
  logic                   awvalid;
  logic                   awready;

  // -------------------------
  // Write data channel (W)
  // -------------------------
  logic [DATA_W-1:0]      wdata;
  logic [STRB_W-1:0]      wstrb;
  logic                   wlast;
  logic [USER_W-1:0]      wuser;
  logic [POISON_W-1:0]    wpoison;
  logic [STRB_W-1:0]      wdatachk;
  logic                   wtrace;
  logic                   wvalid;
  logic                   wready;

  // -------------------------
  // Write response channel (B)
  // -------------------------
  logic [ID_W-1:0]        bid;
  logic [1:0]             bresp;
  logic [USER_W-1:0]      buser;
  logic                   bidunq;
  logic                   btrace;
  logic [LOOP_MAX-1:0]    bloop;
  logic                   bvalid;
  logic                   bready;

  // -------------------------
  // Read address channel (AR)
  // -------------------------
  logic [ID_W-1:0]        arid;
  logic [ADDR_W-1:0]      araddr;
  logic [7:0]             arlen;
  logic [2:0]             arsize;
  logic [1:0]             arburst;
  logic                   arlock;
  logic [3:0]             arcache;
  logic [2:0]             arprot;
  logic [3:0]             arqos;
  logic [3:0]             arregion;
  logic [USER_W-1:0]      aruser;
  logic                   aridunq;
  logic                   artrace;
  logic [LOOP_MAX-1:0]    arloop;
  logic                   arvalid;
  logic                   arready;

  // -------------------------
  // Read data channel (R)
  // -------------------------
  logic [ID_W-1:0]        rid;
  logic [DATA_W-1:0]      rdata;
  logic [1:0]             rresp;
  logic                   rlast;
  logic [USER_W-1:0]      ruser;
  logic                   ridunq;
  logic [POISON_W-1:0]    rpoison;
  logic [STRB_W-1:0]      rdatachk;
  logic                   rtrace;
  logic [LOOP_MAX-1:0]    rloop;
  logic                   rvalid;
  logic                   rready;

  // -------------------------
  // Clocking blocks (BFM friendly)
  // -------------------------
`ifndef VERILATOR
  clocking m_cb @(posedge aclk);
    default input #1step;
    input awid, awaddr, awlen, awsize, awburst, awlock, awcache, awprot, awqos, awregion, awuser, awvalid, awready;
    input awatop, awidunq, awtrace, awloop, awakeup;
    input wdata, wstrb, wlast, wuser, wvalid, wready, wpoison, wdatachk, wtrace;
    input bid, bresp, buser, bvalid, bready, bidunq, btrace, bloop;
    input arid, araddr, arlen, arsize, arburst, arlock, arcache, arprot, arqos, arregion, aruser, arvalid, arready;
    input aridunq, artrace, arloop;
    input rid, rdata, rresp, rlast, ruser, rvalid, rready, ridunq, rpoison, rdatachk, rtrace, rloop;
  endclocking

  clocking s_cb @(posedge aclk);
    default input #1step;
    input awid, awaddr, awlen, awsize, awburst, awlock, awcache, awprot, awqos, awregion, awuser, awvalid, awready;
    input awatop, awidunq, awtrace, awloop, awakeup;
    input wdata, wstrb, wlast, wuser, wvalid, wready, wpoison, wdatachk, wtrace;
    input bid, bresp, buser, bvalid, bready, bidunq, btrace, bloop;
    input arid, araddr, arlen, arsize, arburst, arlock, arcache, arprot, arqos, arregion, aruser, arvalid, arready;
    input aridunq, artrace, arloop;
    input rid, rdata, rresp, rlast, ruser, rvalid, rready, ridunq, rpoison, rdatachk, rtrace, rloop;
  endclocking

  clocking mon_cb @(posedge aclk);
    default input #1step;
    input awid, awaddr, awlen, awsize, awburst, awlock, awcache, awprot, awqos, awregion, awuser, awvalid, awready;
    input awatop, awidunq, awtrace, awloop, awakeup;
    input wdata, wstrb, wlast, wuser, wvalid, wready, wpoison, wdatachk, wtrace;
    input bid, bresp, buser, bvalid, bready, bidunq, btrace, bloop;
    input arid, araddr, arlen, arsize, arburst, arlock, arcache, arprot, arqos, arregion, aruser, arvalid, arready;
    input aridunq, artrace, arloop;
    input rid, rdata, rresp, rlast, ruser, rvalid, rready, ridunq, rpoison, rdatachk, rtrace, rloop;
  endclocking
`endif

  // -------------------------
  // Modports
  // -------------------------
`ifndef VERILATOR
  modport master_mp (
    input  aclk, areset_n,
    clocking m_cb
  );

  modport slave_mp (
    input  aclk, areset_n,
    clocking s_cb
  );

  modport monitor_mp (
    input  aclk, areset_n,
    clocking mon_cb
  );
`endif

  // Odd parity of a data bus, one check bit per byte (A16.2.3).
  function automatic logic [STRB_W-1:0] data_parity(input logic [DATA_W-1:0] d);
    logic [STRB_W-1:0] p;
    for (int i = 0; i < STRB_W; i++) p[i] = ~(^d[8*i +: 8]);
    return p;
  endfunction

  // -------------------------
  // Assertions (included here for widest simulator compatibility)
  // -------------------------
`ifndef KVIPS_AXI5_NO_ASSERTIONS
  `include "axi5_if_sva.svh"
`endif

endinterface

`endif // KVIPS_AXI5_IF_SV
