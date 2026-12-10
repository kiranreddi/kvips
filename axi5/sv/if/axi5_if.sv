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
//   RME_Support          AxNSE                          (A4.5.4)
//   MEC_Support          AxMECID                        (A4.6)
//   NSAccess_Identifiers AxNSAID                        (A10.1)
//   PBHA_Support         AxPBHA                         (A10.2)
//   SUBSYSID_WIDTH       AxSUBSYSID                     (A10.3)
//   MPAM_Support         AxMPAM                         (A12.1)
//   Untranslated_Transactions  AxMMUVALID AxMMUSECSID AxMMUSID AxMMUSSIDV
//                        AxMMUSSID AxMMUATST AxMMUFLOW  (A13, v1 to v4)
//   BRESP_WIDTH / RRESP_WIDTH  3-bit BRESP and RRESP    (A3.3)
//   Busy_Support         BBUSY RBUSY                    (A3.3.3)
//   QoS_Accept           VAWQOSACCEPT VARQOSACCEPT      (A4.8.2)
//   Check_Type = Odd_Parity_Byte_All: the xxxCHK signals of Table A16.4 for
//                        every signal above (A16.2.3)
//
// All signals are always present here.  Whether a feature is in use is a
// property of the link, set in the agent configuration (axi5_agent_cfg) and
// copied into the kvips_axi5_* variables below for the assertions.  A DUT
// that lacks a feature leaves its inputs unconnected and its outputs tied to
// the spec default (zero).  Signals whose width is a property carry the
// largest width the spec allows (loopback 8, SID 32, SSID 20, SUBSYSID 8,
// MPAM 15, BRESP/RRESP 3); a narrower link uses the low bits and keeps the
// rest low.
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
  logic                   awnse;
  logic                   awmmuvalid;
  logic [1:0]             awmmusecsid;
  logic [31:0]            awmmusid;
  logic                   awmmussidv;
  logic [19:0]            awmmussid;
  logic                   awmmuatst;
  logic [1:0]             awmmuflow;
  logic [3:0]             awpbha;
  logic [15:0]            awmecid;
  logic [3:0]             awnsaid;
  logic [7:0]             awsubsysid;
  logic [14:0]            awmpam;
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
  logic [2:0]             bresp;
  logic [1:0]             bbusy;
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
  logic                   arnse;
  logic                   armmuvalid;
  logic [1:0]             armmusecsid;
  logic [31:0]            armmusid;
  logic                   armmussidv;
  logic [19:0]            armmussid;
  logic                   armmuatst;
  logic [1:0]             armmuflow;
  logic [3:0]             arpbha;
  logic [15:0]            armecid;
  logic [3:0]             arnsaid;
  logic [7:0]             arsubsysid;
  logic [14:0]            armpam;
  logic                   arvalid;
  logic                   arready;

  // -------------------------
  // Read data channel (R)
  // -------------------------
  logic [ID_W-1:0]        rid;
  logic [DATA_W-1:0]      rdata;
  logic [2:0]             rresp;
  logic [1:0]             rbusy;
  logic                   rlast;
  logic [USER_W-1:0]      ruser;
  logic                   ridunq;
  logic [POISON_W-1:0]    rpoison;
  logic [STRB_W-1:0]      rdatachk;
  logic                   rtrace;
  logic [LOOP_MAX-1:0]    rloop;
  logic                   rvalid;
  logic                   rready;

  // QoS acceptance (subordinate outputs, A4.8.2)
  logic [3:0]             vawqosaccept;
  logic [3:0]             varqosaccept;

  // -------------------------
  // Parity check signals, Check_Type = Odd_Parity_Byte_All (Table A16.4).
  // WDATACHK and RDATACHK are declared with their channels.
  // -------------------------
  localparam int IDCHK_W     = (ID_W + 1 + 7) / 8;    // {AxIDUNQ, AxID}
  localparam int ADDRCHK_W   = (ADDR_W + 7) / 8;
  localparam int USERCHK_W   = (USER_W + 7) / 8;
  localparam int STRBCHK_W   = (DATA_W + 63) / 64;
  localparam int POISONCHK_W = (DATA_W + 511) / 512;

  // Control signals, checked while ARESETn is high: the inverted signal.
  logic awvalidchk, awreadychk, wvalidchk, wreadychk, bvalidchk, breadychk;
  logic arvalidchk, arreadychk, rvalidchk, rreadychk;
  logic awakeupchk, vawqosacceptchk, varqosacceptchk;

  // Payload, checked while the channel's VALID is high.
  logic [IDCHK_W-1:0]     awidchk;
  logic [ADDRCHK_W-1:0]   awaddrchk;
  logic                   awlenchk, awctlchk0, awctlchk1, awctlchk3;
  logic [USERCHK_W-1:0]   awuserchk;
  logic                   awtracechk, awloopchk, awmmuchk;
  logic [3:0]             awmmusidchk;
  logic [2:0]             awmmussidchk;
  logic                   awpbhachk;
  logic [1:0]             awmecidchk;
  logic                   awnsaidchk, awmpamchk, awsubsysidchk;

  logic [STRBCHK_W-1:0]   wstrbchk;
  logic                   wlastchk;
  logic [USERCHK_W-1:0]   wuserchk;
  logic [POISONCHK_W-1:0] wpoisonchk;
  logic                   wtracechk;

  logic [IDCHK_W-1:0]     bidchk;
  logic                   brespchk;
  logic [USERCHK_W-1:0]   buserchk;
  logic                   btracechk, bloopchk;

  logic [IDCHK_W-1:0]     aridchk;
  logic [ADDRCHK_W-1:0]   araddrchk;
  logic                   arlenchk, arctlchk0, arctlchk1;
  logic [USERCHK_W-1:0]   aruserchk;
  logic                   artracechk, arloopchk, armmuchk;
  logic [3:0]             armmusidchk;
  logic [2:0]             armmussidchk;
  logic                   arpbhachk;
  logic [1:0]             armecidchk;
  logic                   arnsaidchk, armpamchk, arsubsysidchk;

  logic [IDCHK_W-1:0]     ridchk;
  logic                   rrespchk, rlastchk;
  logic [USERCHK_W-1:0]   ruserchk;
  logic [POISONCHK_W-1:0] rpoisonchk;
  logic                   rtracechk, rloopchk;

  // The check signals of each channel as one vector, for hold checks and
  // clocking blocks.
  wire [12:0] ctl_chk = {awvalidchk, awreadychk, wvalidchk, wreadychk, bvalidchk, breadychk,
                         arvalidchk, arreadychk, rvalidchk, rreadychk, awakeupchk,
                         vawqosacceptchk, varqosacceptchk};
  wire [IDCHK_W+ADDRCHK_W+USERCHK_W+20-1:0] aw_chk =
    {awidchk, awaddrchk, awlenchk, awctlchk0, awctlchk1, awctlchk3, awuserchk, awtracechk, awloopchk,
     awmmuchk, awmmusidchk, awmmussidchk, awpbhachk, awmecidchk, awnsaidchk, awmpamchk, awsubsysidchk};
  wire [STRBCHK_W+USERCHK_W+POISONCHK_W+2-1:0] w_chk = {wstrbchk, wlastchk, wuserchk, wpoisonchk, wtracechk};
  wire [IDCHK_W+USERCHK_W+3-1:0] b_chk = {bidchk, brespchk, buserchk, btracechk, bloopchk};
  wire [IDCHK_W+ADDRCHK_W+USERCHK_W+19-1:0] ar_chk =
    {aridchk, araddrchk, arlenchk, arctlchk0, arctlchk1, aruserchk, artracechk, arloopchk,
     armmuchk, armmusidchk, armmussidchk, arpbhachk, armecidchk, arnsaidchk, armpamchk, arsubsysidchk};
  wire [IDCHK_W+USERCHK_W+POISONCHK_W+4-1:0] r_chk = {ridchk, rrespchk, rlastchk, ruserchk, rpoisonchk, rtracechk, rloopchk};

  // The AXI5 extension request attributes as one vector each, in the field
  // order of axi5_types_pkg::axi5_req_ext_t (107 bits).
  localparam int EXT_W = 1 + 1 + 2 + 32 + 1 + 20 + 1 + 2 + 4 + 16 + 4 + 8 + 15;
  wire [EXT_W-1:0] aw_ext = {awnse, awmmuvalid, awmmusecsid, awmmusid, awmmussidv, awmmussid,
                             awmmuatst, awmmuflow, awpbha, awmecid, awnsaid, awsubsysid, awmpam};
  wire [EXT_W-1:0] ar_ext = {arnse, armmuvalid, armmusecsid, armmusid, armmussidv, armmussid,
                             armmuatst, armmuflow, arpbha, armecid, arnsaid, arsubsysid, armpam};

  // Everything a manager or a subordinate drives, except WDATA and RDATA, as
  // one vector each: a change wakes the drivers' check-signal generators.
  wire [$bits({awvalid, awid, awaddr, awlen, awsize, awburst, awlock, awcache, awprot, awqos,
               awregion, awuser, awatop, awidunq, awtrace, awloop, aw_ext, wvalid, wstrb, wlast,
               wuser, wpoison, wtrace, bready, arvalid, arid, araddr, arlen, arsize, arburst,
               arlock, arcache, arprot, arqos, arregion, aruser, aridunq, artrace, arloop, ar_ext,
               rready, awakeup})-1:0] mgr_out =
              {awvalid, awid, awaddr, awlen, awsize, awburst, awlock, awcache, awprot, awqos,
               awregion, awuser, awatop, awidunq, awtrace, awloop, aw_ext, wvalid, wstrb, wlast,
               wuser, wpoison, wtrace, bready, arvalid, arid, araddr, arlen, arsize, arburst,
               arlock, arcache, arprot, arqos, arregion, aruser, aridunq, artrace, arloop, ar_ext,
               rready, awakeup};
  wire [$bits({awready, wready, arready, bvalid, bid, bresp, buser, bidunq, btrace, bloop, bbusy,
               rvalid, rid, rresp, rlast, ruser, ridunq, rpoison, rtrace, rloop, rbusy,
               vawqosaccept, varqosaccept})-1:0] sub_out =
              {awready, wready, arready, bvalid, bid, bresp, buser, bidunq, btrace, bloop, bbusy,
               rvalid, rid, rresp, rlast, ruser, ridunq, rpoison, rtrace, rloop, rbusy,
               vawqosaccept, varqosaccept};


  // -------------------------
  // Clocking blocks (BFM friendly)
  // -------------------------
`ifndef VERILATOR
  clocking m_cb @(posedge aclk);
    default input #1step;
    input awid, awaddr, awlen, awsize, awburst, awlock, awcache, awprot, awqos, awregion, awuser, awvalid, awready;
    input awatop, awidunq, awtrace, awloop, awakeup, aw_ext;
    input wdata, wstrb, wlast, wuser, wvalid, wready, wpoison, wdatachk, wtrace;
    input bid, bresp, buser, bvalid, bready, bidunq, btrace, bloop, bbusy;
    input arid, araddr, arlen, arsize, arburst, arlock, arcache, arprot, arqos, arregion, aruser, arvalid, arready;
    input aridunq, artrace, arloop, ar_ext;
    input rid, rdata, rresp, rlast, ruser, rvalid, rready, ridunq, rpoison, rdatachk, rtrace, rloop, rbusy;
    input vawqosaccept, varqosaccept;
    input ctl_chk, aw_chk, w_chk, b_chk, ar_chk, r_chk;
  endclocking

  clocking s_cb @(posedge aclk);
    default input #1step;
    input awid, awaddr, awlen, awsize, awburst, awlock, awcache, awprot, awqos, awregion, awuser, awvalid, awready;
    input awatop, awidunq, awtrace, awloop, awakeup, aw_ext;
    input wdata, wstrb, wlast, wuser, wvalid, wready, wpoison, wdatachk, wtrace;
    input bid, bresp, buser, bvalid, bready, bidunq, btrace, bloop, bbusy;
    input arid, araddr, arlen, arsize, arburst, arlock, arcache, arprot, arqos, arregion, aruser, arvalid, arready;
    input aridunq, artrace, arloop, ar_ext;
    input rid, rdata, rresp, rlast, ruser, rvalid, rready, ridunq, rpoison, rdatachk, rtrace, rloop, rbusy;
    input vawqosaccept, varqosaccept;
    input ctl_chk, aw_chk, w_chk, b_chk, ar_chk, r_chk;
  endclocking

  clocking mon_cb @(posedge aclk);
    default input #1step;
    input awid, awaddr, awlen, awsize, awburst, awlock, awcache, awprot, awqos, awregion, awuser, awvalid, awready;
    input awatop, awidunq, awtrace, awloop, awakeup, aw_ext;
    input wdata, wstrb, wlast, wuser, wvalid, wready, wpoison, wdatachk, wtrace;
    input bid, bresp, buser, bvalid, bready, bidunq, btrace, bloop, bbusy;
    input arid, araddr, arlen, arsize, arburst, arlock, arcache, arprot, arqos, arregion, aruser, arvalid, arready;
    input aridunq, artrace, arloop, ar_ext;
    input rid, rdata, rresp, rlast, ruser, rvalid, rready, ridunq, rpoison, rdatachk, rtrace, rloop, rbusy;
    input vawqosaccept, varqosaccept;
    input ctl_chk, aw_chk, w_chk, b_chk, ar_chk, r_chk;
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
