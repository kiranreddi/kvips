//------------------------------------------------------------------------------
// axi4_xbar_2x2: a small AXI4 interconnect used as a DUT.  2 managers, 2
// subordinates, address decoded on ADDR_BIT (0 -> s0, 1 -> s1), addresses
// at or above 2**(ADDR_BIT+1) are not supported.
//
// One transaction is in flight at a time.  An idle crossbar grants the next
// manager round-robin (a write beats a read from the same manager), routes
// the whole transaction, and releases on the last B or R beat.  The manager
// index is prepended to the ID towards the subordinates, so IDs from
// different managers never collide: managers must use IDs below
// 2**(ID_W-1), and the IDs they see back have the top bit clear.
//
// This file is a testbench model, not a product: it is simple and slow on
// purpose.  The `fault` input breaks it for the negative tests (0 = none):
//   1 route a write to the wrong subordinate (decode inverted)
//   2 flip a bit of write data
//   3 flip a bit of read data
//   4 do not extend the ID with the manager index
//   5 turn an OKAY write response into SLVERR
//   6 swallow a write (never forwards AW/W, answers B itself)
//------------------------------------------------------------------------------
`timescale 1ns/1ps

module axi4_xbar_2x2 #(
  parameter int ADDR_BIT = 16
) (
  input logic aclk,
  input logic areset_n,
  input int unsigned fault,
  axi4_if m0,
  axi4_if m1,
  axi4_if s0,
  axi4_if s1
);
  // ---- arbitration state ----
  typedef enum logic [1:0] { S_IDLE, S_WR, S_RD } state_e;
  state_e state;
  logic   gm;        // granted manager
  logic   gs;        // granted subordinate
  logic   last_gm;   // manager granted last time
  logic   swallow;   // fault 6: the write is answered here

  wire m0_w = m0.awvalid, m0_r = m0.arvalid;
  wire m1_w = m1.awvalid, m1_r = m1.arvalid;
  wire m0_req = m0_w | m0_r;
  wire m1_req = m1_w | m1_r;

  logic pick_m;      // manager to grant next (valid when any request)
  always_comb begin
    if (m0_req && m1_req) pick_m = ~last_gm;
    else                  pick_m = m1_req;
  end
  wire pick_is_wr = pick_m ? m1_w : m0_w;
  wire [31:0] pick_addr = pick_m ? (m1_w ? m1.awaddr : m1.araddr) : (m0_w ? m0.awaddr : m0.araddr);
  wire sel_s = pick_addr[ADDR_BIT] ^ (fault == 1 && pick_is_wr);

  always_ff @(posedge aclk or negedge areset_n) begin
    if (!areset_n) begin
      state   <= S_IDLE;
      gm      <= 1'b0;
      gs      <= 1'b0;
      last_gm <= 1'b1;
      swallow <= 1'b0;
    end else begin
      case (state)
        S_IDLE: if (m0_req || m1_req) begin
          gm      <= pick_m;
          gs      <= sel_s;
          last_gm <= pick_m;
          swallow <= (fault == 6) && pick_is_wr;
          state   <= pick_is_wr ? S_WR : S_RD;
        end
        S_WR: if (b_hs) state <= S_IDLE;
        S_RD: if (r_hs && r_last) state <= S_IDLE;
        default: state <= S_IDLE;
      endcase
    end
  end

  // ---- handshakes seen by the arbiter (on the granted pair) ----
  wire mb_ready = gm ? m1.bready : m0.bready;
  wire mr_ready = gm ? m1.rready : m0.rready;
  wire sb_valid = gs ? s1.bvalid : s0.bvalid;
  wire sr_valid = gs ? s1.rvalid : s0.rvalid;
  wire r_last   = gs ? s1.rlast  : s0.rlast;
  wire wr_on = (state == S_WR);
  wire rd_on = (state == S_RD);
  // fault 6: the crossbar answers the write itself
  logic swallow_b;
  wire b_valid_m = swallow ? swallow_b : sb_valid;
  wire b_hs = wr_on && b_valid_m && mb_ready;
  wire r_hs = rd_on && sr_valid && mr_ready;

  // fault 6: a one-cycle-late B once W has been accepted
  wire  gm_wvalid = gm ? m1.wvalid : m0.wvalid;
  wire  gm_wlast  = gm ? m1.wlast  : m0.wlast;
  always_ff @(posedge aclk or negedge areset_n) begin
    if (!areset_n) begin swallow_b <= 1'b0; end
    else begin
      if (state == S_IDLE) begin swallow_b <= 1'b0; end
      else if (swallow && gm_wvalid && gm_wlast && wr_on) swallow_b <= 1'b1;
    end
  end

  // ---- muxed IDs (bit selects need named wires) ----
  wire [3:0] aw_id_m = gm ? m1.awid : m0.awid;
  wire [3:0] ar_id_m = gm ? m1.arid : m0.arid;
  wire [3:0] sb_id   = gs ? s1.bid  : s0.bid;
  wire [3:0] sr_id   = gs ? s1.rid  : s0.rid;
  // ---- AW ----
  wire aw_v_m = (gm ? m1.awvalid : m0.awvalid);
  wire aw_r_s = (gs ? s1.awready : s0.awready);
  assign s0.awvalid = wr_on && (gs == 1'b0) && aw_v_m && !swallow;
  assign s0.awaddr = (gm ? m1.awaddr : m0.awaddr);
  assign s0.awlen = (gm ? m1.awlen : m0.awlen);
  assign s0.awsize = (gm ? m1.awsize : m0.awsize);
  assign s0.awburst = (gm ? m1.awburst : m0.awburst);
  assign s0.awlock = (gm ? m1.awlock : m0.awlock);
  assign s0.awcache = (gm ? m1.awcache : m0.awcache);
  assign s0.awprot = (gm ? m1.awprot : m0.awprot);
  assign s0.awqos = (gm ? m1.awqos : m0.awqos);
  assign s0.awregion = (gm ? m1.awregion : m0.awregion);
  assign s0.awuser = (gm ? m1.awuser : m0.awuser);
  assign s0.awid = (fault == 4) ? (gm ? m1.awid : m0.awid) : {gm, aw_id_m[2:0]};
  assign s1.awvalid = wr_on && (gs == 1'b1) && aw_v_m && !swallow;
  assign s1.awaddr = (gm ? m1.awaddr : m0.awaddr);
  assign s1.awlen = (gm ? m1.awlen : m0.awlen);
  assign s1.awsize = (gm ? m1.awsize : m0.awsize);
  assign s1.awburst = (gm ? m1.awburst : m0.awburst);
  assign s1.awlock = (gm ? m1.awlock : m0.awlock);
  assign s1.awcache = (gm ? m1.awcache : m0.awcache);
  assign s1.awprot = (gm ? m1.awprot : m0.awprot);
  assign s1.awqos = (gm ? m1.awqos : m0.awqos);
  assign s1.awregion = (gm ? m1.awregion : m0.awregion);
  assign s1.awuser = (gm ? m1.awuser : m0.awuser);
  assign s1.awid = (fault == 4) ? (gm ? m1.awid : m0.awid) : {gm, aw_id_m[2:0]};
  assign m0.awready = wr_on && (gm == 1'b0) && (aw_r_s || swallow);
  assign m1.awready = wr_on && (gm == 1'b1) && (aw_r_s || swallow);
  // ---- AR ----
  wire ar_v_m = (gm ? m1.arvalid : m0.arvalid);
  wire ar_r_s = (gs ? s1.arready : s0.arready);
  assign s0.arvalid = rd_on && (gs == 1'b0) && ar_v_m && !swallow;
  assign s0.araddr = (gm ? m1.araddr : m0.araddr);
  assign s0.arlen = (gm ? m1.arlen : m0.arlen);
  assign s0.arsize = (gm ? m1.arsize : m0.arsize);
  assign s0.arburst = (gm ? m1.arburst : m0.arburst);
  assign s0.arlock = (gm ? m1.arlock : m0.arlock);
  assign s0.arcache = (gm ? m1.arcache : m0.arcache);
  assign s0.arprot = (gm ? m1.arprot : m0.arprot);
  assign s0.arqos = (gm ? m1.arqos : m0.arqos);
  assign s0.arregion = (gm ? m1.arregion : m0.arregion);
  assign s0.aruser = (gm ? m1.aruser : m0.aruser);
  assign s0.arid = (fault == 4) ? (gm ? m1.arid : m0.arid) : {gm, ar_id_m[2:0]};
  assign s1.arvalid = rd_on && (gs == 1'b1) && ar_v_m && !swallow;
  assign s1.araddr = (gm ? m1.araddr : m0.araddr);
  assign s1.arlen = (gm ? m1.arlen : m0.arlen);
  assign s1.arsize = (gm ? m1.arsize : m0.arsize);
  assign s1.arburst = (gm ? m1.arburst : m0.arburst);
  assign s1.arlock = (gm ? m1.arlock : m0.arlock);
  assign s1.arcache = (gm ? m1.arcache : m0.arcache);
  assign s1.arprot = (gm ? m1.arprot : m0.arprot);
  assign s1.arqos = (gm ? m1.arqos : m0.arqos);
  assign s1.arregion = (gm ? m1.arregion : m0.arregion);
  assign s1.aruser = (gm ? m1.aruser : m0.aruser);
  assign s1.arid = (fault == 4) ? (gm ? m1.arid : m0.arid) : {gm, ar_id_m[2:0]};
  assign m0.arready = rd_on && (gm == 1'b0) && ar_r_s;
  assign m1.arready = rd_on && (gm == 1'b1) && ar_r_s;
  // ---- W ----
  wire w_r_s = (gs ? s1.wready : s0.wready);
  assign s0.wvalid = wr_on && (gs == 1'b0) && (gm ? m1.wvalid : m0.wvalid) && !swallow;
  assign s0.wdata = (gm ? m1.wdata : m0.wdata) ^ ((fault == 2) ? 64'h1 : 64'h0);
  assign s0.wstrb = (gm ? m1.wstrb : m0.wstrb);
  assign s0.wlast = (gm ? m1.wlast : m0.wlast);
  assign s0.wuser = (gm ? m1.wuser : m0.wuser);
  assign s1.wvalid = wr_on && (gs == 1'b1) && (gm ? m1.wvalid : m0.wvalid) && !swallow;
  assign s1.wdata = (gm ? m1.wdata : m0.wdata) ^ ((fault == 2) ? 64'h1 : 64'h0);
  assign s1.wstrb = (gm ? m1.wstrb : m0.wstrb);
  assign s1.wlast = (gm ? m1.wlast : m0.wlast);
  assign s1.wuser = (gm ? m1.wuser : m0.wuser);
  assign m0.wready = wr_on && (gm == 1'b0) && (w_r_s || swallow);
  assign m1.wready = wr_on && (gm == 1'b1) && (w_r_s || swallow);
  // ---- B ----
  assign m0.bvalid = wr_on && (gm == 1'b0) && b_valid_m;
  assign m0.bid   = swallow ? '0 : {1'b0, sb_id[2:0]};
  assign m0.bresp = swallow ? 2'b00 : (((fault == 5) && ((gs ? s1.bresp : s0.bresp) == 2'b00)) ? 2'b10 : (gs ? s1.bresp : s0.bresp));
  assign m0.buser = gs ? s1.buser : s0.buser;
  assign m1.bvalid = wr_on && (gm == 1'b1) && b_valid_m;
  assign m1.bid   = swallow ? '0 : {1'b0, sb_id[2:0]};
  assign m1.bresp = swallow ? 2'b00 : (((fault == 5) && ((gs ? s1.bresp : s0.bresp) == 2'b00)) ? 2'b10 : (gs ? s1.bresp : s0.bresp));
  assign m1.buser = gs ? s1.buser : s0.buser;
  assign s0.bready = wr_on && (gs == 1'b0) && (gm ? m1.bready : m0.bready) && !swallow;
  assign s1.bready = wr_on && (gs == 1'b1) && (gm ? m1.bready : m0.bready) && !swallow;
  // ---- R ----
  assign m0.rvalid = rd_on && (gm == 1'b0) && sr_valid;
  assign m0.rid   = {1'b0, sr_id[2:0]};
  assign m0.rdata = (gs ? s1.rdata : s0.rdata) ^ ((fault == 3) ? 64'h1 : 64'h0);
  assign m0.rresp = gs ? s1.rresp : s0.rresp;
  assign m0.rlast = gs ? s1.rlast : s0.rlast;
  assign m0.ruser = gs ? s1.ruser : s0.ruser;
  assign m1.rvalid = rd_on && (gm == 1'b1) && sr_valid;
  assign m1.rid   = {1'b0, sr_id[2:0]};
  assign m1.rdata = (gs ? s1.rdata : s0.rdata) ^ ((fault == 3) ? 64'h1 : 64'h0);
  assign m1.rresp = gs ? s1.rresp : s0.rresp;
  assign m1.rlast = gs ? s1.rlast : s0.rlast;
  assign m1.ruser = gs ? s1.ruser : s0.ruser;
  assign s0.rready = rd_on && (gs == 1'b0) && (gm ? m1.rready : m0.rready);
  assign s1.rready = rd_on && (gs == 1'b1) && (gm ? m1.rready : m0.rready);


  // The top ID bit is the manager index towards the subordinates, so a manager
  // must not use it (see the header).
  always @(posedge aclk) begin
    if (areset_n && ((m0.awvalid && m0.awid[3]) || (m0.arvalid && m0.arid[3]) ||
                     (m1.awvalid && m1.awid[3]) || (m1.arvalid && m1.arid[3])))
      $error("axi4_xbar_2x2: a manager used an ID with the top bit set");
  end

endmodule
