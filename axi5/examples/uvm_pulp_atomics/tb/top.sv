//------------------------------------------------------------------------------
// KVIPS AXI5 against third-party RTL: pulp-platform/axi_riscv_atomics
//------------------------------------------------------------------------------
// The KVIPS AXI5 master drives atomics into axi_riscv_atomics, which carries
// them out as plain reads and writes on its downstream port.  A KVIPS AXI5
// slave without atomic support is the memory behind it.  The adapter's ALU,
// not KVIPS, computes every atomic result here, so the KVIPS scoreboard and
// assertions are checked against an implementation they did not come from.
//
//   KVIPS master --up (axi5_if)--> axi_riscv_atomics --dn (axi5_if)--> KVIPS slave
//
// The adapter has no AXI5 sideband signals.  The ones it would drive are tied
// low, and the AXI5 properties other than atomics stay off on both links.
//------------------------------------------------------------------------------

`timescale 1ns/1ps

module top;

  import uvm_pkg::*;
  import tb_pkg::*;

  localparam int ADDR_W = 32;
  localparam int DATA_W = 64;
  localparam int ID_W   = 4;
  localparam int USER_W = 1;

  logic aclk;
  logic areset_n;

  axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) up (.*);
  axi5_if #(ADDR_W, DATA_W, ID_W, USER_W) dn (.*);

  initial begin
    aclk = 0;
    forever #5 aclk = ~aclk;
  end

  initial begin
    areset_n = 0;
    repeat (10) @(posedge aclk);
    areset_n = 1;
  end

  // AXI5 signals the adapter does not have.
  assign up.bidunq   = 1'b0;
  assign up.btrace   = 1'b0;
  assign up.bloop    = '0;
  assign up.ridunq   = 1'b0;
  assign up.rpoison  = '0;
  assign up.rdatachk = '0;
  assign up.rtrace   = 1'b0;
  assign up.rloop    = '0;

  assign dn.awakeup  = 1'b0;
  assign dn.awidunq  = 1'b0;
  assign dn.awtrace  = 1'b0;
  assign dn.awloop   = '0;
  assign dn.wpoison  = '0;
  assign dn.wdatachk = '0;
  assign dn.wtrace   = 1'b0;
  assign dn.aridunq  = 1'b0;
  assign dn.artrace  = 1'b0;
  assign dn.arloop   = '0;

  // The adapter has 2-bit responses and none of the request extensions.
  logic [1:0] up_bresp, up_rresp;
  assign up.bresp = {1'b0, up_bresp};
  assign up.rresp = {1'b0, up_rresp};
  assign up.bbusy = '0;
  assign up.rbusy = '0;
  assign up.vawqosaccept = '0;
  assign up.varqosaccept = '0;
  assign {dn.awnse, dn.awmmuvalid, dn.awmmusecsid, dn.awmmusid, dn.awmmussidv, dn.awmmussid, dn.awmmuatst,
          dn.awmmuflow, dn.awpbha, dn.awmecid, dn.awnsaid, dn.awsubsysid, dn.awmpam} = '0;
  assign {dn.arnse, dn.armmuvalid, dn.armmusecsid, dn.armmusid, dn.armmussidv, dn.armmussid, dn.armmuatst,
          dn.armmuflow, dn.arpbha, dn.armecid, dn.arnsaid, dn.arsubsysid, dn.armpam} = '0;

  axi_riscv_atomics #(
    .AXI_ADDR_WIDTH     (ADDR_W),
    .AXI_DATA_WIDTH     (DATA_W),
    .AXI_ID_WIDTH       (ID_W),
    .AXI_USER_WIDTH     (USER_W),
    .AXI_MAX_READ_TXNS  (8),
    .AXI_MAX_WRITE_TXNS (8),
    .RISCV_WORD_WIDTH   (64)
  ) dut (
    .clk_i            (aclk),
    .rst_ni           (areset_n),
    // Upstream: KVIPS master
    .slv_aw_addr_i    (up.awaddr),
    .slv_aw_prot_i    (up.awprot),
    .slv_aw_region_i  (up.awregion),
    .slv_aw_atop_i    (up.awatop),
    .slv_aw_len_i     (up.awlen),
    .slv_aw_size_i    (up.awsize),
    .slv_aw_burst_i   (up.awburst),
    .slv_aw_lock_i    (up.awlock),
    .slv_aw_cache_i   (up.awcache),
    .slv_aw_qos_i     (up.awqos),
    .slv_aw_id_i      (up.awid),
    .slv_aw_user_i    (up.awuser),
    .slv_aw_ready_o   (up.awready),
    .slv_aw_valid_i   (up.awvalid),
    .slv_ar_addr_i    (up.araddr),
    .slv_ar_prot_i    (up.arprot),
    .slv_ar_region_i  (up.arregion),
    .slv_ar_len_i     (up.arlen),
    .slv_ar_size_i    (up.arsize),
    .slv_ar_burst_i   (up.arburst),
    .slv_ar_lock_i    (up.arlock),
    .slv_ar_cache_i   (up.arcache),
    .slv_ar_qos_i     (up.arqos),
    .slv_ar_id_i      (up.arid),
    .slv_ar_user_i    (up.aruser),
    .slv_ar_ready_o   (up.arready),
    .slv_ar_valid_i   (up.arvalid),
    .slv_w_data_i     (up.wdata),
    .slv_w_strb_i     (up.wstrb),
    .slv_w_user_i     (up.wuser),
    .slv_w_last_i     (up.wlast),
    .slv_w_ready_o    (up.wready),
    .slv_w_valid_i    (up.wvalid),
    .slv_r_data_o     (up.rdata),
    .slv_r_resp_o     (up_rresp),
    .slv_r_last_o     (up.rlast),
    .slv_r_id_o       (up.rid),
    .slv_r_user_o     (up.ruser),
    .slv_r_ready_i    (up.rready),
    .slv_r_valid_o    (up.rvalid),
    .slv_b_resp_o     (up_bresp),
    .slv_b_id_o       (up.bid),
    .slv_b_user_o     (up.buser),
    .slv_b_ready_i    (up.bready),
    .slv_b_valid_o    (up.bvalid),
    // Downstream: KVIPS slave (memory)
    .mst_aw_addr_o    (dn.awaddr),
    .mst_aw_prot_o    (dn.awprot),
    .mst_aw_region_o  (dn.awregion),
    .mst_aw_atop_o    (dn.awatop),
    .mst_aw_len_o     (dn.awlen),
    .mst_aw_size_o    (dn.awsize),
    .mst_aw_burst_o   (dn.awburst),
    .mst_aw_lock_o    (dn.awlock),
    .mst_aw_cache_o   (dn.awcache),
    .mst_aw_qos_o     (dn.awqos),
    .mst_aw_id_o      (dn.awid),
    .mst_aw_user_o    (dn.awuser),
    .mst_aw_ready_i   (dn.awready),
    .mst_aw_valid_o   (dn.awvalid),
    .mst_ar_addr_o    (dn.araddr),
    .mst_ar_prot_o    (dn.arprot),
    .mst_ar_region_o  (dn.arregion),
    .mst_ar_len_o     (dn.arlen),
    .mst_ar_size_o    (dn.arsize),
    .mst_ar_burst_o   (dn.arburst),
    .mst_ar_lock_o    (dn.arlock),
    .mst_ar_cache_o   (dn.arcache),
    .mst_ar_qos_o     (dn.arqos),
    .mst_ar_id_o      (dn.arid),
    .mst_ar_user_o    (dn.aruser),
    .mst_ar_ready_i   (dn.arready),
    .mst_ar_valid_o   (dn.arvalid),
    .mst_w_data_o     (dn.wdata),
    .mst_w_strb_o     (dn.wstrb),
    .mst_w_user_o     (dn.wuser),
    .mst_w_last_o     (dn.wlast),
    .mst_w_ready_i    (dn.wready),
    .mst_w_valid_o    (dn.wvalid),
    .mst_r_data_i     (dn.rdata),
    .mst_r_resp_i     (dn.rresp[1:0]),
    .mst_r_last_i     (dn.rlast),
    .mst_r_id_i       (dn.rid),
    .mst_r_user_i     (dn.ruser),
    .mst_r_ready_o    (dn.rready),
    .mst_r_valid_i    (dn.rvalid),
    .mst_b_resp_i     (dn.bresp[1:0]),
    .mst_b_id_i       (dn.bid),
    .mst_b_user_i     (dn.buser),
    .mst_b_ready_o    (dn.bready),
    .mst_b_valid_i    (dn.bvalid)
  );

  // +PULP_BUSLOG prints every handshake on both links, for debugging.
  bit buslog;
  initial buslog = $test$plusargs("PULP_BUSLOG");
  always @(posedge aclk) if (buslog && areset_n) begin
    if (up.awvalid && up.awready) $display("%0t UP AW id=%0h addr=%0h len=%0d size=%0d atop=%0h", $time, up.awid, up.awaddr, up.awlen, up.awsize, up.awatop);
    if (up.wvalid  && up.wready)  $display("%0t UP W  last=%0b", $time, up.wlast);
    if (up.bvalid  && up.bready)  $display("%0t UP B  id=%0h resp=%0d", $time, up.bid, up.bresp);
    if (up.arvalid && up.arready) $display("%0t UP AR id=%0h addr=%0h len=%0d size=%0d", $time, up.arid, up.araddr, up.arlen, up.arsize);
    if (up.rvalid  && up.rready)  $display("%0t UP R  id=%0h last=%0b resp=%0d", $time, up.rid, up.rlast, up.rresp);
    if (dn.awvalid && dn.awready) $display("%0t DN AW id=%0h addr=%0h len=%0d size=%0d lock=%0b", $time, dn.awid, dn.awaddr, dn.awlen, dn.awsize, dn.awlock);
    if (dn.wvalid  && dn.wready)  $display("%0t DN W  last=%0b", $time, dn.wlast);
    if (dn.bvalid  && dn.bready)  $display("%0t DN B  id=%0h resp=%0d", $time, dn.bid, dn.bresp);
    if (dn.arvalid && dn.arready) $display("%0t DN AR id=%0h addr=%0h len=%0d size=%0d lock=%0b", $time, dn.arid, dn.araddr, dn.arlen, dn.arsize, dn.arlock);
    if (dn.rvalid  && dn.rready)  $display("%0t DN R  id=%0h last=%0b resp=%0d", $time, dn.rid, dn.rlast, dn.rresp);
  end

  initial begin
    `include "kvips_wave_dump.svh"
    `KVIPS_MAYBE_ENABLE_WAVES("kvips_axi5_pulp_atomics")
  end

  initial begin
    uvm_config_db#(virtual interface axi5_if #(ADDR_W, DATA_W, ID_W, USER_W))::set(null, "*", "up_vif", up);
    uvm_config_db#(virtual interface axi5_if #(ADDR_W, DATA_W, ID_W, USER_W))::set(null, "*", "dn_vif", dn);
    run_test();
  end

endmodule
