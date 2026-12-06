`timescale 1ns/1ps

// Small synthesizable AHB-Lite RAM slave used by the DUT integration examples.
//
// Timing follows the AHB-Lite specification: an address phase is accepted at
// a rising edge with HREADY high, and its data phase is the following cycle.
// WAIT_STATES holds HREADYOUT low for that many cycles at the start of the
// data phase.  Write data is taken from HWDATA when the data phase completes;
// read data is presented in the last cycle of the data phase.  The response is
// always OKAY.
module ahb_ram_slave #(
  parameter int ADDR_W = 16,
  parameter int DATA_W = 32,
  parameter int HRESP_W = 2,
  parameter int MEM_BYTES = 64*1024,
  parameter int WAIT_STATES = 0
) (
  input  logic                 HCLK,
  input  logic                 HRESETn,
  input  logic [ADDR_W-1:0]    HADDR,
  input  logic [1:0]           HTRANS,
  input  logic                 HWRITE,
  input  logic [2:0]           HSIZE,
  input  logic [2:0]           HBURST,
  input  logic [3:0]           HPROT,
  input  logic                 HSEL,
  input  logic [DATA_W-1:0]    HWDATA,
  input  logic                 HREADY,
  output logic                 HREADYOUT,
  output logic [HRESP_W-1:0]   HRESP,
  output logic [DATA_W-1:0]    HRDATA
);
  localparam int STRB_W     = DATA_W/8;
  localparam int ADDR_LSB   = (STRB_W <= 1) ? 0 : $clog2(STRB_W);
  localparam int MEM_WORDS  = MEM_BYTES/STRB_W;
  localparam int IDX_W      = $clog2(MEM_WORDS);

  logic [DATA_W-1:0] mem [0:MEM_WORDS-1];

  // Transfer in its data phase.
  logic              dph_valid;
  logic              dph_write;
  logic [ADDR_W-1:0] dph_addr;
  logic [2:0]        dph_size;
  logic [7:0]        wait_cnt;

  function automatic logic [STRB_W-1:0] size_mask(input logic [2:0] size, input logic [ADDR_W-1:0] addr);
    logic [STRB_W-1:0] m;
    int unsigned bytes, offs;
    bytes = 1 << size;
    offs  = int'(addr) % STRB_W;
    m = '0;
    for (int b = 0; b < STRB_W; b++) begin
      if ((b >= offs) && (b < offs + bytes)) m[b] = 1'b1;
    end
    return m;
  endfunction

  function automatic int unsigned word_index(input logic [ADDR_W-1:0] addr);
    return int'(addr[ADDR_LSB +: IDX_W]);
  endfunction

  // Read the bytes of a transfer.  fwd_* is a write completing at the same
  // edge (the array updates with a nonblocking write, so forward its bytes).
  function automatic logic [DATA_W-1:0] read_value(
    input logic [ADDR_W-1:0] addr,
    input logic [2:0]        size,
    input logic              fwd_valid,
    input logic [ADDR_W-1:0] fwd_addr,
    input logic [2:0]        fwd_size,
    input logic [DATA_W-1:0] fwd_data
  );
    logic [DATA_W-1:0] v;
    logic [STRB_W-1:0] m, fm;
    v  = '0;
    m  = size_mask(size, addr);
    fm = size_mask(fwd_size, fwd_addr);
    for (int b = 0; b < STRB_W; b++) begin
      if (m[b]) begin
        v[8*b +: 8] = mem[word_index(addr)][8*b +: 8];
        if (fwd_valid && (word_index(fwd_addr) == word_index(addr)) && fm[b])
          v[8*b +: 8] = fwd_data[8*b +: 8];
      end
    end
    return v;
  endfunction

  assign HRESP = '0;

  always_ff @(posedge HCLK or negedge HRESETn) begin
    if (!HRESETn) begin
      HREADYOUT <= 1'b1;
      HRDATA    <= '0;
      dph_valid <= 1'b0;
      dph_write <= 1'b0;
      dph_addr  <= '0;
      dph_size  <= '0;
      wait_cnt  <= '0;
      for (int i = 0; i < MEM_WORDS; i++) mem[i] <= '0;
    end else if (HREADY) begin
      // The data phase in progress (if any) completes at this edge.
      logic wr_done;
      logic [STRB_W-1:0] wm;
      wr_done = dph_valid && dph_write;
      if (wr_done) begin
        wm = size_mask(dph_size, dph_addr);
        for (int b = 0; b < STRB_W; b++)
          if (wm[b]) mem[word_index(dph_addr)][8*b +: 8] <= HWDATA[8*b +: 8];
      end

      if (HSEL && HTRANS[1]) begin
        dph_valid <= 1'b1;
        dph_write <= HWRITE;
        dph_addr  <= HADDR;
        dph_size  <= HSIZE;
        if (WAIT_STATES != 0) begin
          HREADYOUT <= 1'b0;
          HRDATA    <= '0;
          wait_cnt  <= 8'(WAIT_STATES - 1);
        end else begin
          HREADYOUT <= 1'b1;
          HRDATA    <= HWRITE ? '0 : read_value(HADDR, HSIZE, wr_done, dph_addr, dph_size, HWDATA);
        end
      end else begin
        dph_valid <= 1'b0;
        HREADYOUT <= 1'b1;
        HRDATA    <= '0;
      end
    end else if (dph_valid && !HREADYOUT) begin
      // Our data phase is in its wait states.
      if (wait_cnt == 0) begin
        HREADYOUT <= 1'b1;
        HRDATA    <= dph_write ? '0 : read_value(dph_addr, dph_size, 1'b0, '0, '0, '0);
      end else begin
        wait_cnt <= wait_cnt - 1'b1;
      end
    end
  end
endmodule
