//------------------------------------------------------------------------------
// AXI4-Stream FIFO used as the example DUT
//------------------------------------------------------------------------------
// Passes every transfer (TDATA, TSTRB, TKEEP, TLAST, TID, TDEST, TUSER)
// through a DEPTH-entry FIFO.  Input TREADY is high while there is room.
//------------------------------------------------------------------------------
module axi4_stream_fifo #(
  parameter int DEPTH  = 8,
  parameter int DATA_W = 32,
  parameter int ID_W   = 4,
  parameter int DEST_W = 4,
  parameter int USER_W = 4
) (
  axi4_stream_if s_axis,
  axi4_stream_if m_axis
);
  localparam int BYTES = DATA_W / 8;
  localparam int W     = DATA_W + 2 * BYTES + 1 + ID_W + DEST_W + USER_W;
  localparam int PTR_W = (DEPTH > 1) ? $clog2(DEPTH) : 1;

  logic [W-1:0]     mem [0:DEPTH-1];
  logic [PTR_W-1:0] wr_ptr, rd_ptr;
  logic [PTR_W:0]   count;

  wire push = s_axis.tvalid && s_axis.tready;
  wire pop  = m_axis.tvalid && m_axis.tready;

  assign s_axis.tready = s_axis.areset_n && (count < DEPTH);
  assign m_axis.tvalid = (count != 0);
  assign {m_axis.tdata, m_axis.tstrb, m_axis.tkeep, m_axis.tlast,
          m_axis.tid, m_axis.tdest, m_axis.tuser} = mem[rd_ptr];

  always_ff @(posedge s_axis.aclk or negedge s_axis.areset_n) begin
    if (!s_axis.areset_n) begin
      wr_ptr <= '0;
      rd_ptr <= '0;
      count  <= '0;
    end else begin
      if (push) begin
        mem[wr_ptr] <= {s_axis.tdata, s_axis.tstrb, s_axis.tkeep, s_axis.tlast,
                        s_axis.tid, s_axis.tdest, s_axis.tuser};
        wr_ptr <= (wr_ptr == PTR_W'(DEPTH - 1)) ? '0 : wr_ptr + 1'b1;
      end
      if (pop) rd_ptr <= (rd_ptr == PTR_W'(DEPTH - 1)) ? '0 : rd_ptr + 1'b1;
      count <= count + (push ? 1'b1 : 1'b0) - (pop ? 1'b1 : 1'b0);
    end
  end
endmodule
