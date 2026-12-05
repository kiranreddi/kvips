//------------------------------------------------------------------------------
// AXI4-Stream sequences
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_STREAM_SEQUENCES_SVH
`define KVIPS_AXI4_STREAM_SEQUENCES_SVH

class axi4_stream_base_seq #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_sequence #(axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W));

  localparam int BYTES = DATA_W / 8;
  typedef axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) item_t;

  `uvm_object_param_utils(axi4_stream_base_seq#(DATA_W, ID_W, DEST_W, USER_W))

  function new(string name = "axi4_stream_base_seq");
    super.new(name);
  endfunction

  // One packet of n bytes; data random unless a fill byte is given.
  task send(int unsigned n, logic [ID_W-1:0] id = '0, logic [DEST_W-1:0] dest = '0,
            int unsigned pos_pct = 0, bit rand_user = 1'b0, int unsigned gap = 0);
    item_t tr;
    int unsigned beats;
    tr = item_t::type_id::create("pkt");
    start_item(tr);
    tr.data = new[n];
    tr.pos  = new[n];
    foreach (tr.data[i]) begin
      tr.data[i] = 8'($urandom);
      tr.pos[i]  = (pos_pct != 0) && ($urandom_range(99, 0) < pos_pct);
    end
    tr.id = id;
    tr.dest = dest;
    beats = (n + BYTES - 1) / BYTES;
    tr.user = new[rand_user ? beats * 2 : 0]; // spare entries cover null-byte repacking
    foreach (tr.user[i]) tr.user[i] = USER_W'($urandom);
    tr.gap = gap;
    finish_item(tr);
  endtask
endclass

// Random packets: lengths, streams, position bytes and TUSER all random.
class axi4_stream_random_seq #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends axi4_stream_base_seq #(DATA_W, ID_W, DEST_W, USER_W);
  localparam int BYTES = DATA_W / 8;
  typedef axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) item_t;
  int unsigned n_pkts  = 50;
  int unsigned min_len = 1;
  int unsigned max_len = 64;
  int unsigned max_id   = 3;
  int unsigned max_dest = 3;
  int unsigned pos_pct  = 0;
  bit          rand_user = 1'b1;
  int unsigned max_gap  = 0;
  `uvm_object_param_utils(axi4_stream_random_seq#(DATA_W, ID_W, DEST_W, USER_W))
  function new(string name = "axi4_stream_random_seq");
    super.new(name);
  endfunction
  task body();
    for (int i = 0; i < n_pkts; i++)
      send($urandom_range(max_len, min_len), ID_W'($urandom_range(max_id, 0)),
           DEST_W'($urandom_range(max_dest, 0)), pos_pct, rand_user, $urandom_range(max_gap, 0));
  endtask
endclass

`endif // KVIPS_AXI4_STREAM_SEQUENCES_SVH
