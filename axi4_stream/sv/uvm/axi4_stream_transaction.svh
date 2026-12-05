//------------------------------------------------------------------------------
// AXI4-Stream packet
//------------------------------------------------------------------------------
// One item is one packet: the bytes the stream carries (null bytes are not
// part of it), a per-byte "position byte" flag (TKEEP high, TSTRB low), the
// stream identity, and one TUSER value per transfer.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_STREAM_TRANSACTION_SVH
`define KVIPS_AXI4_STREAM_TRANSACTION_SVH

class axi4_stream_item #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_sequence_item;

  localparam int BYTES = DATA_W / 8;

  rand logic [7:0]        data[];
  rand bit                pos[];   // position byte (TSTRB low); same size as data
  rand logic [ID_W-1:0]   id;
  rand logic [DEST_W-1:0] dest;
  rand logic [USER_W-1:0] user[];  // per transfer; empty = all zero
  rand int unsigned       gap;     // extra idle cycles before every transfer

  // Filled in by the driver or monitor.
  logic [BYTES-1:0] keep[$];
  logic [BYTES-1:0] strb[$];
  int unsigned beats;
  int unsigned stalls;      // cycles TVALID waited for TREADY, summed
  int unsigned max_stall;
  int unsigned max_gap;     // longest idle stretch between transfers
  bit          interleaved; // another stream's transfer landed inside this packet
  time         start_t;
  time         end_t;

  constraint c_len  { data.size() inside {[1:256]}; soft data.size() <= 64; }
  constraint c_pos  { pos.size() == data.size(); foreach (pos[i]) soft pos[i] == 1'b0; }
  constraint c_user { soft user.size() == 0; user.size() <= 1024; }
  constraint c_gap  { soft gap == 0; gap <= 16; }

  function new(string name = "axi4_stream_item");
    super.new(name);
  endfunction

  function string convert2string();
    return $sformatf("id=%0d dest=%0d bytes=%0d beats=%0d", id, dest, data.size(), beats);
  endfunction

  function void do_copy(uvm_object rhs);
    axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) r;
    super.do_copy(rhs);
    if (!$cast(r, rhs)) return;
    data = r.data; pos = r.pos; id = r.id; dest = r.dest; user = r.user; gap = r.gap;
    keep = r.keep; strb = r.strb; beats = r.beats; stalls = r.stalls; max_stall = r.max_stall;
    max_gap = r.max_gap; interleaved = r.interleaved; start_t = r.start_t; end_t = r.end_t;
  endfunction

  // Same stream, same bytes (position bytes compare as flags only), same
  // TUSER per transfer when both sides carry it.
  function bit same_as(axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) o, output string why);
    why = "";
    if ((id != o.id) || (dest != o.dest)) begin
      why = $sformatf("stream id/dest %0d/%0d vs %0d/%0d", id, dest, o.id, o.dest);
      return 0;
    end
    if (data.size() != o.data.size()) begin
      why = $sformatf("length %0d vs %0d bytes", data.size(), o.data.size());
      return 0;
    end
    foreach (data[i]) begin
      bit p0, p1;
      p0 = (i < pos.size()) ? pos[i] : 1'b0;
      p1 = (i < o.pos.size()) ? o.pos[i] : 1'b0;
      if (p0 != p1) begin
        why = $sformatf("byte %0d position flag %0d vs %0d", i, p0, p1);
        return 0;
      end
      if (!p0 && (data[i] !== o.data[i])) begin
        why = $sformatf("byte %0d 0x%0h vs 0x%0h", i, data[i], o.data[i]);
        return 0;
      end
    end
    return 1;
  endfunction

  `uvm_object_param_utils(axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W))
endclass

class axi4_stream_sequencer #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_sequencer #(axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W));
  `uvm_component_param_utils(axi4_stream_sequencer#(DATA_W, ID_W, DEST_W, USER_W))
  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction
endclass

// Callback hooks (defaults do nothing).
class axi4_stream_master_cb #(
  int DATA_W = 32, int ID_W = 4, int DEST_W = 4, int USER_W = 4
) extends uvm_callback;
  `uvm_object_param_utils(axi4_stream_master_cb#(DATA_W, ID_W, DEST_W, USER_W))
  function new(string name = "axi4_stream_master_cb"); super.new(name); endfunction
  // Before the packet is split into transfers; may edit the packet.
  virtual function void pre_send(uvm_component drv, axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) tr); endfunction
  // After the last transfer was accepted.
  virtual function void post_send(uvm_component drv, axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) tr); endfunction
endclass

class axi4_stream_slave_cb #(
  int DATA_W = 32, int ID_W = 4, int DEST_W = 4, int USER_W = 4
) extends uvm_callback;
  `uvm_object_param_utils(axi4_stream_slave_cb#(DATA_W, ID_W, DEST_W, USER_W))
  function new(string name = "axi4_stream_slave_cb"); super.new(name); endfunction
  // Called each cycle TVALID is high; return 1 to hold TREADY low this cycle.
  virtual function bit hold_ready(uvm_component drv); return 1'b0; endfunction
endclass

class axi4_stream_monitor_cb #(
  int DATA_W = 32, int ID_W = 4, int DEST_W = 4, int USER_W = 4
) extends uvm_callback;
  `uvm_object_param_utils(axi4_stream_monitor_cb#(DATA_W, ID_W, DEST_W, USER_W))
  function new(string name = "axi4_stream_monitor_cb"); super.new(name); endfunction
  virtual function void observed(uvm_component mon, axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) tr); endfunction
endclass

`endif // KVIPS_AXI4_STREAM_TRANSACTION_SVH
