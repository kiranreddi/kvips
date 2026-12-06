//------------------------------------------------------------------------------
// AXI4-Stream master (transmitter) driver
//------------------------------------------------------------------------------
// Splits each packet into transfers and drives them.  Outputs change on the
// falling edge, handshakes are sampled on the rising edge.
//
// interleave_depth = 1: one packet at a time; item_done after its last
// transfer.  interleave_depth > 1: up to that many packets with distinct
// TID/TDEST share the wire, one transfer each in turn; item_done as soon as a
// packet is accepted.
//
// Every packet sent is published on sent_ap (a copy, with the TKEEP/TSTRB
// pattern used), which a scoreboard can take as the expected stream.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_STREAM_MASTER_DRIVER_SVH
`define KVIPS_AXI4_STREAM_MASTER_DRIVER_SVH

// A packet being sent: its transfers and progress.
class axi4_stream_tx_pkt #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
);
  localparam int BYTES = DATA_W / 8;
  typedef struct {
    logic [DATA_W-1:0] data;
    logic [BYTES-1:0]  keep;
    logic [BYTES-1:0]  strb;
    logic [USER_W-1:0] user;
    bit                last;
  } beat_t;
  axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) tr;
  beat_t       beats[$];
  int unsigned next;
  int unsigned gap_left;
  bit          held;  // item_done still owed (interleave_depth == 1)
endclass

class axi4_stream_master_driver #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_driver #(axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W));

  localparam int    BYTES = DATA_W / 8;
  localparam string RID   = "AXIS_MDRV";

  typedef axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) item_t;
  typedef virtual axi4_stream_if #(DATA_W, ID_W, DEST_W, USER_W) vif_t;
  typedef axi4_stream_master_driver#(DATA_W, ID_W, DEST_W, USER_W) this_t;
  typedef axi4_stream_master_cb#(DATA_W, ID_W, DEST_W, USER_W) cb_t;

  typedef axi4_stream_tx_pkt#(DATA_W, ID_W, DEST_W, USER_W) pkt_t;
  typedef pkt_t::beat_t beat_t;

  axi4_stream_cfg#(DATA_W, ID_W, DEST_W, USER_W) cfg;
  vif_t vif;

  uvm_analysis_port #(item_t) sent_ap;

  pkt_t  active[$];
  item_t pending[$];
  int unsigned rr;
  int unsigned epoch, seen_epoch;
  bit          fault_fired;
  longint unsigned n_pkts, n_beats, n_abort;

  `uvm_component_param_utils(axi4_stream_master_driver#(DATA_W, ID_W, DEST_W, USER_W))
  `uvm_register_cb(this_t, cb_t)

  function new(string name, uvm_component parent);
    super.new(name, parent);
    sent_ap = new("sent_ap", this);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(axi4_stream_cfg#(DATA_W, ID_W, DEST_W, USER_W))::get(this, "", "cfg", cfg))
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    vif = cfg.vif;
    cfg.apply_plusargs();
  endfunction

  function bit in_reset();
    return (vif.areset_n !== 1'b1);
  endfunction

  function int unsigned pick(int unsigned lo, int unsigned hi);
    if (hi <= lo) return lo;
    return $urandom_range(hi, lo);
  endfunction

  function bit fault_now(axi4_stream_fault_e f);
    if ((cfg.fault != f) || fault_fired) return 1'b0;
    fault_fired = 1'b1;
    `uvm_info(RID, $sformatf("injecting fault %s", f.name()), UVM_LOW)
    return 1'b1;
  endfunction

  task drive_idle();
    vif.tvalid <= 1'b0;
    vif.tdata  <= '0;
    vif.tstrb  <= '0;
    vif.tkeep  <= '0;
    vif.tlast  <= 1'b0;
    vif.tid    <= '0;
    vif.tdest  <= '0;
    vif.tuser  <= '0;
  endtask

  // Pack the packet's bytes into transfers, low lane first.
  function pkt_t build(item_t tr);
    pkt_t p;
    int unsigned i;
    int unsigned bi;
    p = new();
    p.tr = tr;
    i = 0;
    bi = 0;
    while (i < tr.data.size()) begin
      beat_t b;
      b.data = '0;
      b.keep = '0;
      b.strb = '0;
      b.last = 1'b0;
      b.user = (bi < tr.user.size()) ? tr.user[bi] : '0;
      for (int l = 0; l < BYTES; l++) begin
        if (i >= tr.data.size()) break;
        // Optional null byte, never on lane 0 so every transfer carries data.
        if ((l != 0) && (cfg.null_pct != 0) && ($urandom_range(99, 0) < cfg.null_pct)) continue;
        b.data[l*8 +: 8] = tr.data[i];
        b.keep[l] = 1'b1;
        b.strb[l] = !((i < tr.pos.size()) && tr.pos[i]);
        i++;
      end
      p.beats.push_back(b);
      bi++;
    end
    if (p.beats.size() == 0) begin
      beat_t b;
      b.data = '0; b.keep = '0; b.strb = '0; b.user = '0;
      p.beats.push_back(b);
    end
    p.beats[p.beats.size() - 1].last = 1'b1;
    tr.keep.delete();
    tr.strb.delete();
    foreach (p.beats[k]) begin
      tr.keep.push_back(p.beats[k].keep);
      tr.strb.push_back(p.beats[k].strb);
    end
    tr.beats = p.beats.size();
    p.gap_left = pick(cfg.min_gap, cfg.max_gap) + tr.gap;
    return p;
  endfunction

  function bit key_busy(item_t tr);
    foreach (active[i])
      if ((active[i].tr.id == tr.id) && (active[i].tr.dest == tr.dest)) return 1'b1;
    return 1'b0;
  endfunction

  function void accept(item_t tr, bit held);
    pkt_t p;
    tr.start_t = $time;
    `uvm_do_callbacks(this_t, cb_t, pre_send(this, tr))
    p = build(tr);
    p.held = held;
    active.push_back(p);
  endfunction

  // Interleaved mode: pull what the sequencer has without blocking.
  task fill_active();
    item_t tr;
    if (cfg.interleave_depth <= 1) return;
    for (int i = 0; (i < pending.size()) && (active.size() < cfg.interleave_depth); ) begin
      if (!key_busy(pending[i])) begin
        accept(pending[i], 1'b0);
        pending.delete(i);
      end else begin
        i++;
      end
    end
    while (active.size() < cfg.interleave_depth) begin
      seq_item_port.try_next_item(tr);
      if (tr == null) break;
      seq_item_port.item_done();
      if (key_busy(tr)) pending.push_back(tr);
      else accept(tr, 1'b0);
    end
  endtask

  function void finish(pkt_t p, bit aborted);
    item_t c;
    p.tr.end_t = $time;
    n_pkts++;
    if (aborted) n_abort++;
    if (!aborted) begin
      `uvm_do_callbacks(this_t, cb_t, post_send(this, p.tr))
      c = item_t::type_id::create("sent");
      c.copy(p.tr);
      sent_ap.write(c);
      if (cfg.trace_enable) `uvm_info(RID, {"sent ", p.tr.convert2string()}, UVM_LOW)
    end
    if (p.held) seq_item_port.item_done();
  endfunction

  function void abort_all();
    foreach (active[i]) finish(active[i], 1'b1);
    active.delete();
    pending.delete();
  endfunction

  task run_phase(uvm_phase phase);
    drive_idle();
    fork
      reset_watch();
      main_loop();
    join
  endtask

  task reset_watch();
    forever begin
      @(negedge vif.areset_n);
      epoch++;
      drive_idle();
      if ((cfg.fault == AXIS_FAULT_VALID_IN_RESET) && !fault_fired) begin
        @(negedge vif.aclk);
        if (fault_now(AXIS_FAULT_VALID_IN_RESET)) begin
          vif.tvalid <= 1'b1;
          repeat (2) @(negedge vif.aclk);
          vif.tvalid <= 1'b0;
        end
      end
    end
  endtask

  task main_loop();
    item_t tr;
    pkt_t  p;
    int unsigned idx;
    bit ok;
    forever begin
      @(negedge vif.aclk);
      if (epoch != seen_epoch) begin
        seen_epoch = epoch;
        abort_all();
      end
      if (in_reset()) continue;
      fill_active();
      if (active.size() == 0) begin
        vif.tvalid <= 1'b0;
        if (pending.size() != 0) begin
          accept(pending.pop_front(), 1'b0);
        end else begin
          seq_item_port.get_next_item(tr);
          if (cfg.interleave_depth > 1) seq_item_port.item_done();
          accept(tr, cfg.interleave_depth <= 1);
        end
        continue;
      end
      idx = rr % active.size();
      p = active[idx];
      if (p.gap_left > 0) begin
        p.gap_left--;
        // Another packet may go while this one waits out its gap.
        rr++;
        vif.tvalid <= 1'b0;
        continue;
      end
      send_beat(p, ok);
      if (!ok) continue;  // reset: abort_all runs at the next edge
      p.next++;
      n_beats++;
      if (p.next >= p.beats.size()) begin
        active.delete(idx);
        finish(p, 1'b0);
      end else begin
        p.gap_left = pick(cfg.min_gap, cfg.max_gap) + p.tr.gap;
      end
      rr++;
    end
  endtask

  task send_beat(pkt_t p, output bit ok);
    beat_t b;
    int unsigned my_epoch;
    int unsigned waited;
    ok = 1'b0;
    my_epoch = epoch;
    b = p.beats[p.next];
    // Fault S5: TSTRB on a null byte (needs a transfer with one).
    if ((cfg.fault == AXIS_FAULT_STRB_NO_KEEP) && (b.keep != '1) && fault_now(AXIS_FAULT_STRB_NO_KEEP))
      b.strb = b.strb | ~b.keep;
    vif.tdata  <= b.data;
    vif.tkeep  <= b.keep;
    vif.tstrb  <= b.strb;
    vif.tlast  <= b.last;
    vif.tuser  <= b.user;
    vif.tid    <= p.tr.id;
    vif.tdest  <= p.tr.dest;
    vif.tvalid <= 1'b1;
    waited = 0;
    forever begin
      @(posedge vif.aclk);
      if (in_reset() || (epoch != my_epoch)) return;
      if (vif.tready === 1'b1) break;
      waited++;
      if ((cfg.handshake_timeout != 0) && (waited >= cfg.handshake_timeout)) begin
        `uvm_error(RID, $sformatf("timeout after %0d cycles waiting for TREADY", waited))
        return;
      end
      @(negedge vif.aclk);
      if (in_reset() || (epoch != my_epoch)) return;
      if (fault_now(AXIS_FAULT_VALID_DROP)) begin
        vif.tvalid <= 1'b0;
        @(negedge vif.aclk);
        vif.tvalid <= 1'b1;
      end
      if (fault_now(AXIS_FAULT_DATA_CHANGE) || fault_now(AXIS_FAULT_X_DATA)) begin
        if (cfg.fault == AXIS_FAULT_X_DATA) vif.tdata <= 'x;
        else vif.tdata <= ~b.data;
        @(posedge vif.aclk);
        if (in_reset() || (epoch != my_epoch)) return;
        if (vif.tready === 1'b1) break;
        waited++;
        @(negedge vif.aclk);
        vif.tdata <= b.data;
      end
    end
    p.tr.stalls += waited;
    if (waited > p.tr.max_stall) p.tr.max_stall = waited;
    ok = 1'b1;
  endtask

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info(RID, $sformatf("master summary: packets=%0d transfers=%0d aborted=%0d", n_pkts, n_beats, n_abort), UVM_LOW)
  endfunction

endclass

`endif // KVIPS_AXI4_STREAM_MASTER_DRIVER_SVH
