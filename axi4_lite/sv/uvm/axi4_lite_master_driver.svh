//------------------------------------------------------------------------------
// AXI4-Lite master driver
//------------------------------------------------------------------------------
// One thread per channel.  Outputs change on the falling edge of ACLK and
// handshakes are sampled on the rising edge, which keeps the driver race-free
// on simulators without clocking blocks (Verilator).
//
// Items flow: dispatch -> {aw_q, w_q} or ar_q -> channel threads -> b_q/r_q
// -> response threads.  AXI4-Lite has no IDs, so responses return in request
// order on each direction and the head of b_q/r_q always owns the next
// response.
//
// Reset: a falling ARESETn aborts every item in flight (reset_aborted = 1),
// empties the queues and drives every output low.  The dispatch thread never
// dies, so the sequencer handshake stays intact.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_MASTER_DRIVER_SVH
`define KVIPS_AXI4_LITE_MASTER_DRIVER_SVH

class axi4_lite_master_driver #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_driver #(axi4_lite_item#(ADDR_W, DATA_W));

  localparam int    STRB_W = DATA_W / 8;
  localparam string RID    = "AXI4L_MDRV";

  typedef axi4_lite_item#(ADDR_W, DATA_W) item_t;
  typedef virtual axi4_lite_if #(ADDR_W, DATA_W) vif_t;

  axi4_lite_cfg#(ADDR_W, DATA_W) cfg;
  vif_t vif;

  item_t aw_q[$];
  item_t w_q[$];
  item_t b_q[$];
  item_t ar_q[$];
  item_t r_q[$];
  item_t inflight[$];

  int unsigned wr_outs;
  int unsigned rd_outs;
  int unsigned epoch;       // bumped on every reset; stale threads compare it
  bit          fault_fired;
  longint unsigned cycle;

  longint unsigned n_wr, n_rd, n_err, n_abort;

  `uvm_component_param_utils(axi4_lite_master_driver#(ADDR_W, DATA_W))
  typedef axi4_lite_master_driver#(ADDR_W, DATA_W) this_t;
  typedef axi4_lite_master_cb#(ADDR_W, DATA_W) cb_t;
  `uvm_register_cb(this_t, cb_t)

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(axi4_lite_cfg#(ADDR_W, DATA_W))::get(this, "", "cfg", cfg))
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    vif = cfg.vif;
    cfg.apply_plusargs();
  endfunction

  //--------------------------------------------------------------------------
  // Helpers
  //--------------------------------------------------------------------------
  function bit in_reset();
    return (vif.areset_n !== 1'b1);
  endfunction

  function int unsigned pick(int unsigned lo, int unsigned hi);
    if (hi <= lo) return lo;
    return $urandom_range(hi, lo);
  endfunction

  function bit fault_now(axi4_lite_fault_e f);
    if ((cfg.fault != f) || fault_fired) return 1'b0;
    fault_fired = 1'b1;
    `uvm_info(RID, $sformatf("injecting fault %s", f.name()), UVM_LOW)
    return 1'b1;
  endfunction

  task drive_aw_idle();
    vif.awvalid <= 1'b0;
    vif.awaddr  <= '0;
    vif.awprot  <= '0;
  endtask

  task drive_w_idle();
    vif.wvalid <= 1'b0;
    vif.wdata  <= '0;
    vif.wstrb  <= '0;
  endtask

  task drive_ar_idle();
    vif.arvalid <= 1'b0;
    vif.araddr  <= '0;
    vif.arprot  <= '0;
  endtask

  task drive_idle();
    drive_aw_idle();
    drive_w_idle();
    drive_ar_idle();
    vif.bready <= 1'b0;
    vif.rready <= 1'b0;
  endtask

  function void complete(item_t tr);
    if (tr.done) return;
    tr.done  = 1'b1;
    tr.end_t = $time;
    if (tr.write) begin
      if (wr_outs > 0) wr_outs--;
      n_wr++;
    end else begin
      if (rd_outs > 0) rd_outs--;
      n_rd++;
    end
    if (tr.reset_aborted || tr.timeout_aborted) n_abort++;
    else if (tr.resp != AXI4L_RESP_OKAY) n_err++;
    foreach (inflight[i]) begin
      if (inflight[i] == tr) begin
        inflight.delete(i);
        break;
      end
    end
    `uvm_do_callbacks(this_t, cb_t, post_drive(this, tr))
    if (cfg.trace_enable) `uvm_info(RID, {"done: ", tr.convert2string()}, UVM_LOW)
    if (cfg.pipelined && cfg.put_responses) seq_item_port.put_response(tr);
  endfunction

  function void abort_all();
    item_t pend[$];
    pend = inflight;
    foreach (pend[i]) begin
      pend[i].reset_aborted = 1'b1;
      complete(pend[i]);
    end
    aw_q.delete();
    w_q.delete();
    b_q.delete();
    ar_q.delete();
    r_q.delete();
    inflight.delete();
    wr_outs = 0;
    rd_outs = 0;
  endfunction

  function void timeout(item_t tr, string what);
    `uvm_error(RID, $sformatf("timeout after %0d cycles waiting for %s: %s",
                              cfg.handshake_timeout, what, tr.convert2string()))
    tr.timeout_aborted = 1'b1;
    complete(tr);
  endfunction

  //--------------------------------------------------------------------------
  // Run
  //--------------------------------------------------------------------------
  task run_phase(uvm_phase phase);
    drive_idle();
    epoch = 0;
    fork
      clock_counter();
      reset_watch();
      dispatch_loop();
      aw_loop();
      w_loop();
      b_loop();
      ar_loop();
      r_loop();
      ready_loop();
    join
  endtask

  task clock_counter();
    forever begin
      @(posedge vif.aclk);
      cycle++;
    end
  endtask

  task reset_watch();
    forever begin
      @(negedge vif.areset_n);
      epoch++;
      abort_all();
      drive_idle();
      // Fault L6: keep AWVALID high through reset.
      if ((cfg.fault == AXI4L_FAULT_VALID_IN_RESET) && !fault_fired) begin
        @(negedge vif.aclk);
        if (fault_now(AXI4L_FAULT_VALID_IN_RESET)) begin
          vif.awvalid <= 1'b1;
          repeat (2) @(negedge vif.aclk);
          vif.awvalid <= 1'b0;
        end
      end
    end
  endtask

  task wait_out_of_reset();
    while (in_reset()) @(posedge vif.aclk);
  endtask

  task dispatch_loop();
    item_t tr;
    forever begin
      seq_item_port.get_next_item(tr);
      wait_out_of_reset();
      prepare(tr);
      `uvm_do_callbacks(this_t, cb_t, pre_drive(this, tr))
      if (tr.write) begin
        while (cfg.pipelined && (wr_outs >= cfg.max_outstanding) && !in_reset()) @(posedge vif.aclk);
        tr.outstanding = wr_outs;
        wr_outs++;
        aw_q.push_back(tr);
        w_q.push_back(tr);
        b_q.push_back(tr);
      end else begin
        while (cfg.pipelined && (rd_outs >= cfg.max_outstanding) && !in_reset()) @(posedge vif.aclk);
        tr.outstanding = rd_outs;
        rd_outs++;
        ar_q.push_back(tr);
        r_q.push_back(tr);
      end
      inflight.push_back(tr);
      if (in_reset()) abort_all();
      if (!cfg.pipelined) begin
        while (!tr.done) @(posedge vif.aclk);
      end
      seq_item_port.item_done();
    end
  endtask

  function void prepare(item_t tr);
    tr.done = 1'b0;
    tr.aw_done = 1'b0;
    tr.w_done = 1'b0;
    tr.reset_aborted = 1'b0;
    tr.timeout_aborted = 1'b0;
    tr.resp = AXI4L_RESP_OKAY;
    tr.start_t = $time;
    if ($isunknown(tr.prot)) tr.prot = cfg.default_prot;
    if ($isunknown(tr.strb)) tr.strb = '1;
    tr.aw_delay += pick(cfg.min_valid_delay, cfg.max_valid_delay);
    tr.w_delay  += pick(cfg.min_valid_delay, cfg.max_valid_delay);
    tr.ar_delay += pick(cfg.min_valid_delay, cfg.max_valid_delay);
    tr.order = cfg.aw_w_order;
    if (tr.order == AXI4L_AW_W_RANDOM)
      tr.order = axi4_lite_aw_w_order_e'($urandom_range(2, 0));
    if (!tr.write) tr.rdata = '0;
  endfunction

  // Shared VALID/READY wait.  Returns 0 on reset or timeout.
  task automatic wait_ready(input int unsigned my_epoch, input item_t tr, input string ch,
                            output int unsigned waited, output bit ok);
    waited = 0;
    ok = 1'b0;
    forever begin
      @(posedge vif.aclk);
      if (in_reset() || (epoch != my_epoch)) return;
      case (ch)
        "AW": if (vif.awready === 1'b1 && vif.awvalid === 1'b1) begin ok = 1'b1; return; end
        "W":  if (vif.wready  === 1'b1 && vif.wvalid  === 1'b1) begin ok = 1'b1; return; end
        "AR": if (vif.arready === 1'b1 && vif.arvalid === 1'b1) begin ok = 1'b1; return; end
        default: ;
      endcase
      waited++;
      if ((cfg.handshake_timeout != 0) && (waited >= cfg.handshake_timeout)) begin
        timeout(tr, {ch, "READY"});
        return;
      end
      @(negedge vif.aclk);
      if (in_reset() || (epoch != my_epoch)) return;
      // Faults that need a stalled transfer.
      if ((ch == "AW") && fault_now(AXI4L_FAULT_AW_DROP)) begin
        vif.awvalid <= 1'b0;
        @(negedge vif.aclk);
        vif.awvalid <= 1'b1;
      end
      // Payload glitches last one cycle.  If the slave happens to accept the
      // glitched beat, the transfer completes with it.
      if ((ch == "W") && fault_now(AXI4L_FAULT_W_CHANGE)) begin
        vif.wdata <= ~tr.wdata;
        @(posedge vif.aclk);
        if (in_reset() || (epoch != my_epoch)) return;
        if (vif.wready === 1'b1) begin ok = 1'b1; return; end
        waited++;
        @(negedge vif.aclk);
        vif.wdata <= tr.wdata;
      end
      if ((ch == "AR") && fault_now(AXI4L_FAULT_AR_CHANGE)) begin
        vif.araddr <= tr.addr ^ STRB_W;
        @(posedge vif.aclk);
        if (in_reset() || (epoch != my_epoch)) return;
        if (vif.arready === 1'b1) begin ok = 1'b1; return; end
        waited++;
        @(negedge vif.aclk);
        vif.araddr <= tr.addr;
      end
    end
  endtask

  //--------------------------------------------------------------------------
  // Channel threads
  //--------------------------------------------------------------------------
  task aw_loop();
    item_t tr;
    int unsigned my_epoch;
    int unsigned waited;
    bit ok;
    forever begin
      @(negedge vif.aclk);
      if (in_reset()) continue;
      if (aw_q.size() == 0) begin
        drive_aw_idle();
        continue;
      end
      tr = aw_q[0];
      if (tr.done) begin
        void'(aw_q.pop_front());
        continue;
      end
      if ((tr.order == AXI4L_W_FIRST) && !tr.w_done) begin
        drive_aw_idle();
        continue;
      end
      if (tr.aw_delay > 0) begin
        tr.aw_delay--;
        drive_aw_idle();
        continue;
      end
      void'(aw_q.pop_front());
      my_epoch = epoch;
      vif.awaddr  <= tr.addr;
      vif.awprot  <= tr.prot;
      vif.awvalid <= 1'b1;
      wait_ready(my_epoch, tr, "AW", waited, ok);
      if (!ok) begin
        if (!in_reset()) drive_aw_idle();
        continue;
      end
      tr.aw_wait = waited;
      tr.aw_done = 1'b1;
    end
  endtask

  task w_loop();
    item_t tr;
    int unsigned my_epoch;
    int unsigned waited;
    bit ok;
    forever begin
      @(negedge vif.aclk);
      if (in_reset()) continue;
      if (w_q.size() == 0) begin
        drive_w_idle();
        continue;
      end
      tr = w_q[0];
      if (tr.done) begin
        void'(w_q.pop_front());
        continue;
      end
      if ((tr.order == AXI4L_AW_FIRST) && !tr.aw_done) begin
        drive_w_idle();
        continue;
      end
      if (tr.w_delay > 0) begin
        tr.w_delay--;
        drive_w_idle();
        continue;
      end
      void'(w_q.pop_front());
      my_epoch = epoch;
      vif.wdata  <= tr.wdata;
      vif.wstrb  <= tr.strb;
      vif.wvalid <= 1'b1;
      wait_ready(my_epoch, tr, "W", waited, ok);
      if (!ok) begin
        if (!in_reset()) drive_w_idle();
        continue;
      end
      tr.w_wait = waited;
      tr.w_done = 1'b1;
    end
  endtask

  task ar_loop();
    item_t tr;
    int unsigned my_epoch;
    int unsigned waited;
    bit ok;
    forever begin
      @(negedge vif.aclk);
      if (in_reset()) continue;
      if (ar_q.size() == 0) begin
        drive_ar_idle();
        continue;
      end
      tr = ar_q[0];
      if (tr.done) begin
        void'(ar_q.pop_front());
        continue;
      end
      if (tr.ar_delay > 0) begin
        tr.ar_delay--;
        drive_ar_idle();
        continue;
      end
      void'(ar_q.pop_front());
      my_epoch = epoch;
      vif.araddr  <= tr.addr;
      vif.arprot  <= tr.prot;
      vif.arvalid <= 1'b1;
      wait_ready(my_epoch, tr, "AR", waited, ok);
      if (!ok) begin
        if (!in_reset()) drive_ar_idle();
        continue;
      end
      tr.ar_wait = waited;
    end
  endtask

  // Responses.  A response with nothing outstanding is reported and dropped.
  task b_loop();
    item_t tr;
    int unsigned stall;
    forever begin
      @(posedge vif.aclk);
      if (in_reset()) begin
        stall = 0;
        continue;
      end
      if (vif.bvalid !== 1'b1) begin
        stall = 0;
        if ((b_q.size() != 0) && (cfg.handshake_timeout != 0) && b_q[0].aw_done && b_q[0].w_done) begin
          b_q[0].resp_wait++;
          if (b_q[0].resp_wait >= cfg.handshake_timeout) timeout(b_q.pop_front(), "BVALID");
        end
        continue;
      end
      if (vif.bready !== 1'b1) begin
        stall++;
        continue;
      end
      if (b_q.size() == 0) begin
        `uvm_info(RID, "B response with no write outstanding: dropped", UVM_LOW)
        continue;
      end
      tr = b_q.pop_front();
      tr.resp = axi4_lite_resp_e'(vif.bresp);
      tr.resp_wait = stall;
      stall = 0;
      complete(tr);
    end
  endtask

  task r_loop();
    item_t tr;
    int unsigned stall;
    int unsigned idle;
    forever begin
      @(posedge vif.aclk);
      if (in_reset()) begin
        stall = 0;
        idle = 0;
        continue;
      end
      if (vif.rvalid !== 1'b1) begin
        stall = 0;
        if ((r_q.size() != 0) && (cfg.handshake_timeout != 0)) begin
          idle++;
          if (idle >= cfg.handshake_timeout) begin
            idle = 0;
            timeout(r_q.pop_front(), "RVALID");
          end
        end else begin
          idle = 0;
        end
        continue;
      end
      idle = 0;
      if (vif.rready !== 1'b1) begin
        stall++;
        continue;
      end
      if (r_q.size() == 0) begin
        `uvm_info(RID, "R response with no read outstanding: dropped", UVM_LOW)
        continue;
      end
      tr = r_q.pop_front();
      tr.rdata = vif.rdata;
      tr.resp  = axi4_lite_resp_e'(vif.rresp);
      tr.resp_wait = stall;
      stall = 0;
      complete(tr);
    end
  endtask

  task ready_loop();
    forever begin
      @(negedge vif.aclk);
      if (in_reset()) begin
        vif.bready <= 1'b0;
        vif.rready <= 1'b0;
        continue;
      end
      if (cfg.resp_ready_pct >= 100) begin
        vif.bready <= 1'b1;
        vif.rready <= 1'b1;
      end else begin
        vif.bready <= ($urandom_range(99, 0) < cfg.resp_ready_pct);
        vif.rready <= ($urandom_range(99, 0) < cfg.resp_ready_pct);
      end
    end
  endtask

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info(RID, $sformatf("master summary: wr=%0d rd=%0d err_resp=%0d aborted=%0d",
                             n_wr, n_rd, n_err, n_abort), UVM_LOW)
  endfunction

endclass

`endif // KVIPS_AXI4_LITE_MASTER_DRIVER_SVH
