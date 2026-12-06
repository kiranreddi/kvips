//------------------------------------------------------------------------------
// AXI4-Lite slave driver (memory model)
//------------------------------------------------------------------------------
// AW, W and AR are accepted on their own threads into FIFOs.  The B thread
// pairs the oldest AW with the oldest W (the slave does not care which came
// first), the R thread serves the oldest AR.  Responses leave in request
// order, as AXI4-Lite requires.
//
// Writes that get an error response do not change memory.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_SLAVE_DRIVER_SVH
`define KVIPS_AXI4_LITE_SLAVE_DRIVER_SVH

class axi4_lite_slave_driver #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_component;

  localparam int    STRB_W = DATA_W / 8;
  localparam string RID    = "AXI4L_SDRV";

  typedef axi4_lite_item#(ADDR_W, DATA_W) item_t;
  typedef virtual axi4_lite_if #(ADDR_W, DATA_W) vif_t;

  axi4_lite_cfg#(ADDR_W, DATA_W) cfg;
  vif_t vif;

  // Word-addressed backing store.
  logic [DATA_W-1:0] mem[longint unsigned];

  typedef struct {
    logic [ADDR_W-1:0] addr;
    logic [2:0]        prot;
  } addr_beat_t;
  typedef struct {
    logic [DATA_W-1:0] data;
    logic [STRB_W-1:0] strb;
  } data_beat_t;

  addr_beat_t aw_fifo[$];
  data_beat_t w_fifo[$];
  addr_beat_t ar_fifo[$];

  bit          fault_fired;
  int unsigned epoch;
  longint unsigned n_wr, n_rd, n_err;

  `uvm_component_param_utils(axi4_lite_slave_driver#(ADDR_W, DATA_W))
  typedef axi4_lite_slave_driver#(ADDR_W, DATA_W) this_t;
  typedef axi4_lite_slave_cb#(ADDR_W, DATA_W) cb_t;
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
  // Backdoor
  //--------------------------------------------------------------------------
  function longint unsigned word_idx(logic [ADDR_W-1:0] a);
    return longint'(a) / STRB_W;
  endfunction

  function logic [DATA_W-1:0] peek(logic [ADDR_W-1:0] a);
    longint unsigned w;
    w = word_idx(a);
    return mem.exists(w) ? mem[w] : cfg.mem_default;
  endfunction

  function void poke(logic [ADDR_W-1:0] a, logic [DATA_W-1:0] d, logic [STRB_W-1:0] strb = '1);
    longint unsigned w;
    logic [DATA_W-1:0] cur;
    w = word_idx(a);
    cur = mem.exists(w) ? mem[w] : cfg.mem_default;
    for (int b = 0; b < STRB_W; b++) if (strb[b]) cur[b*8 +: 8] = d[b*8 +: 8];
    mem[w] = cur;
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

  function axi4_lite_resp_e decode(logic [ADDR_W-1:0] a);
    if (cfg.decerr_enable && cfg.in_window(a, cfg.decerr_lo, cfg.decerr_hi)) return AXI4L_RESP_DECERR;
    if (cfg.slverr_enable && cfg.in_window(a, cfg.slverr_lo, cfg.slverr_hi)) return AXI4L_RESP_SLVERR;
    if ((cfg.slverr_pct != 0) && ($urandom_range(99, 0) < cfg.slverr_pct)) return AXI4L_RESP_SLVERR;
    return AXI4L_RESP_OKAY;
  endfunction

  task drive_idle();
    vif.awready <= 1'b0;
    vif.wready  <= 1'b0;
    vif.arready <= 1'b0;
    vif.bvalid  <= 1'b0;
    vif.bresp   <= '0;
    vif.rvalid  <= 1'b0;
    vif.rdata   <= '0;
    vif.rresp   <= '0;
  endtask

  //--------------------------------------------------------------------------
  // Run
  //--------------------------------------------------------------------------
  task run_phase(uvm_phase phase);
    drive_idle();
    fork
      reset_watch();
      aw_accept();
      w_accept();
      ar_accept();
      b_respond();
      r_respond();
      unsolicited();
    join
  endtask

  task reset_watch();
    forever begin
      @(negedge vif.areset_n);
      epoch++;
      aw_fifo.delete();
      w_fifo.delete();
      ar_fifo.delete();
      drive_idle();
    end
  endtask

  // READY policy shared by the three request channels.  ch: 0=AW 1=W 2=AR.
  task automatic accept(input int ch);
    int unsigned d;
    forever begin
      @(negedge vif.aclk);
      if (in_reset()) continue;
      if (fifo_full(ch)) begin
        set_ready(ch, 1'b0);
        continue;
      end
      if (cfg.max_ready_delay == 0) begin
        // Always ready while there is room.
        set_ready(ch, 1'b1);
        @(posedge vif.aclk);
        if (!in_reset() && valid_of(ch) && (ready_of(ch) === 1'b1)) capture(ch);
        continue;
      end
      // Delayed READY: wait for VALID, count the delay, then hold READY until
      // the handshake.
      set_ready(ch, 1'b0);
      @(posedge vif.aclk);
      if (in_reset() || !valid_of(ch)) continue;
      d = pick(cfg.min_ready_delay, cfg.max_ready_delay);
      // READY changes on a falling edge, so d = 0 and d = 1 both accept on
      // the next rising edge.
      repeat ((d == 0) ? 1 : d) @(negedge vif.aclk);
      if (in_reset()) continue;
      set_ready(ch, 1'b1);
      // Fault L7: one X cycle on WREADY.
      if ((ch == 1) && fault_now(AXI4L_FAULT_X_READY)) begin
        vif.wready <= 1'bx;
        @(negedge vif.aclk);
        vif.wready <= 1'b1;
      end
      forever begin
        @(posedge vif.aclk);
        if (in_reset()) break;
        if (valid_of(ch) && (ready_of(ch) === 1'b1)) begin
          capture(ch);
          break;
        end
      end
      @(negedge vif.aclk);
      set_ready(ch, 1'b0);
    end
  endtask

  task aw_accept(); accept(0); endtask
  task w_accept();  accept(1); endtask
  task ar_accept(); accept(2); endtask

  function bit fifo_full(int ch);
    case (ch)
      0: return aw_fifo.size() >= cfg.slave_queue_depth;
      1: return w_fifo.size()  >= cfg.slave_queue_depth;
      default: return ar_fifo.size() >= cfg.slave_queue_depth;
    endcase
  endfunction

  function bit valid_of(int ch);
    case (ch)
      0: return vif.awvalid === 1'b1;
      1: return vif.wvalid  === 1'b1;
      default: return vif.arvalid === 1'b1;
    endcase
  endfunction

  function logic ready_of(int ch);
    case (ch)
      0: return vif.awready;
      1: return vif.wready;
      default: return vif.arready;
    endcase
  endfunction

  task set_ready(int ch, bit v);
    case (ch)
      0: vif.awready <= v;
      1: vif.wready  <= v;
      default: vif.arready <= v;
    endcase
  endtask

  function void capture(int ch);
    addr_beat_t a;
    data_beat_t d;
    case (ch)
      0: begin a.addr = vif.awaddr; a.prot = vif.awprot; aw_fifo.push_back(a); end
      1: begin d.data = vif.wdata;  d.strb = vif.wstrb;  w_fifo.push_back(d); end
      default: begin a.addr = vif.araddr; a.prot = vif.arprot; ar_fifo.push_back(a); end
    endcase
  endfunction

  task automatic resp_delay(input int unsigned extra);
    repeat (pick(cfg.min_resp_delay, cfg.max_resp_delay) + extra) @(negedge vif.aclk);
  endtask

  task b_respond();
    addr_beat_t a;
    data_beat_t d;
    item_t tr;
    int unsigned extra;
    int unsigned my_epoch;
    forever begin
      @(negedge vif.aclk);
      if (in_reset() || (aw_fifo.size() == 0) || (w_fifo.size() == 0)) continue;
      my_epoch = epoch;
      a = aw_fifo.pop_front();
      d = w_fifo.pop_front();
      tr = item_t::type_id::create("slv_wr");
      tr.write = 1'b1;
      tr.addr  = a.addr;
      tr.prot  = a.prot;
      tr.wdata = d.data;
      tr.strb  = d.strb;
      tr.resp  = decode(a.addr);
      extra = 0;
      `uvm_do_callbacks(this_t, cb_t, pre_respond(this, tr, extra))
      if (tr.resp == AXI4L_RESP_OKAY) poke(tr.addr, tr.wdata, tr.strb);
      else n_err++;
      n_wr++;
      if (fault_now(AXI4L_FAULT_EXOKAY)) tr.resp = AXI4L_RESP_EXOKAY;
      resp_delay(extra);
      if (in_reset() || (epoch != my_epoch)) continue;
      vif.bresp  <= tr.resp;
      vif.bvalid <= 1'b1;
      forever begin
        @(posedge vif.aclk);
        if (in_reset() || (epoch != my_epoch)) break;
        if (vif.bready === 1'b1) break;
        // Fault L3: drop BVALID for one cycle while the master stalls.
        @(negedge vif.aclk);
        if (fault_now(AXI4L_FAULT_B_DROP)) begin
          vif.bvalid <= 1'b0;
          @(negedge vif.aclk);
          vif.bvalid <= 1'b1;
        end
      end
      if (in_reset() || (epoch != my_epoch)) continue;
      @(negedge vif.aclk);
      vif.bvalid <= 1'b0;
    end
  endtask

  task r_respond();
    addr_beat_t a;
    item_t tr;
    int unsigned extra;
    int unsigned my_epoch;
    forever begin
      @(negedge vif.aclk);
      if (in_reset() || (ar_fifo.size() == 0)) continue;
      my_epoch = epoch;
      a = ar_fifo.pop_front();
      tr = item_t::type_id::create("slv_rd");
      tr.write = 1'b0;
      tr.addr  = a.addr;
      tr.prot  = a.prot;
      tr.resp  = decode(a.addr);
      tr.rdata = (tr.resp == AXI4L_RESP_OKAY) ? peek(a.addr) : '0;
      extra = 0;
      `uvm_do_callbacks(this_t, cb_t, pre_respond(this, tr, extra))
      if (tr.resp != AXI4L_RESP_OKAY) n_err++;
      n_rd++;
      resp_delay(extra);
      if (in_reset() || (epoch != my_epoch)) continue;
      vif.rdata  <= tr.rdata;
      vif.rresp  <= tr.resp;
      vif.rvalid <= 1'b1;
      forever begin
        @(posedge vif.aclk);
        if (in_reset() || (epoch != my_epoch)) break;
        if (vif.rready === 1'b1) break;
        @(negedge vif.aclk);
        // Faults L5 and L8: one cycle of changed or unknown RDATA.
        if (fault_now(AXI4L_FAULT_R_CHANGE)) begin
          vif.rdata <= ~tr.rdata;
          @(negedge vif.aclk);
          vif.rdata <= tr.rdata;
        end
        if (fault_now(AXI4L_FAULT_X_RDATA)) begin
          vif.rdata <= 'x;
          @(negedge vif.aclk);
          vif.rdata <= tr.rdata;
        end
      end
      if (in_reset() || (epoch != my_epoch)) continue;
      @(negedge vif.aclk);
      vif.rvalid <= 1'b0;
    end
  endtask

  // Faults L10/L11: a response nobody asked for, fault_delay cycles after
  // reset while the slave is idle.
  task unsolicited();
    bit is_b;
    if (!((cfg.fault == AXI4L_FAULT_B_UNSOLICITED) || (cfg.fault == AXI4L_FAULT_R_UNSOLICITED))) return;
    is_b = (cfg.fault == AXI4L_FAULT_B_UNSOLICITED);
    while (in_reset()) @(posedge vif.aclk);
    repeat (cfg.fault_delay) @(posedge vif.aclk);
    forever begin
      @(negedge vif.aclk);
      // Nothing may be outstanding on the bus, by the interface's own count:
      // a request accepted this cycle may not be in this driver's queue yet,
      // and a response to it would then be legal, not unsolicited.
      if (is_b && (vif.bvalid !== 1'b1) && (aw_fifo.size() == 0) && (w_fifo.size() == 0) &&
          (vif.awvalid !== 1'b1) && (vif.wvalid !== 1'b1) &&
          (vif.kvips_axi4l_b_cnt == vif.kvips_axi4l_aw_cnt) && (vif.kvips_axi4l_b_cnt == vif.kvips_axi4l_w_cnt)) break;
      if (!is_b && (vif.rvalid !== 1'b1) && (ar_fifo.size() == 0) &&
          (vif.arvalid !== 1'b1) &&
          (vif.kvips_axi4l_r_cnt == vif.kvips_axi4l_ar_cnt)) break;
    end
    void'(fault_now(cfg.fault));
    if (is_b) begin
      vif.bresp  <= AXI4L_RESP_OKAY;
      vif.bvalid <= 1'b1;
      do @(posedge vif.aclk); while (vif.bready !== 1'b1);
      @(negedge vif.aclk);
      vif.bvalid <= 1'b0;
    end else begin
      vif.rdata  <= '0;
      vif.rresp  <= AXI4L_RESP_OKAY;
      vif.rvalid <= 1'b1;
      do @(posedge vif.aclk); while (vif.rready !== 1'b1);
      @(negedge vif.aclk);
      vif.rvalid <= 1'b0;
    end
  endtask

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info(RID, $sformatf("slave summary: wr=%0d rd=%0d err_resp=%0d", n_wr, n_rd, n_err), UVM_LOW)
  endfunction

endclass

`endif // KVIPS_AXI4_LITE_SLAVE_DRIVER_SVH
