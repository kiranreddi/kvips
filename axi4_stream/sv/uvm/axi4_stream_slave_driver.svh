//------------------------------------------------------------------------------
// AXI4-Stream slave (receiver) driver
//------------------------------------------------------------------------------
// Drives TREADY only.  The monitor on the same interface reports what was
// received.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_STREAM_SLAVE_DRIVER_SVH
`define KVIPS_AXI4_STREAM_SLAVE_DRIVER_SVH

class axi4_stream_slave_driver #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_component;

  localparam string RID = "AXIS_SDRV";

  typedef virtual axi4_stream_if #(DATA_W, ID_W, DEST_W, USER_W) vif_t;
  typedef axi4_stream_slave_driver#(DATA_W, ID_W, DEST_W, USER_W) this_t;
  typedef axi4_stream_slave_cb#(DATA_W, ID_W, DEST_W, USER_W) cb_t;

  axi4_stream_cfg#(DATA_W, ID_W, DEST_W, USER_W) cfg;
  vif_t vif;
  bit   fault_fired;
  longint unsigned n_beats;

  `uvm_component_param_utils(axi4_stream_slave_driver#(DATA_W, ID_W, DEST_W, USER_W))
  `uvm_register_cb(this_t, cb_t)

  function new(string name, uvm_component parent);
    super.new(name, parent);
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

  // Callbacks may hold TREADY low on a cycle with TVALID high.
  function bit cb_hold();
    `uvm_do_callbacks_exit_on(this_t, cb_t, hold_ready(this), 1'b1)
    return 1'b0;
  endfunction

  task run_phase(uvm_phase phase);
    int unsigned d;
    bit r;
    vif.tready <= 1'b0;
    forever begin
      @(negedge vif.aclk);
      if (in_reset()) begin
        vif.tready <= 1'b0;
        continue;
      end
      if (cfg.max_ready_delay == 0) begin
        r = (cfg.ready_pct >= 100) ? 1'b1 : ($urandom_range(99, 0) < cfg.ready_pct);
        if (r && (vif.tvalid === 1'b1) && cb_hold()) r = 1'b0;
        // Fault S3: one X cycle on TREADY while data is offered.
        if ((cfg.fault == AXIS_FAULT_X_READY) && !fault_fired && (vif.tvalid === 1'b1)) begin
          fault_fired = 1'b1;
          `uvm_info(RID, "injecting fault AXIS_FAULT_X_READY", UVM_LOW)
          vif.tready <= 1'bx;
          continue;
        end
        vif.tready <= r;
        @(posedge vif.aclk);
        if (!in_reset() && (vif.tvalid === 1'b1) && (vif.tready === 1'b1)) n_beats++;
        continue;
      end
      // Delayed TREADY, one transfer per assertion.
      vif.tready <= 1'b0;
      @(posedge vif.aclk);
      if (in_reset() || (vif.tvalid !== 1'b1)) continue;
      d = pick(cfg.min_ready_delay, cfg.max_ready_delay);
      repeat ((d == 0) ? 1 : d) @(negedge vif.aclk);
      if (in_reset()) continue;
      vif.tready <= 1'b1;
      forever begin
        @(posedge vif.aclk);
        if (in_reset()) break;
        if (vif.tvalid === 1'b1) begin
          n_beats++;
          break;
        end
      end
      @(negedge vif.aclk);
      vif.tready <= 1'b0;
    end
  endtask

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info(RID, $sformatf("slave summary: transfers=%0d", n_beats), UVM_LOW)
  endfunction

endclass

`endif // KVIPS_AXI4_STREAM_SLAVE_DRIVER_SVH
