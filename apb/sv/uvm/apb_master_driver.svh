//------------------------------------------------------------------------------
// APB Master Driver
//------------------------------------------------------------------------------
`ifndef KVIPS_APB_MASTER_DRIVER_SVH
`define KVIPS_APB_MASTER_DRIVER_SVH

class apb_master_driver #(
  int ADDR_W = 32,
  int DATA_W = 32,
  int NSEL   = 1
) extends uvm_driver #(apb_item#(ADDR_W, DATA_W));

  localparam int STRB_W = (DATA_W/8);
  localparam string RID = "APB_MDRV";

  typedef virtual apb_if #(ADDR_W, DATA_W, NSEL) apb_vif_t;
  apb_cfg#(ADDR_W, DATA_W, NSEL) cfg;
  apb_vif_t vif;

`ifdef VERILATOR
  `define APB_M_CB vif
  `define APB_M_EVT @(posedge vif.PCLK)
`else
  `define APB_M_CB vif.cb_m
  `define APB_M_EVT @(vif.cb_m)
`endif

  bit fault_fired;
  bit psel_open;   // continuous mode: PSEL still high after the last transfer

  typedef apb_master_driver#(ADDR_W, DATA_W, NSEL) this_t;
  typedef apb_master_cb#(ADDR_W, DATA_W) cb_t;

  `uvm_component_param_utils(apb_master_driver#(ADDR_W, DATA_W, NSEL))
  `uvm_register_cb(this_t, cb_t)

  function bit fault_now(apb_fault_e f);
    if ((cfg.fault != f) || fault_fired) return 1'b0;
    fault_fired = 1'b1;
    `uvm_info(RID, $sformatf("injecting fault %s", f.name()), UVM_LOW)
    return 1'b1;
  endfunction

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if (!uvm_config_db#(apb_cfg#(ADDR_W, DATA_W, NSEL))::get(this, "", "cfg", cfg)) begin
      `uvm_fatal(RID, "Missing cfg in config DB (key: cfg)")
    end
    vif = cfg.vif;
`ifndef VERILATOR
    if (vif == null) `uvm_fatal(RID, "cfg.vif is null")
`endif
    cfg.apply_plusargs();
  endfunction

  task automatic drive_idle();
    vif.PSEL    <= '0;
    vif.PENABLE <= 1'b0;
    vif.PWRITE  <= 1'b0;
    vif.PADDR   <= '0;
    vif.PWDATA  <= '0;
    vif.PPROT   <= 3'b000;
    vif.PSTRB   <= '0;
    vif.PWAKEUP <= 1'b0;
    vif.PAUSER  <= '0;
    vif.PWUSER  <= '0;
  endtask

  task automatic wait_reset_release();
    drive_idle();
    while (vif.PRESETn !== 1'b1) `APB_M_EVT;
    `APB_M_EVT;
  endtask

  function automatic logic [2:0] choose_pprot(apb_item#(ADDR_W, DATA_W) tr);
    logic [2:0] v;
    if (!cfg.is_apb4()) return 3'b000;
    v = cfg.default_pprot;
    if (cfg.randomize_pprot) v = $urandom_range(0, 7);
    if (tr.prot !== 'x) v = tr.prot;
    return v;
  endfunction

  function automatic logic [STRB_W-1:0] choose_pstrb(apb_item#(ADDR_W, DATA_W) tr);
    logic [STRB_W-1:0] v;
    v = '1;
    if (!cfg.is_apb4()) return v;
    v = cfg.default_pstrb;
    if (cfg.randomize_pstrb) v = $urandom_range(0, (1 << STRB_W) - 1);
    if (tr.strb !== 'x) v = tr.strb;
    return v;
  endfunction

  task automatic do_transfer(apb_item#(ADDR_W, DATA_W) tr);
    int unsigned wait_c;
    logic [NSEL-1:0] sel;
    logic [2:0] pprot_v;
    logic [STRB_W-1:0] pstrb_v;
    sel = '0;
    if (cfg.sel_index < NSEL) sel[cfg.sel_index] = 1'b1;
    else sel[0] = 1'b1;

    pprot_v = choose_pprot(tr);
    // APB4: write strobes stay low during a read.
    pstrb_v = tr.write ? choose_pstrb(tr) : '0;
    if (tr.write && fault_now(APB_FAULT_ZERO_STRB_WRITE)) pstrb_v = '0;
    tr.prot = pprot_v;
    tr.strb = pstrb_v;

    // Fault P1: one cycle of PENABLE without PSEL before the transfer.
    if (fault_now(APB_FAULT_PENABLE_NO_PSEL)) begin
      vif.PSEL    <= '0;
      vif.PENABLE <= 1'b1;
      `APB_M_EVT;
      vif.PENABLE <= 1'b0;
      `APB_M_EVT;
    end

    // APB5: raise PWAKEUP wakeup_lead_cycles before PSEL (unless it is still
    // high from the previous transfer).  Fault P13 leaves it low instead.
    if (cfg.is_apb5()) begin
      if (fault_now(APB_FAULT_WAKEUP_LOW)) begin
        vif.PWAKEUP <= 1'b0;
      end else if (vif.PWAKEUP !== 1'b1) begin
        vif.PWAKEUP <= 1'b1;
        repeat (cfg.wakeup_lead_cycles) `APB_M_EVT;
      end else begin
        vif.PWAKEUP <= 1'b1;
      end
    end

    // SETUP phase
    vif.PAUSER  <= cfg.is_apb5() ? tr.auser : '0;
    vif.PWUSER  <= (cfg.is_apb5() && tr.write) ? tr.wuser : '0;
    vif.PADDR   <= tr.addr;
    vif.PWRITE  <= tr.write;
    vif.PWDATA  <= tr.wdata;
    vif.PSEL    <= sel;
    vif.PENABLE <= 1'b0;
    vif.PPROT   <= pprot_v;
    vif.PSTRB   <= pstrb_v;
    if (!tr.write && fault_now(APB_FAULT_PSTRB_ON_READ)) vif.PSTRB <= '1;
    if (fault_now(APB_FAULT_X_CTRL)) vif.PWRITE <= 1'bx;
    if (fault_now(APB_FAULT_X_PPROT)) vif.PPROT <= 3'bxxx;
    if ((NSEL > 1) && fault_now(APB_FAULT_MULTI_PSEL)) vif.PSEL <= sel | (sel << 1) | 1;
    // Fault P2: no SETUP cycle, straight to ACCESS.
    if (fault_now(APB_FAULT_SKIP_SETUP)) begin
      vif.PENABLE <= 1'b1;
    end else begin
      `APB_M_EVT;
      // Fault P3: PSEL dropped after SETUP, then the SETUP is repeated.
      if (fault_now(APB_FAULT_SETUP_ABORT)) begin
        vif.PSEL <= '0;
        `APB_M_EVT;
        vif.PSEL <= sel;
        `APB_M_EVT;
      end
      // ENABLE phase
      vif.PENABLE <= 1'b1;
      vif.PWRITE  <= tr.write;
      vif.PPROT   <= pprot_v;
      vif.PSEL    <= sel;
      // Fault P5: PWDATA changes on the way into ACCESS.
      if (fault_now(APB_FAULT_SETUP_CHANGE)) vif.PWDATA <= ~tr.wdata;
      // Fault P14 (APB5): PAUSER changes on the way into ACCESS.
      if (cfg.is_apb5() && fault_now(APB_FAULT_AUSER_CHANGE)) vif.PAUSER <= ~tr.auser;
    end
    // Advance into the first ACCESS cycle. APB completes in an ACCESS cycle,
    // not in the same delta-cycle as PENABLE assertion.
    `APB_M_EVT;

    wait_c = 0;
    tr.start_t = $time;
    while (`APB_M_CB.PREADY !== 1'b1) begin
      wait_c++;
      // Fault P4: PADDR changes for one wait state.
      if (fault_now(APB_FAULT_WAIT_CHANGE)) begin
        vif.PADDR <= ~tr.addr;
        `APB_M_EVT;
        vif.PADDR <= tr.addr;
        if (`APB_M_CB.PREADY === 1'b1) break;
        wait_c++;
      end
      `APB_M_EVT;
    end

    // COMPLETE
    tr.wait_cycles = wait_c;
    tr.slverr = (`APB_M_CB.PSLVERR === 1'b1);
    tr.resp   = tr.slverr ? APB_RESP_ERR : APB_RESP_OK;
    if (!tr.write) tr.rdata = `APB_M_CB.PRDATA;
    if (cfg.is_apb5()) begin
      tr.buser = `APB_M_CB.PBUSER;
      if (!tr.write) tr.ruser = `APB_M_CB.PRUSER;
    end
    tr.end_t = $time;

    if (cfg.trace_enable) begin
      `uvm_info(RID,
        $sformatf("%s addr=0x%0h wdata=0x%0h rdata=0x%0h pstrb=0x%0h pprot=0x%0h wait=%0d slverr=%0d",
          tr.write ? "WR" : "RD",
          tr.addr, tr.wdata, tr.rdata, pstrb_v, pprot_v, wait_c, tr.slverr),
        UVM_MEDIUM)
    end

    // Fault P6: PENABLE (and PSEL) held one cycle past completion.
    if (fault_now(APB_FAULT_PENABLE_STUCK)) `APB_M_EVT;

    // Return to SETUP/IDLE for next transfer.
    if (cfg.drop_psel_between) begin
      vif.PSEL    <= '0;
      vif.PENABLE <= 1'b0;
      vif.PWAKEUP <= 1'b0;
      `APB_M_EVT;
    end else begin
      // Continuous mode: PENABLE drops now.  If the next item is ready, its
      // SETUP phase starts on this same edge (PSEL stays high); otherwise
      // run_phase drops PSEL so the bus goes IDLE.
      vif.PENABLE <= 1'b0;
      psel_open = 1'b1;
    end
  endtask

  task run_phase(uvm_phase phase);
    apb_item#(ADDR_W, DATA_W) tr;
    wait_reset_release();

    forever begin
      if (psel_open) begin
        // Continuous mode, straight after a completion edge.
        psel_open = 1'b0;
        seq_item_port.try_next_item(tr);
        if (tr == null) begin
          vif.PSEL <= '0;
          vif.PWAKEUP <= 1'b0;
          `APB_M_EVT;
          seq_item_port.get_next_item(tr);
        end
      end else begin
        seq_item_port.get_next_item(tr);
      end
      if (tr == null) begin
        seq_item_port.item_done();
        continue;
      end

      // Force APB3 semantics.
      if (!cfg.is_apb4()) begin
        tr.prot = 3'b000;
        tr.strb = '1;
      end

      `uvm_do_callbacks(this_t, cb_t, pre_send(this, tr))
      do_transfer(tr);
      `uvm_do_callbacks(this_t, cb_t, post_send(this, tr))
      seq_item_port.item_done();
    end
  endtask

endclass

`undef APB_M_CB
`undef APB_M_EVT

`endif // KVIPS_APB_MASTER_DRIVER_SVH
