//------------------------------------------------------------------------------
// AXI4-Lite scoreboard
//------------------------------------------------------------------------------
// Byte-accurate memory model fed from the monitor.  OKAY writes update the
// model through WSTRB; error writes leave it alone (the KVIPS slave and the
// example DUT both drop them).  OKAY reads are compared against the model;
// error reads are only counted.
//
// Controls: config_db bit "enable" (or +KVIPS_AXI4L_SB_OFF), and
// "check_unwritten": compare never-written bytes against "unwritten_value"
// (on by default) or skip them.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_LITE_SCOREBOARD_SVH
`define KVIPS_AXI4_LITE_SCOREBOARD_SVH

class axi4_lite_scoreboard #(
  int ADDR_W = 32,
  int DATA_W = 32
) extends uvm_subscriber #(axi4_lite_item#(ADDR_W, DATA_W));

  localparam int    STRB_W = DATA_W / 8;
  localparam string RID    = "AXI4L_SCB";

  bit                enable = 1'b1;
  bit                check_unwritten = 1'b1;
  logic [DATA_W-1:0] unwritten_value = '0;

  logic [7:0] model[longint unsigned]; // byte address -> byte

  longint unsigned n_wr, n_rd, n_err, n_checked, n_mismatch;

  `uvm_component_param_utils(axi4_lite_scoreboard#(ADDR_W, DATA_W))

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if ($test$plusargs("KVIPS_AXI4L_SB_OFF")) enable = 1'b0;
    void'(uvm_config_db#(bit)::get(this, "", "enable", enable));
    void'(uvm_config_db#(bit)::get(this, "", "check_unwritten", check_unwritten));
  endfunction

  function void write(axi4_lite_item#(ADDR_W, DATA_W) t);
    longint unsigned base;
    logic [DATA_W-1:0] exp;
    logic [DATA_W-1:0] mask;
    bit known;
    if (t.write) n_wr++; else n_rd++;
    if (t.resp != AXI4L_RESP_OKAY) begin
      n_err++;
      return;
    end
    if (!enable) return;
    base = (longint'(t.addr) / STRB_W) * STRB_W;
    if (t.write) begin
      for (int b = 0; b < STRB_W; b++)
        if (t.strb[b]) model[base + b] = t.wdata[b*8 +: 8];
      return;
    end
    known = 1'b0;
    mask  = '0;
    for (int b = 0; b < STRB_W; b++) begin
      if (model.exists(base + b)) begin
        exp[b*8 +: 8]  = model[base + b];
        mask[b*8 +: 8] = 8'hFF;
        known = 1'b1;
      end else begin
        exp[b*8 +: 8] = unwritten_value[b*8 +: 8];
        if (check_unwritten) mask[b*8 +: 8] = 8'hFF;
      end
    end
    if (mask == '0) return;
    n_checked++;
    if ((t.rdata & mask) !== (exp & mask)) begin
      n_mismatch++;
      `uvm_error(RID, $sformatf("read mismatch at 0x%0h: expected 0x%0h, got 0x%0h (checked bits 0x%0h)",
                                t.addr, exp, t.rdata, mask))
    end
  endfunction

  // Forget everything (call after a reset if the memory behind the bus
  // clears on reset).
  function void flush();
    model.delete();
  endfunction

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info(RID, $sformatf("scoreboard: enable=%0d wr=%0d rd=%0d err_resp=%0d checked=%0d mismatch=%0d",
                             enable, n_wr, n_rd, n_err, n_checked, n_mismatch), UVM_LOW)
  endfunction

endclass

`endif // KVIPS_AXI4_LITE_SCOREBOARD_SVH
