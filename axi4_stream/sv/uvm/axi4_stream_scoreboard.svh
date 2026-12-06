//------------------------------------------------------------------------------
// AXI4-Stream scoreboard
//------------------------------------------------------------------------------
// Two inputs: expected packets (from a master driver's sent_ap, or from a
// monitor on the input side of a DUT) and actual packets (from a monitor on
// the output side).  Packets are matched in order per TID/TDEST stream.
//
// compare_beats = 1 also checks the transfer layout (TKEEP, TSTRB, TUSER per
// transfer), for paths that do not repack, such as a FIFO or a direct link.
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_STREAM_SCOREBOARD_SVH
`define KVIPS_AXI4_STREAM_SCOREBOARD_SVH

`uvm_analysis_imp_decl(_axis_exp)
`uvm_analysis_imp_decl(_axis_act)

class axi4_stream_scoreboard #(
  int DATA_W = 32,
  int ID_W   = 4,
  int DEST_W = 4,
  int USER_W = 4
) extends uvm_component;

  localparam string RID = "AXIS_SCB";

  typedef axi4_stream_item#(DATA_W, ID_W, DEST_W, USER_W) item_t;
  typedef axi4_stream_scoreboard#(DATA_W, ID_W, DEST_W, USER_W) this_t;

  uvm_analysis_imp_axis_exp #(item_t, this_t) exp_export;
  uvm_analysis_imp_axis_act #(item_t, this_t) act_export;

  bit enable = 1'b1;
  bit compare_beats = 1'b1;

  // Either side may arrive first (a driver and a monitor on the same wires
  // report the same edge), so both sides queue and match each other.
  item_t exp_q[int unsigned][$];
  item_t act_q[int unsigned][$];
  longint unsigned n_exp, n_act, n_match, n_mismatch;

  `uvm_component_param_utils(axi4_stream_scoreboard#(DATA_W, ID_W, DEST_W, USER_W))

  function new(string name, uvm_component parent);
    super.new(name, parent);
    exp_export = new("exp_export", this);
    act_export = new("act_export", this);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if ($test$plusargs("KVIPS_AXIS_SB_OFF")) enable = 1'b0;
    void'(uvm_config_db#(bit)::get(this, "", "enable", enable));
    void'(uvm_config_db#(bit)::get(this, "", "compare_beats", compare_beats));
  endfunction

  function int unsigned key_of(item_t t);
    return (int'(t.id) << DEST_W) | int'(t.dest);
  endfunction

  function void write_axis_exp(item_t t);
    int unsigned k;
    n_exp++;
    if (!enable) return;
    k = key_of(t);
    if (act_q.exists(k) && (act_q[k].size() != 0)) compare(t, act_q[k].pop_front());
    else exp_q[k].push_back(t);
  endfunction

  function void write_axis_act(item_t t);
    int unsigned k;
    n_act++;
    if (!enable) return;
    k = key_of(t);
    if (exp_q.exists(k) && (exp_q[k].size() != 0)) compare(exp_q[k].pop_front(), t);
    else act_q[k].push_back(t);
  endfunction

  function void compare(item_t e, item_t t);
    string why;
    if (!e.same_as(t, why)) begin
      n_mismatch++;
      `uvm_error(RID, $sformatf("packet mismatch on id=%0d dest=%0d: %s", t.id, t.dest, why))
      return;
    end
    if (compare_beats && !same_layout(e, t, why)) begin
      n_mismatch++;
      `uvm_error(RID, $sformatf("transfer layout mismatch on id=%0d dest=%0d: %s", t.id, t.dest, why))
      return;
    end
    n_match++;
  endfunction

  // Forget everything in flight (after a reset that empties the path).
  function void flush();
    exp_q.delete();
    act_q.delete();
  endfunction

  function bit same_layout(item_t e, item_t a, output string why);
    why = "";
    if (e.keep.size() != a.keep.size()) begin
      why = $sformatf("%0d vs %0d transfers", e.keep.size(), a.keep.size());
      return 0;
    end
    foreach (e.keep[i]) begin
      logic [USER_W-1:0] eu, au;
      if ((e.keep[i] !== a.keep[i]) || (e.strb[i] !== a.strb[i])) begin
        why = $sformatf("transfer %0d keep/strb 0x%0h/0x%0h vs 0x%0h/0x%0h", i, e.keep[i], e.strb[i], a.keep[i], a.strb[i]);
        return 0;
      end
      eu = (i < e.user.size()) ? e.user[i] : '0;
      au = (i < a.user.size()) ? a.user[i] : '0;
      if (eu !== au) begin
        why = $sformatf("transfer %0d tuser 0x%0h vs 0x%0h", i, eu, au);
        return 0;
      end
    end
    return 1;
  endfunction

  // Packets waiting for their other half.
  function int unsigned n_pending_exp();
    int unsigned n;
    n = 0;
    foreach (exp_q[k]) n += exp_q[k].size();
    return n;
  endfunction

  function int unsigned n_pending_act();
    int unsigned n;
    n = 0;
    foreach (act_q[k]) n += act_q[k].size();
    return n;
  endfunction

  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (!enable) return;
    if (n_pending_exp() != 0) `uvm_error(RID, $sformatf("%0d expected packets never arrived", n_pending_exp()))
    if (n_pending_act() != 0) `uvm_error(RID, $sformatf("%0d packets arrived that nobody sent", n_pending_act()))
  endfunction

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info(RID, $sformatf("scoreboard: enable=%0d expected=%0d actual=%0d matched=%0d mismatch=%0d",
                             enable, n_exp, n_act, n_match, n_mismatch), UVM_LOW)
  endfunction

endclass

`endif // KVIPS_AXI4_STREAM_SCOREBOARD_SVH
