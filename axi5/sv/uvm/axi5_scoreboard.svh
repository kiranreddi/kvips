//------------------------------------------------------------------------------
// AXI5 Scoreboard
//------------------------------------------------------------------------------
// Validates read data against expected contents derived from observed writes.
//
// Default behavior:
// - Tracks a simple byte-addressed memory image from completed write transactions
// - On completed read transactions, reconstructs expected data and compares beat-wise
//
// AXI5:
// - Atomics (A6.4): the original value an AtomicLoad/Swap/Compare returns is
//   checked against the image, and the image is updated with the atomic's
//   result.  This model is written separately from the slave's (byte-wise
//   arithmetic here, word arithmetic there) so a mistake in one shows up as a
//   mismatch instead of being shared.
// - Poison (A16.1), with check_poison set: a 64-bit granule a write fully
//   covers takes the write's WPOISON; a partly written granule keeps its
//   poison; an atomic with any WPOISON bit poisons its target.  RPOISON is
//   checked for granules that hold valid read bytes (bits for other lanes may
//   be anything, A16.1).
//
// Runtime switches (plusargs):
// - Disable scoreboard: +KVIPS_AXI5_SB_OFF
// - Warn on reads of unwritten bytes: +KVIPS_AXI5_SB_WARN_UNINIT
//------------------------------------------------------------------------------

`ifndef KVIPS_AXI5_SCOREBOARD_SVH
`define KVIPS_AXI5_SCOREBOARD_SVH

class axi5_scoreboard #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_subscriber #(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W));

  localparam string RID = "AXI5_SCB";

  localparam int STRB_W = DATA_W/8;
  localparam int POISON_W = (DATA_W + 63) / 64;

  bit enable = 1'b1;
  bit warn_uninit = 1'b0;
  bit check_poison = 1'b0;

  // Poisoned granules (address / 8) in the expected image.
  bit exp_poison[longint unsigned];
  longint unsigned sum_atomics;
  longint unsigned sum_atomic_mismatch;
  longint unsigned sum_poison_mismatch;

  // Byte-addressed expected memory image.
  byte unsigned exp_mem[longint unsigned];
  bit           exp_mem_valid[longint unsigned];

  // Summary counters (always-on; even if enable=0 we still count observed txns).
  longint unsigned sum_wr_txns;
  longint unsigned sum_wr_err_txns;
  longint unsigned sum_rd_txns;
  longint unsigned sum_rd_uninit_beats;
  longint unsigned sum_rd_mismatch_beats;

  `uvm_component_param_utils(axi5_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W))

  function new(string name, uvm_component parent);
    super.new(name, parent);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    if ($test$plusargs("KVIPS_AXI5_SB_OFF")) enable = 1'b0;
    if ($test$plusargs("KVIPS_AXI5_SB_WARN_UNINIT")) warn_uninit = 1'b1;
    // Optional per-instance overrides (useful for targeted tests).
    void'(uvm_config_db#(bit)::get(this, "", "enable", enable));
    void'(uvm_config_db#(bit)::get(this, "", "warn_uninit", warn_uninit));
    void'(uvm_config_db#(bit)::get(this, "", "check_poison", check_poison));
    sum_atomics = 0;
    sum_atomic_mismatch = 0;
    sum_poison_mismatch = 0;

    sum_wr_txns = 0;
    sum_wr_err_txns = 0;
    sum_rd_txns = 0;
    sum_rd_uninit_beats = 0;
    sum_rd_mismatch_beats = 0;
  endfunction

  function automatic void get_summary(
    output bit enabled,
    output longint unsigned wr_txns,
    output longint unsigned wr_err_txns,
    output longint unsigned rd_txns,
    output longint unsigned rd_uninit_beats,
    output longint unsigned rd_mismatch_beats
  );
    enabled = enable;
    wr_txns = sum_wr_txns;
    wr_err_txns = sum_wr_err_txns;
    rd_txns = sum_rd_txns;
    rd_uninit_beats = sum_rd_uninit_beats;
    rd_mismatch_beats = sum_rd_mismatch_beats;
  endfunction

  function automatic longint unsigned to_addr_u(logic [ADDR_W-1:0] a);
    return longint'(a);
  endfunction

  function automatic void apply_write_beat(
    longint unsigned base_addr,
    logic [DATA_W-1:0] data,
    logic [STRB_W-1:0] strb
  );
    longint unsigned aligned;
    longint unsigned stride;
    stride = longint'(STRB_W);
    aligned = (base_addr / stride) * stride;
    for (int unsigned b = 0; b < STRB_W; b++) begin
      if (strb[b]) begin
        exp_mem[aligned + longint'(b)] = data[8*b +: 8];
        exp_mem_valid[aligned + longint'(b)] = 1'b1;
      end
    end
  endfunction

  function automatic logic [DATA_W-1:0] build_expected_beat(longint unsigned base_addr, output bit any_uninit);
    logic [DATA_W-1:0] exp;
    longint unsigned aligned;
    longint unsigned stride;
    any_uninit = 1'b0;
    exp = '0;
    stride = longint'(STRB_W);
    aligned = (base_addr / stride) * stride;
    for (int unsigned b = 0; b < STRB_W; b++) begin
      if (exp_mem_valid.exists(aligned + longint'(b)) && exp_mem_valid[aligned + longint'(b)]) begin
        exp[8*b +: 8] = exp_mem[aligned + longint'(b)];
      end else begin
        // Matches default slave mem init (0). Optionally warn for visibility.
        any_uninit = 1'b1;
        exp[8*b +: 8] = 8'h00;
      end
    end
    return exp;
  endfunction

  function automatic byte unsigned img(longint unsigned a);
    if (exp_mem_valid.exists(a) && exp_mem_valid[a]) return exp_mem[a];
    return 8'h00;
  endfunction

  function automatic bit img_poison(longint unsigned a);
    return exp_poison.exists(a >> 3) && exp_poison[a >> 3];
  endfunction

  // Granule poison for one write transaction (see the header).
  function automatic void apply_write_poison(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) t);
    byte unsigned covered[longint unsigned];
    bit           pz[longint unsigned];
    int unsigned  beats;
    beats = t.num_beats();
    for (int unsigned i = 0; i < beats; i++) begin
      longint unsigned base;
      logic [STRB_W-1:0] strb;
      base = (axi5_beat_addr(to_addr_u(t.addr), int'(t.size), int'(t.len), t.burst, i) / STRB_W) * STRB_W;
      strb = (t.strb.size() == beats) ? t.strb[i] : '1;
      for (int unsigned b = 0; b < STRB_W; b++) begin
        longint unsigned g;
        if (!strb[b]) continue;
        g = (base + b) >> 3;
        if (!covered.exists(g)) begin
          covered[g] = 8'h00;
          pz[g] = 1'b0;
        end
        covered[g] |= 8'(1 << ((base + b) & 7));
        if ((i < t.poison.size()) && t.poison[i][b / 8]) pz[g] = 1'b1;
      end
    end
    foreach (covered[g]) begin
      if (covered[g] == 8'hff) exp_poison[g] = pz[g];
      else if (pz[g])        exp_poison[g] = 1'b1;
    end
  endfunction

  // RPOISON check for one beat: bits whose lanes hold valid bytes only.
  function automatic void check_beat_poison(longint unsigned beat_addr, int unsigned nbytes,
                                            logic [POISON_W-1:0] got, string what);
    longint unsigned bus_base;
    bus_base = (beat_addr / STRB_W) * STRB_W;
    for (int unsigned p = 0; p < POISON_W; p++) begin
      longint unsigned lo, hi;
      bit used;
      lo = bus_base + 8 * p;
      hi = lo + 7;
      used = (beat_addr <= hi) && ((beat_addr + nbytes - 1) >= lo);
      if (used && (got[p] !== img_poison(lo))) begin
        sum_poison_mismatch++;
        `uvm_error(RID, $sformatf("POISON MISMATCH %s addr=0x%0h bit %0d: expected %0d, got %0d",
                                  what, lo, p, img_poison(lo), got[p]))
      end
    end
  endfunction

  // Reference model for one atomic (A6.4).  Byte arrays throughout: o is the
  // original value, v the operand, r the result, all lowest address first.
  function automatic void check_atomic(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) t);
    axi5_atomic_kind_e k;
    longint unsigned total, n, base, offs, a0;
    byte unsigned outb[];
    byte unsigned o[], v[], c[], r[];
    bit write_it, any_wpoison, err;
    k = axi5_atop_kind(t.atop);
    total = axi5_atomic_out_bytes(int'(t.size), int'(t.len));
    base  = (to_addr_u(t.addr) / total) * total;
    a0    = to_addr_u(t.addr);
    offs  = a0 - base;
    n     = (k == AXI5_ATOMIC_COMPARE) ? (total >> 1) : total;
    sum_atomics++;
    err = (t.bresp inside {AXI5_RESP_SLVERR, AXI5_RESP_DECERR});
    foreach (t.atomic_rresp[i]) if (t.atomic_rresp[i] inside {AXI5_RESP_SLVERR, AXI5_RESP_DECERR}) err = 1'b1;
    if (err) begin
      sum_wr_err_txns++;
      return;
    end
    // Outbound bytes in container order.
    outb = new[total];
    any_wpoison = 1'b0;
    foreach (outb[j]) begin
      int unsigned bt, ln;
      bt = (t.len == 0) ? 0 : (j / STRB_W);
      ln = (t.len == 0) ? int'(base % STRB_W) + j : (j % STRB_W);
      outb[j] = t.data[bt][8*ln +: 8];
      if ((bt < t.poison.size()) && t.poison[bt][ln / 8]) any_wpoison = 1'b1;
    end
    o = new[n]; v = new[n]; c = new[n]; r = new[n];
    foreach (o[j]) o[j] = img(a0 + j);
    if (k == AXI5_ATOMIC_COMPARE) begin
      foreach (c[j]) c[j] = outb[offs + j];
      foreach (v[j]) v[j] = outb[(offs + n + j) % total];
    end else begin
      foreach (v[j]) v[j] = outb[j];
    end
    write_it = 1'b1;
    case (k)
      AXI5_ATOMIC_SWAP: r = v;
      AXI5_ATOMIC_COMPARE: begin
        r = v;
        foreach (o[j]) if (o[j] != c[j]) write_it = 1'b0;
      end
      default: begin
        bit be;
        int unsigned msb, step;
        be = t.atop[3];
        msb = be ? 0 : int'(n - 1);          // index of the most significant byte
        case (axi5_atomic_op_e'(t.atop[2:0]))
          AXI5_AOP_CLR: foreach (r[j]) r[j] = o[j] & ~v[j];
          AXI5_AOP_EOR: foreach (r[j]) r[j] = o[j] ^ v[j];
          AXI5_AOP_SET: foreach (r[j]) r[j] = o[j] | v[j];
          AXI5_AOP_ADD: begin
            int unsigned carry;
            carry = 0;
            for (int unsigned i = 0; i < n; i++) begin   // least significant byte first
              int unsigned j, sum;
              j = be ? int'(n - 1 - i) : i;
              sum = int'(o[j]) + int'(v[j]) + carry;
              r[j] = 8'(sum);
              carry = sum >> 8;
            end
          end
          default: begin   // SMAX SMIN UMAX UMIN: compare from the most significant byte
            int cmp;   // -1: o < v, 0: equal, 1: o > v
            bit signed_op, want_max;
            signed_op = (t.atop[2:0] inside {AXI5_AOP_SMAX, AXI5_AOP_SMIN});
            want_max  = (t.atop[2:0] inside {AXI5_AOP_SMAX, AXI5_AOP_UMAX});
            cmp = 0;
            for (int unsigned i = 0; (i < n) && (cmp == 0); i++) begin
              int unsigned j;
              int ob, vb;
              j = be ? i : int'(n - 1 - i);
              ob = int'(o[j]);
              vb = int'(v[j]);
              if (signed_op && (i == 0)) begin
                if (ob > 127) ob -= 256;
                if (vb > 127) vb -= 256;
              end
              if (ob < vb) cmp = -1;
              else if (ob > vb) cmp = 1;
            end
            if (want_max) r = (cmp >= 0) ? o : v;
            else          r = (cmp <= 0) ? o : v;
          end
        endcase
      end
    endcase
    // The original value on R, on the lanes of an n-byte read at AWADDR.
    if (axi5_atop_has_rdata(t.atop)) begin
      foreach (o[j]) begin
        int unsigned bt, ln;
        bt = (n <= STRB_W) ? 0 : (j / STRB_W);
        ln = int'((a0 + j) % STRB_W);
        if (bt >= t.atomic_rdata.size()) begin
          sum_atomic_mismatch++;
          `uvm_error(RID, $sformatf("ATOMIC %s addr=0x%0h: no read beat %0d", axi5_atop_name(t.atop), a0, bt))
          break;
        end
        if (t.atomic_rdata[bt][8*ln +: 8] !== o[j]) begin
          sum_atomic_mismatch++;
          `uvm_error(RID, $sformatf("ATOMIC %s addr=0x%0h byte %0d: original 0x%02h expected, 0x%02h returned",
                                    axi5_atop_name(t.atop), a0, j, o[j], t.atomic_rdata[bt][8*ln +: 8]))
        end
      end
      if (check_poison)
        for (int unsigned bt = 0; bt < t.atomic_rdata.size(); bt++)
          check_beat_poison(a0 + bt * STRB_W, (n <= STRB_W) ? int'(n) : STRB_W, t.atomic_rpoison[bt], "atomic read");
    end
    if (write_it) begin
      foreach (r[j]) begin
        exp_mem[a0 + j] = r[j];
        exp_mem_valid[a0 + j] = 1'b1;
      end
      if (any_wpoison) foreach (r[j]) exp_poison[(a0 + j) >> 3] = 1'b1;
    end
  endfunction

  virtual function void write(axi5_item#(ADDR_W, DATA_W, ID_W, USER_W) t);
    if (t == null) return;

    // Reset-aborted requests never completed on an AXI response channel and
    // therefore must not mutate the scoreboard's architectural model.
    if (t.reset_aborted || t.timeout_aborted) return;

    t.allocate_payload();

    if (t.is_write) begin
      int unsigned beats;
      beats = t.num_beats();
      sum_wr_txns++;

      // Do not model memory updates for transactions that did not complete
      // successfully (error response), or for failed exclusive writes (LOCK=1
      // but BRESP != EXOKAY in our slave model).
      if ((t.bresp == AXI5_RESP_SLVERR) || (t.bresp == AXI5_RESP_DECERR)) begin
        sum_wr_err_txns++;
        return;
      end
      if (t.lock && (t.bresp != AXI5_RESP_EXOKAY)) begin
        sum_wr_err_txns++;
        return;
      end
      if (!enable) return;
      if (t.is_atomic()) begin
        check_atomic(t);
        return;
      end
      apply_write_poison(t);

      for (int unsigned i = 0; i < beats; i++) begin
        longint unsigned base = axi5_beat_addr(to_addr_u(t.addr), int'(t.size), int'(t.len), t.burst, i);
        logic [STRB_W-1:0] strb = (t.strb.size() == beats) ? t.strb[i] : '1;
        apply_write_beat(base, t.data[i], strb);
      end
    end else begin
      int unsigned beats;
      beats = t.num_beats();
      sum_rd_txns++;
      if (!enable) return;
      for (int unsigned i = 0; i < beats; i++) begin
        bit any_uninit;
        longint unsigned base;
        logic [DATA_W-1:0] exp;

        if ((t.rresp.size() == beats) && ((t.rresp[i] == AXI5_RESP_SLVERR) || (t.rresp[i] == AXI5_RESP_DECERR))) begin
          continue;
        end

        base = axi5_beat_addr(to_addr_u(t.addr), int'(t.size), int'(t.len), t.burst, i);
        exp  = build_expected_beat(base, any_uninit);
        if (any_uninit) begin
          sum_rd_uninit_beats++;
          if (warn_uninit) begin
            `uvm_warning(RID, $sformatf("Read touches unwritten bytes at addr=0x%0h (treated as 0)", base))
          end
        end
        if (t.data[i] !== exp) begin
          sum_rd_mismatch_beats++;
          `uvm_error(RID,
            $sformatf("READ MISMATCH addr=0x%0h beat=%0d exp=0x%0h got=0x%0h", base, i, exp, t.data[i]))
        end
        if (check_poison && (i < t.poison.size()))
          check_beat_poison(base, axi5_size_to_bytes(int'(t.size)) - int'(base % axi5_size_to_bytes(int'(t.size))),
                            t.poison[i], "read");
      end
    end
  endfunction

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info(RID,
      $sformatf("AXI5 SB summary: enable=%0d wr_txns=%0d wr_err=%0d rd_txns=%0d rd_mismatch_beats=%0d rd_uninit_warn_beats=%0d atomics=%0d atomic_mismatch=%0d poison_mismatch=%0d",
        enable, sum_wr_txns, sum_wr_err_txns, sum_rd_txns, sum_rd_mismatch_beats, sum_rd_uninit_beats,
        sum_atomics, sum_atomic_mismatch, sum_poison_mismatch),
      UVM_LOW)
  endfunction

endclass

`endif // KVIPS_AXI5_SCOREBOARD_SVH
