//------------------------------------------------------------------------------
// axi4_sys_scoreboard: system-level scoreboard for an AXI4 interconnect with N
// managers and M subordinates.
//
// Connect one monitor analysis port per manager port (the manager side of the
// interconnect) with m_in[i].analysis_export, and one per subordinate port with
// s_in[j].analysis_export.  The scoreboard pairs every transaction seen on a
// manager port with the one that came out of the interconnect and checks:
//
//   route     the transaction left through the subordinate its address maps to
//   payload   addr, len, size, burst, lock and the sideband (cache, prot, qos,
//             region) arrive unchanged; write data and strobes arrive
//             unchanged
//   response  the write response and every read beat (data and response)
//             reach the manager unchanged
//   id        the ID towards the subordinate is {manager index, manager ID}
//             when id_extend is on (IDs from different managers never collide)
//   lost      nothing is left unmatched at the end of the test (no dropped or
//             invented transaction)
//   excl      exclusive accesses across managers: a store returns EXOKAY only
//             if its ID still holds a reservation that no other write has
//             overlapped since the exclusive load; otherwise OKAY
//
// Errors are counted per class.  With report_errors = 0 they are only counted
// (negative tests use that and check the counters).
//------------------------------------------------------------------------------
`ifndef KVIPS_AXI4_SYS_SCOREBOARD_SVH
`define KVIPS_AXI4_SYS_SCOREBOARD_SVH

typedef enum int {
  AXI4_SYS_ERR_ROUTE = 0,
  AXI4_SYS_ERR_PAYLOAD,
  AXI4_SYS_ERR_RESP,
  AXI4_SYS_ERR_ID,
  AXI4_SYS_ERR_LOST,
  AXI4_SYS_ERR_EXCL,
  AXI4_SYS_ERR_UNMAPPED,
  AXI4_SYS_ERR_NUM
} axi4_sys_err_e;

class axi4_sys_region extends uvm_object;
  longint unsigned base;
  longint unsigned size;
  int unsigned     sub;     // subordinate index
  function new(string name = "axi4_sys_region"); super.new(name); endfunction
endclass

typedef class axi4_sys_scoreboard;

// An item waiting for its partner on the other side of the interconnect.
class axi4_sys_rec #(int ADDR_W = 32, int DATA_W = 64, int ID_W = 4, int USER_W = 1);
  axi4_item#(ADDR_W, DATA_W, ID_W, USER_W) it;
  int unsigned idx;
endclass

// One analysis input; remembers which port it is.
class axi4_sys_port #(int ADDR_W = 32, int DATA_W = 64, int ID_W = 4, int USER_W = 1)
  extends uvm_subscriber#(axi4_item#(ADDR_W, DATA_W, ID_W, USER_W));
  axi4_sys_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W) sb;
  bit          is_mgr;
  int unsigned idx;
  function new(string name, uvm_component parent); super.new(name, parent); endfunction
  virtual function string get_type_name(); return "axi4_sys_port"; endfunction
  virtual function void write(axi4_item#(ADDR_W, DATA_W, ID_W, USER_W) t);
    sb.on_item(is_mgr, idx, t);
  endfunction
endclass

class axi4_sys_scoreboard #(
  int ADDR_W = 32,
  int DATA_W = 64,
  int ID_W   = 4,
  int USER_W = 1
) extends uvm_component;

  typedef axi4_item#(ADDR_W, DATA_W, ID_W, USER_W) item_t;
  typedef axi4_sys_port#(ADDR_W, DATA_W, ID_W, USER_W) port_t;
  typedef axi4_sys_rec#(ADDR_W, DATA_W, ID_W, USER_W) rec_t;

  `uvm_component_param_utils(axi4_sys_scoreboard#(ADDR_W, DATA_W, ID_W, USER_W))

  // ---- configuration (set before build_phase) ----
  int unsigned num_mgrs   = 2;
  int unsigned num_subs   = 2;
  bit          enable     = 1'b1;
  bit          report_errors = 1'b1;
  // Subordinate ID = {manager index, manager ID}; manager IDs use id_bits.
  bit          id_extend  = 1'b1;
  int unsigned id_bits    = ID_W - 1;
  bit          excl_check = 1'b1;
  int unsigned excl_max_bytes = 128;

  axi4_sys_region regions[$];

  port_t m_in[];
  port_t s_in[];

  // ---- state ----
  rec_t m_q[$];     // manager-side items not yet paired
  rec_t s_q[$];     // subordinate-side items not yet paired
  longint unsigned err_cnt[axi4_sys_err_e];
  longint unsigned n_paired, n_wr, n_rd, n_excl_ok, n_excl_fail;
  longint unsigned per_sub[int unsigned];

  typedef struct {
    bit              valid;
    longint unsigned lo;
    longint unsigned hi;
  } resv_t;
  resv_t resv[logic [ID_W-1:0]];

  function new(string name, uvm_component parent);
    super.new(name, parent);
    for (int c = 0; c < int'(AXI4_SYS_ERR_NUM); c++) err_cnt[axi4_sys_err_e'(c)] = 0;
  endfunction

  function void add_region(longint unsigned base, longint unsigned size, int unsigned sub);
    axi4_sys_region r = new($sformatf("region_%0d", regions.size()));
    r.base = base; r.size = size; r.sub = sub;
    regions.push_back(r);
  endfunction

  function void build_phase(uvm_phase phase);
    super.build_phase(phase);
    void'(uvm_config_db#(bit)::get(this, "", "enable", enable));
    void'(uvm_config_db#(bit)::get(this, "", "report_errors", report_errors));
    m_in = new[num_mgrs];
    s_in = new[num_subs];
    for (int unsigned i = 0; i < num_mgrs; i++) begin
      m_in[i] = new($sformatf("m_in_%0d", i), this);
      m_in[i].sb = this; m_in[i].is_mgr = 1'b1; m_in[i].idx = i;
    end
    for (int unsigned j = 0; j < num_subs; j++) begin
      s_in[j] = new($sformatf("s_in_%0d", j), this);
      s_in[j].sb = this; s_in[j].is_mgr = 1'b0; s_in[j].idx = j;
    end
  endfunction

  // ---- helpers ----
  function automatic longint unsigned span_bytes(item_t t);
    return (longint'(t.len) + 1) * (longint'(1) << t.size);
  endfunction

  // The bytes a burst can touch.  INCR runs upward from the address, FIXED stays
  // on one beat, and WRAP stays inside the aligned container that holds the
  // address (so a legal burst near the top of a region is not out of it).
  function automatic void burst_range(item_t t, output longint unsigned lo, output longint unsigned hi);
    longint unsigned beat  = longint'(1) << t.size;
    longint unsigned total = span_bytes(t);
    lo = longint'(t.addr);
    case (t.burst)
      AXI4_BURST_FIXED: hi = lo + beat - 1;
      AXI4_BURST_WRAP: begin
        lo = (lo / total) * total;
        hi = lo + total - 1;
      end
      default: hi = lo + total - 1;
    endcase
  endfunction

  // Subordinate that owns the whole burst, -1 if none (or it straddles two).
  function automatic int decode(item_t t);
    longint unsigned lo, hi;
    burst_range(t, lo, hi);
    foreach (regions[i]) begin
      if ((lo >= regions[i].base) && (lo < regions[i].base + regions[i].size)) begin
        return (hi < regions[i].base + regions[i].size) ? int'(regions[i].sub) : -1;
      end
    end
    return -1;
  endfunction

  function automatic logic [ID_W-1:0] expect_sid(int unsigned mgr, logic [ID_W-1:0] mid);
    logic [ID_W-1:0] lowmask = (ID_W'(1) << id_bits) - 1;
    if (!id_extend) return mid;
    return (ID_W'(mgr) << id_bits) | (mid & lowmask);
  endfunction

  function void err(axi4_sys_err_e c, string msg);
    err_cnt[c]++;
    if (report_errors) `uvm_error("AXI4_SYS", msg)
  endfunction

  function automatic string who(item_t t);
    return $sformatf("%s id=0x%0h addr=0x%0h len=%0d size=%0d burst=%0d",
                     t.is_write ? "WRITE" : "READ", t.id, t.addr, t.len, t.size, t.burst);
  endfunction

  // Same transaction, ignoring the ID (checked separately) and the payload.
  function automatic bit same_txn(item_t m, item_t s);
    return (m.is_write == s.is_write) && (m.addr == s.addr) && (m.len == s.len) &&
           (m.size == s.size) && (m.burst == s.burst) && (m.lock == s.lock) &&
           (m.cache == s.cache) && (m.prot == s.prot) && (m.qos == s.qos) &&
           (m.region == s.region);
  endfunction

  function automatic bit same_txn_loose(item_t m, item_t s, int unsigned midx);
    // Used to pair the two sides: address, type and shape, and the extended ID.
    return (m.is_write == s.is_write) && (m.addr == s.addr) && (m.len == s.len) &&
           (m.size == s.size) && (m.burst == s.burst) &&
           ((s.id == expect_sid(midx, m.id)) || (s.id == m.id) || !id_extend);
  endfunction

  // ---- entry point ----
  function void on_item(bit is_mgr, int unsigned idx, item_t t);
    rec_t r;
    if (!enable) return;
    r = new(); r.it = t; r.idx = idx;
    if (is_mgr) begin
      foreach (s_q[k]) begin
        if (same_txn_loose(t, s_q[k].it, idx)) begin
          rec_t s = s_q[k]; s_q.delete(k);
          compare(t, idx, s.it, s.idx);
          return;
        end
      end
      m_q.push_back(r);
    end else begin
      foreach (m_q[k]) begin
        if (same_txn_loose(m_q[k].it, t, m_q[k].idx)) begin
          rec_t m = m_q[k]; m_q.delete(k);
          compare(m.it, m.idx, t, idx);
          return;
        end
      end
      s_q.push_back(r);
    end
  endfunction

  function void compare(item_t m, int unsigned midx, item_t s, int unsigned sidx);
    int dec = decode(m);
    n_paired++;
    per_sub[sidx]++;
    if (m.is_write) n_wr++; else n_rd++;

    if (dec < 0) err(AXI4_SYS_ERR_UNMAPPED, $sformatf("manager %0d: %s is not inside one mapped region", midx, who(m)));
    else if (dec != int'(sidx))
      err(AXI4_SYS_ERR_ROUTE, $sformatf("manager %0d: %s went to subordinate %0d, map says %0d", midx, who(m), sidx, dec));

    if (!same_txn(m, s))
      err(AXI4_SYS_ERR_PAYLOAD, $sformatf("manager %0d: %s changed on the way (lock/cache/prot/qos/region)", midx, who(m)));
    if (s.id !== expect_sid(midx, m.id))
      err(AXI4_SYS_ERR_ID, $sformatf("manager %0d: %s reached the subordinate with id 0x%0h, expected 0x%0h",
                                     midx, who(m), s.id, expect_sid(midx, m.id)));

    if (m.is_write) begin
      if (m.data.size() != s.data.size()) begin
        err(AXI4_SYS_ERR_PAYLOAD, $sformatf("manager %0d: %s write beats %0d vs %0d", midx, who(m), m.data.size(), s.data.size()));
      end else begin
        foreach (m.data[i]) begin
          if ((m.data[i] !== s.data[i]) || (m.strb[i] !== s.strb[i]))
            err(AXI4_SYS_ERR_PAYLOAD, $sformatf("manager %0d: %s beat %0d data 0x%0h/strb 0x%0h became 0x%0h/0x%0h",
                                                midx, who(m), i, m.data[i], m.strb[i], s.data[i], s.strb[i]));
        end
      end
    end else begin
      if (m.data.size() != s.data.size()) begin
        err(AXI4_SYS_ERR_RESP, $sformatf("manager %0d: %s read beats %0d vs %0d", midx, who(m), m.data.size(), s.data.size()));
      end else begin
        foreach (m.data[i]) begin
          if (m.data[i] !== s.data[i])
            err(AXI4_SYS_ERR_RESP, $sformatf("manager %0d: %s beat %0d read data 0x%0h became 0x%0h",
                                             midx, who(m), i, s.data[i], m.data[i]));
        end
      end
      foreach (m.rresp[i]) begin
        if ((i < s.rresp.size()) && (m.rresp[i] !== s.rresp[i]))
          err(AXI4_SYS_ERR_RESP, $sformatf("manager %0d: %s beat %0d response %0d became %0d",
                                           midx, who(m), i, s.rresp[i], m.rresp[i]));
      end
    end
    if (m.is_write && (m.bresp !== s.bresp))
      err(AXI4_SYS_ERR_RESP, $sformatf("manager %0d: %s write response %0d became %0d", midx, who(m), s.bresp, m.bresp));

    if (excl_check) check_exclusive(s);
  endfunction

  // Exclusive model.  It runs on the subordinate-side item of each pair, at the
  // moment the pair is matched, so it assumes that pairs complete in the order
  // the subordinate served them.  That holds for an in-order interconnect (the
  // example crossbar serves one transaction at a time).  An interconnect that
  // lets a manager's exclusive store and another manager's write to the same
  // address overtake each other on the manager side needs the model fed from
  // the subordinate monitors directly.
  function bit excl_legal(item_t t);
    longint unsigned total = span_bytes(t);
    if (total > longint'(excl_max_bytes)) return 1'b0;
    if ((total & (total - 1)) != 0) return 1'b0;
    if ((longint'(t.addr) % total) != 0) return 1'b0;
    return 1'b1;
  endfunction

  function void check_exclusive(item_t s);
    longint unsigned lo = longint'(s.addr);
    longint unsigned hi = lo + span_bytes(s) - 1;
    resv_t r;
    if (!s.is_write) begin
      if (s.lock && excl_legal(s)) begin
        r.valid = 1'b1; r.lo = lo; r.hi = hi;
        resv[s.id] = r;
      end
      return;
    end
    // Write.  An exclusive store checks its reservation first.
    if (s.lock && excl_legal(s)) begin
      bit hold = resv.exists(s.id) && resv[s.id].valid && (resv[s.id].lo == lo) && (resv[s.id].hi == hi);
      axi4_resp_e want = hold ? AXI4_RESP_EXOKAY : AXI4_RESP_OKAY;
      if (s.bresp !== want)
        err(AXI4_SYS_ERR_EXCL, $sformatf("exclusive store id=0x%0h addr=0x%0h got %0s, expected %0s",
                                         s.id, s.addr, s.bresp.name(), want.name()));
      if (hold) n_excl_ok++; else n_excl_fail++;
      if (resv.exists(s.id)) resv[s.id].valid = 1'b0;
      if (!hold) return;                     // a failed store writes nothing
    end
    // The write took effect: it ends every reservation it overlaps, of any ID.
    foreach (resv[i]) begin
      if (resv[i].valid && (lo <= resv[i].hi) && (hi >= resv[i].lo)) resv[i].valid = 1'b0;
    end
  endfunction

  function void check_phase(uvm_phase phase);
    super.check_phase(phase);
    if (!enable) return;
    foreach (m_q[k])
      err(AXI4_SYS_ERR_LOST, $sformatf("manager %0d: %s never came out of the interconnect", m_q[k].idx, who(m_q[k].it)));
    foreach (s_q[k])
      err(AXI4_SYS_ERR_LOST, $sformatf("subordinate %0d: %s was not issued by any manager", s_q[k].idx, who(s_q[k].it)));
  endfunction

  function longint unsigned total_errors();
    longint unsigned n = 0;
    foreach (err_cnt[c]) n += err_cnt[c];
    return n;
  endfunction

  function void report_phase(uvm_phase phase);
    super.report_phase(phase);
    `uvm_info("AXI4_SYS", $sformatf("system SB: paired=%0d (wr=%0d rd=%0d) excl_ok=%0d excl_fail=%0d errors: route=%0d payload=%0d resp=%0d id=%0d lost=%0d excl=%0d unmapped=%0d",
      n_paired, n_wr, n_rd, n_excl_ok, n_excl_fail,
      err_cnt[AXI4_SYS_ERR_ROUTE], err_cnt[AXI4_SYS_ERR_PAYLOAD], err_cnt[AXI4_SYS_ERR_RESP],
      err_cnt[AXI4_SYS_ERR_ID], err_cnt[AXI4_SYS_ERR_LOST], err_cnt[AXI4_SYS_ERR_EXCL],
      err_cnt[AXI4_SYS_ERR_UNMAPPED]), UVM_NONE)
  endfunction

endclass

`endif // KVIPS_AXI4_SYS_SCOREBOARD_SVH
