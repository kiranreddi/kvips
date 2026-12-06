//------------------------------------------------------------------------------
// KVIPS portable functional coverage
//------------------------------------------------------------------------------
// SystemVerilog covergroups are the native way to collect coverage, and the
// KVIPS monitors keep theirs for commercial simulators.  Verilator does not
// collect covergroup coverage, so the open-source flow would otherwise have no
// coverage numbers at all.  kvips_cov_model is a small bin counter that runs
// on every simulator: a monitor declares coverpoints and their bins up front,
// calls hit() as transactions complete, and the model reports per-coverpoint
// and total percentages plus the list of holes.
//
// Percentages follow covergroup type coverage: each coverpoint scores
// hit_bins / declared_bins, and the total is the weighted mean of the
// coverpoints.  A sample for a bin that was never declared is ignored (like an
// ignore_bins entry) but counted, so a typo shows up in the report.
//
// Runtime switches (plusargs, read by kvips_cov_model::configure):
//   +KVIPS_COV_GOAL=<pct>   report_check() raises UVM_ERROR below this total
//   +KVIPS_COV_DIR=<dir>    write_file() dumps "<dir>/<name>.cov" per model
//------------------------------------------------------------------------------
`ifndef KVIPS_COV_PKG_SV
`define KVIPS_COV_PKG_SV

package kvips_cov_pkg;

  import uvm_pkg::*;
  `include "uvm_macros.svh"

  class kvips_cov_model extends uvm_object;
    `uvm_object_utils(kvips_cov_model)

    // Coverpoints, in declaration order.
    string           cp_name[$];
    int unsigned     cp_weight[$];
    int              cp_idx[string];

    // Bins, flat.  Key is "<cp>/<bin>".
    string           bin_cp[$];
    string           bin_name[$];
    longint unsigned bin_hits[$];
    int              bin_idx[string];

    longint unsigned undeclared_hits;
    longint unsigned samples;

    real             goal = 0.0;
    string           out_dir = "";

    function new(string name = "kvips_cov_model");
      super.new(name);
      undeclared_hits = 0;
      samples = 0;
    endfunction

    function void configure();
      int unsigned g;
      string d;
      if ($value$plusargs("KVIPS_COV_GOAL=%d", g)) goal = real'(g);
      if ($value$plusargs("KVIPS_COV_DIR=%s", d)) out_dir = d;
    endfunction

    function void add_cp(string cp, int unsigned weight = 1);
      if (cp_idx.exists(cp)) return;
      cp_idx[cp] = cp_name.size();
      cp_name.push_back(cp);
      cp_weight.push_back(weight);
    endfunction

    function void add_bin(string cp, string bin);
      string key;
      add_cp(cp);
      key = {cp, "/", bin};
      if (bin_idx.exists(key)) return;
      bin_idx[key] = bin_name.size();
      bin_cp.push_back(cp);
      bin_name.push_back(bin);
      bin_hits.push_back(0);
    endfunction

    function void add_bins(string cp, string names[$]);
      foreach (names[i]) add_bin(cp, names[i]);
    endfunction

    // Bins named "0" .. "n-1".
    function void add_range(string cp, int unsigned n);
      for (int unsigned i = 0; i < n; i++) add_bin(cp, $sformatf("%0d", i));
    endfunction

    // Cross of two bin lists.  Sample it with hit_cross(name, a, b).
    function void add_cross(string name, string a[$], string b[$]);
      foreach (a[i]) foreach (b[j]) add_bin(name, {a[i], ",", b[j]});
    endfunction

    function void hit(string cp, string bin);
      string key;
      key = {cp, "/", bin};
      samples++;
      if (bin_idx.exists(key)) bin_hits[bin_idx[key]]++;
      else undeclared_hits++;
    endfunction

    function void hit_cross(string name, string a, string b);
      hit(name, {a, ",", b});
    endfunction

    function longint unsigned hits_of(string cp, string bin);
      string key;
      key = {cp, "/", bin};
      if (!bin_idx.exists(key)) return 0;
      return bin_hits[bin_idx[key]];
    endfunction

    function void cp_counts(string cp, output int unsigned n_bins, output int unsigned n_hit);
      n_bins = 0;
      n_hit = 0;
      foreach (bin_cp[i]) begin
        if (bin_cp[i] != cp) continue;
        n_bins++;
        if (bin_hits[i] != 0) n_hit++;
      end
    endfunction

    function real cp_pct(string cp);
      int unsigned nb, nh;
      cp_counts(cp, nb, nh);
      if (nb == 0) return 100.0;
      return 100.0 * real'(nh) / real'(nb);
    endfunction

    function real total_pct();
      real acc;
      real wsum;
      acc = 0.0;
      wsum = 0.0;
      foreach (cp_name[i]) begin
        if (cp_weight[i] == 0) continue;
        acc  += cp_pct(cp_name[i]) * real'(cp_weight[i]);
        wsum += real'(cp_weight[i]);
      end
      if (wsum == 0.0) return 100.0;
      return acc / wsum;
    endfunction

    function void holes(ref string h[$]);
      h.delete();
      foreach (bin_hits[i]) begin
        if (bin_hits[i] == 0) h.push_back({bin_cp[i], "/", bin_name[i]});
      end
    endfunction

    function string report();
      string s;
      string h[$];
      int unsigned nb, nh;
      s = $sformatf("Coverage %s: %0.1f%% over %0d coverpoints (%0d samples)\n",
                    get_name(), total_pct(), cp_name.size(), samples);
      foreach (cp_name[i]) begin
        cp_counts(cp_name[i], nb, nh);
        s = {s, $sformatf("  %-28s %6.1f%%  %0d/%0d bins%s\n", cp_name[i], cp_pct(cp_name[i]), nh, nb,
                          (cp_weight[i] == 0) ? "  (informational)" : "")};
      end
      holes(h);
      if (h.size() != 0) begin
        s = {s, $sformatf("  holes (%0d):", h.size())};
        foreach (h[i]) begin
          if (i == 24) begin
            s = {s, $sformatf(" ... and %0d more", h.size() - 24)};
            break;
          end
          s = {s, " ", h[i]};
        end
        s = {s, "\n"};
      end
      if (undeclared_hits != 0)
        s = {s, $sformatf("  samples for undeclared bins: %0d\n", undeclared_hits)};
      return s;
    endfunction

    // One line per bin: "<cp> <bin> <hits>".  Small and easy to merge across
    // runs with scripts/kvips_cov_merge.py.
    function void write_file();
      int fd;
      string fn;
      if (out_dir == "") return;
      fn = {out_dir, "/", get_name(), ".cov"};
      fd = $fopen(fn, "w");
      if (fd == 0) begin
        `uvm_warning("KVIPS_COV", {"cannot write ", fn})
        return;
      end
      foreach (bin_hits[i]) $fdisplay(fd, "%s %s %0d", bin_cp[i], bin_name[i], bin_hits[i]);
      $fclose(fd);
    endfunction

    // Print the report and enforce +KVIPS_COV_GOAL.
    function void report_check(string rid);
      `uvm_info(rid, report(), UVM_LOW)
      write_file();
      if ((goal > 0.0) && (total_pct() < goal))
        `uvm_error(rid, $sformatf("coverage %0.1f%% is below the goal of %0.1f%%", total_pct(), goal))
    endfunction
  endclass

  // Bucket helpers shared by the protocol monitors.
  function automatic string kvips_cov_wait_bin(int unsigned c);
    if (c == 0) return "0";
    if (c == 1) return "1";
    if (c <= 3) return "2_3";
    if (c <= 7) return "4_7";
    return "8_plus";
  endfunction

  function automatic string kvips_cov_strb_bin(int unsigned ones, int unsigned width);
    if (ones == 0) return "none";
    if (ones == width) return "full";
    if (ones == 1) return "single";
    return "partial";
  endfunction

endpackage

`endif // KVIPS_COV_PKG_SV
