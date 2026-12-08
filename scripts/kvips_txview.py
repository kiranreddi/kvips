#!/usr/bin/env python3
"""kvips_txview: decode APB, AHB and AXI4 transactions from a VCD file.

    kvips_txview.py waves.vcd                      # text table
    kvips_txview.py waves.vcd --html view.html     # table + timeline page
    kvips_txview.py waves.vcd --csv out.csv --json out.json
    kvips_txview.py waves.vcd --protocol axi4 --scope tb_top.axi

It works on any VCD that has the standard AMBA signal names (PSEL/PENABLE,
HTRANS/HREADY, awvalid/wvalid/...), from any simulator, including the ones
KVIPS dumps with +KVIPS_WAVES.  Everything is sampled the way the protocol is:
the value each signal had just before a rising clock edge.

Standard library only.  This is a post-simulation viewer: it does not need the
UVM database and does not replace an interactive debugger.
"""
import argparse
import csv
import html
import json
import re
import sys

# --------------------------------------------------------------------------
# VCD reading
# --------------------------------------------------------------------------

PROTOCOL_SIGNALS = {
    "apb": ["PCLK", "PSEL", "PENABLE", "PWRITE", "PADDR", "PWDATA", "PRDATA", "PREADY"],
    "ahb": ["HCLK", "HTRANS", "HREADY", "HADDR", "HWRITE", "HSIZE", "HBURST", "HWDATA", "HRDATA", "HRESP"],
    "axi4": ["aclk", "awvalid", "awready", "awid", "awaddr", "awlen", "awsize", "awburst",
             "wvalid", "wready", "wdata", "wlast", "bvalid", "bready", "bid", "bresp",
             "arvalid", "arready", "arid", "araddr", "arlen", "arsize", "arburst",
             "rvalid", "rready", "rid", "rdata", "rresp", "rlast"],
}
OPTIONAL = {"apb": ["PSLVERR", "PSTRB"], "ahb": [], "axi4": ["wstrb"]}


class Vcd:
    def __init__(self, path):
        self.scopes = {}          # scope path -> {name: (id, width)}
        self.timescale_ps = 1000  # default 1 ns
        self.changes = {}         # id -> [(time, value)]
        self._parse(path)

    def _parse(self, path):
        stack = []
        want_ids = None
        in_defs = True
        cur = 0
        with open(path, "r", errors="replace") as f:
            ts_next = False
            for raw in f:
                line = raw.strip()
                if not line:
                    continue
                if in_defs:
                    if line.startswith("$timescale"):
                        body = line
                        while "$end" not in body:
                            body += " " + next(f).strip()
                        m = re.search(r"(\d+)\s*(fs|ps|ns|us|ms|s)", body)
                        if m:
                            mult = {"fs": 0.001, "ps": 1, "ns": 1e3, "us": 1e6, "ms": 1e9, "s": 1e12}[m.group(2)]
                            self.timescale_ps = int(m.group(1)) * mult
                    elif line.startswith("$scope"):
                        stack.append(line.split()[2])
                    elif line.startswith("$upscope"):
                        if stack:
                            stack.pop()
                    elif line.startswith("$var"):
                        p = line.split()
                        # $var wire 32 ! NAME [31:0] $end
                        width, vid, name = int(p[2]), p[3], p[4]
                        path_s = ".".join(stack)
                        self.scopes.setdefault(path_s, {}).setdefault(name, (vid, width))
                    elif line.startswith("$enddefinitions"):
                        in_defs = False
                    continue
                if want_ids is None:
                    want_ids = {v[0] for s in self.scopes.values() for v in s.values()}
                    for i in want_ids:
                        self.changes[i] = []
                c = line[0]
                if c == "#":
                    cur = int(line[1:])
                elif c in "01xXzZ":
                    vid = line[1:]
                    if vid in self.changes:
                        self.changes[vid].append((cur, int(c) if c in "01" else None))
                elif c in "bB":
                    val, vid = line[1:].split()
                    if vid in self.changes:
                        self.changes[vid].append((cur, int(val, 2) if set(val) <= {"0", "1"} else None))
                # $dumpvars etc. are ignored


def matching_scopes(vcd, protocol, wanted_scope=None):
    need = PROTOCOL_SIGNALS[protocol]
    return [path for path, sigs in vcd.scopes.items()
            if (not wanted_scope or path == wanted_scope or path.endswith("." + wanted_scope))
            and all(n in sigs for n in need)]


def pick_scope(vcd, protocol, wanted_scope=None):
    """The scope holding the complete signal set of the protocol (the shortest
    path if several do; the caller can warn, see matching_scopes)."""
    hits = matching_scopes(vcd, protocol, wanted_scope)
    return min(hits, key=len) if hits else None


def detect_protocol(vcd):
    for proto in ("axi4", "ahb", "apb"):
        if pick_scope(vcd, proto):
            return proto
    return None


class Sampler:
    """Value of each signal just before every rising edge of the clock."""

    def __init__(self, vcd, scope, names, clock):
        self.vcd = vcd
        sigs = vcd.scopes[scope]
        self.ids = {n: sigs[n][0] for n in names if n in sigs}
        clk = vcd.changes[sigs[clock][0]]
        prev = None
        self.edges = []
        for t, v in clk:
            if v == 1 and prev == 0:
                self.edges.append(t)
            prev = v
        self.period = (self.edges[1] - self.edges[0]) if len(self.edges) > 1 else 1

    def rows(self):
        idx = {n: 0 for n in self.ids}
        cur = {n: None for n in self.ids}
        for e in self.edges:
            for n, i in self.ids.items():
                ch = self.vcd.changes[i]
                k = idx[n]
                while k < len(ch) and ch[k][0] < e:   # strictly before the edge
                    cur[n] = ch[k][1]
                    k += 1
                idx[n] = k
            yield e, dict(cur)


def ns(vcd, t):
    return t * vcd.timescale_ps / 1000.0


# --------------------------------------------------------------------------
# Decoders.  Each returns a list of transaction dicts.
# --------------------------------------------------------------------------

def decode_apb(vcd, scope):
    names = PROTOCOL_SIGNALS["apb"] + OPTIONAL["apb"]
    s = Sampler(vcd, scope, names, "PCLK")
    out, setup_t, waits = [], None, 0
    for t, v in s.rows():
        sel, en = v.get("PSEL"), v.get("PENABLE")
        if sel and not en:
            setup_t, waits = t, 0
        elif sel and en:
            if v.get("PREADY"):
                wr = bool(v.get("PWRITE"))
                out.append({
                    "proto": "apb", "kind": "WRITE" if wr else "READ", "t_start": setup_t if setup_t is not None else t,
                    "t_end": t, "addr": v.get("PADDR"), "data": [v.get("PWDATA") if wr else v.get("PRDATA")],
                    "resp": "SLVERR" if v.get("PSLVERR") else "OKAY", "waits": waits,
                    "info": ""})
                setup_t = None
            else:
                waits += 1
    return out, s


def decode_ahb(vcd, scope):
    s = Sampler(vcd, scope, PROTOCOL_SIGNALS["ahb"], "HCLK")
    out, pend, burst, waits = [], None, None, 0
    size_names = {0: "byte", 1: "half", 2: "word", 3: "dword"}
    burst_names = {0: "SINGLE", 1: "INCR", 2: "WRAP4", 3: "INCR4", 4: "WRAP8", 5: "INCR8", 6: "WRAP16", 7: "INCR16"}

    def flush():
        nonlocal burst
        if burst:
            out.append(burst)
            burst = None

    for t, v in s.rows():
        ready = v.get("HREADY")
        if not ready:
            if pend is not None:
                waits += 1
            continue
        if pend is not None:                      # data phase completes now
            wr = pend["write"]
            val = v.get("HWDATA") if wr else v.get("HRDATA")
            err = bool(v.get("HRESP"))
            pend["burst"]["data"].append(val)
            pend["burst"]["waits"] += waits
            pend["burst"]["t_end"] = t
            if err:
                pend["burst"]["resp"] = "ERROR"
        pend, waits = None, 0
        trans = v.get("HTRANS")
        if trans in (2, 3):                       # NONSEQ or SEQ accepted
            wr = bool(v.get("HWRITE"))
            if trans == 2:
                flush()
                burst = {"proto": "ahb", "kind": "WRITE" if wr else "READ", "t_start": t, "t_end": t,
                         "addr": v.get("HADDR"), "data": [], "resp": "OKAY", "waits": 0,
                         "info": "%s %s" % (burst_names.get(v.get("HBURST"), "?"), size_names.get(v.get("HSIZE"), "?"))}
            if burst is None:                     # SEQ without NONSEQ: start anyway
                burst = {"proto": "ahb", "kind": "WRITE" if wr else "READ", "t_start": t, "t_end": t,
                         "addr": v.get("HADDR"), "data": [], "resp": "OKAY", "waits": 0, "info": "SEQ"}
            pend = {"write": wr, "burst": burst}
        elif trans == 0:
            flush_after = True
            if pend is None:
                flush()
    # a data phase still open at the end of the trace is not reported
    flush()
    return out, s


def decode_axi4(vcd, scope):
    names = PROTOCOL_SIGNALS["axi4"] + OPTIONAL["axi4"]
    s = Sampler(vcd, scope, names, "aclk")
    writes, reads, out = [], [], []
    orphan_w = []
    for t, v in s.rows():
        if v.get("awvalid") and v.get("awready"):
            rec = {"proto": "axi4", "kind": "WRITE", "t_start": t, "t_end": None, "id": v.get("awid"),
                   "addr": v.get("awaddr"), "len": v.get("awlen"), "size": v.get("awsize"),
                   "burst": v.get("awburst"), "data": [], "resp": None, "w_done": False, "waits": 0, "info": ""}
            while orphan_w and not rec["w_done"]:
                d, last = orphan_w.pop(0)
                rec["data"].append(d)
                rec["w_done"] = bool(last)
            writes.append(rec)
        if v.get("wvalid") and v.get("wready"):
            tgt = next((w for w in writes if not w["w_done"]), None)
            if tgt is None:
                orphan_w.append((v.get("wdata"), v.get("wlast")))
            else:
                tgt["data"].append(v.get("wdata"))
                tgt["w_done"] = bool(v.get("wlast"))
        if v.get("bvalid") and v.get("bready"):
            tgt = next((w for w in writes if w["id"] == v.get("bid") and w["w_done"] and w["resp"] is None), None)
            if tgt is not None:
                tgt["resp"] = {0: "OKAY", 1: "EXOKAY", 2: "SLVERR", 3: "DECERR"}.get(v.get("bresp"), "?")
                tgt["t_end"] = t
                out.append(tgt)
                writes.remove(tgt)
        if v.get("arvalid") and v.get("arready"):
            reads.append({"proto": "axi4", "kind": "READ", "t_start": t, "t_end": None, "id": v.get("arid"),
                          "addr": v.get("araddr"), "len": v.get("arlen"), "size": v.get("arsize"),
                          "burst": v.get("arburst"), "data": [], "resp": "OKAY", "waits": 0, "info": ""})
        if v.get("rvalid") and v.get("rready"):
            tgt = next((r for r in reads if r["id"] == v.get("rid")), None)
            if tgt is not None:
                tgt["data"].append(v.get("rdata"))
                rr = {0: "OKAY", 1: "EXOKAY", 2: "SLVERR", 3: "DECERR"}.get(v.get("rresp"), "?")
                if rr != "OKAY":
                    tgt["resp"] = rr
                if v.get("rlast"):
                    tgt["t_end"] = t
                    out.append(tgt)
                    reads.remove(tgt)
    out.sort(key=lambda r: r["t_start"])
    for r in out:
        r["info"] = "len=%s size=%s burst=%s" % (r["len"], r["size"], {0: "FIXED", 1: "INCR", 2: "WRAP"}.get(r["burst"], "?"))
    return out, s


DECODERS = {"apb": decode_apb, "ahb": decode_ahb, "axi4": decode_axi4}


def decode(path, protocol="auto", scope=None):
    vcd = Vcd(path)
    if protocol == "auto":
        protocol = detect_protocol(vcd)
        if protocol is None:
            raise SystemExit("no APB, AHB or AXI4 signal set found in %s" % path)
    sc = pick_scope(vcd, protocol, scope)
    if sc is None:
        raise SystemExit("no scope with the complete %s signal set (try --scope)" % protocol)
    hits = matching_scopes(vcd, protocol, scope)
    if len(hits) > 1:
        print("kvips_txview: %d scopes have the full %s signal set (%s); showing %s. Use --scope to choose."
              % (len(hits), protocol, ", ".join(sorted(hits)), sc), file=sys.stderr)
    txs, sampler = DECODERS[protocol](vcd, sc)
    return vcd, protocol, sc, txs, sampler


# --------------------------------------------------------------------------
# Output
# --------------------------------------------------------------------------

def hx(v, w=0):
    return "x" if v is None else ("0x%0*x" % (w, v))


def rows_for(vcd, sampler, txs):
    out = []
    for i, t in enumerate(txs):
        cyc = max(1, round((t["t_end"] - t["t_start"]) / sampler.period) + 1) if t["t_end"] is not None else None
        out.append({
            "n": i, "proto": t["proto"], "kind": t["kind"], "id": t.get("id"),
            "start_ns": ns(vcd, t["t_start"]), "end_ns": ns(vcd, t["t_end"]) if t["t_end"] is not None else None,
            "cycles": cyc, "addr": t["addr"], "beats": len(t["data"]), "data": t["data"],
            "resp": t["resp"], "waits": t["waits"], "info": t["info"]})
    return out


def print_text(protocol, scope, rows, out=sys.stdout):
    out.write("# %s transactions from scope %s: %d\n" % (protocol.upper(), scope, len(rows)))
    out.write("%4s  %-5s %6s %9s %8s  %-5s %5s %5s  %-9s %s\n" % ("#", "dir", "id", "start_ns", "cycles", "beats", "waits", "resp", "addr", "data / info"))
    for r in rows:
        d = " ".join(hx(x) for x in r["data"][:4]) + (" ..." if len(r["data"]) > 4 else "")
        out.write("%4d  %-5s %6s %9.1f %8s  %-5d %5d %-9s %-9s %s %s\n" % (
            r["n"], r["kind"], "-" if r["id"] is None else r["id"], r["start_ns"],
            "-" if r["cycles"] is None else r["cycles"], r["beats"], r["waits"], r["resp"], hx(r["addr"]), d, r["info"]))


def write_csv(path, rows):
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["n", "dir", "id", "start_ns", "end_ns", "cycles", "addr", "beats", "waits", "resp", "info", "data"])
        for r in rows:
            w.writerow([r["n"], r["kind"], r["id"], r["start_ns"], r["end_ns"], r["cycles"], hx(r["addr"]), r["beats"],
                        r["waits"], r["resp"], r["info"], " ".join(hx(x) for x in r["data"])])


HTML_HEAD = """<!doctype html><html lang="en"><meta charset="utf-8"><title>%(title)s</title>
<style>
body{font:14px/1.5 -apple-system,Segoe UI,Helvetica,Arial,sans-serif;margin:24px;background:#16171b;color:#e9eaee}
h1{font-size:18px;margin:0 0 4px}.sub{color:#9aa0ac;margin-bottom:16px}
table{border-collapse:collapse;width:100%%;font:12.5px ui-monospace,Menlo,Consolas,monospace}
th,td{padding:5px 10px;text-align:left;border-bottom:1px solid #2a2d35;white-space:nowrap}
th{color:#9aa0ac;font-weight:500;position:sticky;top:0;background:#16171b}
tr:hover td{background:#20232a}.w{color:#ffd21e}.r{color:#7fd4e8}.e{color:#ff6b6b}
.tl{margin:12px 0 20px;background:#1b1d23;border-radius:8px;padding:10px}svg text{fill:#9aa0ac;font:10px ui-monospace,Menlo,monospace}
</style><body>
"""


def write_html(path, protocol, scope, vcd, rows, sampler):
    if not rows:
        t0, t1 = 0, 1
    else:
        t0 = min(r["start_ns"] for r in rows)
        t1 = max((r["end_ns"] or r["start_ns"]) for r in rows)
    span = max(t1 - t0, 1e-9)
    W, lane_h = 1100, 22
    lanes = {"WRITE": 0, "READ": 1}
    svg = ['<svg width="%d" height="%d" role="img" aria-label="transaction timeline">' % (W, 2 * lane_h + 28)]
    for k, y in lanes.items():
        svg.append('<text x="0" y="%d">%s</text>' % (y * lane_h + 15, k))
    for r in rows:
        x = 50 + (r["start_ns"] - t0) / span * (W - 60)
        w = max(2.0, ((r["end_ns"] or r["start_ns"]) - r["start_ns"]) / span * (W - 60))
        y = lanes[r["kind"]] * lane_h + 3
        col = "#ff6b6b" if r["resp"] not in ("OKAY", "EXOKAY") else ("#ffd21e" if r["kind"] == "WRITE" else "#7fd4e8")
        tip = "#%d %s addr=%s beats=%d waits=%d resp=%s %.1f-%.1f ns" % (
            r["n"], r["kind"], hx(r["addr"]), r["beats"], r["waits"], r["resp"], r["start_ns"], r["end_ns"] or r["start_ns"])
        svg.append('<rect x="%.1f" y="%d" width="%.1f" height="%d" fill="%s" opacity="0.85"><title>%s</title></rect>' % (x, y, w, lane_h - 6, col, html.escape(tip)))
    svg.append('<text x="50" y="%d">%.0f ns</text><text x="%d" y="%d" text-anchor="end">%.0f ns</text>' % (2 * lane_h + 20, t0, W - 10, 2 * lane_h + 20, t1))
    svg.append("</svg>")
    parts = [HTML_HEAD % {"title": html.escape("KVIPS %s transactions" % protocol.upper())},
             "<h1>%s transactions</h1><div class='sub'>scope %s &middot; %d transactions &middot; clock period %.1f ns &middot; decoded by kvips_txview</div>" % (
                 protocol.upper(), html.escape(scope), len(rows), ns(vcd, sampler.period)),
             "<div class='tl'>" + "".join(svg) + "</div>",
             "<table><tr><th>#</th><th>dir</th><th>id</th><th>start ns</th><th>cycles</th><th>addr</th><th>beats</th><th>waits</th><th>resp</th><th>info</th><th>data</th></tr>"]
    for r in rows:
        cls = "e" if r["resp"] not in ("OKAY", "EXOKAY") else ("w" if r["kind"] == "WRITE" else "r")
        d = " ".join(hx(x) for x in r["data"][:8]) + (" &hellip;" if len(r["data"]) > 8 else "")
        parts.append("<tr><td>%d</td><td class='%s'>%s</td><td>%s</td><td>%.1f</td><td>%s</td><td>%s</td><td>%d</td><td>%d</td><td class='%s'>%s</td><td>%s</td><td>%s</td></tr>" % (
            r["n"], cls, r["kind"], "-" if r["id"] is None else r["id"], r["start_ns"],
            "-" if r["cycles"] is None else r["cycles"], hx(r["addr"]), r["beats"], r["waits"],
            "e" if r["resp"] not in ("OKAY", "EXOKAY") else "", r["resp"], html.escape(r["info"]), d))
    parts.append("</table></body></html>\n")
    with open(path, "w") as f:
        f.write("".join(parts))


def main(argv=None):
    ap = argparse.ArgumentParser(description="Decode APB, AHB and AXI4 transactions from a VCD.")
    ap.add_argument("vcd")
    ap.add_argument("--protocol", choices=["auto", "apb", "ahb", "axi4"], default="auto")
    ap.add_argument("--scope", help="scope path (or its tail) holding the signals, if more than one matches")
    ap.add_argument("--html", help="write a table and timeline page")
    ap.add_argument("--csv", help="write a CSV")
    ap.add_argument("--json", help="write JSON")
    ap.add_argument("--quiet", action="store_true", help="no text table on stdout")
    a = ap.parse_args(argv)
    vcd, proto, scope, txs, sampler = decode(a.vcd, a.protocol, a.scope)
    rows = rows_for(vcd, sampler, txs)
    if not a.quiet:
        print_text(proto, scope, rows)
    if a.html:
        write_html(a.html, proto, scope, vcd, rows, sampler)
    if a.csv:
        write_csv(a.csv, rows)
    if a.json:
        with open(a.json, "w") as f:
            json.dump({"protocol": proto, "scope": scope, "transactions": rows}, f, indent=1)
    return 0


if __name__ == "__main__":
    sys.exit(main())
