#!/usr/bin/env python3
"""Tests for kvips_txview.  Synthetic VCDs check exact decoding; the files in
testdata/ are real KVIPS Verilator dumps whose counts are checked against what
the UVM scoreboard reported for the same run."""
import os
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kvips_txview as tv  # noqa: E402

DATA = os.path.join(HERE, "testdata")


def make_vcd(path, scope, clock, sigs, cycles):
    """sigs: name -> (width, [value at edge 0, edge 1, ...]).  The clock rises at
    10*k+5 and each value changes at 10*k, so the value 'before' edge k is
    sigs[name][k]."""
    ids = {}
    out = ["$timescale 1ns $end", "$scope module %s $end" % scope, "$var wire 1 ! %s $end" % clock]
    for i, (n, (w, _)) in enumerate(sigs.items()):
        ids[n] = chr(34 + i)
        out.append("$var wire %d %s %s $end" % (w, ids[n], n))
    out += ["$upscope $end", "$enddefinitions $end"]
    for k in range(cycles):
        out.append("#%d" % (10 * k))
        out.append("0!")
        for n, (w, vals) in sigs.items():
            v = vals[k] if k < len(vals) else vals[-1]
            out.append(("b%s %s" % (format(v, "b"), ids[n])) if w > 1 else ("%d%s" % (v, ids[n])))
        out.append("#%d" % (10 * k + 5))
        out.append("1!")
    out.append("#%d" % (10 * cycles))
    with open(path, "w") as f:
        f.write("\n".join(out) + "\n")


class SyntheticTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.p = os.path.join(self.tmp.name, "t.vcd")

    def tearDown(self):
        self.tmp.cleanup()

    def run_decode(self, proto=None):
        vcd, protocol, scope, txs, s = tv.decode(self.p, proto or "auto")
        return protocol, tv.rows_for(vcd, s, txs)

    def test_apb_zero_wait_write_and_slverr_read_with_waits(self):
        # cycle:        0  1  2  3  4  5  6  7
        sigs = {
            "PSEL":    (1, [0, 1, 1, 1, 1, 1, 1, 0]),
            "PENABLE": (1, [0, 0, 1, 0, 1, 1, 1, 0]),
            "PWRITE":  (1, [0, 1, 1, 0, 0, 0, 0, 0]),
            "PADDR":   (16, [0, 0x40, 0x40, 0x44, 0x44, 0x44, 0x44, 0]),
            "PWDATA":  (32, [0, 0xAB, 0xAB, 0, 0, 0, 0, 0]),
            "PRDATA":  (32, [0, 0, 0, 0, 0, 0, 0x1234, 0]),
            "PREADY":  (1, [1, 1, 1, 1, 0, 0, 1, 1]),
            "PSLVERR": (1, [0, 0, 0, 0, 0, 0, 1, 0]),
        }
        make_vcd(self.p, "tb.apb", "PCLK", sigs, 8)
        proto, rows = self.run_decode()
        self.assertEqual(proto, "apb")
        self.assertEqual(len(rows), 2)
        w, r = rows
        self.assertEqual((w["kind"], w["addr"], w["data"], w["waits"], w["resp"]), ("WRITE", 0x40, [0xAB], 0, "OKAY"))
        self.assertEqual((r["kind"], r["addr"], r["data"], r["waits"], r["resp"]), ("READ", 0x44, [0x1234], 2, "SLVERR"))

    def test_ahb_incr4_burst_with_a_stall(self):
        # edge:           0     1     2    3     4     5     6
        sigs = {
            "HTRANS": (2, [2,    3,    3,   3,    3,    0,    0]),
            "HREADY": (1, [1,    1,    0,   1,    1,    1,    1]),
            "HADDR":  (32, [0x100, 0x104, 0x108, 0x108, 0x10C, 0, 0]),
            "HWRITE": (1, [1, 1, 1, 1, 1, 0, 0]),
            "HSIZE":  (3, [2] * 7),
            "HBURST": (3, [3] * 7),
            "HWDATA": (32, [0, 0xD0, 0xD1, 0xD1, 0xD2, 0xD3, 0]),
            "HRDATA": (32, [0] * 7),
            "HRESP":  (2, [0] * 7),
        }
        make_vcd(self.p, "tb.ahb", "HCLK", sigs, 7)
        proto, rows = self.run_decode()
        self.assertEqual(proto, "ahb")
        self.assertEqual(len(rows), 1)
        b = rows[0]
        self.assertEqual((b["kind"], b["addr"], b["beats"], b["waits"], b["resp"]), ("WRITE", 0x100, 4, 1, "OKAY"))
        self.assertEqual(b["data"], [0xD0, 0xD1, 0xD2, 0xD3])
        self.assertIn("INCR4", b["info"])

    def test_ahb_error_response_is_reported(self):
        sigs = {
            "HTRANS": (2, [2, 0, 0]), "HREADY": (1, [1, 1, 1]), "HADDR": (32, [0x20, 0, 0]),
            "HWRITE": (1, [0, 0, 0]), "HSIZE": (3, [2] * 3), "HBURST": (3, [0] * 3),
            "HWDATA": (32, [0] * 3), "HRDATA": (32, [0, 0, 0]), "HRESP": (2, [0, 1, 0]),
        }
        make_vcd(self.p, "tb.ahb", "HCLK", sigs, 3)
        _, rows = self.run_decode()
        self.assertEqual(rows[0]["resp"], "ERROR")

    def test_axi4_write_and_interleaved_reads_by_id(self):
        z = lambda n=1: [0] * n
        # cycle:                0  1  2  3  4  5
        sigs = {
            "awvalid": (1, [1, 0, 0, 0, 0, 0]), "awready": (1, [1, 1, 1, 1, 1, 1]),
            "awid": (4, [3] * 6), "awaddr": (32, [0x100] * 6), "awlen": (8, [1] * 6),
            "awsize": (3, [3] * 6), "awburst": (2, [1] * 6),
            "wvalid": (1, [0, 1, 1, 0, 0, 0]), "wready": (1, [1] * 6),
            "wdata": (64, [0, 0x11, 0x22, 0, 0, 0]), "wlast": (1, [0, 0, 1, 0, 0, 0]),
            "bvalid": (1, [0, 0, 0, 1, 0, 0]), "bready": (1, [1] * 6),
            "bid": (4, [3] * 6), "bresp": (2, [0] * 6),
            # two reads: id 5 (1 beat) and id 6 (2 beats, interleaved with it)
            "arvalid": (1, [0, 1, 1, 0, 0, 0]), "arready": (1, [1] * 6),
            "arid": (4, [0, 5, 6, 0, 0, 0]), "araddr": (32, [0, 0x200, 0x300, 0, 0, 0]),
            "arlen": (8, [0, 0, 1, 0, 0, 0]), "arsize": (3, [3] * 6), "arburst": (2, [1] * 6),
            "rvalid": (1, [0, 0, 1, 1, 1, 0]), "rready": (1, [1] * 6),
            "rid": (4, [0, 0, 6, 5, 6, 0]), "rdata": (64, [0, 0, 0xA1, 0xB0, 0xA2, 0]),
            "rresp": (2, [0, 0, 0, 2, 0, 0]), "rlast": (1, [0, 0, 0, 1, 1, 0]),
        }
        make_vcd(self.p, "tb.axi", "aclk", sigs, 6)
        proto, rows = self.run_decode()
        self.assertEqual(proto, "axi4")
        self.assertEqual(len(rows), 3)
        wr = [r for r in rows if r["kind"] == "WRITE"][0]
        self.assertEqual((wr["id"], wr["addr"], wr["data"], wr["resp"]), (3, 0x100, [0x11, 0x22], "OKAY"))
        r5 = [r for r in rows if r["kind"] == "READ" and r["id"] == 5][0]
        r6 = [r for r in rows if r["kind"] == "READ" and r["id"] == 6][0]
        self.assertEqual((r5["data"], r5["resp"]), ([0xB0], "SLVERR"))
        self.assertEqual((r6["data"], r6["resp"]), ([0xA1, 0xA2], "OKAY"))

    def test_unknown_values_are_kept_as_x_not_crashes(self):
        sigs = {"PSEL": (1, [0, 1, 1]), "PENABLE": (1, [0, 0, 1]), "PWRITE": (1, [0, 1, 1]),
                "PADDR": (16, [0, 8, 8]), "PWDATA": (32, [0, 5, 5]), "PRDATA": (32, [0, 0, 0]), "PREADY": (1, [1, 1, 1])}
        make_vcd(self.p, "tb.apb", "PCLK", sigs, 3)
        with open(self.p) as f:
            txt = f.read().replace("b101 ", "bxx1 ", 1)
        with open(self.p, "w") as f:
            f.write(txt)
        _, rows = self.run_decode()
        self.assertEqual(len(rows), 1)

    def test_outputs_are_written(self):
        sigs = {"PSEL": (1, [0, 1, 1]), "PENABLE": (1, [0, 0, 1]), "PWRITE": (1, [0, 1, 1]),
                "PADDR": (16, [0, 8, 8]), "PWDATA": (32, [0, 5, 5]), "PRDATA": (32, [0, 0, 0]), "PREADY": (1, [1, 1, 1])}
        make_vcd(self.p, "tb.apb", "PCLK", sigs, 3)
        h, c = os.path.join(self.tmp.name, "o.html"), os.path.join(self.tmp.name, "o.csv")
        self.assertEqual(tv.main([self.p, "--html", h, "--csv", c, "--quiet"]), 0)
        with open(h) as f:
            self.assertIn("APB transactions", f.read())
        with open(c) as f:
            self.assertEqual(len(f.read().strip().splitlines()), 2)   # header + 1 row

    def test_several_matching_scopes_are_reported_not_hidden(self):
        sigs = {"PSEL": (1, [0, 1, 1]), "PENABLE": (1, [0, 0, 1]), "PWRITE": (1, [0, 1, 1]),
                "PADDR": (16, [0, 8, 8]), "PWDATA": (32, [0, 5, 5]), "PRDATA": (32, [0, 0, 0]), "PREADY": (1, [1, 1, 1])}
        make_vcd(self.p, "tb.a", "PCLK", sigs, 3)
        with open(self.p) as f:
            one = f.read()
        head, _, rest = one.partition("$enddefinitions $end\n")
        scope2 = head.split("$scope", 1)[1]
        # a second copy of the same signals in another scope, with its own ids
        two = head.replace("tb.a", "tb.a") + "$scope" + scope2.replace("tb.a", "tb.b").replace("$var wire", "$var wire")
        import subprocess
        with open(self.p, "w") as f:
            f.write(two + "$enddefinitions $end\n" + rest)
        p = subprocess.run([sys.executable, os.path.join(HERE, "kvips_txview.py"), self.p, "--quiet"], capture_output=True, text=True)
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertIn("2 scopes have the full apb signal set", p.stderr)
        self.assertIn("--scope", p.stderr)

    def test_no_known_protocol_is_an_error(self):
        make_vcd(self.p, "tb.x", "clk", {"foo": (1, [0, 1])}, 2)
        with self.assertRaises(SystemExit):
            tv.decode(self.p)


class RealDumpTests(unittest.TestCase):
    """Real dumps from the KVIPS benches on Verilator."""

    def decode(self, name):
        vcd, proto, scope, txs, s = tv.decode(os.path.join(DATA, name))
        return proto, tv.rows_for(vcd, s, txs)

    def test_apb_wait_state_test(self):
        proto, rows = self.decode("apb_wait_states.vcd")
        self.assertEqual(proto, "apb")
        self.assertEqual([(r["kind"], r["addr"], r["data"][0], r["waits"]) for r in rows],
                         [("WRITE", 0x600, 0xCAFE0001, 3), ("WRITE", 0x604, 0xCAFE0002, 3),
                          ("READ", 0x600, 0xCAFE0001, 3), ("READ", 0x604, 0xCAFE0002, 3)])

    def test_ahb_smoke_matches_the_uvm_scoreboard(self):
        # UVM scoreboard for this run: wr=39 rd=24 err=0
        proto, rows = self.decode("ahb_smoke.vcd")
        self.assertEqual(proto, "ahb")
        beats = lambda k: sum(r["beats"] for r in rows if r["kind"] == k)
        self.assertEqual((beats("WRITE"), beats("READ")), (39, 24))
        self.assertTrue(all(r["resp"] == "OKAY" for r in rows))

    def test_ahb_burst_dump_groups_beats(self):
        # UVM scoreboard for this run: wr=28 rd=28 (INCR4, INCR8 and INCR16, write then read)
        proto, rows = self.decode("ahb_incr_burst.vcd")
        self.assertEqual([(r["kind"], r["beats"]) for r in rows],
                         [("WRITE", 4), ("READ", 4), ("WRITE", 8), ("READ", 8), ("WRITE", 16), ("READ", 16)])
        for r, base in zip(rows, (0x100, 0x100, 0x200, 0x200, 0x300, 0x300)):
            self.assertEqual(r["addr"], base)
        self.assertEqual(rows[0]["data"], [0x10000000 + j for j in range(4)])
        self.assertEqual(rows[4]["data"], [0x10200000 + j for j in range(16)])
        self.assertEqual([r["info"].split()[0] for r in rows], ["INCR4", "INCR4", "INCR8", "INCR8", "INCR16", "INCR16"])

    def test_axi4_smoke_matches_the_uvm_scoreboard(self):
        # UVM scoreboard for this run: wr_txns=43 rd_txns=43, no mismatches
        proto, rows = self.decode("axi4_smoke.vcd")
        self.assertEqual(proto, "axi4")
        writes = [r for r in rows if r["kind"] == "WRITE"]
        reads = [r for r in rows if r["kind"] == "READ"]
        self.assertEqual((len(writes), len(reads)), (43, 43))
        self.assertTrue(all(r["resp"] == "OKAY" for r in rows))
        # The bench reads every burst back: same address, same data.
        for w, r in zip(writes, reads):
            self.assertEqual((w["addr"], w["data"]), (r["addr"], r["data"]))


if __name__ == "__main__":
    unittest.main()
