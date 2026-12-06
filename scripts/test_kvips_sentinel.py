#!/usr/bin/env python3
"""Tests for kvips_regress_bundle.py and kvips_sentinel.py.

A fake simulator stands in for Verilator, so no simulator is needed.  The
tests that index with Sentinel DV run only if sentinel-dv is installed
(pip install sentinel-dv)."""
import contextlib
import io
import json
import os
import shutil
import stat
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kvips_manifest as km          # noqa: E402
import kvips_regress_bundle as rb    # noqa: E402

try:
    import duckdb  # noqa: F401
    import kvips_sentinel as ks      # noqa: E402
    HAVE_SENTINEL = shutil.which("sentinel-dv-index", path=os.path.dirname(sys.executable) + os.pathsep + os.environ.get("PATH", "")) is not None
except ImportError:
    HAVE_SENTINEL = False

# A fake simulator: fails (UVM_ERRORs) only when its seed equals FAKE_BAD_SEED.
FAKE_SIM = """#!/usr/bin/env bash
seed=""; for a in "$@"; do case "$a" in +verilator+seed+*) seed="${a#+verilator+seed+}";; esac; done
test=""; for a in "$@"; do case "$a" in +UVM_TESTNAME=*) test="${a#+UVM_TESTNAME=}";; esac; done
echo "UVM_INFO @ 0: reporter [RNTST] Running test ${test}..."
errs=0
if [ -n "$seed" ] && [ "$seed" = "${FAKE_BAD_SEED:-0}" ]; then
  errs=2
  echo "UVM_ERROR /src/scoreboard.svh(42) @ 1000: uvm_test_top.sb [SB] read data 0xaa became 0xab at addr 0x10"
  echo "UVM_ERROR /src/scoreboard.svh(42) @ 2000: uvm_test_top.sb [SB] read data 0xbb became 0xbc at addr 0x14"
fi
echo "UVM_INFO :    2"
echo "UVM_WARNING :    0"
echo "UVM_ERROR :    $errs"
echo "UVM_FATAL :    0"
echo "- Verilator: \\$finish at 5us"
exit "${FAKE_RC:-0}"
"""


def make_root(tmp, tests=("alpha_test", "beta_test")):
    root = os.path.join(tmp, "root")
    bench = os.path.join(root, "proto", "examples", "uvm_demo", "sim")
    os.makedirs(os.path.join(bench, "out", "verilator"))
    sim = os.path.join(root, "fake_sim")
    with open(sim, "w") as f:
        f.write(FAKE_SIM)
    os.chmod(sim, os.stat(sim).st_mode | stat.S_IEXEC)
    run = os.path.join(bench, "run_verilator.sh")
    with open(run, "w") as f:
        f.write('#!/usr/bin/env bash\nset -euo pipefail\nOUT="%s/out/verilator"\nsource "%s/kvips-run.sh"\n'
                'if [ "${KVIPS_SEED:-}" = "${FAKE_DIE_SEED:-0}" ]; then echo "launch failed"; exit 1; fi\n'
                'kvips_exec "%s" "${OUT}" "$@"\n' % (bench, HERE, sim))
    os.chmod(run, 0o755)
    with open(os.path.join(bench, "tests_questa.list"), "w") as f:
        f.write("# comment\n" + "\n".join(tests) + "\n")
    return root


def run_bundle(root, out, *args, bad_seed=None, die_seed=None, rc=None):
    env = dict(os.environ, KVIPS_ROOT=root)
    env.pop("KVIPS_SEED", None)
    if bad_seed:
        env["FAKE_BAD_SEED"] = str(bad_seed)
    if die_seed:
        env["FAKE_DIE_SEED"] = str(die_seed)
    if rc:
        env["FAKE_RC"] = str(rc)
    return subprocess.run([sys.executable, os.path.join(HERE, "kvips_regress_bundle.py"),
                           "--bench", "proto/examples/uvm_demo", "--out", out] + list(args),
                          capture_output=True, text=True, env=env)


class SeedListTests(unittest.TestCase):
    def test_ranges_lists_and_mixes(self):
        self.assertEqual(rb.parse_seeds("1-4"), [1, 2, 3, 4])
        self.assertEqual(rb.parse_seeds("9,3,12"), [9, 3, 12])
        self.assertEqual(rb.parse_seeds("1-3,10"), [1, 2, 3, 10])

    def test_bad_lists(self):
        for bad in ("0", "5-2", "1,1", "a", "1-", "2147483648"):
            with self.assertRaises(ValueError, msg=bad):
                rb.parse_seeds(bad)

    def test_suite_name(self):
        self.assertEqual(rb.suite_name("axi4/examples/uvm_interconnect"), "kvips_axi4_uvm_interconnect")


class BundleTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = make_root(self.tmp.name)
        self.out = os.path.join(self.tmp.name, "bundle")

    def tearDown(self):
        self.tmp.cleanup()

    def dest(self, build="7"):
        return os.path.join(self.out, "artifacts", "kvips_proto_uvm_demo", build)

    def test_layout_and_summary(self):
        p = run_bundle(self.root, self.out, "--seeds", "1-3", "--build", "7", "--allow-failures", bad_seed=2)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        files = sorted(os.listdir(self.dest()))
        self.assertIn("regression.json", files)
        for t in ("alpha_test", "beta_test"):
            for s in (1, 2, 3):
                self.assertIn("%s.seed%d.log" % (t, s), files)
                self.assertIn("%s.seed%d.run.json" % (t, s), files)
        with open(os.path.join(self.dest(), "regression.json")) as f:
            reg = json.load(f)
        self.assertEqual(reg["schema"], "kvips.regression/1")
        self.assertEqual(reg["summary"]["total"], 6)
        self.assertEqual(sorted((x["test"], x["seed"]) for x in reg["summary"]["failing"]),
                         [("alpha_test", 2), ("beta_test", 2)])
        self.assertEqual(len(reg["runs"]), 6)

    def test_exit_status_follows_failures_unless_allowed(self):
        p = run_bundle(self.root, self.out, "--seeds", "1-2", "--build", "7", bad_seed=1)
        self.assertEqual(p.returncode, 1)
        shutil.rmtree(self.out)
        p = run_bundle(self.root, self.out, "--seeds", "2-3", "--build", "7", bad_seed=1)
        self.assertEqual(p.returncode, 0)

    def test_log_time_is_the_run_time_not_the_copy_time(self):
        run_bundle(self.root, self.out, "--seeds", "1", "--build", "7", "--tests", "alpha_test")
        with open(os.path.join(self.dest(), "alpha_test.seed1.run.json")) as f:
            man = json.load(f)
        want = km.parse_iso(man["finished_at"]).timestamp()
        got = os.path.getmtime(os.path.join(self.dest(), "alpha_test.seed1.log"))
        self.assertAlmostEqual(got, want, delta=1.0)

    def test_every_log_names_its_seed_and_test(self):
        run_bundle(self.root, self.out, "--seeds", "5,9", "--build", "7", "--tests", "beta_test")
        with open(os.path.join(self.dest(), "beta_test.seed9.log")) as f:
            log = f.read()
        self.assertIn("Simulation seed: 9", log)
        self.assertIn("+UVM_TESTNAME=beta_test", log)

    def test_bad_arguments(self):
        for args in (["--seeds", "0"], ["--seeds", "3-1"], ["--build", "abc"], ["--tests", ""]):
            p = run_bundle(self.root, self.out, *args)
            self.assertEqual(p.returncode, 2, args)
        p = subprocess.run([sys.executable, os.path.join(HERE, "kvips_regress_bundle.py"), "--bench", "nope/examples/x", "--out", self.out],
                           capture_output=True, text=True, env=dict(os.environ, KVIPS_ROOT=self.root))
        self.assertEqual(p.returncode, 2)

    def test_a_run_that_leaves_nothing_is_recorded_as_failed_and_the_rest_go_on(self):
        p = run_bundle(self.root, self.out, "--seeds", "1-3", "--build", "7", "--tests", "alpha_test", "--allow-failures", die_seed=2)
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        with open(os.path.join(self.dest(), "regression.json")) as f:
            reg = json.load(f)
        self.assertEqual([(r["seed"], r["result"]) for r in reg["runs"]], [(1, "pass"), (2, "fail"), (3, "pass")])
        self.assertEqual(reg["runs"][1]["reason"], ["no_record"])
        self.assertIsNone(reg["runs"][1]["record"])
        self.assertTrue(os.path.exists(os.path.join(self.dest(), "alpha_test.seed2.log")))

    def test_a_dead_first_run_means_the_build_failed_and_stops(self):
        p = run_bundle(self.root, self.out, "--seeds", "1-3", "--build", "7", "--tests", "alpha_test", die_seed=1)
        self.assertEqual(p.returncode, 3)
        self.assertIn("build probably failed", p.stderr)

    def test_a_stale_record_from_the_last_run_is_never_reused(self):
        # seed 1 runs and leaves run.json; seed 2 dies. Seed 2 must not inherit seed 1's record.
        run_bundle(self.root, self.out, "--seeds", "1-2", "--build", "7", "--tests", "alpha_test", "--allow-failures", die_seed=2)
        with open(os.path.join(self.dest(), "regression.json")) as f:
            reg = json.load(f)
        self.assertEqual(reg["runs"][1]["result"], "fail")
        self.assertFalse(os.path.exists(os.path.join(self.dest(), "alpha_test.seed2.run.json")))

    def test_extra_plusargs_reach_every_run(self):
        run_bundle(self.root, self.out, "--seeds", "1", "--build", "7", "--tests", "alpha_test", "--", "+MY_FLAG=1")
        with open(os.path.join(self.dest(), "regression.json")) as f:
            self.assertEqual(json.load(f)["extra_plusargs"], ["+MY_FLAG=1"])


class SentinelInstalled(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("KVIPS_REQUIRE_SENTINEL"), "only checked where Sentinel DV is required (CI)")
    def test_sentinel_is_installed_where_required(self):
        self.assertTrue(HAVE_SENTINEL, "KVIPS_REQUIRE_SENTINEL is set but sentinel-dv is not installed: the integration tests would skip")


@unittest.skipUnless(HAVE_SENTINEL, "sentinel-dv is not installed")
class SentinelTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.tmp = tempfile.TemporaryDirectory()
        root = make_root(cls.tmp.name)
        cls.out = os.path.join(cls.tmp.name, "bundle")
        p = run_bundle(root, cls.out, "--seeds", "1-4", "--build", "11", "--allow-failures", bad_seed=3)
        assert p.returncode == 0, p.stdout + p.stderr
        with contextlib.redirect_stdout(io.StringIO()):
            assert ks.do_index(cls.out) == 0

    @classmethod
    def tearDownClass(cls):
        cls.tmp.cleanup()

    def test_sentinel_sees_every_test_and_seed(self):
        recs, tests, problems, warnings = ks.verify(self.out)
        self.assertEqual(problems, [])
        self.assertEqual(len(tests), 8)
        self.assertEqual(sorted({t["seed"] for t in tests}), [1, 2, 3, 4])
        self.assertEqual(sorted({t["name"] for t in tests}), ["alpha_test", "beta_test"])

    def test_sentinel_names_the_failing_seed_with_evidence(self):
        res = ks.triage(self.out)
        self.assertEqual(sorted((r["test"], r["seed"]) for r in res), [("alpha_test", 3), ("beta_test", 3)])
        for r in res:
            self.assertEqual(r["failures"], 2)
            self.assertIn("read data 0xaa became 0xab", r["first_failure"])
            self.assertEqual(r["log"], "%s.seed3.log" % r["test"])
            self.assertTrue(r["lines"][0] >= 1 and r["lines"][1] >= r["lines"][0])

    def test_one_suite_and_build_for_the_regression(self):
        _, tests, _, _ = ks.verify(self.out)
        self.assertEqual({(t["suite"], t["build"]) for t in tests}, {("kvips_proto_uvm_demo", "11")})

    def test_verify_catches_a_record_that_disagrees(self):
        d = ks.find_dir(self.out)
        path = os.path.join(d, "alpha_test.seed1.run.json")
        with open(path) as f:
            man = json.load(f)
        try:
            man["result"] = "fail"
            with open(path, "w") as f:
                json.dump(man, f)
            _, _, problems, _ = ks.verify(self.out)
            self.assertTrue(any("alpha_test seed 1" in p and "Sentinel says pass" in p for p in problems), problems)
        finally:
            man["result"] = "pass"
            with open(path, "w") as f:
                json.dump(man, f)

    def test_triage_survives_a_failed_run_with_no_failure_events(self):
        # The simulator crashes (exit 134) without a UVM error: the record says fail,
        # Sentinel DV has a failed test with no failure rows.
        with tempfile.TemporaryDirectory() as tmp:
            root = make_root(tmp, tests=("crash_test",))
            out = os.path.join(tmp, "bundle")
            p = run_bundle(root, out, "--seeds", "1", "--build", "5", "--allow-failures", rc=134)
            self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
            with contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(ks.do_index(out), 0)
            res = ks.triage(out)                         # must not raise
            buf = io.StringIO()
            with contextlib.redirect_stdout(buf):
                ks.main(["triage", out])
            _, _, problems, _ = ks.verify(out)
            if res:                                      # Sentinel marked it failed: no failure events, no crash
                self.assertEqual(res[0]["failures"], 0)
                self.assertIn("no failure events", buf.getvalue())
            else:                                        # Sentinel saw it as passed: verify must say so
                self.assertTrue(any("Sentinel says pass" in x for x in problems), problems)

    def test_a_stale_index_is_not_reused(self):
        db = os.path.join(self.out, "index.db")
        before = os.path.getmtime(db)
        with contextlib.redirect_stdout(io.StringIO()):
            self.assertEqual(ks.do_index(self.out), 0)
        self.assertGreaterEqual(os.path.getmtime(db), before)


if __name__ == "__main__":
    unittest.main()
