#!/usr/bin/env python3
"""Tests for kvips_manifest.py and kvips-run.sh (seed handling and run records).

The shell function is exercised with a fake simulator binary, so no Verilator
is needed."""
import json
import os
import re
import stat
import subprocess
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kvips_manifest as km  # noqa: E402

PASS_LOG = """UVM_INFO @ 0: reporter [RNTST] Running test t...
--- UVM Report Summary ---
** Report counts by severity
UVM_INFO :    8
UVM_WARNING :    0
UVM_ERROR :    0
UVM_FATAL :    0
- Verilator: $finish at 50us; walltime 0.1 s
"""
FAIL_LOG = PASS_LOG.replace("UVM_ERROR :    0", "UVM_ERROR :    2").replace("UVM_FATAL :    0", "UVM_FATAL :    1")


class ParseTests(unittest.TestCase):
    def test_counts_from_a_summary(self):
        c = km.parse_log(FAIL_LOG)
        self.assertEqual((c["info"], c["warning"], c["error"], c["fatal"]), (8, 0, 2, 1))
        self.assertTrue(c["summary_found"] and c["finished"])

    def test_last_summary_wins(self):
        c = km.parse_log(FAIL_LOG + PASS_LOG)
        self.assertEqual((c["error"], c["fatal"]), (0, 0))

    def test_no_summary_means_the_run_did_not_finish(self):
        c = km.parse_log("UVM_INFO @ 0: starting\n")
        self.assertFalse(c["summary_found"])
        result, why = km.decide(c, 0)
        self.assertEqual(result, "fail")
        self.assertIn("no_uvm_summary", why)

    def test_decide(self):
        self.assertEqual(km.decide(km.parse_log(PASS_LOG), 0), ("pass", []))
        r, why = km.decide(km.parse_log(FAIL_LOG), 0)
        self.assertEqual(r, "fail")
        self.assertIn("uvm_error=2", why)
        self.assertIn("uvm_fatal=1", why)
        r, why = km.decide(km.parse_log(PASS_LOG), 134)
        self.assertEqual((r, why), ("fail", ["exit_code=134"]))
        r, why = km.decide(km.parse_log("%Error: something\n" + PASS_LOG), 0)
        self.assertEqual((r, why), ("fail", ["simulator_error=1"]))

    def test_warnings_are_counted_but_do_not_fail_the_record(self):
        c = km.parse_log(PASS_LOG.replace("UVM_WARNING :    0", "UVM_WARNING :    3"))
        self.assertEqual(km.decide(c, 0)[0], "pass")
        self.assertEqual(c["warning"], 3)

    def test_seed_range_is_what_verilator_accepts(self):
        for ok in ("1", "7", "2147483647"):
            self.assertEqual(km.valid_seed(ok), int(ok))
        for bad in ("0", "-1", "2147483648", "abc", "", "1.5", "0x10"):
            with self.assertRaises(ValueError, msg=bad):
                km.valid_seed(bad)


class CocotbHelperTests(unittest.TestCase):
    def setUp(self):
        import run_cocotb_verilator as rc
        self.rc = rc
        self.tmp = tempfile.TemporaryDirectory()
        self.old = os.environ.get("KVIPS_VERILATOR_BIN")

    def tearDown(self):
        if self.old is None:
            os.environ.pop("KVIPS_VERILATOR_BIN", None)
        else:
            os.environ["KVIPS_VERILATOR_BIN"] = self.old
        self.tmp.cleanup()

    def test_verilator_bin_may_be_a_directory_or_the_executable(self):
        d = os.path.join(self.tmp.name, "bin")
        os.makedirs(d)
        exe = os.path.join(d, "verilator")
        open(exe, "w").close()
        os.environ["KVIPS_VERILATOR_BIN"] = d
        self.assertEqual(str(self.rc.find_verilator_bin()), d)
        os.environ["KVIPS_VERILATOR_BIN"] = exe
        self.assertEqual(str(self.rc.find_verilator_bin()), d)

    def test_a_bad_verilator_bin_is_reported_not_ignored(self):
        os.environ["KVIPS_VERILATOR_BIN"] = os.path.join(self.tmp.name, "nowhere")
        import contextlib
        import io
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            self.assertIsNone(self.rc.find_verilator_bin())
        self.assertIn("neither a directory nor a file", err.getvalue())

    def test_results_are_read_from_cocotb_xml(self):
        x = os.path.join(self.tmp.name, "results.xml")
        with open(x, "w") as f:
            f.write('<testsuites><testsuite><testcase name="a"/><testcase name="b"><failure/></testcase>'
                    '<testcase name="c"><skipped/></testcase></testsuite></testsuites>')
        r = self.rc.read_results(__import__("pathlib").Path(x))
        self.assertEqual([t["result"] for t in r["tests"]], ["pass", "fail", "skip"])
        self.assertEqual(r["failed"], 1)


FAKE_SIM = """#!/usr/bin/env bash
# fake simulator: prints its arguments, then a UVM summary chosen by FAKE_ERRORS
echo "ARGS: $*"
echo "UVM_INFO @ 0: reporter [RNTST] Running test x..."
echo "UVM_WARNING :    0"
echo "UVM_ERROR :    ${FAKE_ERRORS:-0}"
echo "UVM_FATAL :    0"
echo "- Verilator: \\$finish at 1us"
exit "${FAKE_RC:-0}"
"""


class ShellTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.sim = os.path.join(self.tmp.name, "fake_sim")
        with open(self.sim, "w") as f:
            f.write(FAKE_SIM)
        os.chmod(self.sim, os.stat(self.sim).st_mode | stat.S_IEXEC)
        self.out = os.path.join(self.tmp.name, "out")
        os.makedirs(self.out)

    def tearDown(self):
        self.tmp.cleanup()

    def run_exec(self, *args, env=None):
        e = {k: v for k, v in os.environ.items() if not k.startswith(("KVIPS_", "FAKE_"))}
        e.update(env or {})
        cmd = 'set -euo pipefail; source "%s/kvips-run.sh"; kvips_exec "%s" "%s" "$@"' % (HERE, self.sim, self.out)
        p = subprocess.run(["bash", "-c", cmd, "x"] + list(args), capture_output=True, text=True, env=e)
        man = None
        mp = os.path.join(self.out, "run.json")
        if os.path.exists(mp):
            with open(mp) as f:
                man = json.load(f)
        log = ""
        lp = os.path.join(self.out, "run.log")
        if os.path.exists(lp):
            with open(lp) as f:
                log = f.read()
        return p, man, log

    def test_default_seed_is_recorded_as_default(self):
        p, man, log = self.run_exec("+UVM_TESTNAME=t1")
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertIsNone(man["seed"])
        self.assertEqual(man["seed_source"], "default")
        self.assertNotIn("+verilator+seed", log)
        self.assertNotIn("Simulation seed:", log)
        self.assertIn("seed=default", log)
        self.assertIn("KVIPS run: +UVM_TESTNAME=t1 ", log)

    def test_env_seed_is_passed_and_recorded(self):
        p, man, log = self.run_exec("+UVM_TESTNAME=t1", env={"KVIPS_SEED": "42"})
        self.assertEqual(p.returncode, 0, p.stderr)
        self.assertEqual((man["seed"], man["seed_source"]), (42, "env"))
        self.assertIn("ARGS: +UVM_TESTNAME=t1 +verilator+seed+42", log)
        self.assertIn("Simulation seed: 42", log)

    def test_argument_seed_wins_over_env(self):
        p, man, log = self.run_exec("+UVM_TESTNAME=t1", "+verilator+seed+9", env={"KVIPS_SEED": "42"})
        self.assertEqual((man["seed"], man["seed_source"]), (9, "arg"))
        self.assertEqual(log.count("ARGS: +UVM_TESTNAME=t1 +verilator+seed+9"), 1)
        self.assertNotIn("seed+42", log)

    def test_invalid_seed_stops_before_running(self):
        for bad in ("0", "abc", "2147483648"):
            p, man, log = self.run_exec("+UVM_TESTNAME=t1", env={"KVIPS_SEED": bad})
            self.assertEqual(p.returncode, 2, bad)
            self.assertIn("seed must be", p.stderr)
            self.assertFalse(os.path.exists(os.path.join(self.out, "run.log")), bad)

    def test_header_and_footer_are_what_log_scrapers_expect(self):
        p, man, log = self.run_exec("+UVM_TESTNAME=t1", env={"KVIPS_SEED": "3"})
        lines = log.splitlines()
        self.assertRegex(lines[0], r"^Date: \d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$")
        self.assertEqual(lines[-1], "FINAL RESULT: PASS")
        self.assertTrue(lines[-2].startswith("KVIPS result: pass seed=3"))
        self.assertTrue(lines[-2].endswith("test=t1"))
        # the first test-like word is the +UVM_TESTNAME one
        self.assertIn("+UVM_TESTNAME=t1", lines[1])
        self.assertNotRegex(lines[1].replace("+UVM_TESTNAME=t1", ""), r"(?i)\btest\s+\w")

    def test_a_failing_run_is_a_failing_record_and_keeps_the_exit_code(self):
        p, man, log = self.run_exec("+UVM_TESTNAME=t1", env={"FAKE_ERRORS": "4", "KVIPS_SEED": "11"})
        self.assertEqual(p.returncode, 0)                 # the simulator itself exited 0
        self.assertEqual(man["result"], "fail")
        self.assertIn("uvm_error=4", man["result_reason"])
        self.assertEqual(log.splitlines()[-1], "FINAL RESULT: FAIL")
        p, man, log = self.run_exec("+UVM_TESTNAME=t1", env={"FAKE_RC": "7"})
        self.assertEqual(p.returncode, 7)                 # exit status is the simulator's
        self.assertEqual(man["exit_code"], 7)

    def test_the_callers_errexit_setting_is_restored(self):
        for flag, want in (("set -e", "on"), ("set +e", "off")):
            cmd = '%s; source "%s/kvips-run.sh"; kvips_exec "%s" "%s" +UVM_TESTNAME=t1 >/dev/null; ' \
                  'case $- in *e*) echo on;; *) echo off;; esac' % (flag, HERE, self.sim, self.out)
            p = subprocess.run(["bash", "-c", cmd], capture_output=True, text=True,
                               env={k: v for k, v in os.environ.items() if not k.startswith(("KVIPS_", "FAKE_"))})
            self.assertEqual(p.stdout.strip().splitlines()[-1], want, flag)

    def test_manifest_fields(self):
        p, man, log = self.run_exec("+UVM_TESTNAME=t1", env={"KVIPS_SEED": "5", "KVIPS_RUN_ID": "reg-1"})
        for k in ("schema", "run_id", "test", "bench", "seed", "seed_source", "result", "result_reason", "exit_code",
                  "started_at", "finished_at", "duration_s", "simulator", "uvm", "simulator_errors", "log", "git", "platform"):
            self.assertIn(k, man)
        self.assertEqual(man["schema"], "kvips.run/1")
        self.assertEqual(man["test"], "t1")
        self.assertEqual(man["log"], "run.log")
        self.assertRegex(man["started_at"], r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ$")
        self.assertTrue(os.path.exists(os.path.join(self.out, "t1.run.json")))
        # no hostname or user name in the record
        blob = json.dumps(man)
        self.assertNotIn(os.uname().nodename, blob)
        self.assertNotIn(os.environ.get("USER", "\0"), blob)


if __name__ == "__main__":
    unittest.main()
