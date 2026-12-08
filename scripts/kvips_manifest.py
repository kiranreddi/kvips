#!/usr/bin/env python3
"""kvips_manifest: the run record written next to every KVIPS simulation log.

Called by scripts/kvips-run.sh after a simulation finishes:

    kvips_manifest.py finish --log run.log --out run.json --test T --bench B \\
        --seed 7 --seed-source env --started ISO --finished ISO --exit-code 0 \\
        --simulator "Verilator 5.054"

It reads the finished log, appends two result lines to it (the second one is
the form Sentinel DV and many other log scrapers look for), and writes a JSON
manifest.  See docs/regression-manifest.md for the schema.

    kvips_manifest.py now           # prints "<epoch> <ISO-8601 UTC>"

Standard library only.
"""
import argparse
import datetime
import json
import os
import re
import secrets
import subprocess
import sys

SCHEMA = "kvips.run/1"
SEED_MIN, SEED_MAX = 1, 2147483647      # what +verilator+seed accepts


def now_iso(epoch=None):
    t = datetime.datetime.fromtimestamp(epoch if epoch is not None else datetime.datetime.now().timestamp(),
                                        datetime.timezone.utc)
    return t.strftime("%Y-%m-%dT%H:%M:%SZ")


def parse_iso(s):
    return datetime.datetime.strptime(s, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc)


def valid_seed(text):
    """Return the seed as int, or raise ValueError."""
    if not re.fullmatch(r"[0-9]+", text or ""):
        raise ValueError("seed must be a whole number, got %r" % (text,))
    n = int(text)
    if not SEED_MIN <= n <= SEED_MAX:
        raise ValueError("seed must be between %d and %d, got %d" % (SEED_MIN, SEED_MAX, n))
    return n


_SUMMARY = re.compile(r"^UVM_(INFO|WARNING|ERROR|FATAL)\s*:\s*(\d+)\s*$", re.M)
_VERILATOR_ERR = re.compile(r"^%Error", re.M)
_EXIT_STATUS = re.compile(r"^- Verilator: \$finish at ", re.M)


def parse_log(text):
    """Counts from a UVM report summary, plus Verilator errors.

    The last summary in the log wins (some benches print one per phase)."""
    counts = {}
    for sev, n in _SUMMARY.findall(text):
        counts[sev.lower()] = int(n)
    return {
        "summary_found": bool(counts),
        "info": counts.get("info", 0),
        "warning": counts.get("warning", 0),
        "error": counts.get("error", 0),
        "fatal": counts.get("fatal", 0),
        "simulator_errors": len(_VERILATOR_ERR.findall(text)),
        "finished": bool(_EXIT_STATUS.search(text)),
    }


def decide(counts, exit_code):
    """('pass'|'fail', [reasons])"""
    why = []
    if exit_code != 0:
        why.append("exit_code=%d" % exit_code)
    if not counts["summary_found"]:
        why.append("no_uvm_summary")
    if counts["error"]:
        why.append("uvm_error=%d" % counts["error"])
    if counts["fatal"]:
        why.append("uvm_fatal=%d" % counts["fatal"])
    if counts["simulator_errors"]:
        why.append("simulator_error=%d" % counts["simulator_errors"])
    return ("fail" if why else "pass"), why


def git_info(root):
    def run(*a):
        try:
            return subprocess.run(["git", "-C", root] + list(a), capture_output=True, text=True, timeout=10).stdout.strip()
        except (OSError, subprocess.SubprocessError):
            return ""
    commit = run("rev-parse", "HEAD")
    if not commit:
        return None
    return {"commit": commit, "dirty": bool(run("status", "--porcelain", "--untracked-files=no"))}


def build_manifest(a, counts, result, why, root):
    started, finished = parse_iso(a.started), parse_iso(a.finished)
    sim_name, _, sim_ver = (a.simulator or "").partition(" ")
    seed = int(a.seed) if a.seed else None
    return {
        "schema": SCHEMA,
        "run_id": a.run_id or ("kvips-" + a.started.replace("-", "").replace(":", "") + "-" + secrets.token_hex(3)),
        "test": a.test or "unknown",
        "bench": a.bench,
        "seed": seed,
        "seed_source": a.seed_source,          # arg | env | default
        "result": result,
        "result_reason": why,
        "exit_code": a.exit_code,
        "started_at": a.started,
        "finished_at": a.finished,
        "duration_s": int((finished - started).total_seconds()),
        "simulator": {"name": sim_name or None, "version": sim_ver or None},
        "uvm": {k: counts[k] for k in ("info", "warning", "error", "fatal")},
        "simulator_errors": counts["simulator_errors"],
        "log": os.path.basename(a.log),
        "git": git_info(root),
        "platform": {"system": os.uname().sysname, "machine": os.uname().machine},
    }


def finish(a):
    with open(a.log, "r", errors="replace") as f:
        text = f.read()
    counts = parse_log(text)
    result, why = decide(counts, a.exit_code)
    root = a.root or os.getcwd()
    man = build_manifest(a, counts, result, why, root)
    with open(a.log, "a") as f:
        f.write("KVIPS result: %s seed=%s errors=%d fatals=%d warnings=%d exit_code=%d test=%s\n" % (
            result, man["seed"] if man["seed"] is not None else "default",
            counts["error"], counts["fatal"], counts["warning"], a.exit_code, man["test"]))
        f.write("FINAL RESULT: %s\n" % ("PASS" if result == "pass" else "FAIL"))
    with open(a.out, "w") as f:
        json.dump(man, f, indent=2)
        f.write("\n")
    return 0


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest="cmd", required=True)
    sub.add_parser("now")
    v = sub.add_parser("validate-seed")
    v.add_argument("seed")
    f = sub.add_parser("finish")
    f.add_argument("--log", required=True)
    f.add_argument("--out", required=True)
    f.add_argument("--test")
    f.add_argument("--bench", default="")
    f.add_argument("--seed", default="")
    f.add_argument("--seed-source", default="default", choices=["arg", "env", "default"])
    f.add_argument("--started", required=True)
    f.add_argument("--finished", required=True)
    f.add_argument("--exit-code", type=int, required=True)
    f.add_argument("--simulator", default="")
    f.add_argument("--run-id", default="")
    f.add_argument("--root", default="")
    a = ap.parse_args(argv)
    if a.cmd == "now":
        import time
        t = time.time()
        print("%.3f %s" % (t, now_iso(t)))
        return 0
    if a.cmd == "validate-seed":
        try:
            valid_seed(a.seed)
        except ValueError as e:
            print("kvips: %s" % e, file=sys.stderr)
            return 2
        return 0
    return finish(a)


if __name__ == "__main__":
    sys.exit(main())
