#!/usr/bin/env python3
"""kvips_sentinel: index a KVIPS regression bundle with Sentinel DV and check
that Sentinel sees what KVIPS recorded.

    kvips_sentinel.py index  <bundle>     # write sentinel.yaml, run sentinel-dv-index
    kvips_sentinel.py verify <bundle>     # compare the index with the run records
    kvips_sentinel.py triage <bundle>     # failing seeds with failure summaries and log lines

<bundle> is the --out folder of kvips_regress_bundle.py.  Run it with a Python
that has sentinel-dv installed (it needs duckdb for verify and triage), for
example a virtualenv with `pip install sentinel-dv`.

Sentinel DV is only read from; KVIPS does not import it.  What is compared:

  * every run record has a Sentinel test with the same name and seed;
  * the result matches (pass/fail) and a failed run has failures, a passed run none;
  * all runs of the regression share one suite and build;
  * Sentinel's time for the run lies within the run's own start and finish
    (2 s of slack).  This one is reported as a warning, because the published
    Sentinel DV 2.3.1 stamps runs with the time they were indexed, not the time
    they ran.  Builds that read the log's Date: line pass it.  --require-run-time
    turns the warning into a failure.

Exit status 0 if everything matches, 1 if not, 2 for usage or setup problems.
"""
import argparse
import glob
import json
import os
import shutil
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import kvips_manifest as km  # noqa: E402

SLACK_S = 2


def find_dir(bundle):
    hits = glob.glob(os.path.join(bundle, "artifacts", "*", "*", "regression.json"))
    if len(hits) != 1:
        raise SystemExit("expected one artifacts/<suite>/<build>/regression.json under %s, found %d" % (bundle, len(hits)))
    return os.path.dirname(hits[0])


def config_text(bundle):
    b = os.path.abspath(bundle)
    return """# Written by kvips_sentinel.py; indexes one KVIPS regression bundle.
artifact_roots:
  - %s/artifacts
index:
  type: duckdb
  path: %s/index.db
adapters:
  uvm: true
  cocotb: true
  assertions: true
  coverage: true
  waveform_summary: false
security:
  max_page_size: 200
  max_response_bytes: 2097152
redaction:
  enabled: true
  redact_paths: true
""" % (b, b)


def do_index(bundle):
    find_dir(bundle)
    cfg = os.path.join(bundle, "sentinel.yaml")
    with open(cfg, "w") as f:
        f.write(config_text(bundle))
    db = os.path.join(bundle, "index.db")
    if os.path.exists(db):
        os.remove(db)      # a stale index would mix old runs into the answer
    exe = shutil.which("sentinel-dv-index", path=os.path.dirname(sys.executable) + os.pathsep + os.environ.get("PATH", ""))
    if not exe:
        print("sentinel-dv-index not found; install it (pip install sentinel-dv) into this Python's environment", file=sys.stderr)
        return 2
    p = subprocess.run([exe, "--config", os.path.abspath(cfg), "--index-all"], capture_output=True, text=True)
    sys.stdout.write(p.stdout)
    sys.stderr.write(p.stderr)
    return p.returncode


def load_records(d):
    with open(os.path.join(d, "regression.json")) as f:
        reg = json.load(f)
    recs = []
    for r in reg["runs"]:
        if r["record"] is None:            # the run left no record; use the summary's entry
            recs.append({"test": r["test"], "seed": r["seed"], "result": r["result"], "result_reason": r["reason"],
                         "started_at": r["started_at"], "finished_at": r["finished_at"]})
            continue
        with open(os.path.join(d, r["record"])) as f:
            recs.append(json.load(f))
    return reg, recs


def read_index(bundle):
    try:
        import duckdb
    except ImportError:
        raise SystemExit("duckdb is not available; run this with the Python that has sentinel-dv installed")
    db = os.path.join(bundle, "index.db")
    if not os.path.exists(db):
        raise SystemExit("no index at %s; run 'index' first" % db)
    c = duckdb.connect(db, read_only=True)
    tests = c.execute("""select t.test_id, t.name, t.seed, t.status, t.created_at, r.suite, r.ci_build_id,
                                (select count(*) from failures f where f.test_id = t.test_id) as nfail
                         from tests t join runs r on r.run_id = t.run_id order by t.seed""").fetchall()
    out = []
    for tid, name, seed, status, created, suite, build, nfail in tests:
        out.append({"test_id": tid, "name": name, "seed": seed, "status": status, "created_at": created,
                    "suite": suite, "build": build, "failures": nfail})
    return c, out


def verify(bundle):
    d = find_dir(bundle)
    reg, recs = load_records(d)
    _, tests = read_index(bundle)
    problems, warnings = [], []
    by_key = {}
    for t in tests:
        by_key.setdefault((t["name"], t["seed"]), []).append(t)
    for m in recs:
        key = (m["test"], m["seed"])
        hit = by_key.get(key, [])
        if len(hit) != 1:
            problems.append("%s seed %s: Sentinel has %d matching tests, expected 1" % (m["test"], m["seed"], len(hit)))
            continue
        t = hit[0]
        if t["status"] != m["result"]:
            problems.append("%s seed %s: Sentinel says %s, run record says %s" % (m["test"], m["seed"], t["status"], m["result"]))
        if m["result"] == "fail" and t["failures"] == 0:
            problems.append("%s seed %s: failed run has no failures in Sentinel" % (m["test"], m["seed"]))
        if m["result"] == "pass" and t["failures"] != 0:
            problems.append("%s seed %s: passed run has %d failures in Sentinel" % (m["test"], m["seed"], t["failures"]))
        try:
            ts = km.parse_iso(t["created_at"].split(".")[0].rstrip("Z") + "Z").timestamp()
            lo = km.parse_iso(m["started_at"]).timestamp() - SLACK_S
            hi = km.parse_iso(m["finished_at"]).timestamp() + SLACK_S
            if not lo <= ts <= hi:
                warnings.append("%s seed %s: Sentinel time %s is outside the run (%s to %s)" % (
                    m["test"], m["seed"], t["created_at"], m["started_at"], m["finished_at"]))
        except (ValueError, AttributeError):
            warnings.append("%s seed %s: unreadable Sentinel time %r" % (m["test"], m["seed"], t["created_at"]))
    if len(tests) != len(recs):
        problems.append("Sentinel has %d tests, the bundle has %d run records" % (len(tests), len(recs)))
    if len({(t["suite"], t["build"]) for t in tests}) != 1:
        problems.append("runs are spread over more than one suite/build: %s" % sorted({(t["suite"], t["build"]) for t in tests}))
    return recs, tests, problems, warnings


def triage(bundle):
    c, tests = read_index(bundle)
    out = []
    for t in tests:
        if t["status"] == "pass":
            continue
        rows = c.execute("""select f.summary, f.component, f.time_ns, e.path, e.start_line, e.end_line
                            from failures f left join evidence e on e.owner_kind = 'failure' and e.owner_id = f.failure_id
                            where f.test_id = ? order by e.start_line""", [t["test_id"]]).fetchall()
        first = rows[0] if rows else None
        out.append({"test": t["name"], "seed": t["seed"], "failures": t["failures"],
                    "first_failure": first[0] if first else None,
                    "component": first[1] if first else None,
                    "log": first[3] if first else None,
                    "lines": [first[4], rows[-1][5]] if (first and first[4] is not None) else None})
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["index", "verify", "triage"])
    ap.add_argument("bundle")
    ap.add_argument("--json", action="store_true", help="machine-readable output (verify, triage)")
    ap.add_argument("--require-run-time", action="store_true",
                    help="verify: fail, not warn, if Sentinel's run times are not the runs' own")
    a = ap.parse_args(argv)
    if a.cmd == "index":
        return do_index(a.bundle)
    if a.cmd == "triage":
        res = triage(a.bundle)
        if a.json:
            print(json.dumps(res, indent=1))
        else:
            for r in res:
                if r["failures"] == 0:
                    print("FAIL %s seed %s: Sentinel DV recorded no failure events (see the run record's result_reason)" % (r["test"], r["seed"]))
                    continue
                print("FAIL %s seed %s: %d failures; first: %s" % (r["test"], r["seed"], r["failures"], r["first_failure"]))
                if r["log"] and r["lines"]:
                    print("     evidence: %s lines %s-%s" % (r["log"], r["lines"][0], r["lines"][1]))
                else:
                    print("     evidence: no log lines recorded")
            if not res:
                print("no failing runs")
        return 0
    recs, tests, problems, warnings = verify(a.bundle)
    if a.require_run_time:
        problems, warnings = problems + warnings, []
    if a.json:
        print(json.dumps({"runs": len(recs), "sentinel_tests": len(tests), "problems": problems, "warnings": warnings}, indent=1))
    else:
        print("%d run records, %d Sentinel tests, %d problems, %d warnings" % (len(recs), len(tests), len(problems), len(warnings)))
        for p in problems:
            print("  - " + p)
        for w in warnings:
            print("  ! " + w)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
