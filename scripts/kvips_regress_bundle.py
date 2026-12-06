#!/usr/bin/env python3
"""kvips_regress_bundle: run a KVIPS bench over tests and seeds and collect the
logs and run records into one folder that Sentinel DV (or a person) can read.

    kvips_regress_bundle.py --bench axi4/examples/uvm_interconnect \\
        --tests axi4_ic_smoke_test --seeds 1-6 --out regress_out \\
        --allow-failures -- +KVIPS_IC_FAULT_AT_SEED=4

Layout (the artifacts/<suite>/<build>/ shape is the one Sentinel DV groups into
a single run):

    <out>/artifacts/<suite>/<build>/
        <test>.seed<N>.log          the simulation log, with Date, seed and result lines
        <test>.seed<N>.run.json     the run record (schema kvips.run/1)
        regression.json             the summary (schema kvips.regression/1)

Everything after "--" is passed to every simulation as extra plusargs.
Standard library only; it calls the bench's own sim/run_verilator.sh.
"""
import argparse
import json
import os
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.environ.get("KVIPS_ROOT") or os.path.dirname(HERE)   # KVIPS_ROOT is for the tests
sys.path.insert(0, HERE)
import kvips_manifest as km  # noqa: E402


def parse_seeds(text):
    """'1-6' -> [1..6]; '3,9,12' -> [3, 9, 12]; both may be mixed."""
    out = []
    for part in text.split(","):
        part = part.strip()
        if "-" in part:
            a, b = part.split("-", 1)
            lo, hi = km.valid_seed(a), km.valid_seed(b)
            if hi < lo:
                raise ValueError("seed range %s is backwards" % part)
            out.extend(range(lo, hi + 1))
        else:
            out.append(km.valid_seed(part))
    if len(set(out)) != len(out):
        raise ValueError("duplicate seeds in %r" % text)
    return out


def tests_of(bench_dir):
    lst = os.path.join(bench_dir, "sim", "tests_questa.list")
    with open(lst) as f:
        return [ln.strip() for ln in f if ln.strip() and not ln.lstrip().startswith("#")]


def suite_name(bench):
    parts = bench.strip("/").split("/")
    # axi4/examples/uvm_interconnect -> kvips_axi4_uvm_interconnect
    return "kvips_%s_%s" % (parts[0], parts[-1])


def first_build_failed(runs, proc):
    """True if nothing has run yet, so a missing record means the build itself failed."""
    return not runs


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    extra = []
    if "--" in argv:
        i = argv.index("--")
        argv, extra = argv[:i], argv[i + 1:]
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--bench", required=True, help="e.g. axi4/examples/uvm_interconnect")
    ap.add_argument("--tests", help="comma-separated; default: every test in the bench's tests_questa.list")
    ap.add_argument("--seeds", default="1", help="e.g. 1-6 or 3,9,12 (default: 1)")
    ap.add_argument("--out", required=True)
    ap.add_argument("--build", help="build number for the folder name (default: GITHUB_RUN_NUMBER or the epoch seconds)")
    ap.add_argument("--suite", help="suite name (default: kvips_<protocol>_<bench>)")
    ap.add_argument("--allow-failures", action="store_true", help="exit 0 even if some runs fail")
    ap.add_argument("--keep-build", action="store_true", help="reuse an existing simulator build")
    a = ap.parse_args(argv)

    bench_dir = os.path.join(ROOT, a.bench)
    runner = os.path.join(bench_dir, "sim", "run_verilator.sh")
    if not os.path.exists(runner):
        print("no such bench: %s" % a.bench, file=sys.stderr)
        return 2
    try:
        seeds = parse_seeds(a.seeds)
    except ValueError as e:
        print("kvips_regress_bundle: %s" % e, file=sys.stderr)
        return 2
    tests = [t.strip() for t in (a.tests.split(",") if a.tests is not None else tests_of(bench_dir)) if t.strip()]
    if not tests:
        print("no tests to run", file=sys.stderr)
        return 2

    t_start = time.time()
    started = km.now_iso(t_start)
    build = a.build or os.environ.get("GITHUB_RUN_NUMBER") or str(int(t_start))
    if not build.isdigit():
        print("--build must be a number (Sentinel DV groups runs by a numeric build folder)", file=sys.stderr)
        return 2
    suite = a.suite or suite_name(a.bench)
    reg_id = "kvips-reg-%s-%s" % (started.replace("-", "").replace(":", ""), build)
    dest = os.path.join(a.out, "artifacts", suite, build)
    os.makedirs(dest, exist_ok=True)
    simout = os.path.join(bench_dir, "sim", "out", "verilator")

    runs, first, last_man = [], True, None
    for test in tests:
        for seed in seeds:
            env = dict(os.environ)
            env.update({"KVIPS_SEED": str(seed), "KVIPS_RUN_ID": reg_id,
                        "VERILATOR_REUSE_BUILD": "1" if (a.keep_build or not first) else "0"})
            first = False
            cmd = [runner, "+UVM_TESTNAME=" + test] + extra
            print("== %s seed %d" % (test, seed), flush=True)
            man_src, log_src = os.path.join(simout, "run.json"), os.path.join(simout, "run.log")
            for stale in (man_src, log_src):       # never pick up the previous run's files
                if os.path.exists(stale):
                    os.remove(stale)
            p = subprocess.run(cmd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            stem = "%s.seed%d" % (test, seed)
            if not (os.path.exists(man_src) and os.path.exists(log_src)):
                # The run died before it could write anything (a failed build, a launch error).
                # Record it as failed and go on, so the rest of the regression is not lost.
                if first_build_failed(runs, p):
                    print(p.stdout[-2000:], file=sys.stderr)
                    print("the first run left no log or record: the build probably failed", file=sys.stderr)
                    return 3
                now = km.now_iso()
                with open(os.path.join(dest, stem + ".log"), "w") as f:
                    f.write("Date: %s\nKVIPS run: +UVM_TESTNAME=%s seed=%d\n%s\nFINAL RESULT: FAIL\n" % (now, test, seed, p.stdout[-4000:]))
                runs.append({"test": test, "seed": seed, "result": "fail", "reason": ["no_record"], "log": stem + ".log",
                             "record": None, "started_at": now, "finished_at": now})
                print("   FAIL no_record", flush=True)
                continue
            shutil.copyfile(log_src, os.path.join(dest, stem + ".log"))
            # Readers that have no better clock use the file's modification time,
            # so make it the time the run finished, not the time it was copied.
            with open(man_src) as f:
                man = json.load(f)
            fin = km.parse_iso(man["finished_at"]).timestamp()
            os.utime(os.path.join(dest, stem + ".log"), (fin, fin))
            man["log"] = stem + ".log"
            with open(os.path.join(dest, stem + ".run.json"), "w") as f:
                json.dump(man, f, indent=2)
                f.write("\n")
            last_man = man
            runs.append({"test": test, "seed": seed, "result": man["result"], "reason": man["result_reason"],
                         "log": stem + ".log", "record": stem + ".run.json",
                         "started_at": man["started_at"], "finished_at": man["finished_at"]})
            print("   %s %s" % (man["result"].upper(), ",".join(man["result_reason"])), flush=True)

    failing = [{"test": r["test"], "seed": r["seed"]} for r in runs if r["result"] != "pass"]
    t_end = time.time()
    summary = {
        "schema": "kvips.regression/1", "regression_id": reg_id, "suite": suite, "build": int(build),
        "bench": a.bench, "extra_plusargs": extra, "started_at": started, "finished_at": km.now_iso(t_end),
        "duration_s": int(t_end - t_start), "simulator": last_man["simulator"] if last_man else None,
        "git": last_man["git"] if last_man else None,
        "runs": runs,
        "summary": {"total": len(runs), "passed": len(runs) - len(failing), "failed": len(failing), "failing": failing},
    }
    with open(os.path.join(dest, "regression.json"), "w") as f:
        json.dump(summary, f, indent=2)
        f.write("\n")
    print("bundle: %s  (%d runs, %d failed)" % (dest, len(runs), len(failing)))
    return 0 if (a.allow_failures or not failing) else 1


if __name__ == "__main__":
    sys.exit(main())
