#!/usr/bin/env python3
"""Check that the Verilator and cocotb versions KVIPS names are the same everywhere.

Sources of truth:
  Verilator  .github/verilator-version        (what CI builds)
  cocotb     .github/actions/setup-cocotb/action.yml   (what CI installs)

Every place below must name the same version.  Run from anywhere:
    python3 scripts/check_versions.py [--root DIR]
Exit status 1 and a list of mismatches if any file disagrees.  Standard library only.
"""
import argparse
import os
import re
import sys

# (file, regex whose group 1 is the version, what it is)
VERILATOR = [
    (".devcontainer/Dockerfile", r"git checkout v(5\.\d+)", "devcontainer build"),
    (".pre-commit-config.yaml", r"rev: v(5\.\d+)", "pre-commit hook"),
    ("README.md", r"- Verilator (5\.\d+) \(CI", "README tooling list"),
    ("README.md", r"\| Verilator \| (5\.\d+) \|", "README simulator table"),
    ("README.md", r"verilator/verilator\n    rev: v(5\.\d+)", "README pre-commit example"),
    ("axi4_lite/README.md", r"Verilator \((5\.\d+), as in CI\)", "AXI4-Lite README"),
    ("axi4_stream/README.md", r"Verilator \((5\.\d+), as in CI\)", "AXI4-Stream README"),
    ("common/cocotb/README.md", r"Verilator (5\.\d+)\+ on PATH", "cocotb README"),
    ("docs/getting-started.md", r"Verilator 5\.0 or later \(validated: (5\.\d+)\)", "getting-started"),
]
COCOTB = [
    (".github/actions/setup-cocotb/action.yml", r'cocotb==(\d+\.\d+\.\d+)', "CI action"),
    ("apb/examples/cocotb_dut/sim/run_cocotb_verilator.sh", r"cocotb==(\d+\.\d+\.\d+)", "APB run script"),
    ("ahb/examples/cocotb_dut/sim/run_cocotb_verilator.sh", r"cocotb==(\d+\.\d+\.\d+)", "AHB run script"),
    ("axi4/examples/cocotb_dut/sim/run_cocotb_verilator.sh", r"cocotb==(\d+\.\d+\.\d+)", "AXI4 run script"),
    ("common/cocotb/README.md", r"cocotb==(\d+\.\d+\.\d+)", "cocotb README"),
]


def read(root, rel):
    with open(os.path.join(root, rel), encoding="utf-8") as f:
        return f.read()


def check(root):
    problems = []
    want_v = read(root, ".github/verilator-version").strip().lstrip("v")
    m = re.fullmatch(r"5\.\d+", want_v)
    if not m:
        problems.append(".github/verilator-version: %r is not a Verilator 5.x version" % want_v)
    want_c = None
    hit = re.search(COCOTB[0][1], read(root, COCOTB[0][0]))
    if hit:
        want_c = hit.group(1)
    else:
        problems.append("%s: no cocotb==X.Y.Z pin" % COCOTB[0][0])
    for table, want, name in ((VERILATOR, want_v, "Verilator"), (COCOTB[1:], want_c, "cocotb")):
        for rel, rx, what in table:
            try:
                text = read(root, rel)
            except OSError:
                problems.append("%s: file is missing (%s)" % (rel, what))
                continue
            found = re.findall(rx, text)
            if not found:
                problems.append("%s: no %s version found (%s)" % (rel, name, what))
            for v in found:
                if want and v != want:
                    problems.append("%s: %s says %s, the source of truth says %s (%s)" % (rel, name, v, want, what))
    return want_v, want_c, problems


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--root", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    a = ap.parse_args(argv)
    v, c, problems = check(a.root)
    print("Verilator %s, cocotb %s, %d problems" % (v, c, len(problems)))
    for p in problems:
        print("  - " + p)
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
