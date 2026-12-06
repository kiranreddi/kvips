#!/usr/bin/env python3
"""Check that every name in a KVIPS vplan.yaml exists in the sources.

For each rule:
  - the assertion label appears in the assertions file
  - each coverage name is declared in the coverage file
    (cov.add_bin/add_bins/add_range/add_cp/add_cross("<name>", ...) or a
    covergroup coverpoint "cp_<name>:" / "<name>:")
  - each test is listed in one of the test lists and defined as a class
  - the negative test, if any, is listed and defined too

Also reports assertions in the assertions file that no rule mentions, so a
new check cannot land without a plan entry.

The vplan uses a small YAML subset (see axi4_lite/docs/vplan.yaml), parsed
here with the standard library only.

Usage:
  scripts/check_vplan.py [vplan.yaml ...]   # default: every */docs/vplan.yaml
Exit status 1 on any problem.
"""
import glob
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))


def parse_scalar(v):
    v = v.strip()
    if v.startswith("[") and v.endswith("]"):
        inner = v[1:-1].strip()
        return [x.strip() for x in inner.split(",") if x.strip()] if inner else []
    return v


def parse_vplan(path):
    """Top-level scalars, plus lists of dicts under 'rules' and 'features'."""
    doc = {}
    section = None
    item = None
    with open(path) as f:
        for raw in f:
            line = raw.rstrip("\n")
            if not line.strip() or line.lstrip().startswith("#"):
                continue
            indent = len(line) - len(line.lstrip())
            text = line.strip()
            if indent == 0:
                key, _, val = text.partition(":")
                if val.strip():
                    doc[key] = parse_scalar(val)
                    section = None
                else:
                    doc[key] = []
                    section = key
                item = None
                continue
            if section is None:
                raise ValueError(f"{path}: unexpected indented line: {line}")
            if text.startswith("- "):
                item = {}
                doc[section].append(item)
                text = text[2:]
            if item is None:
                raise ValueError(f"{path}: entry outside a list item: {line}")
            key, _, val = text.partition(":")
            item[key.strip()] = parse_scalar(val)
    return doc


def as_list(v):
    if v is None or v == "":
        return []
    return v if isinstance(v, list) else [v]


def read(rel):
    with open(os.path.join(ROOT, rel)) as f:
        return f.read()


def check(path):
    problems = []
    doc = parse_vplan(path)
    rel = os.path.relpath(path, ROOT)

    sva = read(doc["assertions_file"])
    cov = read(doc["coverage_file"])
    listed = set()
    for tl in as_list(doc.get("tests_files")):
        for line in read(tl).splitlines():
            line = line.strip()
            if line and not line.startswith("#"):
                listed.add(line)

    # Test classes may live anywhere under the protocol's examples folder.
    proto_dir = os.path.dirname(os.path.dirname(doc["assertions_file"]))
    proto_dir = os.path.dirname(proto_dir)
    class_src = ""
    for f in glob.glob(os.path.join(ROOT, proto_dir, "examples", "**", "*.sv*"), recursive=True):
        with open(f) as fh:
            class_src += fh.read()

    def test_defined(t):
        return (re.search(r"\bclass\s+" + re.escape(t) + r"\b", class_src) or
                re.search(r"`\w+\(\s*" + re.escape(t) + r"\s*,", class_src))

    def cov_declared(name):
        pat = r'k?cov\.add_(?:bin|bins|range|cp|cross)\(\s*"' + re.escape(name) + r'"'
        return re.search(pat, cov) or re.search(r"\b(?:cp_)?" + re.escape(name) + r"\s*:\s*coverpoint", cov)

    mentioned = set()
    fail_ids = set()
    for kind in ("rules", "features"):
        for r in doc.get(kind, []):
            rid = r.get("id", "?")
            for a in as_list(r.get("assertion")):
                if a.startswith("fail:"):
                    # Checked by procedural code that reports through the
                    # protocol's fail hook, e.g. kvips_axi4_fail(15, ...).
                    n = a.split(":", 1)[1]
                    fail_ids.add(n)
                    if not re.search(r"_fail\(\s*" + re.escape(n) + r"\s*,", sva):
                        problems.append(f"{rid}: no fail-hook report for rule {n} in {doc['assertions_file']}")
                    continue
                mentioned.add(a)
                if not re.search(r"\b" + re.escape(a) + r"\s*:\s*assert\b", sva):
                    problems.append(f"{rid}: assertion {a} not found in {doc['assertions_file']}")
            for c in as_list(r.get("coverage")):
                if not cov_declared(c):
                    problems.append(f"{rid}: coverage {c} not declared in {doc['coverage_file']}")
            tests = as_list(r.get("tests"))
            neg = r.get("negative")
            if kind == "rules" and not tests:
                problems.append(f"{rid}: no tests")
            for t in tests + as_list(neg):
                if t not in listed:
                    problems.append(f"{rid}: test {t} is not in any test list")
                if not test_defined(t):
                    problems.append(f"{rid}: test {t} has no class definition")

    for a in re.findall(r"^\s*(\w+)\s*:\s*assert\s+property", sva, re.M):
        if a not in mentioned:
            problems.append(f"assertion {a} is not covered by any vplan rule")

    # Every rule number the fail hook reports must belong to a vplan rule.
    rule_nums = {re.sub(r"\D", "", r.get("id", "")) for r in doc.get("rules", [])}
    for n in set(re.findall(r"_fail\(\s*(\d+)\s*,", sva)):
        if n not in rule_nums:
            problems.append(f"fail-hook rule {n} has no vplan rule")

    n_rules = len(doc.get("rules", []))
    n_neg = sum(1 for r in doc.get("rules", []) if r.get("negative"))
    print(f"{rel}: {n_rules} rules ({n_neg} with negative tests), "
          f"{len(doc.get('features', []))} features, {len(problems)} problem(s)")
    for p in problems:
        print(f"  - {p}")
    return problems


def main(argv):
    paths = argv[1:] or sorted(glob.glob(os.path.join(ROOT, "*", "docs", "vplan.yaml")))
    if not paths:
        print("no vplan.yaml files found")
        return 1
    bad = 0
    for p in paths:
        bad += len(check(os.path.abspath(p)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
