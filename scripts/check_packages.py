#!/usr/bin/env python3
"""Check that the FuseSoC cores and Bender.yml name only files that exist,
and that every VIP source file is packaged.

Standard library only.  Exit status 1 on any problem.
"""
import glob
import os
import re
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
PROTOCOLS = ["apb", "ahb", "axi4", "axi4_lite", "axi4_stream", "axi5"]


def core_files(path):
    """Files listed in a CAPI2 core, relative to the repo root."""
    root = os.path.dirname(path)
    out = []
    for line in open(path):
        m = re.match(r"\s+-\s+([\w./-]+\.(?:sv|svh|v))\b", line)
        if m:
            out.append(os.path.relpath(os.path.join(root, m.group(1)), ROOT))
    return out


def bender_entries(path):
    """(files, include_dirs) named in Bender.yml."""
    files, dirs = [], []
    section = None
    for line in open(path):
        s = line.strip()
        if s.endswith(":"):
            section = s[:-1].lstrip("- ").strip()
            continue
        m = re.match(r"-\s+([\w./-]+)$", s)
        if not m:
            continue
        if section == "files":
            files.append(m.group(1))
        elif section in ("include_dirs", "export_include_dirs"):
            dirs.append(m.group(1))
    return files, dirs


def main():
    problems = []
    packaged = set()
    cores = sorted(glob.glob(os.path.join(ROOT, "*", "kvips_*.core")))
    if len(cores) != len(PROTOCOLS) + 1:
        problems.append(f"expected {len(PROTOCOLS) + 1} cores, found {len(cores)}")
    for c in cores:
        for f in core_files(c):
            packaged.add(f)
            if not os.path.isfile(os.path.join(ROOT, f)):
                problems.append(f"{os.path.relpath(c, ROOT)}: missing {f}")

    files, dirs = bender_entries(os.path.join(ROOT, "Bender.yml"))
    for f in files:
        if not os.path.isfile(os.path.join(ROOT, f)):
            problems.append(f"Bender.yml: missing file {f}")
    for d in dirs:
        if not os.path.isdir(os.path.join(ROOT, d)):
            problems.append(f"Bender.yml: missing include dir {d}")

    # Every VIP source must be in its core.
    for p in PROTOCOLS:
        for f in glob.glob(os.path.join(ROOT, p, "sv", "**", "*.sv*"), recursive=True):
            rel = os.path.relpath(f, ROOT)
            if rel.endswith(("axi4_assertions.sv", "axi5_assertions.sv")):
                continue  # standalone bind module, compiled on its own
            if rel not in packaged:
                problems.append(f"{rel} is not in {p}/kvips_{p}.core")

    print(f"{len(cores)} cores, {len(packaged)} packaged files, "
          f"{len(files)} Bender files, {len(problems)} problem(s)")
    for p in problems:
        print(f"  - {p}")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
