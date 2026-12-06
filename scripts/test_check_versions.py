#!/usr/bin/env python3
"""Tests for check_versions.py: the repository agrees with itself, and a
disagreement is found."""
import os
import shutil
import sys
import tempfile
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
sys.path.insert(0, HERE)
import check_versions as cv  # noqa: E402


def copy_tracked(dst):
    files = {rel for rel, _, _ in cv.VERILATOR + cv.COCOTB} | {".github/verilator-version"}
    for rel in files:
        os.makedirs(os.path.dirname(os.path.join(dst, rel)) or dst, exist_ok=True)
        shutil.copy(os.path.join(ROOT, rel), os.path.join(dst, rel))


class VersionTests(unittest.TestCase):
    def test_this_repository_is_consistent(self):
        v, c, problems = cv.check(ROOT)
        self.assertEqual(problems, [])
        self.assertRegex(v, r"^5\.\d+$")
        self.assertRegex(c, r"^\d+\.\d+\.\d+$")

    def test_a_stale_verilator_mention_is_found(self):
        with tempfile.TemporaryDirectory() as d:
            copy_tracked(d)
            p = os.path.join(d, "axi4_lite/README.md")
            with open(p) as f:
                s = f.read()
            with open(p, "w") as f:
                f.write(s.replace(cv.read(d, ".github/verilator-version").strip().lstrip("v"), "5.001"))
            _, _, problems = cv.check(d)
            self.assertTrue(any("axi4_lite/README.md" in x and "5.001" in x for x in problems), problems)

    def test_a_stale_cocotb_pin_is_found(self):
        with tempfile.TemporaryDirectory() as d:
            copy_tracked(d)
            p = os.path.join(d, "common/cocotb/README.md")
            with open(p) as f:
                s = f.read()
            with open(p, "w") as f:
                f.write(s.replace("cocotb==2.1.0", "cocotb==1.9.2"))
            _, _, problems = cv.check(d)
            self.assertTrue(any("common/cocotb/README.md" in x and "1.9.2" in x for x in problems), problems)

    def test_a_missing_file_is_reported(self):
        with tempfile.TemporaryDirectory() as d:
            copy_tracked(d)
            os.remove(os.path.join(d, ".devcontainer/Dockerfile"))
            _, _, problems = cv.check(d)
            self.assertTrue(any("Dockerfile" in x and "missing" in x for x in problems), problems)


if __name__ == "__main__":
    unittest.main()
