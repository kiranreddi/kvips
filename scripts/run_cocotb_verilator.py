#!/usr/bin/env python3
"""Build and run a KVIPS cocotb+UVM example under Verilator with custom DPI."""

from __future__ import annotations

import argparse
import os
import sys
from pathlib import Path
from typing import Sequence

sys.path.insert(0, str(Path(__file__).resolve().parent))
import kvips_manifest as km  # noqa: E402


def find_verilator_bin() -> Path | None:
    """KVIPS_VERILATOR_BIN (a bin directory or the executable), else the newest
    /opt/verilator-*/bin, else None (use PATH)."""
    env = os.environ.get("KVIPS_VERILATOR_BIN")
    if env:
        p = Path(env)
        # Either the bin directory or the verilator executable itself.
        if p.is_dir():
            return p
        if p.is_file():
            return p.parent
        print(f"kvips: KVIPS_VERILATOR_BIN={env} is neither a directory nor a file; using PATH", file=sys.stderr)
        return None

    def key(p: Path):
        try:
            return tuple(int(x) for x in p.parent.name.split("-", 1)[1].split("."))
        except (IndexError, ValueError):
            return (0,)

    hits = sorted(Path("/opt").glob("verilator-*/bin"), key=key, reverse=True)
    return hits[0] if hits else None


def verilator_version() -> str:
    import subprocess

    try:
        out = subprocess.check_output(["verilator", "--version"], text=True)
        return " ".join(out.split()[:2])
    except (OSError, subprocess.CalledProcessError):
        return "unknown"


def read_results(path: Path) -> dict:
    """Counts and per-test results from cocotb's xUnit file."""
    import xml.etree.ElementTree as ET

    tests, failed = [], 0
    if path.exists():
        for tc in ET.parse(path).getroot().iter("testcase"):
            bad = tc.find("failure") is not None or tc.find("error") is not None
            skipped = tc.find("skipped") is not None
            tests.append({"name": tc.get("name"), "result": "fail" if bad else ("skip" if skipped else "pass")})
            failed += 1 if bad else 0
    return {"tests": tests, "failed": failed}


def ensure_uvm(root: Path) -> Path:
    import subprocess

    env = os.environ.copy()
    env["ROOT"] = str(root)
    cmd = (
        f'source "{root}/scripts/ensure-verilator-uvm.sh" && '
        "ensure_verilator_uvm && printf %s \"$UVM_HOME\""
    )
    out = subprocess.check_output(["bash", "-lc", cmd], env=env, text=True).strip()
    uvm_home = Path(out.splitlines()[-1])
    if not uvm_home.is_dir():
        raise SystemExit(f"UVM_HOME not found: {uvm_home}")
    return uvm_home


def abs_sources(root: Path, filelist: Path) -> tuple[list[Path], list[str]]:
    sources: list[Path] = []
    includes: list[str] = []
    for raw in filelist.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("+incdir+"):
            p = line[len("+incdir+") :]
            includes.append(str(root / p if not p.startswith("/") else Path(p)))
            continue
        if line.startswith("+") or line.startswith("-"):
            continue
        sources.append(root / line if not line.startswith("/") else Path(line))
    return sources, includes


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--protocol", choices=["apb", "axi4", "ahb"], required=True)
    ap.add_argument("--test-module", default=None)
    ap.add_argument("--testcase", default=None, help="Optional single cocotb test name")
    ap.add_argument("--jobs", type=int, default=max(1, (os.cpu_count() or 2) // 2))
    ap.add_argument("--waves", action="store_true")
    ap.add_argument("--seed", default=None,
                    help="random seed for cocotb and Verilator (default: KVIPS_SEED, else the tools' own)")
    args = ap.parse_args()
    seed_source = "arg" if args.seed is not None else ("env" if os.environ.get("KVIPS_SEED") else "default")
    if args.seed is None:
        args.seed = os.environ.get("KVIPS_SEED", "")
    seed = None
    if args.seed:
        try:
            seed = km.valid_seed(args.seed)
        except ValueError as e:
            print(f"kvips: {e}", file=sys.stderr)
            return 2

    root = Path(__file__).resolve().parents[1]
    os.environ["KVIPS_ROOT"] = str(root)
    vbin = find_verilator_bin()
    if vbin is not None and vbin.is_dir():
        os.environ["PATH"] = f"{vbin}:{os.environ.get('PATH', '')}"

    py_path = root / "common" / "cocotb" / "python"
    os.environ["PYTHONPATH"] = (
        f"{py_path}:{os.environ['PYTHONPATH']}" if os.environ.get("PYTHONPATH") else str(py_path)
    )

    ex_dir = root / args.protocol / "examples" / "cocotb_dut"
    filelist = ex_dir / "sim" / "filelist.f"
    tests_dir = ex_dir / "tests"
    build_dir = ex_dir / "sim" / "out" / "cocotb_verilator"

    uvm_home = ensure_uvm(root)
    sources, includes = abs_sources(root, filelist)
    sources = [uvm_home / "uvm_pkg.sv"] + sources
    includes = [str(uvm_home), str(root / "common" / "cocotb" / "sv")] + includes

    dpi_c = root / "common" / "cocotb" / "sv" / "kvips_cocotb_dpi.c"
    dpi_h_dir = root / "common" / "cocotb" / "sv"

    test_module = args.test_module or f"test_{args.protocol}"
    sys.path.insert(0, str(tests_dir))
    sys.path.insert(0, str(py_path))

    from cocotb_tools.runner import Verilator  # cocotb >= 2.0

    class KvipsVerilator(Verilator):
        """Verilator runner that avoids --public-flat-rw (breaks UVM process)."""

        def _get_define_options(self, defines):
            opts = []
            for name, value in defines.items():
                if value is None or value is True or value == "":
                    opts.append(f"-D{name}")
                else:
                    opts.append(f"-D{name}={value}")
            return opts

        def _build_command(self) -> Sequence[Sequence[str]]:
            cmds = super()._build_command()
            fixed = []
            for cmd in cmds:
                new_cmd = []
                i = 0
                while i < len(cmd):
                    tok = cmd[i]
                    if tok == "--public-flat-rw":
                        i += 1
                        continue
                    if tok == "-LDFLAGS" and i + 1 < len(cmd):
                        # Export DPI symbols so Python ctypes can resolve them.
                        ld = cmd[i + 1]
                        if "--export-dynamic" not in ld and "-rdynamic" not in ld:
                            # GNU ld spells it --export-dynamic; macOS ld64 only
                            # takes -rdynamic through the compiler driver.
                            ld = ld + (" -rdynamic" if sys.platform == "darwin" else " -Wl,--export-dynamic")
                        new_cmd.extend([tok, ld])
                        i += 2
                        continue
                    new_cmd.append(tok)
                    i += 1
                fixed.append(new_cmd)
            return fixed

    runner = KvipsVerilator()

    defines = {
        "UVM_NO_DPI": True,  # Accellera UVM DPI off (Verilator-safe)
        "UVM_USE_PROCESS_CONTAINER": True,
        "KVIPS_COCOTB_DPI": True,  # our custom DPI enabled
    }


    build_args = [
        "--timing",
        "--bbox-unsup",
        "--no-unlimited-stack",
        "-Wno-fatal",
        "-Wno-PKGNODECL",
        "-Wno-UNDRIVEN",
        "-Wno-TIMESCALEMOD",
        "-Wno-SYNCASYNCNET",
        "-Wno-MISINDENT",
        "-Wno-WIDTHTRUNC",
        "-Wno-WIDTHEXPAND",
        "-Wno-CASTCONST",
        "-Wno-REALCVT",
        "-Wno-CONSTRAINTIGN",
        "-Wno-SELRANGE",
        "-Wno-REDEFMACRO",
        "-j",
        str(args.jobs),
        "-CFLAGS",
        f"-Wno-deprecated-declarations -I{dpi_h_dir}",
        str(dpi_c),
    ]

    toplevel = "tb_top" if args.protocol == "apb" else "top"

    plusargs = ["+UVM_NO_RELNOTES", "+UVM_VERBOSITY=UVM_LOW"]
    if seed is not None:
        plusargs.append(f"+verilator+seed+{seed}")
    if args.protocol == "apb":
        plusargs.append("+APB_PROTOCOL=APB4")

    runner.build(
        verilog_sources=sources,
        includes=includes,
        defines=defines,
        hdl_toplevel=toplevel,
        build_dir=str(build_dir),
        build_args=build_args,
        always=True,
        waves=args.waves,
        timescale=("1ns", "1ps"),
        verbose=True,
    )

    # Also mark clk/rst public via plusargs? cocotb needs rising_edge on bridge.clk
    # bridge.clk is a port — make top-level clocks public with verilator public in top.

    import cocotb

    started_t = km.now_iso()
    error = None
    try:
        runner.test(
            hdl_toplevel=toplevel,
            test_module=test_module,
            testcase=args.testcase,
            build_dir=str(build_dir),
            plusargs=plusargs,
            waves=args.waves,
            verbose=True,
            seed=seed,
            extra_env={
                "KVIPS_ROOT": str(root),
                "PYTHONPATH": os.environ["PYTHONPATH"],
            },
        )
    except Exception as exc:  # cocotb raises when a test fails; the record is still wanted
        error = exc

    res = read_results(build_dir / "results.xml")
    ok = error is None and res["tests"] and res["failed"] == 0
    record = {
        "schema": km.SCHEMA,
        "framework": "cocotb",
        "test": test_module,
        "bench": f"{args.protocol}/examples/cocotb_dut",
        "seed": seed,
        "seed_source": seed_source,
        "result": "pass" if ok else "fail",
        "started_at": started_t,
        "finished_at": km.now_iso(),
        "simulator": dict(zip(("name", "version"), (verilator_version().split(" ", 1) + [None])[:2])),
        "cocotb": {"version": cocotb.__version__},
        "tests": res["tests"],
        "git": km.git_info(str(root)),
        "platform": {"system": os.uname().sysname, "machine": os.uname().machine},
    }
    import json

    (build_dir / "run.json").write_text(json.dumps(record, indent=2) + "\n")
    print(f"KVIPS result: {record['result']} seed={seed if seed is not None else 'default'} "
          f"tests={len(res['tests'])} failed={res['failed']} cocotb={cocotb.__version__} "
          f"simulator={verilator_version()}")
    if error is not None:
        raise error
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
