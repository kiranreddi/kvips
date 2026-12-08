# Seeds and run records

Every simulation KVIPS starts through a bench's `sim/run_verilator.sh` leaves a
run record next to its log, and every run can be given a seed. Both exist so
that, after a regression, anyone can answer three questions without guessing:
which run failed, with which seed, and when.

## Seeds

A seed makes a random run reproducible. KVIPS uses Verilator's own seed.

| You do | The run uses | Recorded as |
|---|---|---|
| nothing | Verilator's built-in default | `seed: null`, `seed_source: "default"` |
| `KVIPS_SEED=7` | seed 7 | `seed: 7`, `seed_source: "env"` |
| pass `+verilator+seed+7` | seed 7 | `seed: 7`, `seed_source: "arg"` (it wins over `KVIPS_SEED`) |

```bash
KVIPS_SEED=7 axi4/examples/uvm_interconnect/sim/run_verilator.sh +UVM_TESTNAME=axi4_ic_smoke_test
```

What was checked on Verilator 5.048:

- With no seed, a run is **deterministic**: the same test gives the same result
  every time. The default seed's number is not exposed, so such a run is
  recorded as `default` and cannot be named by number.
- A seed reproduces its run, and different seeds give different random choices.
- A seed must be a whole number from **1 to 2147483647**. KVIPS rejects anything
  else (including 0) with exit status 2 before the simulator starts.

If you want a regression whose runs can be named, give every run a seed. The
regression runner below does that.

## The run record

Each run writes, into the bench's `sim/out/verilator/`:

- `run.log`: the simulator output, with a header and a footer added by KVIPS;
- `run.json` and `<test>.run.json`: the run record.

Log header (the first lines):

```
Date: 2026-12-06T06:11:12Z
KVIPS run: +UVM_TESTNAME=axi4_ic_smoke_test bench=axi4/examples/uvm_interconnect seed=5 seed_source=env
Simulator: Verilator 5.054
Simulation seed: 5
```

Log footer (the last two lines):

```
KVIPS result: pass seed=5 errors=0 fatals=0 warnings=0 exit_code=0 test=axi4_ic_smoke_test
FINAL RESULT: PASS
```

These lines are written in the forms that log scrapers, Sentinel DV among them,
already look for (`Date:`, `Simulation seed: N`, `FINAL RESULT: PASS|FAIL`).
`+UVM_TESTNAME=` comes first in the second line on purpose, because a scraper
that takes the first test-like word would otherwise take a word from the
bench path.

Record fields (`schema: "kvips.run/1"`):

| Field | Meaning |
|---|---|
| `run_id` | `KVIPS_RUN_ID` if set (the runs of one regression share it), else a unique id |
| `test`, `bench` | the UVM test and the bench folder |
| `seed`, `seed_source` | as in the table above |
| `result`, `result_reason` | `pass` or `fail`, and why (`uvm_error=2`, `exit_code=134`, `no_uvm_summary`, `simulator_error=1`) |
| `exit_code` | the simulator's own exit status |
| `started_at`, `finished_at`, `duration_s` | UTC, ISO 8601, whole seconds |
| `simulator` | `{name, version}`, from `verilator --version` |
| `uvm` | message counts from the UVM report summary |
| `log` | the log's file name |
| `git` | `{commit, dirty}` of the KVIPS checkout |
| `platform` | `{system, machine}` |

No host name or user name is recorded.

A run **fails** if the simulator exits non-zero, if the UVM report summary is
missing (the run did not finish), or if it counted any UVM error or fatal or a
Verilator `%Error`. Warnings are counted but do not fail the record. (The
per-bench `regress_verilator.sh` scripts are stricter and also fail on
warnings; that is a CI policy and is unchanged.)

The simulator's exit status is passed through unchanged. A run with UVM errors
exits 0 and has `result: fail`.

## cocotb runs

`scripts/run_cocotb_verilator.py` (called by each `run_cocotb_verilator.sh`)
takes `--seed` or `KVIPS_SEED`, gives it to cocotb and to Verilator, and writes
`sim/out/cocotb_verilator/run.json` with `framework: "cocotb"`, the seed, the
result of each cocotb test, and the **cocotb and Verilator versions**.

## A regression over tests and seeds

`scripts/kvips_regress_bundle.py` runs a bench over tests and seeds and collects
everything into one folder:

```bash
python3 scripts/kvips_regress_bundle.py \
    --bench axi4/examples/uvm_interconnect \
    --tests axi4_ic_smoke_test --seeds 1-6 \
    --out regress_bundle --allow-failures
```

```
regress_bundle/artifacts/<suite>/<build>/
    <test>.seed<N>.log          one per test and seed
    <test>.seed<N>.run.json
    regression.json             schema kvips.regression/1: every run, and the failing ones
```

- `--seeds` takes `1-6`, `3,9,12`, or a mix. `--tests` defaults to the bench's
  whole `tests_questa.list`. Anything after `--` goes to every simulation.
- `<suite>` is `kvips_<protocol>_<bench>`; `<build>` is `--build`, else
  `GITHUB_RUN_NUMBER`, else the time in seconds. It must be a number.
- The build is made once and reused for the other runs.
- Each copied log's file time is set to the time the run finished.
- Without `--allow-failures`, the exit status is 1 if any run failed.

## Planted fault, for triage experiments

The interconnect bench can fail on exactly one seed:
`+KVIPS_IC_FAULT_AT_SEED=4` makes the crossbar flip a read-data bit, but only in
a run whose seed is 4. A regression over seeds 1-6 then has one known-bad run.
This is a fixture with a known answer, not a bug found by chance; see
[sentinel-dv.md](sentinel-dv.md) for how it is used.
