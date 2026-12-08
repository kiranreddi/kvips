# Triage a KVIPS regression with Sentinel DV

[Sentinel DV](https://github.com/kiranreddi/sentinel-dv) is a read-only MCP
server over verification artifacts. It indexes logs, results and coverage and
gives an agent failure signatures, evidence and triage steps. It does not run
simulations.

KVIPS does not import Sentinel DV. The integration is a **file format**: KVIPS
regressions produce a folder that Sentinel DV indexes as it is, and a small
script checks that what Sentinel reports matches what KVIPS recorded.

## Steps

```bash
# 1. Run a regression over tests and seeds (Verilator on PATH)
python3 scripts/kvips_regress_bundle.py --bench axi4/examples/uvm_interconnect \
    --tests axi4_ic_smoke_test --seeds 1-6 --out regress_bundle --allow-failures \
    -- +KVIPS_IC_FAULT_AT_SEED=4

# 2. Install Sentinel DV and index the bundle
python3 -m venv .sdv && .sdv/bin/pip install "sentinel-dv==2.3.1"
.sdv/bin/python scripts/kvips_sentinel.py index  regress_bundle

# 3. Check Sentinel against KVIPS's own records, then triage
.sdv/bin/python scripts/kvips_sentinel.py verify regress_bundle
.sdv/bin/python scripts/kvips_sentinel.py triage regress_bundle
```

Triage prints one line per failing run and where the evidence is:

```
FAIL axi4_ic_smoke_test seed 4: 169 failures; first: [AXI4_SYS] manager 0: READ id=0x0 addr=0x1928 ...
     evidence: axi4_ic_smoke_test.seed4.log lines 8-176
```

`index` writes `regress_bundle/sentinel.yaml` (point your agent's
`SENTINEL_DV_CONFIG` at it) and `regress_bundle/index.db`. It removes an old
`index.db` first, so a stale index cannot mix old runs into the answer.

`verify` checks, for every run record: Sentinel has one test with the same name
and seed; the result matches; a failed run has failures and a passed run has
none; all runs share one suite and build; and Sentinel's time for the run falls
inside the run's own start and finish.

## What Sentinel DV does with a KVIPS bundle (measured)

Tested against the published `sentinel-dv 2.3.1` and against a snapshot of the
unreleased work in the Sentinel DV checkout:

| Item | Published 2.3.1 | Unreleased work (snapshot) |
|---|---|---|
| Test name and seed | correct | correct |
| Pass or fail, and the failures with log line numbers | correct | correct |
| Grouping | one "run" per log; runs share `suite` and `ci_build_id` (read from the `artifacts/<suite>/<build>/` folders, which it labels `jenkins`) | same |
| Run time | **the time the index was built**, not the run's | the run's own time, from the log's `Date:` line |
| Simulator | not detected (it knows VCS, Questa, Xcelium and Riviera) | not checked |

So with the published release, `verify` passes with one **warning** per run
about the time. `verify --require-run-time` turns that warning into a failure;
use it once a Sentinel DV release reads the `Date:` line.

## What this has and has not shown

Shown: a seeded KVIPS regression can be indexed by Sentinel DV, which then names
the one failing seed and cites the log lines. This is checked automatically by
the `Sentinel DV Triage` workflow on every relevant change, and by
`scripts/test_kvips_sentinel.py`.

Not measured: whether Sentinel DV makes an engineer or an agent faster. That
needs the comparison below, and it has not been run.

## The comparison to run next

1. Use the planted-fault regression above (seeds 1 to N, one bad seed), and keep
   the real, seed-dependent failures from KVIPS history as a second, qualitative set.
2. Give each client (for example Codex, Claude Code, Copilot) the same bundle
   and the same question: which seed failed, and what is the evidence?
3. Run each client twice on every regression, once with the bundle's raw files
   only and once with Sentinel DV connected. Randomise the order.
4. Record the time to a stated answer, whether the seed is correct, and whether
   the cited evidence (file and lines) is correct, scored against `regression.json`.
5. Use several regressions with the bad seed in different places. One regression
   is an anecdote.

## Limits

- The Sentinel DV bridge covers the UVM benches. cocotb runs write their own
  `run.json`; Sentinel DV reads cocotb results from `results.xml`.
- Verilator logs are not recognised as a simulator by Sentinel DV 2.3.1.
- The planted fault is a known answer on purpose; it says whether a client finds
  a known seed, not whether it can find an unknown cause.
