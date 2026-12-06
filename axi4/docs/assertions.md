# Assertions (AXI4 VIP)

Assertions are bound into `axi4_if` through
`kvips/axi4/sv/assertions/axi4_if_sva.svh`. They run on every simulator,
Verilator included (before v0.2.0 they were compiled out under Verilator):
the example run scripts compile with `--assert`. Define
`KVIPS_AXI4_NO_ASSERTIONS` to leave them out.

Each rule has a number (An). [`vplan.yaml`](vplan.yaml) maps every rule to
its assertion, coverage bins, tests and a negative test that breaks the rule
and checks that this rule, and no other, fires.

## Rules

| Rule | Check | Default |
|---|---|---|
| A1-A5 | AW, W, B, AR, R: VALID stays high and the payload stable until READY | on |
| A6 | AxSIZE not wider than the data bus | on |
| A7 | AxBURST not the reserved encoding | on |
| A8 | FIXED and WRAP bursts at most 16 beats | on (burst group) |
| A9 | at most 4KB per burst | on (burst group) |
| A10 | WRAP length 2, 4, 8 or 16 | on (burst group) |
| A11 | WRAP start address aligned to the transfer size | on (burst group) |
| A12 | INCR bursts do not cross 4KB | on (burst group) |
| A13 | exclusive accesses: INCR, at most 16 beats and 128 bytes, aligned, no 4KB cross | on (exclusive group) |
| A14 | no X/Z on a channel while its VALID is high | off (`+KVIPS_AXI4_ASSERT_KNOWN`) |
| A15 | no W beat without an outstanding AW; no more than AWLEN+1 beats | on |
| A16 | WLAST on, and only on, the last W beat | on |
| A17 | B only after the write's last data beat | on |
| A18 | EXOKAY only for exclusive accesses | on (exclusive group) |
| A19 | no R beat without an outstanding AR for its RID; no more than ARLEN+1 beats | on |
| A20 | RLAST on, and only on, the last R beat | on |
| A21 | outstanding writes/reads within a limit (profile) | off until a limit is set |
| A22 | VALIDs low while reset is held and on the edge it ends | on |

A15-A20 come from a stateful tracker of the AW/W/B and AR/R channels. After a
missing WLAST or RLAST the tracker ends the burst on its counted last beat, so
one fault is reported once rather than cascading into later bursts.

## Runtime switches

Plusargs, or the matching interface variable set through the virtual
interface in a test's build phase:

- `+KVIPS_AXI4_ASSERT_OFF` (`kvips_axi4_assertions_on = 0`): disable all
- `+KVIPS_AXI4_ASSERT_KNOWN` (`kvips_axi4_known_checks_on = 1`): enable A14
- `+KVIPS_AXI4_ASSERT_BURST_OFF` (`kvips_axi4_burst_checks_on = 0`): disable A8-A12
- `+KVIPS_AXI4_ASSERT_EXCL_OFF` (`kvips_axi4_excl_checks_on = 0`): disable A13 and the read side of A18
- `+KVIPS_AXI4_ASSERT_MAX_OUTS_W=<n>` / `_R=<n>` (`kvips_axi4_max_outs_w/_r`): arm A21
- `+KVIPS_AXI4_EXPECT_RULE=<n>` (`kvips_axi4_expect_rule`): negative tests; rule
  An prints `KVIPS_EXPECTED_FAIL` instead of an error. Hits per rule are
  counted in `kvips_axi4_hits[]`.

## Negative tests

`axi4_neg_a*_test` in the back-to-back bench. The KVIPS agents are switched
to monitor-only and the test drives every AXI4 signal itself, so each test
breaks exactly one rule after a legal write and read. A9 needs a data bus
wider than 128 bits and A14 needs a 4-state simulator; on the example bench
both report "not applicable" and only check that the legal traffic is clean.

## Changes in v0.2.0

- The rules run under Verilator.
- A11 required a WRAP start address aligned to the whole wrap container; the
  spec only requires alignment to the transfer size, which is what it checks
  now.
- A21 never fired on Verilator (its property used a property-level `or`); it
  is now a plain boolean check.
- A22 is new.
