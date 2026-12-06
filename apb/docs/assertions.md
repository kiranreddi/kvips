# Assertions (SVA)

Assertions are bound into `apb_if` through
`kvips/apb/sv/assertions/apb_if_sva.svh`. They run on every simulator,
Verilator included: the example run scripts compile with `--assert`. Define
`KVIPS_APB_NO_ASSERTIONS` to leave them out.

Each rule has a number (Pn). [`vplan.yaml`](vplan.yaml) maps every rule to its
assertion, coverage bins, tests and a negative test that injects the fault and
checks that this rule, and no other, fires.

## Rules

| Rule | Assertion | Checks | Default |
|---|---|---|---|
| P1 | `a_penable_only_with_psel` | PENABLE only with PSEL | on |
| P2 | `a_setup_precedes_access` | ACCESS entered only from SETUP | on |
| P3 | `a_access_follows_setup` | SETUP lasts one cycle, then ACCESS with the same PSEL | on |
| P4 | `a_stable_during_wait` | address/control/data/PENABLE stable through wait states | on (strict) |
| P5 | `a_stable_into_access` | address/control/data unchanged from SETUP into ACCESS | on |
| P6 | `a_penable_low_after_done` | PENABLE drops after completion | on |
| P7 | `a_known_controls` | no X/Z on PSEL/PENABLE/PWRITE/PADDR while selected | on (4-state simulators) |
| P8 | `a_onehot_psel` | at most one PSEL | on (strict) |
| P9 | `a_pstrb_low_on_read` | APB4: PSTRB low during reads | on |
| P10 | `a_pprot_known_when_selected` | APB4: PPROT known while selected | on (4-state simulators) |
| P11 | `a_pstrb_nonzero_on_write` | APB4: a write enables at least one lane (the spec allows none) | on (strict) |
| P12 | `a_max_wait` | completion within N wait states (profile) | off until armed |
| P13 | `a_pwakeup_with_psel` | APB5: PWAKEUP high whenever PSEL is high (profile) | off until armed |
| P14 | `a_user_stable` | APB5: PAUSER and PWUSER stable from SETUP to completion | on in APB5 mode (strict) |

P13 is a KVIPS profile rule. KVIPS masters raise PWAKEUP
`wakeup_lead_cycles` before PSEL and hold it through the transfer; arm P13
when your requester should behave the same. Check the exact wake-up wording
against your copy of the APB5 specification (IHI 0024), which this check has
not been verified against line by line.

## Runtime switches

Plusargs, or the matching interface variable set through the virtual
interface in a test's build phase:

- `+KVIPS_APB_ASSERT_OFF` (`kvips_apb_assert_en = 0`): disable all
- `+KVIPS_APB_ASSERT_KNOWN_OFF` (`kvips_apb_known_en = 0`): disable P7, P10
- `+KVIPS_APB_ASSERT_STRICT_OFF` (`kvips_apb_strict_en = 0`): disable P4, P8, P11, P14
- `+KVIPS_APB_PSTRB_ZERO_OK` (`kvips_apb_zero_strb_ok = 1`): allow all-low PSTRB writes
- `+KVIPS_APB_MAX_WAIT=<n>` (`kvips_apb_max_wait`): arm P12
- `+APB_PROTOCOL=APB3` (`kvips_apb_apb4_en = 0`): APB4-only rules off
- `+APB_PROTOCOL=APB5` (`kvips_apb_apb5_en = 1`): APB5 rules P13, P14 on
- `+KVIPS_APB_WAKEUP_CHECK` (`kvips_apb_wakeup_chk = 1`): arm P13
- `+KVIPS_APB_EXPECT_RULE=<n>` (`kvips_apb_expect_rule`): negative tests; rule
  Pn prints `KVIPS_EXPECTED_FAIL` instead of an error. Hits per rule are
  counted in `kvips_apb_hits[]`.

## Negative tests

`apb_neg_p*_test` in the back-to-back bench, one per rule, driven by
`apb_cfg.fault` (`apb_fault_e`), which fires once. P7 and P10 need a 4-state
simulator and P8 needs NSEL > 1; on the example bench they report "not
applicable".
