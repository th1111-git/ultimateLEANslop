# P2 StallCount: Step B report

Implements proposals/P2-stepA.md (revision 2, approved in round 3) with DEC-001, DEC-002 and
DEFERRED-001. Not committed. Checks: `lake build` OK; `scripts/regress.sh` OK (legacy hashes,
no sorry / axiom / native_decide, legacy search byte-identical); `scripts/coverage.sh` OK;
`scripts/calls-search-output.txt` byte-identical after the P1 touches (re-run, `diff` exit 0).

## Files

New, under `UltimateLEAN/Play/` (all imported from `UltimateLEAN.lean`):
`StallTypes.lean` (slice, view, input, snapshot `PendingSC`), `Live.lean` (8.1.1–8.1.4, `dead`,
`live`), `Stall.lean` (Core, 32 constructors), `StallStage.lean` (frames, `candidates`,
`rules_iff`, alphabet), `P2Harness.lean` (stand-in, composite `Step2`, `start₂`, `runPath2`),
`Alpha.lean` (α, `dom`, stage checks), `StallEnv.lean` (Assume_SC, env reachability, module
Total / Det, coverage), `PlayGaps.lean` (carried gaps), `RefineDefs.lean` (legacy events, Δ, τ,
Canon), `Refinement.lean` (corollary, executable checks and soundness), `RefineFindings.lean`
(refutations and anchor theorems), `StallPrecedence.lean`, `PlayRobustness.lean`.
Changed (P1 touch E-1, mechanical): `Event.lean`, `Calls.lean`, `CallsStage.lean`,
`CallsEnv.lean`, `CallsProps.lean`, `CallsWitness.lean`, `scripts/CallsSearch.lean`.
New script: `scripts/StallSearch.lean` (`lake exe stallsearch`, 2 min 48 s), output
`scripts/stall-search-output.txt`.

## Constructors (`UltimateLEAN.Play.Stall.Core`, 32)

r_9_1, r_9_1_pivotAfterTurnover, r_9_4_leave, fact_markerReturns, r_9_4_switch, r_9_4_sub,
r_19_3_1, fact_positioning, r_9_4_completion, r_9_4_turnover, r_18_2_5_2_resume,
fact_callMade, fact_claimFastCount, r_9_5_1, r_9_5_2, r_9_5_3, r_9_5_4, r_9_5_5, r_9_5_5_2,
r_19_1_2_timeOut, r_13_4_1_defBreach, r_13_4_1_contested, r_15_9_3_def, r_15_9_3_off,
r_15_11_def, r_15_11_off, r_17_6_1_3, r_18_1_3, r_18_2_5_2, fact_timeOut, r_20_3_6,
r_20_3_6_switch. Each quotes its rule text; GAP / candidate comments at the guards.

**StallCount alphabet:** utter, markerLeaves, markerReturns, markerSwitch, substitute _,
positioning _, pivotEstablished _, possessionEstablished _, discDown _, call .., discuss,
claimFastCount, timeOut _, timeOutEnds, respond r (r ≠ contest). Outside: pass, pickUp, playOn,
check, verify, delayWarning, claimAffected, limitExceeded. **Calls alphabet** (changed): the 10
new P2 events are outside it.

## Theorems (main ones)

- Module: `Stall.core_iff`, `Stall.rules_iff`, `Stall.alphabet_sound`, `Stall.mono`,
  `Stall.total_full` (Total under `full`), `Stall.not_total` (fails under coreOnly / alphabet,
  env-reachable), `Stall.not_det` (fails in every mode), `Stall.calls_outcome_shape`
  (Guarantee_Calls ⇒ Assume_SC), `P2.coverage_P2` (every new event Core-covered at a reachable
  state except `uncoveredP2` = pivotEstablished false (S11), timeOut marker / receiver /
  otherDefender (D2 findings, `uncoveredP2_stall`, `uncoveredP2_calls`)).
- Composite: `total2_full`, `not_total2_alphabet` (QP1-5 class: first `pickUp`),
  `not_det2_full`, `not_det2_alphabet`; stage: `not_total_stall_alphabet` (GAP-002),
  `not_det_stall_alphabet`, `not_det_stall_full` (GAP-006).
- Carried gaps: `gap001` … `gap012` (see GAPS.md notes), `gap009_dead`, `art_after_ten_gone`;
  after the refutation pass `gap003_injury`, `gap007_accepted`, `gap012_thrower`.
- Refinement: `alpha_start₂`, `corr_start` (3 (i)), `dom_closed`, `reach_dom`,
  `reachable_abs₂` (corollary, conditional on `Theorem1`), `thm3_of` / `thm3b_of` / `thm4_of`
  (soundness of the executable checks), `thm3_anchors`, `thm3b_anchors`, `thm4_anchors`
  (theorems 3 (ii), 3b, 4 at 7 anchor states, by `decide`), **`not_theorem1`**, **`not_thm3`**.
- Precedence: `Stall.layers_acyclic`, `gap004_T_stands`, `gap006_stands_all`,
  `gap007_T_stands`, `gap010_T_stands`, `gap012_T_stands`, `textual_noEffect`;
  `gap006_encodings`.

## Verdicts per mode

| | coreOnly | alphabet | full |
|---|---|---|---|
| StallCount stage Total (env-reachable) | fails | fails | holds (`total_full`) |
| StallCount stage Det | fails | fails | fails |
| Composite Total (from `start₂`) | fails | fails (`not_total2_alphabet`) | holds (`total2_full`) |
| Composite Det | fails | fails (`not_det2_alphabet`) | fails (`not_det2_full`) |

**What `full` covers up:** the failing steps of GAP-001, 002, 003, 005, 008 (a), 009 (the
situational frame gives "unchanged"), plus the QP1-5 class (ordinary physical events outside
Calls' Core) and the StallCount named class `pivotEstablished` with no pause. Search: 1,086
no-result classes (event | Calls status | pending class) at depth 5; they include the carried
gaps, S7, S11 and calls Calls does not accept (one slot, P1's A21).

## Refinement findings (P2; DEC-003, DEFERRED-002)

The Play model (P2: Calls + StallCount + stand-in, from `start₂`, mode `full`) was compared
with the frozen legacy stall-count model through the abstraction `alpha`. By DEC-003 the
approved statements `Theorem1` (six fixed Δ classes) and `Theorem3ii` (approved exclusions)
are kept unchanged; their refutations are the P2 result. These are refinement findings, not
rule gaps (no GAP entry).

- **`not_theorem1`** (`UltimateLEAN/Play/RefineFindings.lean`). Six reachable families of Play
  steps that are no stutter, no legacy step and in no Δ class: `t1_checkAfterTimeOut` (a check
  ending a time-out taken before the pivot leaves play dead under 8.1.2), `t1_stallOutNoStop`
  (a stall-out call that does not stop play, then claim and acceptance: "eight" with no phase
  change), `t1_pivotInStoppage` (a pivot established during a stoppage resets the warning),
  `t1_pivotResumes` (one pivot ends 8.1.2 and resumes a paused count; legacy needs two steps),
  `t1_warnInStoppage` (an 8.5.2 warning during a stoppage before the pivot),
  `t1_passInStoppage` (a pass in a stoppage that began before the pivot). Cause: the legacy
  model has one `phase` field and cannot express several 8.1.x dead-play conditions at once,
  nor a stall-out call that does not stop play.
- **`not_thm3`**. Four reachable counterexamples to theorem 3 (ii): `t3_checkHiddenPivot`,
  `t3_delayWarningHiddenPivot`, `t3_pivotPaused` (same cause), and `t3_markingInStoppage`: a
  marking infraction accepted while play is stopped. 18.1.3 applies only "where play has not
  stopped"; the Play clause follows that wording, while the legacy step applies "minus one"
  in a stoppage. This one is the **legacy model breaking 18.1.3's wording**; the Play guard is
  not changed (H4).
- **Positive part.** Theorems 3 (ii), 3b and 4 are proved at seven anchor states
  (`thm3_anchors`, `thm3b_anchors`, `thm4_anchors`). On the full closure of 352 legacy states
  (`scripts/stall-search-output.txt`), 3b and 4 have no failure; their universal kernel proofs
  are DEFERRED-002.
- **`reachable_abs₂`** assumes the refuted `Theorem1`. It proves nothing until it is restated.
- Extra Δ classes / exclusions (`DeltaR`, `Theorem1R`, `Theorem3iiR`) may only be added as
  separate definitions after rules-reviewer approval (DEC-003). They are not results.

## Candidates (no new GAP IDs; D7, proposal §2)

S1–S13 as in Step A, all with module or `start₂` witnesses only. Search observations:
- stage overlaps (88 clause sets): GAP-004/006/007/010/012 families; S8 (9.5.x vs 13.4.1 /
  18.2.5.2); S6 (`r_9_4_turnover` with a resolution clause, provisional P3); 15.9.3 / 15.11 vs
  9.5.x with both sides (S3, **provisional, depends on DEC-002**); `r_9_5_4` overlaps (resolved
  by Textual).
- composite overlaps (42 events): respond / timeOut / substitute (StallCount), and call events
  (P1's Calls overlaps, unchanged); stand-in-only alternatives are a named class (36,825 pairs).
- S13 stays visible: `r_9_1_pivotAfterTurnover` fires only in dead play.
- **R1 (refuter, from the GAP-003 P2 witness): 13.2.1 / 17.2.2 vs 9.5.2 vs 9.4.** After an
  accepted offensive receiving foul (a turnover with stoppage), 9.5.2 says "maximum nine"
  while 9.4 (new marker) says "one". Linked to S6; **provisional (P3)**. No GAP ID (D7).
- **R2 (refuter): 20.3's thrower-only limit on time-outs.** "After the pull only a thrower
  with possession of the disc may call a time-out" bears on charging a time-out for an injured
  non-thrower (19.1.2). Linked to GAP-012, GAP-013, S10; owner P6. No GAP ID (D7).

## Refuter verdicts (proposals/P2-refutation.md; round 1 review applied)

Recorded in the GAPS.md P2 notes; no reclassification (D6), Type and Strength unchanged.
- Stand: GAP-001 (observation), 002 (weak; omitted 9.4-radius counter now cited), 004 (weak
  observation), 005 (weak), 006, 008, 010 (moderate); GAP-009 stands, but `gap009_dead` is weak
  (20.4 applies "while play is live").
- Weakened at the P2 witness, new witness added, old kept: GAP-003 (`gap003` weakened, 15.4 /
  13.2.1; new `gap003_injury`), GAP-007 (`gap007` weakened, 9.5.3 "contested stall-out"; new
  `gap007_accepted`: "one" vs "eight" on an accepted claim), GAP-012 (`gap012` weakened, 20.3
  thrower-only time-outs; new `gap012_thrower`).
- COVERAGE.md: 8.1.1, 8.1.2, 8.1.4 now TYPE/CONST to `dead_8_1_1` / `dead_8_1_2` /
  `dead_8_1_4` (stand-in view fields; owners P5 / P3 / P3).
- StallPrecedence: the `g_9_5_5` carve-out (`cls ≠ check`, 9.5.5 "However:") is listed as
  Textual on the record (in the Core guard as the text's own ranking; no layer edge).

## New / changed GAP IDs

No new GAP ID. Changed (P2 note appended, nothing deleted): GAP-001, 002, 003, 004, 005, 006
(verdict change: stands under every layer; new precedence column), 007, 008, 009 (new dead-play
witness), 010, 011 (deferred P7), 012, 013 (deferred P6); frame-cover note added.

## Deviations from Step A

1. 32 constructors, not 33: the proposal's count was an arithmetic slip; its table lists 32.
2. Resolution clauses also guard on the event class (`resolvedOf`); needed for
   `AlphabetSound`, since `playOn` is outside the alphabet. Meaning unchanged.
3. Stand-in: `respond` resolving a turnover call uses `respTurn` (offence swap +
   `pivotRequired`, literally the contract row); an earlier draft also reset `retrievalWarned`,
   which was not in the row and was removed.
4. Calls (P1 touch): `step_alphabet_iff_coreOnly` now needs `alphabet e = true`;
   `NoCoreWitness.noResult` and `coverage` gained the same hypothesis; `alphabet_all` removed.
   `CallsSearch` prints `possessionEstablished _` as in P1 (byte-identical output).
5. GAP-007 witness takes candidate 1 at the stall-out call (`r_13_2_stop`; 0 is `r_13_3_call`).
6. τ: a legacy `call (stallOut b)` at `sTen` maps to the claim and response only (the call was
   already made by τ(utter)).
7. Theorems 1 and 3 (ii) refuted instead of proved (kept as approved, DEC-003); 3 (ii) / 3b / 4
   proved at anchors; universal 3b / 4 DEFERRED-002.
8. REPORT.md: only a new "Refinement findings" section added (DEC-003); alphabets are listed
   here.
