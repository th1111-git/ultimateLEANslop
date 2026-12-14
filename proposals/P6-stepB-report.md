# P6 Stoppages: Step B report

Implements `proposals/P6-stepA.md` (revision 4, approved in round 3) with DEC-026 … DEC-035, the
DEC-035 addendum and the reviewer's notes for Step B. No `sorry`, `axiom` or `native_decide`.
Nothing committed. Build status: see "Checks" at the end.

Reviewer notes carried into Step B, and where they are answered:
- L20 at `phase = running`: the first `timeOutEnds` with `fs = restartAsTO` ends both time-outs;
  reported as part of L20, not settled by event order (`wL20`; see "Changes against Step A", item 6:
  on every reachable path StallCount's 20.3.6 has no number there).
- L36 goes to the refutation pass (which must address the Introduction's "override the general
  case" on the held-disc overlap) and is never headlined (`REPORT.md` §12, `P6Precedence.lean`).
- L37: the `thrower` role denotes the releaser while the disc is in the air: confirmed before `wL37`
  counts (`wL37` states `lastThrower = some A` and `throwerTeam current = some A` after the pass;
  Possession's `throwEff` sets `lastThrower := some offence`, and `throwerTeam .current` reads
  `lastThrower` while the disc is in the air or caught).
- Cause-free wound witnesses are primary for GAP-012 (c) (`gap012c_P6`) and GAP-013 (`gap013w_P6`);
  the held-disc live witness is primary for GAP-009 (`gap009_P6`).
- REPORT.md states that 20.3.2 has no Core transition and is carried by FieldLoc's alphabet frame
  (§12).
- Required deliverables (DEC-030, DEC-033): `tech_sync_1`, `tech_sync_2`, `granted_sync`,
  `granted_sync_global`, `seq_swap_start_stop`, `seq_swap_stop_start` are proved
  (`P6Sync.lean`); `unequal_reach` is proved and the search reports the unequal pairs reached.
- GAP-021's "Possible resolutions (b)": a dated line says it is superseded by DEC-025.

## Review round 2 (A1, B1–B5, the DEC-036 addendum): what changed

All changed verdicts are **provisional, depends on DEC-036** (D5). Design: `proposals/P6-calls-touch.md`
(revision 2, accepted with changes and built).

- **A1 (L39 split).** 8.1's transferring branch (`wL39` part 2) is a limitation of Possession's state
  (the 13.1.1 transfer clears `lastThrower`), tied to the `(r_13_1_1, r_8_1)` pair: not a candidate.
  A technical before the pull with play continued unknowingly: `wL39_prePull` (from `start₆`), a weak
  candidate (L39 (b)).
- **The Calls touch** (DEC-036): `SlotKind.attempt`; `CallsView.live` (pre-state); `timeOut _` and
  `equipmentFix _` in Calls' alphabet; `Calls.Core.r_16_1_attempt_noCall` (54 clauses);
  `equipmentFix (r : Role)` (addendum: `some team(r)` as caller; ignored outside Calls,
  `P6.stop_ignores_equipCaller`, `P6.equipment_outside_others`).
- **B2 closure**: 15.9 on `respond incorrect`, the check-in (10.1: the four check-in clauses admit an
  attempt slot, `Calls.checkSlotOk`, and `checkedIn` clears it), 16.3, 1.12; `q4_accept` and `r_15_11`
  exclude attempts (class QP1-attemptResponse). Witness `wAttemptClose`.
- **B1 StallCount**: `Stall.g_9_5_5` excludes `SlotKind.attempt`; 15.9.3 only on `incorrect` (no
  result without a snapshot). `gap009_P6_touch`: on `r_20_4`'s branch Calls opens the attempt slot
  and the check-in closes it; GAP-009's StallCount no-result is unchanged.
- **B4 classes**: QP1-noAttempt (`P6.qp1NoAttempt`: exactly `timeOut _` / `equipmentFix _` with play
  not live); live with the slot occupied: A21 (`P6.a21Attempt`); QP6-attempt (`P6.qp6Attempt`).
  REPORT.md §12 states that alphabet-mode totality now hides dead-play time-out steps behind
  QP1-noAttempt.
- **B5**: `CallsView.live` reads the pre-state (swap and sync lemmas rebuild unchanged);
  `P6.r_10_3_attempt_disjoint` proved.
- **Re-stated Calls statements**: `alphabet`, `isAttemptEvent`, `alphabet_iff`, `fire_outside`,
  `core_fire` / `fire_core`, `calls_call_factors`, `calls_role_factors`, `CallsProps.core_overlap`
  (no new pair), `CallsWitness.coverage` / `uncovered` / `meaningless_noCore`, `StallEnv.ocShapeB`
  (AS-oc admits `made attempt`), `StallEnv.uncoveredP2_calls` (now with `v.live = false`, as in every
  P2–P5 harness).
- **Witnesses re-run (all build)**: `gap009_P6`, `gap009_P6_n1`, `gap009_P6_air`, `allot_matters`,
  L36 (`pair_20_3_20_4`, `L36_stands`), `wL25`, `noDecrement_core`, `wL20` / `pFsTO6`,
  `gap013_P6_n1`, `unequal_reach`, `t1_families_P6` / `t1_family1_changes` (same statements; the
  live time-outs now also open Calls' attempt slot, the dead ones are QP1-noAttempt). Changed:
  `wL2`, `wL3`, `wL24` (**changes (QP1-noAttempt)**), `wL35` (path shortened), `wL13` (path: 16.3
  closes the attempt slot before the injury call), `wL4`, `wL37`, `wL17_L38` (QP6-attempt).
  `delta_dead_timeOut` unchanged.
- **GAPS.md** (D6 dated lines): GAP-023 (a), (b) and GAP-028 (a) reclassified QP6-attempt with this
  evidence; leftovers pending (the pass in the air; the loose-disc variant); GAP-025 (A1 split);
  GAP-009, GAP-015 (d), GAP-024 (iv), GAP-027 (a) witness changes.
- **Searches** (re-run): `globalsearch6 4 3 1` (696 s; 96,210 / 111,634 / 114,212 G-pre states for
  n = 0 / 1 / 2; 80 events per state, `equipmentFix` with two callers) and with `TOAccounting` off
  (635 s). Stoppages' buckets add **QP6-attempt** and **L35**; Calls' attempt-event no-results are
  only **QP1-noAttempt** and **A21**; the remaining L4 / L37 / L17 buckets are the dead-play or
  slot-occupied variants (pending); no residue. Sync, Inv-ST and the DEC-033 pairs are as in round
  1. Module searches re-run: `stall-search-output.txt` (217 s), `poss-search-output.txt` (344 s),
  `field-search-output.txt` (828 s) are byte-identical (their harnesses have `live = false`, their
  outputs print no time-out Calls verdict); `calls-search-output.txt` (2,657 s) is identical except
  the printed view field `live := false` (the P1 search enumerates views with `live = false` and no
  attempt events; the touch is exercised by the global search and the kernel witnesses).
- **Checks**: `lake build` (293 jobs), `scripts/regress.sh`, `scripts/coverage.sh` (140 UNMAPPED):
  pass.

## Review round 1 (CHANGES): what changed

1. **L40 removed (artefact).** `Stop.g_r_19_2_3` and `Possession.g_r_19_2_3` no longer require a
   technical call pending in Calls; 19.2.3 needs only the technical stoppage called with the disc in
   the air (or play continued unknowingly), which `techAfter` records. `tech_sync_1` re-proved;
   `wL40` now shows both modules firing after the call is resolved; `wL27` part (b) unchanged (the
   check-in before the judgment still has no clause).
2. **L12 restated as ambiguous wording.** New clause `Stop.Core.r_19_2_1_2_limit_any` (19.2.1.2
   during any stoppage, `stoppage813`, no record) beside `r_19_2_1_2_limit` (technical only); not
   ranked. With a technical call pending both fire with the same result. `wL12`: the any-stoppage
   reading fires during a foul stoppage. Stoppages: 29 clauses.
3. **L39 mostly an artefact.** New clause `Possession.Core.r_19_2_3_2_passer` (the passer,
   `lastThrower`, as `r_16_2_4_2_1_passer`; Q3); new overlap pair `(r_19_2_3_2,
   r_19_2_3_2_passer)` (two readings, as the 16.2.4.2.1 pair); `causeOf_clause` and
   `core_overlap` re-proved (59 clauses). `tech_sync_2` restated: at least one Possession reading
   fires exactly when Stoppages' `r_19_2_3_2` fires and some thrower is known. `wL39`: on 8.1's
   withholding branch the passer reading fires; **residual**: on 8.1's transferring branch
   (`pTechAir0`, `lastThrower := none`) Stoppages fires and Possession has no result.
4. **QP6-option** (named class, `Stop.qp6Option`, never gap evidence): a choice the applicable
   clause does not offer (stay under 19.1.2 / 19.2.1.2; a charge under 19.1.3) or a second choice.
   The "stay" half of `gap013w_P6` / `gap013_P6` is dropped from GAP-013's evidence (the charge half
   stands); L29 is refuted (`wL29` now shows the class); R-P6-1 is classified: its first half (a
   choice while 19.1.6's play continues) folds into GAP-026 (a), its second half is QP6-option.
5. **Item 5 (DEC-036), required part**: dated lines on GAP-023 and GAP-028 (a) add 16.1 and 15.9,
   restate them as a coverage limitation (the model does not route non-call stop attempts through
   16.1 / 15.9), record the refuter's WEAKER verdict, and mark them not counted. The touch itself is
   designed in `proposals/P6-calls-touch.md` (not implemented; to be reviewed first, DEC-036
   condition 4).
6. **D6 dated lines** in GAPS.md for GAP-012, 013, 022–028 (classification kept, verdicts
   recorded). L36: refuted by the Introduction, recorded in REPORT.md §12, no SpecificText row.
   Not reclassified: the GAP-003 K9 continuation (a QP6-fsTO class item), GAP-021, GAP-015 (d).
7. Re-run: the affected witnesses (`gap013w_P6`, `gap013_P6`, `wL29`, `wL40`, `wL12`, `wL39`,
   `wL27`), GlobalSearch6 (both `TOAccounting` settings; see the search section), `lake build`,
   `scripts/regress.sh`, `scripts/coverage.sh`.

The sections below are the round-0 report, updated where round 1 changed a statement.

## Files

New (all under `UltimateLEAN/Play/`, imported from `UltimateLEAN.lean`):
- `StopTypes.lean` (`TOPhase`, `InjKind`, `InjStatus`, `InjRec`, the slice, `init n`, `View`,
  `Quiet Bool`, `toWindow`, `phaseStops`, `stoppage813`, `techPending`, `choicePending`,
  `choiceOrSubPending`, `subOfRecord`, and the TYPE/CONST rows `subForbidden_20_3_1`,
  `throwerSame_20_3_3`, `order_20_3_4_5`), `Stop.lean` (Core, 28 constructors, rule text quoted;
  `core_iff`, `core_guard`), `StopStage.lean` (`alphabet`, `guard_alphabet`, `stage`,
  `candidates`, `rules_iff`, `step_cases`, `total_full`, `granted_only`), `StopEnv.lean`
  (`assumeB`, `meaninglessB`, `ReachableEnv`, `not_total`, `not_det`, the `pair_*` witnesses,
  `l37_noCore`, `l6_noCore`, `l27a_noCore`, `r_20_4_held_incl`, `r_20_4_not_incl`).
- `PossOverlapRows11.lean`: `core_overlap` rows for the three new Possession clauses.
- `P6Harness.lean`: `G6`, `envOf`, `proj₅env`, the views, `injuredHolder`, `toAcc` (the
  `TOAccounting` layer), the pipeline, `Step6 ag ta m`, `start₆ c n`, `start₆_proj`, `Reach6`,
  `cands6C`, `cands6`, `stopC_iff`, `step6C_iff`, `step6_iff`, `runPath6`, `steps_of_run6`,
  `reach_of_run6`, `reach6_mono`, `wit6`, `reach_wit6`, `total6_full`.
- `P6Defs.lean`: per-module diagnostics (`stopClauses`, `stopNoResB`, `posClauses`, `posNoResB`,
  `stallInputs`, `stallClauses`, `stallSomeNoResB`, `stallNoResB`, `stallTwoB`, `noSuccB`,
  `twoSuccB`, `coreFiresB`, `GW`).
- `P6Sync.lean`: `step_parts`, `granted_sync`, `granted_sync_global`, `tech_sync_1`,
  `tech_sync_2`, `seq_swap_start_stop`, `seq_swap_stop_start`, `orders_agree`, `newPoint_sync6`,
  `otherStoppage_P5_agree`, `toAcc_counters`, `toAccounting_mono`, `restartAtPivot_20_3_2`,
  `sub_roles_19_3_1`, `calls_ignores_injuryCause`, `stall_ignores_subEq`, `start_ignores_subEq`,
  `new_events_outside`, `new_events_pos_stop`.
- `P6Witness.lean`: prefixes (`rdy6`, `airPrefix6`, `catchPrefix6`, `catchBase6`, `counted6`),
  `prefix6_proj`, `allot_matters`, `noDecrement_core`, `unequal_reach`, every L witness, GAP-009 /
  012 / 013 witnesses, `wL20`, `wK9_P6`, `possession_G1_affectsPlay`.
- `PlayGaps6.lean`: `gap001_P6` … `gap010_P6` (carried gaps).
- `P6Coverage.lean`: `CoveredG6`, `coverage_P6`, `uncovered₆`.
- `P6Precedence.lean`: `stopEdges`, `layers_acyclic₆`, `r_19_1_4_disjoint_encoding`,
  `L36_stands`.
- `Refinement6.lean`: `stopRefinesB`, `refines_timeOut_live`, `refines_20_2`,
  `delta_dead_timeOut`, `alpha₆`, `Theorem1₆`, `T1Counter6`, `t1_family1_changes`,
  `t1_families_P6`, `not_theorem1₆`.
- `scripts/GlobalSearch6.lean` (`lake exe globalsearch6 [dPre] [dSeed] [ta]`), outputs
  `scripts/global6-search-output.txt` (`TOAccounting` on) and
  `scripts/global6-search-output-toaccounting-off.txt`; lakefile entry.

Touched (T-E1, T-C1, T-S1, T-P1, T-SP1, T-H): `CallTypes.lean` (`InjuryCause`, `CallType.injury
(c)`, 45 call types), `Event.lean` (`substitute r eq`, `playerChoice`, `affectsPlay`, `injuryDrop`,
`equipmentFix`, `LimitKind.wound r`, `PlayerChoice`; 1,207 event values), `Calls.lean`,
`CallsStage.lean`, `CallsProps.lean`, `CallsEnv.lean`, `CallsWitness.lean` (patterns, alphabet),
`Stall.lean`, `StallStage.lean`, `StallEnv.lean` (`r_9_4_sub` and `r_19_3_1` for every `eq`),
`Start.lean`, `StartStage.lean`, `PossTypes.lean` (view fields `injuredHolder`, `techAfter`,
`techPending`; `causeOf` on `affectsPlay false`), `Possession.lean` (+3 clauses), `PossStage.lean`,
`PossCause.lean` (`clauseCause`, `e_r_19_2_3_1_cases`, `causeOf_clause` cases), `PossProps.lean`
(`possession_G1` restricted), `PossWitness.lean`, `PossOverlap*.lean` (simp lists), `FieldStage.lean`,
the P2–P5 harnesses and witness files (event patterns only), `RefineDefs.lean`, and the P3–P5
search scripts (event patterns).

## Constructors

- `Stop.Core` (29, round 1: + `r_19_2_1_2_limit_any`): `r_19_1_1`, `r_19_1_2_sub`, `r_19_1_2_charge`, `r_19_1_2_chargeTO`,
  `r_19_1_3_stay`, `r_19_1_3_sub`, `r_19_1_6`, `fact_technical`, `r_19_2_1_2_limit`,
  `r_19_2_1_2_sub`, `r_19_2_1_2_charge`, `r_19_2_1_2_chargeTO`, `r_19_2_3_cont`, `r_19_2_3_1`,
  `r_19_2_3_2`, `r_19_3`, `r_19_3_opp`, `r_19_3_wound`, `r_19_2_1_2_subbed`, `r_20_2`,
  `r_20_2_end`, `r_20_3`, `r_20_3_end`, `r_20_4`, `fact_markerSwitched`, `fact_checkedIn`,
  `r_10_3`, `r_4_5`.
- `Possession.Core` (+4, 59): `r_19_1_4`, `r_19_2_3_1`, `r_19_2_3_2`, `r_19_2_3_2_passer` (round 1).
- Calls, StartOfPlay, FieldLoc, Score, StallCount: no new constructor (patterns and views only).

## Theorems and verdicts

### Module level (Stoppages)

| | Stoppages | Calls / Possession / FieldLoc / Score / StallCount (re-run) |
|---|---|---|
| `core_iff`, `rules_iff` (every mode), `alphabet_sound`, `mono`, `total_full` | yes | yes (all rebuild) |
| not total, `coreOnly` / `alphabet` | `Stop.not_total` (L2) | unchanged witnesses |
| deterministic | **no, every mode** (`Stop.not_det`, L36); pairs `pair_20_3_20_4` (L36), `pair_charge` (GAP-012), `pair_charge_wound` (GAP-012 (c)), `pair_wound_sub` (L11), `pair_19_3_opp` (L32) | Possession: `core_overlap` re-proved with 58 clauses (`PossOverlapRows1` … `11`); no new overlap pair (the new clauses fire only on `injuryDrop` / `affectsPlay _`) |

Module verdicts are witnessed by `decide` on `ReachableEnv` slices (`reach_sInj`, `reach_sWound`,
`reach_sOpp`). **No separate compiled module search was run** (deviation 2): the module's
no-result and two-result sets are reported per reached state by the global search.

### Harness and global

| Theorem | Status |
|---|---|
| `step6_iff`, `runPath6`, `reach_of_run6`, `reach6_mono`, `afterGoal_mono`, `total6_full` (layer off, `full`, both `TOAccounting` settings) | proved |
| `granted_sync`, `granted_sync_global` (StallCount's `timeOutAvailable` is `true` exactly on `r_20_3`'s result) | proved |
| `tech_sync_1` (the two 19.2.3.1 guards are the same bit) | proved |
| `tech_sync_2` (round 1: at least one Possession reading fires = Stoppages' fires ∧ some thrower known) | proved; the residual one-sided case is L39's second part (`wL39`) |
| `seq_swap_start_stop`, `seq_swap_stop_start`, `orders_agree` | proved |
| `newPoint_sync6` (P5's six guards equal on the P6 views; Stoppages' fires with them unless a choice is pending) | proved; the exception is L34 (a) (`wL34`) |
| `otherStoppage_P5_agree` | proved |
| `toAccounting_mono` (DEC-026: only `toLeftA` / `toLeftB` differ) | proved |
| `restartAtPivot_20_3_2` (META; FieldLoc unchanged on `timeOut`, `timeOutEnds`, `check`) | proved |
| `sub_roles_19_3_1` (META; a substitution changes no Calls, Possession, FieldLoc or Score field) | proved |
| `calls_ignores_injuryCause`, `stall_ignores_subEq`, `start_ignores_subEq`, `new_events_outside`, `new_events_pos_stop` | proved |
| `allot_matters` (L1), `noDecrement_core` (L31), `unequal_reach` (DEC-033) | proved (`P6Witness.lean`) |
| `coverage_P6` | proved for every P6 event; `uncovered₆ = []` |
| `prefix6_proj` (the prefixes project onto P5's prefix states, every n) | proved |

### Precedence (`P6Precedence.lean`)

| Row | Layer | Verdict |
|---|---|---|
| `ST.r_20_4` vs `ST.r_20_3` | none (withdrawn, R5) | L36: a Core overlap that no layer resolves, only because SpecificText needs full guard inclusion; on the overlap the inclusion holds (`Stop.r_20_4_held_incl`) and 20.4's scope is narrower; **flagged for the refutation pass, never headlined** (`L36_stands`) |
| `Pos.r_19_1_4` vs `Pos.r_13_1_1` | SpecificEncoding (reported, not used) | `r_19_1_4_disjoint_encoding` |
| GAP-012's and L11's readings | none, never | stand under every layer |

`layers_acyclic₆`: Stoppages has no edge; the new Possession clauses have no edge in any layer;
`Possession.P5Prec.layers_acyclic₅` and the P1–P4 layer theorems rebuild with 58 clauses.

### Refinement (`Refinement6.lean`)

- `stopRefinesB` (DEC-003 style; findings, not gaps): holds at a granted 20.3 time-out and at a
  20.2 time-out (`refines_timeOut_live`, `refines_20_2`). Delta: in dead play the stand-in offered
  three alternatives (granted, not granted, nothing), the real module only grants
  (`delta_dead_timeOut`); every stand-in alternative the real module never gives (QP6-fsTO) is the
  stand-in-only class.
- **Theorem 1**: `alpha₆ := alpha₅ ∘ proj₅env`. Five families persist from `start₆` (n = 1).
  **Family 1 changes** (`t1_family1_changes`): on P4/P5's path the check comes during the 75 s; with
  the real module that is not a check-in (Calls' `checkPendingElsewhere` covers only "the completion
  of a time-out", 10.1). With `timeOutEnds` first it persists (`t1_families_P6`). `not_theorem1₆`.

## Re-witnessing from `start₆` (§6)

All paths start at `start₆ ⟨A, _⟩ n`, `AfterGoal` on, `TOAccounting` on, mode `full`, unless stated.

### Carried GAPs (`PlayGaps6.lean`, `P6Witness.lean`; dated lines in GAPS.md)

| GAP | Verdict | Theorem |
|---|---|---|
| 001, 002, 004, 005, 007, 008 (a), 010 | persists | `gapNNN_P6` (n = 1) |
| 003 | persists (`gap003_P6`, `gap003_injury_P6`); the K9 R-full continuation **changes (QP6-fsTO)** | `wK9_P6` |
| 006 | persists; Stoppages adds only `oppMay` | `gap006_P6` |
| 009 | live: persists. Primary `gap009_P6` (n = 0, disc held, not provisional): `[r_20_3, r_20_4]` (L36) and StallCount no result on `r_20_4`'s branch. `gap009_P6_n1` (n = 1 after a granted time-out; provisional DEC-026). Extra `gap009_P6_air` (pass in the air: `[r_20_4]` alone, StallCount no result). Dead part: **changes** (`wL24`: `r_20_3` alone grants) | as listed |
| 012 | persists, no longer on a stand-in. Primary cause-free `gap012c_P6` (the wound: two global successors). `gap012_P6`, `gap012_receiver_P6` (provisional DEC-027): "six" vs "eight" at the acceptance | as listed |
| 013 | **first Lean witness**. Primary cause-free `gap013w_P6` (n = 0, the wound: neither charge nor stay has a result; no global successor under `alphabet`). `gap013_P6`, `gap013_P6_n1` (provisional DEC-027) | as listed |
| 015 (d) / 016 | persists with the real module (`wL2`: every role) | `wL2` |
| 021 | dated line: "Possible resolutions (b)" superseded by DEC-025 | — |
| 011, 014, 017–020 | not re-witnessed (no Stoppages clause on their failing step) | — |

### L candidates (`P6Witness.lean`, kernel `decide`)

| ID | Verdict | Theorem | Provisional | Proposed GAP |
|---|---|---|---|---|
| L1 | witnessed: `[r_20_3, r_20_4]` at n = 0, `[r_20_3]` at n = 1, 2 | `allot_matters` | — | GAP-022 |
| L2 | witnessed (every role) | `wL2` | — | GAP-015 (d) |
| L3 | witnessed: `r_20_2` grants at 0 | `wL3` | — | GAP-022 |
| L4 | witnessed (receiver, marker; search: the thrower role with the disc loose) | `wL4` | — | GAP-023 |
| L5 | folded into GAP-012 | `gap012_receiver_P6` | DEC-027 | GAP-012 |
| L6 | = GAP-013 (round 1: the charge half only; "stay" is QP6-option) | `gap013w_P6`, `gap013_P6` | DEC-027 (injury only) | GAP-013 |
| L7 | witnessed: after the acceptance StallCount has nothing on `playerChoice` | `wL7` | DEC-027 | GAP-012 family |
| L8 | witnessed: no Stoppages clause at the continuation end | `wL8` | DEC-027 | GAP-026 |
| L10 | witnessed: 8.1's withheld turnover is made by 19.2.3.1 | `wL10` | DEC-030, DEC-032, DEC-034 | GAP-025 |
| L11 | witnessed: two global successors | `wL11` | — | GAP-024 |
| L12 | round 1: ambiguous wording (two readings, `r_19_2_1_2_limit` / `_limit_any`); the any-stoppage reading fires | `wL12` | — | GAP-028 (c) |
| L13 | witnessed: `r_19_3` fires while `throwerSame_20_3_3` is false | `wL13` | — | GAP-024 |
| L14 | reading candidate (both scopes of 20.3.1 in `wL13`) | — | — | REPORT.md |
| L17, L38 | witnessed | `wL17_L38` | — | GAP-028 |
| L19 | witnessed | `wL19` | — | GAP-024 |
| L20 | witnessed (see deviation 6) | `wL20` | DEC-014, DEC-017 | reviewer's family map (GAP-003 instance; L21) |
| L21 | reading note (7.5.1's "as if" charges nothing, D2) | — | — | GAP-022 |
| L24 | **changes**: `r_20_3` grants (GAP-009's dead part) | `wL24` | — | GAP-022 |
| L25 | witnessed: `r_20_3` fires again | `wL25` | — | GAP-022 |
| L27 (a) | witnessed (choice pending; `subChosen`) | `wL27` | — | GAP-026 |
| L27 (b) | witnessed | `wL27` | — | GAP-027 |
| L29 | round 1: **refuted** (QP6-option: 19.1.3 offers no charge) | `wL29` | DEC-027 | GAP-026 (c), refuted |
| L30 | Inv-ST "running → timeOut snapshot" violated in the search (the R-full charge) | search | DEC-027 | GAP-012 family |
| L31 | witnessed | `noDecrement_core` | — | GAP-022 |
| L32 | witnessed: two global successors | `wL32` | — | GAP-024 |
| L33 | limitation (single record), witnessed | `wL33` | — | none |
| L34 (a) | witnessed with `AfterGoal` on and off (gap candidate) | `wL34` | — | GAP-026 |
| L34 (b) | layer effect, never a gap | `wL34` | DEC-019 | none |
| L35 | witnessed | `wL35` | — | GAP-027 |
| L36 | round 1: **refuted** by the Introduction (20.4 is the specific rule on the overlap); recorded in REPORT.md §12; no SpecificText row; never headlined | `gap009_P6`, `pair_20_3_20_4`, `L36_stands` | — | none |
| L37 | witnessed (the role is the releaser) | `wL37` | — | GAP-023 |
| **L39** (new) | round 1: artefact of the current-thrower guard; with the passer reading Possession fires on 8.1's withholding branch; residual one-sided case on the transferring branch | `wL39` | DEC-030 | GAP-025 (b), artefact |
| **L40** (new, search residue) | round 1: **artefact** of the "technical call pending" guard, removed; both modules now fire | `wL40` | DEC-030, DEC-032 | GAP-027 (c), artefact |
| L9, L15, L16, L18, L22, L23, L26, L28 | observations / readings / limitations as in Step A; no Lean failure | — | — | none |

Also: `w_r_19_1_6` (19.1.6's second sentence fires), `w_r_19_1_4` (19.1.4), `w_r_10_3`,
`possession_G1_affectsPlay` (finding: Possession's G1 excludes `affectsPlay _`).

### §6.2: results changed by QP6-fsTO

| Item | Verdict | Re-witnessed in |
|---|---|---|
| The K9 R-full continuation (`pK9 ++ [timeOutEnds]`) | **changes (QP6-fsTO)**: Stoppages no result, no global successor under `alphabet`, one under `full` | `full` (`wK9_P6`) |
| `pK9` itself (the check) | persists (StallCount no result, StartOfPlay restarts) | `alphabet` and `full` (`wK9_P6`) |
| L20 (`pFsTO6`): first `timeOutEnds` | Stoppages `r_20_3_end`; StallCount no result (20.3.6 has no number) | `full` (`wL20`) |
| L20: second `timeOutEnds` | **changes (QP6-fsTO)**: Stoppages no result | `full` (`wL20`) |
| The P5 global search's R-full paths | every `timeOutEnds` with `fs = restartAsTO` and no running time-out is now a Stoppages no-result under `alphabet` (bucket QP6-fsTO in `scripts/global6-search-output.txt`) | `full` |
| `coverage_P5` / `coverage_P6` | no witness needs the step | — |

## Global search (`scripts/global6-search-output.txt`), re-run after review round 1

`lake exe globalsearch6 4 3 1` (G-pre depth 4 from `start₆ ⟨A/B, _⟩ n`, G-seed depth 3 from
`airPrefix6`, `catchPrefix6`, `catchBase6` × 2 receivers, n ∈ {0, 1, 2}, `AfterGoal` on,
`TOAccounting` on): 681 s. `TOAccounting` off: `scripts/global6-search-output-toaccounting-off.txt`,
636 s (the same Stoppages no-result buckets; counters fall only through the charges, so fewer
unequal pairs). Executable evidence, not a proof; every bound is "not reached / not violated within
depth k". Possession and StallCount no-result rows are reported only when P6-relevant.

| Run (layer on) | States (depth) | Stop triage buckets | Module two-result sets | Global no successor (alphabet, P6-relevant) | Global two successors (full) | Sync | Inv-ST | Unequal pairs |
|---|---|---|---|---|---|---|---|---|
| G-pre n = 0 | 95,922 (4) | 23 | 28 | 314 | 126 | 2 | 1 | 0 |
| G-seed n = 0 | 54,018 (3) | 22 | 30 | 313 | 143 | 1 | 2 | 0 |
| G-pre n = 1 | 110,158 (4) | 23 | 29 | 314 | 131 | 2 | 2 | 2 |
| G-seed n = 1 | 50,960 (3) | 22 | 31 | 314 | 148 | 1 | 2 | 2 |
| G-pre n = 2 | 112,696 (4) | 22 | 29 | 314 | 131 | 2 | 2 | 6 |
| G-seed n = 2 | 51,268 (3) | 20 | 31 | 314 | 148 | 1 | 2 | 4 |

Buckets that changed in round 1: "residue" (L40) is gone (the guard is removed); "L12" is gone (the
any-stoppage reading fires; without any stoppage the step is Meaningless); "L29" and "L6 / GAP-013
(stay …)" and R-P6-1's second half are now **QP6-option**; R-P6-1's first half is now "GAP-026 (a)
(a choice while 19.1.6's play continues)". State counts grew (after the judgment the technical
stoppage can now be resolved in either order).

Findings of the search:
- **Stoppages no-result triage**: only named classes (QP6-call, QP6-check, QP6-switch, QP6-cont,
  QP6-phys, QP6-fsTO, QP6-option), the candidates (L2, L4 and its loose-disc variant, L6's charge
  half, L8, L17, L19, L27 (a), L27 (b), L37, L38, GAP-026 (a)) and the limitation L33. **No residue.**
  L34 and L35 need more depth than searched; their kernel witnesses stand.
- **Module two-result sets (Stoppages)**: GAP-012 and its wound twin, L32, L11, sets combining the
  19.3 readings, and L36 (`[r_20_3, r_20_4]`).
- **Global two successors**: new sets with Stoppages: `substitute _ _` (L11, L32, GAP-006),
  `timeOut thrower` with the disc held (L36), an injury call with the disc in the air (A19 (a):
  Calls' `r_16_1_attempt` vs `r_19_1_6`, now also visible in Stoppages' status).
- **Synchronisation**: `granted_sync` and `newPoint_sync` never violated within the bound;
  `tech_sync` (19.2.3.2) is one-sided only where no thrower is known under either reading (L39's
  residual case: the disc on the ground after 8.1's transferring branch; a technical before the
  pull).
- **Inv-ST** (candidate invariants): `toLeft ≤ n` holds; "phase = running → a time-out snapshot"
  fails on the R-full charge (L30, as expected); "techAfter → a technical slot pending" fails when the
  call is resolved before the judgment, which round 1 made legitimate: withdrawn as an invariant.
- **DEC-033**: with `TOAccounting` on, all six unequal pairs `(a, b)`, `a, b ≤ 2`, are reached from
  n = 2 (`(0, 2)` by two 20.2 time-outs of one team before the pull), `(0, 1)` / `(1, 0)` from n = 1;
  with it off, `(0, 1)` / `(1, 0)` from n = 1 and `(1, 2)` / `(2, 1)` from n = 2. Not reached with the
  layer off: `(0, 2)`, `(2, 0)` (two charges by one team, beyond the bound). Listed as the DEC-033
  limitation in REPORT.md §12; no P6 verdict rests on an unreached pair.
- **Coverage within the bound**: `pointStarts`, `injuryDrop` and some charges need more depth;
  `coverage_P6` covers every P6 event by kernel paths.

## New or changed gap IDs (for the refutation pass)

- **New (proposed; entered in GAPS.md with Status "proposed … pending the P6 refutation pass and
  the reviewer's family map")**: GAP-022 (allotment and accounting: L1, L31, L3, L24, L25, L21),
  GAP-023 (time-out without possession: L37, L4), GAP-024 (19.3's scope: L11, L32, L19, L13),
  GAP-025 (19.2.3 vs 8.1, and "the thrower" after the landing: L10, L39), GAP-026 (the injured
  player's choice against the restart and the next point; causes with no choice: L27 (a), L34 (a),
  L29, L8), GAP-027 (a check-in during a time-out or before the 19.2.3 judgment; the judgment after
  the call is resolved: L35, L27 (b), L40), GAP-028 (10.3 and 19.2.1.2 outside their stoppage: L17,
  L38, L12).
- **For the refutation pass without a GAP ID**: L36 (round 1: refuted by the Introduction; never
  headlined), L20 (reviewer's family map). R-P6-1 is classified in round 1 (GAP-026 (a) /
  QP6-option).
- **Round 1 (D6 dated lines, classification kept)**: GAP-012 (receiver witness weaker), GAP-013
  (stay half artefact), GAP-022 (L25, L21 weaker), GAP-023 (a), (b) weaker and not counted
  (DEC-036), GAP-024 (iii) weaker, GAP-025 (a) weaker, (b) artefact, GAP-026 (a), (b), (d) weaker,
  (c) refuted, GAP-027 (a), (b) weaker, (c) artefact, GAP-028 (a) not counted (DEC-036), (a), (b),
  (c) weaker. Pending DEC-036's Calls touch: GAP-023 (a), (b), its search variant, GAP-028 (a).
- **Changed (dated lines, D6)**: GAP-003 (QP6-fsTO line; new instance on the L20 path), GAP-009
  (live persists; dead part changes; "provisional P6" answered), GAP-012 (persists; cause-free
  primary), GAP-013 (first Lean witness), GAP-015 (d) / GAP-016 ("pending P6" answered), GAP-021
  (resolution (b) superseded by DEC-025), GAP-001, 002, 004, 005, 006, 007, 008, 010 (persist).

## Deviations and changes against Step A

1. **GAP IDs entered now.** Step A §6 says "new GAP IDs only after the P6 refutation labels and the
   reviewer's family map"; the Step B instruction says to add new gaps to GAPS.md. They are entered
   with Status "proposed (P6 Step B) … pending the refutation pass and the reviewer's family map";
   Type and Strength are proposals. GAPS.md is append-only (219 inserted lines, none changed).
2. **No compiled module search** for Stoppages (Step A §5.1: "by compiled search plus `decide` on
   witnesses, as P3"): module verdicts are kernel witnesses on `ReachableEnv`; the module's
   no-result and two-result sets per reached state come from the global search.
3. **`Pos.r_19_2_3_2`'s guard also needs a current thrower** (Q3, Definitions "Thrower"): with the
   disc on the ground no player is "the thrower", so the clause does not apply (L39, new). So
   `tech_sync_2` is stated with that condition, and the one-sided case is a finding with a path.
4. **`causeOf` on `affectsPlay false`**: 19.2.3.1's turnover gets the withheld turnover's cause
   (`stop`, or `intercept` for a defensive catch), as Step A T-P1 planned
   (`causeOf_clause` re-proved).
5. **`possession_G1` restricted** to `e ∉ {pointStarts, affectsPlay _}` (finding
   `possession_G1_affectsPlay`).
6. **L20**: the reviewer expected StallCount's `r_20_3_6` to fire on the first `timeOutEnds`. On the
   reachable path the pending snapshot (the time-out's, equal to 7.5.1's) has no number (the count
   never started before a false start), so 20.3.6's "maximum nine" is undefined and StallCount has
   no result (GAP-003's 7.5.1 instance). `r_20_3_6` is the clause for that step; it cannot compute.
   `wL20` states this.
7. **19.1.3's clauses** do not carry 19.1.2's "Calls not continuing" guard (as approved: Step A §1.1
   row 4 has none). The asymmetry is reported; on reachable states `status = choice` already
   implies the continuation ended.
8. **New search script** `scripts/GlobalSearch6.lean` instead of extending `GlobalSearch.lean`
   (the P5 search and `scripts/global-search-output.txt` stay as regression evidence, not re-run).
   Depths: G-pre 4, G-seed 3 (Step A §6's plan).
9. **Theorem 1, family 1 changes** (see Refinement).
10. **P2–P5 search outputs re-run** with the changed event types: `stall-search-output.txt`
    (263 s), `poss-search-output.txt` (440 s), `field-search-output.txt` (1,019 s) and
    `calls-search-output.txt` (2,931 s). Each is identical to the P5 output after replacing the
    printed event names (`CallType.injury (InjuryCause.notByOpponent)` ↦ `CallType.injury`,
    `Event.substitute (Role.r) false` ↦ `Event.substitute (Role.r)`): no class or count changes. The
    P1–P5 harnesses' event lists contain no P6 event, so Possession's new clauses do not appear there.

No interpretive question was opened (QUESTIONS.md unchanged).

## Checks

- `lake build`: passes (293 jobs). On this machine parallel builds of the eleven `PossOverlapRows*`
  files exhaust memory ("resource exhausted"); they were built in batches of four.
- `scripts/regress.sh`: OK (legacy hashes, no `sorry` / `axiom` / `native_decide`, legacy search
  byte-identical).
- `scripts/coverage.sh`: OK (140 UNMAPPED rows remain; Sections 19 and 20 have none).

## Review round 3: APPROVE (2026-12-15)

Reviewer APPROVE, including the D6 reclassification of GAP-023 (a), GAP-023 (b) and
GAP-028 (a) to the QP6-attempt class. Carried forward (not blocking):

1. Classify StallCount's no-result on 15.9 after a refused attempt (`wAttemptClose`, part 4)
   as either (i) 9.6.1's "prior to the call" having no referent for a non-call stoppage, a
   candidate provisional on DEC-036, or (ii) a modelling artefact (no snapshot taken). Fix
   the doc comment's GAP-009 citation, which is wrong. This case is never counted under
   GAP-009. Due by P7 / P10.
2. P1 inconsistency: QP1-attemptResponse excludes `accept` on attempt slots, while
   `q4_accept` still closes injury, technical and spirit slots. Revisit in P10.
3. Report with A21: a granted 20.3 time-out holds Calls' single slot until the check-in
   or a 16.3 agreement, which blocks injury and foul calls during the 75 s (`wL13`,
   `wL35`). Due in P7, when the second slot arrives, and in the P10 report.
