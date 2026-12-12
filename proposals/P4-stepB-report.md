# P4 Field: Step B report

Implements `proposals/P4-stepA.md` (revision 2, approved) with the reviewer's two non-blocking
notes: `stayOrMove` outside a pending 13.11 choice in dead play is in `Field.QP4_move` only (in
live play it is QP4-act; `QP4_move_act_disjoint`), and F6's first case has a hand-picked realistic
path (`w_F6_stop`, `w_F6_pickUp`). `lake build` (200 jobs), `scripts/regress.sh` and
`scripts/coverage.sh` pass. No `sorry`, `axiom` or `native_decide`. Nothing committed.

## Files

New (all under `UltimateLEAN/Play/`, imported from `UltimateLEAN.lean`):
- `FieldTypes.lean`: Section 2 constants (`fieldLength` … `dims_consistent`), `TLKind`,
  `PivotLoc`, `PullHist`, `CallSnap`, the FieldLoc / Score slices and views, 13.7 as
  `tl_13_7_1` … `tl_13_7_5` / `tlCandidates`, `pivotZone`, `discAtPivot`, `goal_14_1`,
  `applies_14_3`, `ref_11_8_undefined`.
- `FieldLoc.lean`: `base`, the guards, `Core` (33 constructors, rule text quoted), `fire`.
- `FieldStage.lean`: FieldLoc `core_iff`, `alphabet`, `guard_alphabet`, `Frame`, `stage`,
  `candidates`, `rules_iff`, `step_cases`, `total_full`; Score `Core.r_14_1` (14.1 / 14.4 quoted),
  `rules_iff`, `total_full`, `core_det`.
- `FieldEnv.lean`: `assumeB` (Assume_Field), `meaninglessB`, `ReachableEnv`; `Loc.not_det`,
  `Loc.not_total`; `Score.det`, `Score.not_total`.
- `FieldProps.lean`: `swap_consistent`, `base_swaps`, `cause_shape`, `stall_ignores_spot`,
  `stall_ignores_field`, `new_events_outside_{calls,stall,pos}`, `new_events_inside_loc`,
  `QP4_move` (8.1.5, META), `QP4_act`, `QP4_move_act_disjoint`, `QP4_move_noCore`.
- `FieldOverlap.lean`: `Loc.core_overlap` (sufficient list, see Deviations).
- `P4Harness.lean`: `G4`, the pipeline `seq Calls (seq Env4 (seq Possession (seq FieldLoc (seq
  Score Stall))))`, the `AfterGoal` layer (`Step4 ag`), `afterGoal_mono`, `start₄`, `start₄air`,
  `start₄_proj`, `step4_iff`, `runPath4`, `reach_of_run4(air)`, `reach4_mono`, `total4_full`.
- `FieldWitness.lean`: candidate witnesses; `FieldPrecedence.lean`: layers, `layers_acyclic`,
  stands / resolved; `FieldCoverage.lean`: `coverage_P4`; `PlayGaps4.lean`: carried gaps on the
  P4 harness; `Refinement4.lean`: `alpha₄`, theorem 1 families.
- `PossCause.lean`: `causeOf_clause` (DEC-011); `PossG2.lean`: `view_assumeCalls` (G2);
  `PossOverlapRows9.lean`: rows for the three new Possession clauses.
- `scripts/FieldSearch.lean` (`lake exe fieldsearch [depth]`, lakefile entry), output
  `scripts/field-search-output.txt`.

Touched (T-E1, T-C1, T-S1, T-P1, T-P2, T-H): `Types.lean` (`FieldZone`, `Spot`), `Event.lean`
(nine events; `possessionEstablished newMarker spot goalContacts`), `Calls*.lean`, `Stall*.lean`,
`Poss*.lean`, `PossOverlap*.lean`, `P2Harness.lean`, `PlayGaps*.lean`, `RefineDefs.lean`,
`scripts/{Calls,Stall,Poss}Search.lean` (patterns `_ _ _`, representatives `.rep false`).

## Constructors

- `Field.Loc.Core` (33): `fact_location`, `fact_turnover`, `r_11_6`, `r_8_4`, `r_7_9`, `r_7_10`,
  `r_7_11`, `r_7_11_1`, `r_7_12_options`, `r_7_12_signal`, `r_7_12_open`, `r_7_12_closed`,
  `r_13_7_3_call`, `r_13_7_4_call`, `r_13_7_5_call`, `fact_tlZone`, `r_13_8`, `r_13_9`,
  `r_13_10`, `r_13_11`, `r_13_11_1_stay`, `r_13_11_1_fake`, `r_13_11_2`, `r_13_11_2_1`,
  `r_11_3_2_1`, `r_14_3`, `r_14_3_crossed`, `r_8_4_1`, `r_8_4_1_unstated`, `r_8_5_4`,
  `r_13_12_loc`, `def_pivotLoc_established`, `fact_snapCleared`.
- `Field.Score.Core` (1): `r_14_1`.
- `Possession.Core` (+3, now 50): `r_11_4`, `r_8_1_2_noCarry_pickUp`, `r_8_1_2_noCarry_catch`.

## Theorems (module level)

| | FieldLoc | Score | Possession (re-run) |
|---|---|---|---|
| `core_iff`, `rules_iff` (every mode), `alphabet_sound`, `mono` | yes | yes | yes |
| `total_full` | yes | yes | yes |
| not total, `coreOnly` / `alphabet` | `Loc.not_total` (QP4-act: `fake`) | `Score.not_total` (QP4-noScore) | `not_total` (unchanged witness) |
| deterministic | no, every mode: `Loc.not_det` (pull straight out: `r_7_12_options` vs `r_13_8`, F10 echo) | yes, every mode: `Score.det` | no (unchanged) |
| overlap list | `Loc.core_overlap` (sufficient) | — | `core_overlap` (47 → 50 rows, 45 + 6 pairs) |

DEC-011: `causeOf_clause` is **proved** (for every Possession clause whose effect changes the
offence, `causeOf` returns that clause's cause, `clauseCause`). No collision, so the cause is not
carried per clause. `cause_shape` (AF-oc): the cause is present exactly on a turnover.

## Verdicts per mode and per `AfterGoal` setting (P4 harness)

- `full`: `total4_full` (layer off): every state, every event has a successor. With the layer on
  a goal state has no successor outside `afterGoalAdmits` (by design; `w_F12` shows it on `pass`).
- `alphabet` / `coreOnly`: not total (FieldLoc QP4-* classes, F19) and not deterministic (F1, F4,
  F5, F6, F7, F8, F10, B6, …), in both settings of the layer.
- What the frames cover: under `full`, FieldLoc's situational frame covers QP4-noTurnover,
  QP4-lateSignal, QP4-act, `Field.QP4_move`, and the candidates F19 and F2's 13.12 echo (no
  turnover-location candidate); Score's frame covers QP4-noScore.
- Search (`scripts/field-search-output.txt`, `lake exe fieldsearch 4 3`, 11 min). Main run from
  `start₄`/`start₄air`, depth 4, `full`: 256,905 states, 2,735,638 edges, 109 events; identical
  with AfterGoal on and off (no goal is reachable within depth 4), so the main run has no
  masked entries. FieldLoc no-result buckets: `Field.QP4_move` 48,556, QP4-act fake 3,785,
  QP4-act stayOrMove live 3,676, QP4-lateSignal 52,283, QP4-noTurnover 1,124,677, F19/F2 279,
  F19 585 (raw counts; classes, not gaps). FieldLoc determinism sets: 69 (all within the
  co-firing pairs in `FieldOverlap.overlapPair`); Possession determinism sets: 23 (16 from P3
  plus the B6 pairs). Inv-F violation: `tlKind ≠ none → pivotReq = afterTurnover ∨ pivotLoc =
  established` after the B6 I2 pick-up (F26 family).
  The harness's Possession `alphabet` no-result list (997 entries) is raw, not filtered by
  Assume_Pos; it is Possession's own P3 classes (QP3-*, triaged in `poss-search-output.txt`)
  seen through the harness, plus the new `caught defence` states (F26 family). Under `full`
  every one is covered by Possession's situational frame.
- Post-goal run from the three `goalSeeds` (goal = [true, true, true]; the third is `w_F12`'s
  contested-goal state, added after review round 1), depth 3: layer on 175 states / 1,635 edges;
  layer off 14,175 states / 144,309 edges. The main run is byte-identical to the two-seed run, and
  the masked list has the same distinct entries. **Masked pending P5** (present only with
  AfterGoal off, i.e. play continuing after a goal with no pull): FieldLoc no-result buckets
  `Field.QP4_move` 52, QP4-act fake 5, QP4-act stayOrMove 8, QP4-lateSignal 61,
  QP4-noTurnover 646, F19/F2 2, F19 7 (distinct entries); FieldLoc determinism sets 8 (13.8/13.9/
  13.10/13.11 combinations and [r_8_4_1, r_8_4_1_unstated]); Possession determinism sets 11
  (def_throw/13.6, 8.1 with 13.1.x/13.2.x, 13.2.x/13.2_deferred, 8.1.2_end/8.1.2_wrongLocation);
  Possession no-results 385 distinct (calls, checks, responds, utter, playOn, discuss,
  delayWarning, claimAffected, pivotEstablished, handover, intentionalDrop on post-goal
  states); observations: A-goal (Calls' Assume) violated (by design of the layer) and F18.
  None is a candidate in its own right before P5 owns the post-goal pull.

## Candidates (all stay candidates, D7: no global start before P5; no new GAP entry)

Each is a `runPath4` witness from `start₄` / `start₄air` with the layer on (and so off,
`reach4_mono`), the failing step shown on the FieldLoc (or Possession / Score) stage.

| ID | Witness | Result |
|---|---|---|
| F1 | `w_F1`, `w_F1_clauses` | `r_13_9` vs `r_13_10` (13.7.3 central vs 13.7.1-L attacking EZ); stands under all layers |
| F2 | `w_F2` | 1.12 return: offence changes, `pivotReq = afterTurnover`, no 13.7 kind, no candidate, `pivotLoc = none`. **Label (refutation): weakened: likely echo of B18 (a return modelled as a 13.x transfer) plus 10.2.x unencoded.** Residual: reading-found candidate R3 below |
| F3 | `w_F3` | **Folded into F4** (refutation): 11.8.1 + Def. "Possession" (the caught disc is "part of that player") fix the out-of-bounds point, so "undefined 11.8" is weakened. `w_F3` is kept as the model fact `ref_11_8_undefined` |
| F4 | `w_F4_besideEZ` (+`_clauses`: `[r_13_8, r_11_3_2_1]`), `w_F4_besideAttackEZ` (+`_clauses`: `[r_13_8, r_11_3_2_1, r_14_3_crossed]`); `w_F4` | 13.8 vs 11.3.2.1 when an interceptor leaves the field **beside an end zone** (spot `outside attackEZ` / `outside defendEZ` in the thrower's frame): the central-zone point and the crossing point really differ; stands under all layers. The central-spot witness `w_F4` (`outside central`) is labelled **label-equality artefact risk** (Q7: both clauses may name the same point) |
| F5 | `w_F5`, `w_F5_clauses` | `r_11_3_2_1` vs `r_14_3_crossed`; stands |
| F6 (**stands**, refutation) | `w_F6_stop` / `w_F6_pickUp` (realistic: landed pull rolls into the attacking EZ, picked up there); `w_F6_catch`; `w_F6_catchAttackEZ` | first case: 7.10 at the stop, 14.3 at the pick-up, never on one event (later label wins); 7.9 vs 11.3.2.1; **new**: 7.9 vs 14.3 is expressible (pull caught in the attacking EZ; physically remote) |
| F7 | `w_F7`, `w_F7_clauses` | `r_7_12_open` / `r_7_12_closed` / `r_13_8` (B4 caveat) |
| F8 | `w_F8` | `r_8_4_1` vs `r_8_4_1_unstated` |
| F9 | `w_F9` | `r_8_5_4` relabels a determined 13.11 stay (midpoint) |
| F10 / B4 | `w_F10`, `w_B4_field` | `r_7_10` vs `r_13_9` on a pull landing |
| F11 | `w_F11` | `pivotLoc = goalLine` with `pivotReq = none` |
| F12 | `w_F12` | goal call contested, cannot agree, check-in: `goal = true`, status clear; `pass` blocked with the layer on, admitted with it off. **Label (refutation): artefact risk** (the model fixes the 14.1.1 judgment as fact while allowing `cannotAgree`; 1.12 / 14.2 / Def. "Play" suggest the goal is undone). Its state is now the third post-goal search seed |
| F14 | `w_F14` | check-in with `discZone = out` |
| F18 | `w_F18` | after the (a0) "ten" `utter`: kind `thrower`, no zone, no candidate |
| F19 | `w_F19` | `unknowingContinuation` after an accepted receiving foul with the 13.7.5 zone pending: no FieldLoc result |
| F21 / F22 | `w_F22` | `catchDisc both`, `discOut`: `r_11_4`, disc `awarded false`, offence changes (provisional DEC-009/010) |
| F23 | `w_F23` | Callahan: `goal = true` and `r_13_10` (goal line), compatible |
| F24 | `w_F24` | `r_13_8` relabels a determined stay after the disc rolls out (8.1 branch) |
| F25 | `w_F25`; `F25_pull_incl`, `F25_no_competitor` (FieldPrecedence) | pull caught, first contact out-of-bounds: `r_11_4` to the pulling team; FieldLoc `r_13_8`. **Label: stands only with precedence off.** Through the layers: no encoded layer (Possession or FieldLoc, any union) removes it, because no Core clause transcribing 7.8 / 7.9's retention competes with `r_11_4` (`F25_no_competitor`); the pull situation lies inside `r_11_4`'s guard (`F25_pull_incl`), so 7.8 / 7.9 are narrower: the SpecificText shape, with 7.8's "in-bounds or out-of-bounds" and the Introduction's "some rules cover specific situations and override the general case". Weakest layer it depends on: **SpecificText (unencoded edge 7.8 / 7.9 over 11.4)** |
| B6 | `w_B6_intercept`, `w_B6_pickUp` | `r_13_1_2` vs `r_8_1_2_noCarry_catch`; `def_pickUp` / `r_13_5` vs `r_8_1_2_noCarry_pickUp` |
| F26 (new) | `w_F26` (P4 harness); residue bucket of `scripts/poss-search-output.txt` | `discOut` while a **defender** holds the caught disc (before possession is established): 11.6 "A disc becomes out-of-bounds when it first contacts the out-of-bounds area" can apply, 11.2 keeps the defender in-bounds, 11.4 names only offensive receivers; no clause says whether the interception still happens. Missing case (candidate; provisional DEC-009). **Label (refutation): weakened, close to refuted: 11.2 + Def. "Possession" suggest 11.6 cannot fire; admitted only by DEC-009's widened AP-phys (provisional).** The same label applies to the poss-search residue bucket (`discOut` from `caught defence`); the generated output file is not hand-edited, the label lives here and in REPORT.md |
| B1 | `w_B1_field` | `r_13_1_3` vs `r_8_1` (Possession); FieldLoc `[r_7_11, r_13_8]` on the 13.1.3 branch, `[r_7_11]` on the 8.1 branch |

F9 (geometry), F15, F16, F20: notes without witnesses, as planned. Precedence
(`FieldPrecedence.lean`): `layers_acyclic`; Textual resolves `r_13_8` vs `r_13_9`
(`r13_8_resolved_T`); F1, F4, F5, F6, F7, F8, F10 stand under every union of layers; F25 under
every encoded layer (see its row).

**Refutation (proposals/P4-refutation.md, round 1) applied as labels** (D6: not
reclassifications): F2 weakened; F3 folded into F4; F4's central-spot witness has a
label-equality artefact risk; F6 stands; F12 artefact risk; F25 stands only with precedence off;
F26 weakened, close to refuted.

**Reading-found candidates (refuter's suggestions; not gaps; also in GAPS.md "Noted while
reading")**:
- R2: 7.12 "without first touching the playing field or an offensive player", read against 11.2:
  an out-of-bounds offensive player is part of the out-of-bounds area.
- R3: a return that changes the team in possession (1.12 / 10.2.x): is it a "turnover" for 9.3.1
  and 8.5.1? This is the residual of F2.
- (R1, 13.8 vs 11.3.2.1 for a catcher leaving the field, is folded into F4.)

**Known limitation (REPORT.md):** in the model StallCount reads no FieldLoc / Score field
(`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot. This
link is not yet modelled (most relevant to GAP-001 / 002). The GAPS.md P4 lines now say so,
and the P4 lines of GAP-010, 012, 002 and 004 sit above their entry's `---` separator.

## Regression (P1–P3 re-run, not patched)

- Legacy: `scripts/search-output.txt` byte-identical (`regress.sh`).
- P1, P2: all theorems rebuild (patterns only). `calls-search-output.txt`: re-run (45 min), byte-identical. `stall-search-output.txt`: the
  only diff is the printed form of `possessionEstablished` (two more arguments), 72 lines, as
  predicted.
- P3 module: `rules_iff`, `total_full`, `not_total`, `not_det`, `possession_G1`, `coverage_P3`
  re-proved (simp lists extended with the three new guards; `core_overlap` rows extended with
  `DiscState.outable`). The `discOut`-of-`caught` no-result is gone (`r_11_4`).
- P3 harness witnesses: all unchanged except **`w_B24_lateCatch`**, which **changes**: the
  representative spot `Spot.rep` is a central-zone stop, where B6 reading I2 applies, so
  `r_8_1_2_noCarry_catch` now fires beside `r_13_1_2` (both give the disc to team A). Step A §7.3
  predicted "unchanged" because it assumed the B6 clauses read only `discAtPivot`; the catch
  clause reads `spot` (as Step A §3.6 specifies).
- `scripts/poss-search-output.txt` (P3 harness, depth 5; 5 min 54 s) **changes**, every change
  explained:
  - states 177,619 → 187,950, edges 2,488,917 → 2,622,050: the B6 catch branch
    (`r_8_1_2_noCarry_catch`, `pivotReq := none`) adds states;
  - determinism sets 16 → 19: new `[r_12_2, noCarry_catch]` (5,300), `[r_12_3, noCarry_catch]`
    (5,256), `[r_13_1_2, noCarry_catch]` (163): B6 reading I2 at the representative central spot,
    as predicted (the pick-up pair cannot appear: `discAtPivot = false` on the P3 harness);
  - no-result buckets 12 → 13: a **new `residue` bucket** (2,913): `discOut` from `caught defence`
    (four classes by `pcall`), admitted by the widened AP-phys ("`discOut` from `caught`", Step A
    §4.1 / DEC-009) and handled by no clause: `r_11_4` covers only offensive or simultaneous
    catchers (11.4: "an offensive receiver"). New candidate **F26**, below. The planned
    "`discOut`-of-`caught` classes move to `r_11_4`" did happen for `caught offence|both` (no such
    class remains);
  - G3 / Inv-P violations 2 → 3: new "G3: retrievalWarned → pivotReq" (143): an 8.5.2 retrieval
    warning, then an interception at the pivot location under B6 reading I2, which clears
    `pivotReq` but not `retrievalWarned`. A finding about the G3 statement under I2, not fixed;
  - the counts of the other buckets grow with the state count; no class disappears.
- Carried gaps on the P4 harness (`PlayGaps4.lean`): GAP-001 … 012 all **persist** with the layer
  on and off; GAP-003 keeps its P3 form. Notes appended in GAPS.md (append-only).
- Refinement: `alpha₄_start₄`; the six theorem-1 families persist (`t1_families_P4`).

## DEFERRED-003 (revisited first)

G2 done (`view_assumeCalls`). G3 / Inv-P kernel proofs and StallCount's AS-view widening, and
theorems 3 (ii) / 3b / 4 at the anchors, re-deferred with evidence (DECISIONS.md), with a
firm deadline: **P5 Step B**, before P5's Step B report (no further deferral without an arbiter
decision).

## New or changed GAP IDs

None. GAPS.md: one P4 line appended to each of GAP-001 … 010 and 012 (persists), reworded after the refutation (model-scoped StallCount/pivot wording; four lines moved above their `---`); two reading-found candidates (R2, R3) appended to "Noted while reading".

## Deviations from Step A (with reasons)

1. `TCause.returned` instead of `return` (a Lean keyword).
2. New bookkeeping constructor `fact_snapCleared` (33 FieldLoc constructors): a resolution
   without a turnover clears the 13.7.3–13.7.5 snapshot; without it that event would be a
   FieldLoc no-result in a reachable state although `base` changes the slice (QP1-5 pattern).
3. `tlZone` also records 13.7.1's zone for `tlKind = stop` (where the disc stopped or was picked
   up); `newSnap` is written only when Calls opens the call (`Stall.opensCall`).
4. `Loc.core_overlap` is a **sufficient** list (pairs of label clauses with different labels, plus
   `r_7_11`, `r_13_12_loc`, `def_pivotLoc_established`), proved by the label/base structure; the
   exact co-firing list is the search's (69 clause sets in the main run).
5. Possession's `r_8_1` is not extended to `discOut` from `caught` (8.1 states no "no transfer"
   for 11.4 in dead play): as P3's B1 caveat, determinism there is type-only.
6. F6: the first case never co-fires (see table); the 7.9 / 14.3 case Step A called inexpressible
   is expressible through `spot = field attackEZ`.
7. `w_B24_lateCatch` restated (see Regression), not patched.
8. Inv-F `tlKind ≠ none → pivotReq = afterTurnover ∨ pivotLoc = established` is violated under B6
   reading I2 (the no-carry pick-up clears `pivotReq`); reported, not fixed.

## Revisit at P5 Step B (from the round-2 review)

- **F25:** P5 transcribes 7.8 as a clause. Then add a 7.8 vs 11.4 SpecificText precedence row and
  re-state F25's weakest layer. Until then F25 is labelled "stands only with precedence off".
- **`w_F4_besideAttackEZ`:** add a comment saying that `defendEZ` is relative to the pre-catch
  offence (the interceptor now attacks that end zone).
