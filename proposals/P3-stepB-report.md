# P3 Possession: Step B report

Implements proposals/P3-stepA.md (revision 2 with the round-3 fixes) with DEC-001…DEC-006,
DEFERRED-001/002/003. Round 2 (after DEC-006 and the arbiter's D8 note on DEFERRED-003) is
described in the section "Round 2" at the end; it supersedes deviation 2 and item 9 below. Not committed. Checks: `lake build` OK (119 jobs); `scripts/regress.sh` OK
(legacy hashes, no sorry / axiom / native_decide, legacy search byte-identical);
`scripts/coverage.sh` OK. Searches: see "Regression".

## Files

New, under `UltimateLEAN/Play/` (all imported from `UltimateLEAN.lean`):
`PossTypes.lean` (slice, view, `PCall`, `DiscState`, `transfer`, `throwerTeam`,
`completedPass`, `deadFacts`), `Possession.lean` (Core, 47 constructors since round 3, `guard` / `eff` /
`fire`), `PossStage.lean` (`core_iff`, alphabet, frames, `candidates`, `rules_iff`,
`step_cases`, `transfer_turnover`, `total_full`), `PossEnv.lean` (Assume_Pos,
Meaningless_Pos, env reachability, module `not_det` / `not_total`), `PossProps.lean`
(`breach_8_3`, `breach_13_5`, `clash_13_4_3_13_3`, `interception_dead_typeOnly`,
`possession_G1`), `P3Harness.lean` (reduced stand-in, `seq Calls (seq Env3 (seq Possession
Stall))`, `start₃`, `start₃air`, `start₃_proj`, `step3_iff`, `runPath3`), `PossWitness.lean`
(candidate witnesses, composite verdicts, coverage), `PossPrecedence.lean` (layers, verdicts).
Touched (T-E1, T-C1, T-C2, T-L1, T-S1–S4, T-H2): `Event.lean`, `Calls.lean`, `CallsStage.lean`,
`CallsEnv.lean`, `CallsWitness.lean`, `Live.lean`, `Stall.lean`, `StallStage.lean`,
`StallEnv.lean`, `P2Harness.lean`, `PlayGaps.lean`, `RefineDefs.lean`, `RefineFindings.lean`,
`scripts/CallsSearch.lean`, `scripts/StallSearch.lean`. Docs: `COVERAGE.md`, `REPORT.md` §10
(alphabets), `DECISIONS.md` (DEFERRED-003), `QUESTIONS.md` (Q-P3-1).

## Constructors (`UltimateLEAN.Play.Possession.Core`, 46)

def_throw, r_12_1, r_12_1_1, def_catch_end, r_12_2, r_12_3, r_13_1_1, r_13_1_1_1,
r_13_1_1_1_pull, r_13_1_2, r_13_1_3, r_13_1_4, r_8_1, r_13_2_1, r_13_2_2_atTen,
r_13_2_2_notAtUtter, r_13_2_2, r_13_2_3 … r_13_2_7, r_13_2_deferred, r_13_2_accepted,
r_13_4_3_afterContest, r_13_4_3_afterPass, def_pickUp, r_13_5, r_13_6_drop, r_13_6_transfer,
r_13_6_pass, r_13_12, r_13_12_uncalled, r_8_1_2_end, r_8_1_2_wrongLocation, r_8_1_3_checkIn,
r_8_5_2_warning, r_8_5_2_preStall, fact_callMade, fact_turnoverAccepted, r_1_12_disc,
r_16_2_4_2_1_current, r_16_2_4_2_1_passer, r_16_2_4_1_stands, r_15_9_1_stands,
r_16_3_stands. Each constructor quotes its rule text. Calls gains `r_13_4_2` (52 clauses).

## Theorems

- Module: `core_iff`, `rules_iff` (every mode), `alphabet_sound`, `mono`, `step_cases`,
  `transfer_turnover` (signal ↔ team changed), `total_full`, `not_total` (coreOnly /
  alphabet; QP3-pivot), `not_det` (every mode; B3), `possession_G1` (Guarantee G1: a change of
  team only on `Stall.turnoverEvent₃` events), `interception_dead_typeOnly`.
- Harness: `step3_iff`, `reach_of_run3`, `start₃_proj`, `total3_full` (both starts),
  `not_total3` (coreOnly / alphabet: first `pickUp`, P1's QP1-5 class), `not_det3` (every mode:
  the 13.2.3 call at `start₃`, B3), `coverage_P3` (+ `uncoveredP3_noCore`), `w_r_13_4_2`.
- Precedence: `layers_acyclic`, `drop_incl`, `r13_2_1_incl`, `B1_stands_all`,
  `B2_resolved_ST`, `B3_stands_all`, `B5_resolved_T`, `B8_stands_all`, `B10_stands_all`,
  `B20_stands_all`, `B22_stands_all`.

## Verdicts per mode

| | coreOnly | alphabet | full |
|---|---|---|---|
| Possession module, Total (env-reachable, non-meaningless) | no | no | yes |
| Possession module, Deterministic | no | no | no |
| Composite (Calls + Possession + Stall), Total from `start₃` | no | no | yes (both starts) |
| Composite, Deterministic from `start₃` | no | no | no |

What the frames cover: under `full` the situational frame covers every Possession no-result
(the named classes QP3-pivot, -transfer, -res, -report, -stallOut, -utter, -contest, and the
candidates B9, B16, B17's R-acc-only input, B23's empty return); the alphabet frame covers the
11 outside events. Under `alphabet` the composite already fails on P1's class (first `pickUp`
at `start₃`, Calls has no clause). **Respond-contest class:** `respond contest` outside 13.4.3
has no result in Possession (QP3-contest) and in StallCount (T-S1, no turnover signal):
`w_respondContest_noResult`; StallCount's search lists it (below).

**B1 determinism caveat.** For an interception in dead play `r_13_1_2` is the only clause;
determinism holds there only because 8.1 has no expressible "no transfer" result
(`interception_dead_typeOnly`). It is not a result. `w_B24_lateCatch` passes through such a
state.

## Candidates (all stay candidates, D7: no global start before P5; no GAP-NNN entry)

Witnesses in `PossWitness.lean`, reachable under `full` from `start₃` / `start₃air`, failing
step on the Possession stage under `alphabet`:
- B1 `w_B1` (landed pull rolls out: 13.1.3 vs 8.1); B2 `w_B2` (13.2.1 vs 8.1); B3 `w_B3`,
  `w_B3_atTen` (D1 readings, E-P3-2; classification: ambiguous wording, D1; the depending
  DECs are DEC-004 for the `awarded` disc on paths (a0)/(a), and DEC-002 for 13.2.1;
  this replaces "provisional if the arbiter logs it"); B21 `w_B21_stall` (9.1 "ten" vs 9.4
  "one"); B4 `w_B4` (untouched pull lands: only 13.1.1, turnover to the pulling team);
  B5 `w_B5` (DEC-001); B8 `w_B8`; B9 `w_B9` (no thrower: no result); B10 `w_B10`;
  B12/A1 `w_A1_breach83`; B14 `w_B14`; B16 `w_B16`; B17 `w_B17_discOut` (only R-unc fires);
  B18 `w_S6_B18` (9.4 "one" and 9.5 "five" at the 13.2.1 acceptance); B20 `w_B20`;
  B22 `w_B22` (13.1.1, 8.1 and 13.4.3 on one `discDown`); B24 `w_B24_lateCatch`.
- **B23 changed:** no reversal found. After 13.4.3 the disc is loose and `transfer` left no
  recorded thrower, so `r_1_12_disc` cannot fire; `cannotAgree` then has no Possession result
  (the B9 class), `w_B23_noReturn`. `clash_13_4_3_13_3` is defined but has no witness.
- **B22a** (limitation, not a finding): on paths (a0)/(a) a pass attempted after the transfer
  cannot be modelled (`awarded` is not `held`), so missing 13.4.3 firings there are not gaps.
- **New observation (B7, provisional DEC-004):** after 13.2.1 the receiver who caused the foul
  still traps the disc (`caught`, now on the defence); the next `possessionEstablished` is an
  interception (`r_13_1_2`) back to the fouling team. No rule sequences the hand-over.
- **New observation (B24 analogue):** under reading (a) a late pass that comes down after the
  call is a 13.1.1 down for the new offence, a second transfer.
- No-result B6, B11, B13, B15, B19: types cannot express or no witness built (B6 needs P4).

## Regression (P1 / P2 re-run, not patched)

| Theorem / output | Before | After | Reason |
|---|---|---|---|
| `Calls.Clause.all` | 51 | 52 | `r_13_4_2` (DEC-005) |
| `CallsView.all` | 88 | 208 | `awarded` disc (DEC-004), `completedPass` |
| `Calls.core_overlap` | 26 pairs | 26 pairs | `r_13_4_2` has `r_13_3_contest`'s result; `r_15_10` is FIV-only (the expected new pairs did not arise) |
| P1 `total_full`, `not_total`, `not_det`, `coverage`, residues | — | unchanged | rebuild |
| `Stall.rules_iff`, `total_full`, `not_total`, `not_det`, `coverage_P2` | — | unchanged | rebuild |
| `Stall.meaningless_utter_noCore` | no turnover hypothesis | needs `i.2.turnover = false` | T-S1: `utter` is a turnover event (a0); Possession never signals one at "ten" |
| `stall_P2inputs_unchanged` | — | new, proved | T-S2 |
| P2 composite and gap theorems (`gap001`…`gap012`, …) | — | unchanged | rebuild on the P2 harness |
| `scripts/stall-search-output.txt` | 1086 classes | 1122 | +18 `claimAffected`, +18 `respond contest` no-result classes (T-S1 alphabet; the P2 stand-in never signals a turnover there). No other line changed |
| `scripts/calls-search-output.txt` | 88 views | 208 views (43 min) | see below |

Calls search diff, class by class: after deleting the new `completedPass := false` line from
the printed views and masking numbers, the old and new outputs are identical (same 18
no-result classes, same 26 determinism pairs, same invariant, exit and A5 sections, same
first examples). Only the view count and the per-class counts grew (×2.3–2.4, the new
`awarded` disc values and `completedPass`). `r_13_4_2` adds no line: its result equals
`r_13_3_contest`'s. No regression finding.

DEFERRED-002: not discharged; it needs the P3 refinement (DEFERRED-003 item 2). Re-dated to
P10 at the latest.

## Deviations from Step A (with reasons)

1. Event `catch` is named `catchDisc` (`catch` is a Lean keyword).
2. `Calls.r_13_4_2`'s guard: slot `turnover true` (SlotKind merges the 13.2 kinds) +
   `completedPass` + `wasContested = false` (as `r_13_3_contest`). `completedPass` cannot see
   an early-release completed pass: Q-P3-1 (DEC-005 returns this to the reviewer).
3. 13.2 reading-(a) clauses, `r_13_2_deferred` and `fact_callMade` require Calls to open the
   call (`Stall.opensCall`), as P2's E-2.
4. `r_13_1_2` keeps `lastThrower` (the passer) so B8 "passer" is expressible.
5. `DiscState.award` also flips the catcher's side of a caught disc (roles are relative;
   DEC-004's "caught stays physical"); `downDisc` no longer flips (it was a double flip).
6. 13.4.3 path (b): the transfer happens only if the stalled team (StallCount's
   `offenceAtCall`) still has the disc (`stalledStill`); after a 13.1 interception it already
   moved. Path (a) interception is not expressible (B1 / B22a).
7. Uniform constructor style `| r_x (h : g_r_x … = true) : Core .r_x … (e_r_x …)`.
8. Textual includes `r_13_1_1_1_pull` over `r_13_1_1` as approved; this resolves B5 to R2
   (`B5_resolved_T`), although §6.3 expected B5 to stand. Reported, not changed.
9. Deferred (D8, DEFERRED-003): PlayGaps3, Refinement3, PossSearch, symbolic
   `core_overlap`, G2/G3/Inv-P. No GAPS.md entry changes (no witness or verdict changed).

## Round 2: DEC-006 and the DEFERRED-003 items

### DEC-006 (AUTO-DECISION, D4; anything using it is provisional, D5)

- `Pos.Slice.stalledPassCompleted : Bool` (`false` at `posStart`; raw slice 5,253,120).
  `e_r_12_2 v s` (used by `r_12_2` and `r_12_3`) sets it to `v.countAt == .ten` on a pass,
  `false` on a pull; `throwEff` clears it; every other effect copies it.
- `Possession.completedPass s stallOutPending := stallOutPending && s.stalledPassCompleted &&
  <team disjuncts>` (`pcall.isStallOutCall` and `lastThrowLate` dropped).
- `P3Harness.cview`: `completedPass := Possession.completedPass g.pos (stallOutPending g) &&
  Possession.noNewCountTen (countAt g.stall.count)`, `stallOutPending g :=
  g.stall.pending.any (·.cls == .stallOut)`.
- **Read-time test, proposed for rules-reviewer approval:** `noNewCountTen now := now != .ten`.
  StallCount's state cannot tell "the receiver's new count reached ten" from "the count stayed at
  ten" (the same-marker case, GAP-002): both leave the count at uttered ten. The test therefore
  blocks both, which is conservative: in the same-marker case 13.4.2 does not fire.
  `completedPass_not_13_4_1` (P3Harness): when StallCount's count is at ten, `completedPass` is
  false, so a holder who received a completed pass and is then counted to a stall-out never
  gets 13.4.2. Limitation witness: `w_r_13_4_2_sameMarker_blocked` (field true, bit false).
- Witnesses (PossWitness): `w_r_13_4_2` (late release, re-proved), `w_r_13_4_2_early_callInAir`
  and `w_r_13_4_2_early_callAfterCatch` (release at "nine", "ten" started in the air, caught,
  call before / after the catch): `completedPass` is true and Calls fires `r_13_3_contest` and
  `r_13_4_2` with equal results. No verdict changed (13.4.2's result equals 13.3's).

### Item 1: `Play/PlayGaps3.lean` (done)

The P2 gap witnesses re-run on the P3 harness (`Reach3 full`, StallCount stage under `alphabet`
on the P3-produced inputs). Verdicts:

| Gap | P3 theorem | Verdict |
|---|---|---|
| GAP-001 | `gap001_P3` | persists |
| GAP-002 | `gap002_P3` | persists |
| GAP-003 | `gap003_P3_changes`, `gap003_injury_P3` | **changes**: the marker's foul call accepted now has two Possession readings; on the 8.1 input (no transfer) the 9.5.2 no-result persists, on the 13.2.1 transfer input StallCount's `r_9_4_turnover` gives a result (some-input form). Injury variant persists |
| GAP-004 … GAP-006 | `gap004_P3` … `gap006_P3` | persist |
| GAP-007 | `gap007_P3`, `gap007_accepted_P3` | persists; the accepted variant gains an extra `r_9_4_turnover` result (Possession signals the 13.2 turnover) |
| GAP-008a/b | `gap008a_P3`, `gap008b_P3` | persist |
| GAP-009 | `gap009_P3` (live and dead) | persists |
| GAP-010 | `gap010_P3` | persists |
| GAP-012 | `gap012_P3` (receiver and thrower) | persists |

GAPS.md: dated P3 notes appended under GAP-003 and GAP-007 (no entry deleted or rewritten, H5).
GAP-011 and `art_after_ten_gone` are not re-run (GAP-011 is a Calls-only finding with its P1
witness; the artefact needs the P2 canonical states, see item 2).

### Item 2: `Play/Refinement3.lean` (partly done)

Done: `toG2`, `toE2`, `alpha₃`, `alpha₃_start₃`, `Theorem1₃`, the executable counterexample check
with soundness (`t1Counter3_of`, `not_theorem1₃_of`), and `t1_families_P3`: all six P2
theorem-1 counterexample families persist on the P3 harness (time-out then defender touch,
stall-out call then accept, time-out then pivot, travel accepted then pivot, second time-out then
warning, receiving foul then pass; same causes as P2); `not_theorem1₃`.
Not done: theorems 3 (ii), 3b and 4 at the seven anchors. Blocker: P2's `tau` maps a legacy
event to P2 stand-in events and the anchors are `G2` canonical states (`Canon`); a P3 version
needs a `tau₃` producing P3 events (with Possession's catch / possession events) and a P3
canonical-state construction, i.e. a new definition layer, not a re-run.

### Item 3: `scripts/PossSearch.lean` (done, bounded)

`lake exe posssearch` → `scripts/poss-search-output.txt`. BFS over `Reach3 full` from `start₃`
and `start₃air`, 78 events: depth 5, 199,893 states, 3,236,010 edges, 6 min 38 s (depth 4:
38,895 states, 48 s). Results:
- Possession no-result under `alphabet` (Assume_Pos, non-meaningless): 937 classes (event |
  disc | pcall). Most are events in Possession's alphabet with no clause for the disc / pcall
  combination, covered under `full` by the situational frames. Not yet triaged one by one against
  the named classes QP3-* and the candidates (DEFERRED-003 item 3).
- Two different Core results: 17 clause sets, all inside `overlapList`.
- G2: 0 violations. G3 / Inv-P: 5 violated statements (below).

### Item 4: `Possession.core_overlap` (done)

`PossOverlap.lean`: `guard_overlap` and `core_overlap` (two firing Core clauses give equal
results unless `overlapPair c1 c2`), symbolic over all inputs, proved row by row in
`PossOverlapRows1..8` (35–155 s per row, about 48 min CPU; the 8 files build in parallel).
`PossOverlapList.lean`: 45 pairs, tagged `search` (19, found from reachable states),
`Step A §4` (20, anticipated, not found at depth 5) and `symbolic only` (6: 13.2.1 /
fact_turnoverAccepted, 8.1 / fact_turnoverAccepted, 8.1 / 15.9.1 stands, 8.1 / 13.2.2
notAtUtter, 13.4.3 afterContest / 13.2.2 atTen and / notAtUtter). The list is sufficient,
not shown minimal. The determinism verdict now reads "exactly the pairs of `overlapList` can
differ"; only `search` pairs are known reachable (D7).

### Item 5: G2 / G3 / Inv-P (checked by search; findings)

G2 (`view_assumeCalls`): no violation at depth 5 (executable evidence, no kernel proof).
G3 and Inv-P as proposed in Step A §5.2 do **not** hold; first paths:
1. `pivotAfterTurnover` with a pivot requirement: handover call, `pivotEstablished false`,
   `discOut` (transfer / entry does not clear `pivotAfterTurnover`).
2. pivot requirement while the disc is in the air: handover call at `start₃air` (pull in the
   air).
3. `awarded` without `pivotReq = afterTurnover`: `pickUp`, handover call, `pivotEstablished false`.
4. `firstPossessor` with the disc not held: `pickUp`, `intentionalDrop false` (`r_13_6_drop`
   keeps the flag).
5. `pcall` keeps a 13.2 call snapshot after the call is retracted: handover call, `retract`.
These are reported to the rules-reviewer (invariant wrong, or an approved effect to change);
they are not fixed in Step B (H4). StallCount's AS-view assumption (G3) is therefore not
established; StallCount verdicts on the P3 harness are stated on produced inputs only.

### Deferred (DEFERRED-003, status with evidence added in DECISIONS.md)

Item 2 (theorems 3 / 3b / 4 anchors: needs `tau₃` and a P3 `Canon`), item 3 triage of the 937
classes, item 5 kernel proofs. DEFERRED-002 still blocked on item 2.

### Checks (round 2)

`lake build` OK (155 jobs; the 8 overlap row files take about 7.5 min wall on 12 cores from
clean); `scripts/regress.sh` OK; `scripts/coverage.sh` OK. Not committed.

## Round 3: rules-reviewer CHANGES (round 1), DEC-007, DEC-008

1. **GAP-007 artefact (DEC-007).** `Possession.View.fastClaimPending` (projected by `P3.pview`
   from `g.stall.pending.any (·.fastClaim)`; `vLive` sets it `false`); `!v.fastClaimPending` is a
   conjunct of `g_r_13_2_accepted` and `g_fact_turnoverAccepted` (both now take `v`; `r_8_1`'s
   no-transfer case inherits it). On that acceptance Possession has no clause (no clause added,
   D2); under `full` the situational frame covers it (REPORT.md lists it). Re-run:
   `gap007_accepted_P3` now proves the 9.5.1 / 9.5.3 overlap, **no** `r_9_4_turnover`, and a
   Possession no-result witness. The GAP-007 P3 note in GAPS.md (uncommitted) is corrected: the
   gap persists; the 9.4 result was an encoding artefact. Provisional (D5, DEC-007).
2. **B5.** `r_13_1_1_1_pull` removed from the Textual layer (the "however" of 13.1.1.1 covers a
   pass; pull-as-pass is DEC-001's D1 split). `r_13_1_1_1` over `r_13_1_1` kept.
   `B5_resolved_T` replaced by `P3.B5_stands_all` (B5 stands under every union of layers);
   `layers_acyclic` re-proved. Deviation 8 above is withdrawn.
3. **DEC-008.** `Stall.Slice.restartedSinceCatch : Bool` (`false` in `init`; raw StallCount slice
   ×2). New `Stall.restartCount s n` sets the count and the flag; `restart` uses it. New Core
   constructor `Stall.fact_catchDisc` (on `catchDisc _`, clears the flag; 33 clauses); `catchDisc`
   joins `Stall.alphabet` (REPORT.md updated). `noNewCountTen now restarted := now != .ten ||
   !restarted`; `P3.cview` passes `g.stall.restartedSinceCatch`. `completedPass_not_13_4_1` now
   has the hypothesis `restartedSinceCatch = true`; its situation is witnessed
   (`w_completedPass_not_13_4_1`). New provisional witness `P3.gap002_13_4_overlap` (same-marker
   catch at "ten", stall-out call, fast-count claim: Calls' `r_13_4_2` and StallCount's
   `r_13_4_1_defBreach` / `_contested` both enabled); `w_r_13_4_2_sameMarker_blocked` replaced
   by `w_r_13_4_2_sameMarker` (`completedPass` now true). P3 note appended to GAP-002.
   **Deviation (reported):** DEC-008 says `Stall.restart` "is the single place counts restart";
   it is not: 9.4's clauses (`r_9_4_leave`, `_switch`, `_sub`, `_completion`) and
   `turnoverResult` (`r_9_4_turnover`) set `count := .restartAt 1` directly. Setting the flag only
   in `restart` would leave it `false` after 9.4's restart on a new marker, so a new count that
   reaches "ten" would enable 13.4.2 in 13.4.1's situation (what DEC-008 rejects). I applied the
   contract ("count restarted since the catch") at every count restart via `restartCount`; the
   arbiter may confirm. P2 references `fire_r_9_4_turnover_P2` and PlayGaps' GAP-006 witnesses use
   `restartCount` too (old fields unchanged).
4. **G3 / Inv-P classification** (search now follows only env-reachable edges: Assume_Pos on some
   produced input and Calls' Assume, as §5.2 states the invariants over env-reachable slices):
   1. `pivotAfterTurnover → pivotReq = none`: **(b) encoding defect**. `entry` kept
      `pivotAfterTurnover` across a second turnover; 9.3.1 "once a pivot point is established
      after a turnover" refers to the latest turnover. Fixed (`entry` clears it). No violation.
   2. `pivotReq ≠ none → disc ∈ {held, onGround, caught, awarded}`: the reported path (handover
      call while the pull is in the air) is **(b)**: 13.2.3 "the disc is intentionally transferred
      from one offensive player to another" needs an offensive player with the disc. Fixed in
      Assume_Pos (AP-phys: a 13.2.3 call only with the disc held or caught). Residual:
      **(c) text-backed**: `pickUp` then `pass` before the pivot (8.1.2 dead play; 8.3 "The
      thrower may not transfer possession of the disc during dead play to another player", B12,
      no consequence stated), and B24 (stall-out call while the late pass is in the air: a 13.2
      turnover during the flight; 8.1.2 "When the disc must be carried to the pivot location
      after ... a turnover"). So the invariant is **(a) mis-stated** as well: StallCount's AS-view
      must admit `inAir` with a pivot requirement (StallCount verdicts on P3 are stated on
      produced inputs, not under AS-view).
   3. `awarded → pivotReq = afterTurnover`: **(a)**; the only path used `pivotEstablished` on an
      awarded disc, which violates Assume_Pos (7.9, 8.5.1: "the thrower must establish a pivot
      point"). No violation over env-reachable edges.
   4. `firstPossessor → held`: **(a) mis-stated**: 13.6 "they must re-establish possession"; the
      flag marks the player who must re-establish it. Restated `firstPossessor → held ∨
      (designated ∧ loose)`; no violation.
   5. stale `pcall` after a retraction: **(b)**: no clause cleared the snapshot on 15.11
      ("Retracted ... Play resumes as if an accepted breach has been caused by that player").
      Fixed by a bookkeeping constructor `Possession.fact_retracted` (not a rule clause; clears
      `pcall`; the team in possession is unchanged, since whether a reading-(a) transfer is undone
      is not stated; 47 constructors; `core_overlap` re-proved with a new row, list unchanged).
      Residual: after `cannotAgree current` with no current thrower the snapshot stays: **(c)**,
      the B9 no-result (frame keeps the slice).
   Witness paths (all 43 `wit` / `witAir` paths in PossWitness, PlayGaps3, PossPrecedence,
   Refinement3, checked prefix by prefix against the five original statements): only `pB14`
   (through #4; consistent with the restated invariant) and `pB24` (through #2's text-backed
   residual) pass through such states; neither is an artefact. No other witness does.
5. **The no-result classes.** Depth-5 env-reachable search (162,865 states, 4 min 18 s): 975
   classes, triaged by script (`triage` in `scripts/PossSearch.lean`): named QP3-* 327
   (res 257, contest 27, utter 27, pivot 8, transfer 8); candidates 104 (B9 100; the pulling team
   catches the pull, 7.7 / P5, 4); DEC-007 frame-covered 3; **not covered by a named class: 541**
   in three buckets: a `check` that Calls does not turn into a check-in (270), a defence delay
   warning outside 8.5.2's situation (39), a call Calls does not open (232). Residue after the
   buckets: 0. The earlier claim that the named classes cover the no-results is withdrawn; the
   three buckets are proposed to the reviewer as named classes or candidates.
6. **`Possession.utter_atTen_noTurnover`** (Core form) and **`utter_atTen_signal`** (stage form,
   every mode): on `utter` with the count at "ten" Possession never changes the team / signals a
   turnover. Backs `Stall.meaningless_utter_noCore`'s hypothesis.
7. GAP-003 P3 note: "9.4 gives one" marked shaky (9.1 "counting from one (1)", 17.2.2 "the stall
   count can not be started").

Searches re-run: `scripts/poss-search-output.txt` (above); `scripts/stall-search-output.txt`:
Part A unchanged; Part B 57,810 → 71,624 states (the flag doubles distinct states); every class
list identical (no-result 1122, determinism 88, theorem 1 132, Δ 20) except the
composite-difference list, which gains `discDown central`, `possessionEstablished false/true`:
on those paths (`foul call, pickUp, pass, …`) the count is still at "one", so the stand-in's
turnover alternative (9.4 restart to "one") and the no-turnover alternative now differ only in
`restartedSinceCatch`. Not a new finding. `scripts/calls-search-output.txt` not affected (no
Calls change).

## Round 4: rules-reviewer CHANGES (round 2)

The arbiter confirmed DEC-008 as implemented (every restart sets `restartedSinceCatch`;
`r_9_5_5_2` resumes the count and does not set it).

1. `g_fact_retracted` is restricted to snapshots with no transfer (`.receiving`,
   `called13_2 _ false`, `stallOutIncomplete false`). After a reading-(a) transfer the
   retraction has no Possession clause (15.11 "Play resumes as if an accepted breach has been
   caused by that player" does not settle whether the transfer is undone). This is a candidate,
   with witness `P3.w_retract_effected_noResult` (pick-up, handover call taken under reading (a),
   then `respond retract`: no result under `alphabet`). It stays a candidate (D7).
2. AP-phys: a 13.2.3 handover call is excluded only while the disc is in the air. Calls with the
   disc on the ground or awarded (the receiver dropped it) are admitted again.
3. REPORT.md: QP3-checkNotIn (270) and QP3-callNotOpened (232) are now named Possession
   situational-frame classes, because the triggering signal belongs to Calls and Calls' verdict
   owns those cases. "Defence delay warning outside 8.5.2's situation" (39) is recorded as a
   candidate (8.5.2's scope; the text states no consequence). The search triage uses these names
   and adds the retraction candidate.

Search re-run (`scripts/poss-search-output.txt`): depth 5, 177,619 states, 5 min 4 s, 1,020
no-result classes with no residue. Named classes: QP3-res 260, QP3-checkNotIn 280,
QP3-callNotOpened 248, QP3-contest 28, QP3-utter 28, QP3-pivot 8, QP3-transfer 8. Candidates:
B9 104, delay warning outside 8.5.2 42, retraction after a reading-(a) transfer 7, the pulling
team catches the pull 4. DEC-007 frame-covered: 3. Determinism sets: 16, all in
`overlapList`. G2: 0. G3 / Inv-P: the two residuals classified (c) in round 3 (B12 pass before
the pivot; a stale snapshot after an unresolvable return, B9 class). Checks: `lake build` (155
jobs), `scripts/regress.sh` and `scripts/coverage.sh` all pass. Not committed.
