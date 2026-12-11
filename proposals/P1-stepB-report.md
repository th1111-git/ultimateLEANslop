# P1 Step B report: Calls module

Implements `proposals/P1-stepA.md` revision 3 (approved). Nothing is committed.

All results are **module-level** (D7). In P1 the view (`CallsView`: disc, offence,
check-due-elsewhere, goal scored) is a free environment, constrained only by `Assume_Calls`,
so every failure below is a **candidate**. None has a witness from a global start in which
the view is produced by its owning modules (P3, P4, P5, P6), so **no entry is added to
`GAPS.md`** and no GAP ID is created or changed.

## 1. Files

| File | Content |
|---|---|
| `UltimateLEAN/Play/Types.lean` | + `Side`, `Side.other`, `Role.side` (shared vocabulary, PLAN §3.1) |
| `UltimateLEAN/Play/CallTypes.lean` | `FoulKind`, `InfractionKind`, `MVGround`, `ViolationKind`, `TurnoverKind`, `CallType` (43 values), `TurnoverKind.is13_2`, `CallType.hasGround`, `CallType.wfAgainst` (A-wf) |
| `UltimateLEAN/Play/Event.lean` | the global `Event` (1,065 values) and its parameter types |
| `UltimateLEAN/Play/Calls.lean` | slice, view, output signal, `ThrowKind`, `Clause` (51), **`Core`** (51 constructors, rule text quoted above each), `fire` (one executable function per constructor) |
| `UltimateLEAN/Play/CallsStage.lean` | `core_iff`, `alphabet`, `Frame`, `stage`, `candidates`, **`rules_iff`**, `calls_call_factors`, `calls_role_factors` |
| `UltimateLEAN/Play/CallsEnv.lean` | `assumeB` (Assume_Calls), `meaninglessB`, `ReachableEnv`, `runEnv`, enumerations, `repEvents` |
| `UltimateLEAN/Play/CallsProps.lean` | `InvG`, **`core_overlap`**, `calls_guarantee`, `stopped_exits`, `restore10_2`, `stoppage_lists`, `entitled` |
| `UltimateLEAN/Play/CallsPrecedence.lean` | local `Textual` / `SpecificText` layers, acyclicity, guard inclusion, `det_layers`, residues |
| `UltimateLEAN/Play/CallsWitness.lean` | witnesses (all env-reachable from `init`), Total/Det verdicts, coverage |
| `scripts/CallsSearch.lean` (+ `lean_exe callssearch` in `lakefile.toml`) | exhaustive per-module search; output in `scripts/calls-search-output.txt` |
| `COVERAGE.md` | the 68 rows of §9 plus the 4 optional `Def:` rows |
| `DECISIONS.md`, `PLAN.md` §8 pointer | DEC-001 (written by the implementer under D4; revised by the arbiter to D1 then D3, option (d); implemented here) |

Build: `lake build` passes; `scripts/regress.sh` passes (legacy hashes, no
sorry/axiom/native_decide, legacy search byte-identical); `scripts/coverage.sh` passes.

## 2. Constructors added (51, `UltimateLEAN.Play.Calls.Core.*`)

The §4 table (47), plus `r_16_2_4_1_pull`, `r_16_2_4_2_pull`, `r_16_2_4_1_late_pull` and
`r_16_2_4_2_late_pull` (reading R2 of revised DEC-001, provisional): `r_16_1_call`, `r_16_1_attempt`, `r_19_2_1`, `r_15_2`, `r_13_3_call`,
`r_13_2_stop`, `r_14_2_call`, `r_15_7`, `r_18_1_4`, `r_18_2_6`, `r_19_1_6`, `r_16_2_2`,
`r_16_2_3_called`, `r_16_2_3_occurs`, `r_16_2_4_1_late`, `r_16_2_4_2_late`, `r_16_2_1`,
`r_16_2_4_1`, `r_16_2_4_2`, `r_16_2_4_1_playOn`, `r_16_2_4_2_1`, `r_19_1_6_end`,
`r_7_5_2_ground`, `r_18_2_7`, `q4_accept`, `r_18_2_5`, `r_17_6_1_3`, `r_15_10`, `r_18_1_2`,
`r_18_1_2_contactReading`, `r_18_2_8`, `r_13_3_contest`, `r_14_2_contest`, `r_15_11`,
`r_14_2_retract`, `r_16_3_1`, `r_16_3_2`, `r_15_9_1`, `r_15_9_2`, `r_1_12`,
`r_13_3_unresolved`, `r_10_4`, `r_10_5_warning`, `r_10_5_discIn`, `r_10_6_1_1`, `r_10_6_1_2`,
`r_10_6_2`.

Encoding notes (no change of meaning; listed so the reviewer can check them):
- `Core` is indexed by `Clause` (`Core c v s e s' o`), so overlaps are reported by clause
  name. The stage's core is `∃ c, Core c …`.
- Revised DEC-001 (D1 then D3): `PendingCall.passInvolved : Bool` is now
  `throwInvolved : ThrowKind` (`none | pull | pass`), and the view's `caught` and `onGround`
  carry a `pull` flag (80 views; 88 with `held`, below). "open p" fills it with `DiscView.throwNow` (the throw in
  the air or just caught, else `none`); calls that let play continue with the disc in the
  air or come down use `DiscView.throwOf` (also reads `onGround pull`); `r_16_2_1`,
  `r_16_2_2` and the two `_late` clauses set `.pass`. `r_16_2_4_1` / `r_16_2_4_2` require
  `= .pass`; `r_16_2_4_1_pull` / `r_16_2_4_2_pull` (same guards with `= .pull`) encode
  reading R2 (7.1 "a throw by the defence, called a “pull”"; Definitions "Throw": "A pass is
  the equivalent of a throw"). Reading R1 (Definitions "Pull": "not considered a legal
  pass") has no clause. The guards are disjoint, so the two readings never fire on the same
  input: where only an R2 clause fires, R1 is a NoResult (A5).
- Arbiter's follow-up to DEC-001 and reviewer round 1: `held` also carries `pull` ("the last
  throw was the pull"; 88 views). The `_late` clauses are split by reading like
  `r_16_2_4_x`: `r_16_2_4_1_late` / `r_16_2_4_2_late` require `held false` and record
  `.pass`; `r_16_2_4_1_late_pull` / `r_16_2_4_2_late_pull` (reading R2, provisional) require
  `held true` and record `.pull`. Other `held` guards read `isHeld` (no change of meaning).
  Under reading R1 a late call on a breach during the pull gets no 16.2.4 clause; only 16.1
  "play stops" fires (`tw_A5_late`, `tw_A5_late_R1`).
- 16.2.4 "establishing team": `caught by` gives the catcher's team; `pickUp` gives the
  current offence (Definitions, "Possession of the disc", last sentence).
- `r_10_5_warning` stores the warning team as `view.teamOf giver` (absolute).
- 15.9 "the opposition gains or retains possession" is read as "the view's current offence
  is not the caller's team" (§7.10).

## 3. Theorems (statement summaries)

Agreement and frames
- `core_iff`: `Core c v s e s' o ↔ fire c v s e = some (s', o)`.
- `mem_coreCandidates`, `noCore_iff`: the tagged candidate list is exactly the Core results.
- **`rules_iff`**: `stage.Step m g e () s o c ↔ (s, o, c) ∈ candidates m g e`, every
  `FrameMode`.
- `calls_alphabet_sound`, `calls_mono`, `step_alphabet_iff_coreOnly` (in P1 the alphabet is
  every event, so `alphabet` = `coreOnly`), `step_frame_unchanged`, `step_cases`.
- `calls_call_factors`, `calls_role_factors`: a call's step depends on the call type only
  through `toSlotKind` and `hasGround`, and the marker and another defender call alike
  (justifies the search's representative events).
- `reachableEnv_iff`: all three frame modes reach the same slices (frames are self-loops).

Structure
- `invG_*`, `reachableEnv_invG`: a pending goal call always has play stopped.
- **`core_overlap`**: on every slice satisfying `InvG` (so every env-reachable slice), two
  Core clauses firing on the same input give the same result unless their pair is one of
  the 26 pairs of `overlapList`. Proved by case analysis over all constructor pairs, not by
  enumeration. `step_overlap` lifts it to every frame mode.
- `calls_guarantee`: G1–G6 of §5 for every step in every mode.
- `stopped_exits`: the clauses that move status out of `stopped` are exactly among the four
  checks, `r_7_5_2_ground`, `r_16_2_1`, and the call-time 16.2 / 19.1.6 clauses (A31).
- `restore_A16_previous`, `restore_A16_overlap`, `restore_accepted_after_pass` (10.2 table);
  `restore_pull_both_readings` (a call tied to the pull gets the 10.2.1 row under R1 and the
  10.2.2 rows under R2).
- `FiringWitness`, `tw_A5`, `tw_A5b`: on env-reachable inputs after a call during the pull,
  exactly one clause fires and it is a reading-R2 clause; `tw_A5_R1`: the `.pass` clauses do
  not fire there, so under R1 there is no result.
- `stoppage_lists` (A17), `w_A22` with `entitled`.

Precedence (`CallsPrecedence.lean`)
- `layers_acyclic` (by `decide`, rank function), `guard_inclusion` (every dominance edge is a
  guard inclusion), `det_layers` (two surviving clauses agree unless their pair is a residue).
- `residue_none` (26 pairs), `residue_textual` (19), `residue_specificText` (22),
  `residue_both` (11: A27 ×10, A26 ×1).

Verdicts and witnesses (`CallsWitness.lean`)
- **`total_full`**: total under `full` for every input.
- **`not_total`**: not total under `coreOnly` or `alphabet` on env-reachable,
  non-meaningless inputs (witness `tw_A3`).
- **`not_det`**: not deterministic under any mode (witness `ow_16_2_3_called`).
- `ow_*` (20): one env-reachable witness per overlap pair, so `core_overlap` is exact.
- `tw_*` (16): one NoResult witness per totality class (§6); `meaningless_noCore`: no Core
  clause fires on a `Meaningless_Calls` input, in any state.
- `w_A1`, `w_A6`, `w_A19b`, `w_A22`, `w_A23`, `w_A31`, `w_inv_*`: observations.
- **`coverage`** / **`uncovered`**: every A-wf event except five is handled by a Core clause
  on an env-reachable slice; no Core clause ever handles the five.

## 4. Total / Deterministic per frame mode (module level, env-reachable, Assume_Calls)

| Mode | Total | Deterministic |
|---|---|---|
| `coreOnly` | **no** (`not_total`); failure classes in §6 | **no** (`not_det`); exactly the 26 pairs of `overlapList` |
| `alphabet` ("frames off") | **no**, identical to `coreOnly` in P1 (`step_alphabet_iff_coreOnly`) | **no**, same 26 pairs |
| `full` ("frames on") | **yes**, for every input (`total_full`) | **no**, same 26 pairs (`step_overlap`: frames never add a second result) |
| `full` + Textual | yes | no: 19 residues (`residue_textual`) |
| `full` + SpecificText | yes | no: 22 residues (`residue_specificText`) |
| `full` + Textual + SpecificText | yes | no: 15 residues, A27 (14 pairs) and A26 (1 pair) (`residue_both`) |

**What frames cover up.** The situational frame (`full`) turns every totality failure of §6
into "nothing changes", including the D2-uncovered events. It never affects determinism.

**Exhaustive search** (`scripts/CallsSearch.lean`, output `scripts/calls-search-output.txt`,
run with `lake build callssearch && ./.lake/build/bin/callssearch`, about 15 min): **9,348
env-reachable slices** of 51,888 (BFS depth 8), each with all 88 views and 300 representative
events (justified by `calls_call_factors` and `calls_role_factors`), under `Assume_Calls`. It
confirms the Lean results independently: exactly the 26 overlap pairs of `overlapList`;
exactly the 12 exits from `stopped` of `stoppedExits`; `InvG` never violated; 4,452,480
meaningless inputs, none with a Core result (`meaningless_noCore` proves this for all
inputs); 18 totality classes, all classified (none `UNCLASSIFIED`). A5 is no longer a
totality class: the reading-R2 clauses `r_16_2_4_1_pull` and `r_16_2_4_2_pull` each fire on
11,520 inputs, always alone (no other clause fires), so reading R1 leaves exactly those
inputs without a result and the two readings never overlap.
(With 80 views, before `held pull`: same 18 classes and pairs. Before revised DEC-001: 6,408 slices of 34,608, 56 views, 19 classes including A5 with
11,520 triples.)

## 5. Determinism: overlaps and their classification

| Pair (clause over clause) | Layer that removes it | Classification | Witness |
|---|---|---|---|
| `r_16_2_2`, `r_16_2_3_called`, `r_16_2_3_occurs`, `r_16_2_4_1_late`, `r_16_2_4_2_late`, `r_16_2_4_1_late_pull`, `r_16_2_4_2_late_pull` vs `r_16_1_call` | Textual (16.1 "unless in situations specified in 15.9, 16.2, and 16.3") | resolved by the text; not a gap | `ow_16_2_2`, `ow_16_2_3_called`, `ow_16_2_3_occurs`, `ow_16_2_4_1_late`, `ow_16_2_4_2_late`, `ow_16_2_4_1_late_pull`, `ow_16_2_4_2_late_pull` |
| the same seven vs `r_18_1_4` and vs `r_18_2_6` (14 pairs; the two `_late_pull` pairs each are reading R2, provisional) | none | **A27, contradiction (candidate)**: 18.1.4 "stop play" / 18.2.6 "Play stops" vs 16.2.2 / 16.2.3 "play continues"; neither guard contains the other | `ow_A27_18_1_4_a`–`g`, `ow_A27_18_2_6_a`–`g` |
| `r_13_2_stop` vs `r_13_3_call` | SpecificText | **[encoding-induced]** (13.3 is silent on stopping) | `ow_13_2` |
| `r_18_1_2` vs `r_15_10` | SpecificText | **[encoding-induced]** | `ow_18_1_2` |
| `r_18_2_8` vs `r_15_10` | SpecificText | **[encoding-induced]** | `ow_18_2_8` |
| `r_18_1_2_contactReading` vs `r_15_10` | none | **A26, ambiguous wording (candidate)**: two D1 readings of 18.1.1 "include"; not encoding-induced (15.2 says infractions do not stop) | `ow_A26` |
| `r_19_1_6` vs `r_16_1_attempt` | SpecificText only; residue under Textual | **A19 (a), contradiction (candidate)**: the SpecificText verdict goes against 16.1's closed exception list | `ow_A19a` |

Same-result overlaps (no failure): `r_19_2_1` / `r_16_1_attempt`; `r_18_1_4`, `r_18_2_6` /
`r_16_1_call` (disc not in the air); `r_16_2_3_called` / `r_16_2_3_occurs`; `q4_accept` /
`r_18_2_5` / `r_17_6_1_3`; `r_1_12` / `r_13_3_unresolved`; `r_15_11` / `r_14_2_retract`
(same only because of `InvG`).

## 6. Totality failures under `coreOnly` / `alphabet`, by class

Every class has a Lean NoResult witness on an env-reachable slice (`tw_*`, checked by
`decide`), and its shortest path in the search output. Counts are (slice, view,
representative event) triples. All are covered by the `full` frame.

| Class | Count | Classification | Lean witness |
|---|---|---|---|
| A21: a new call while one is pending | 181,536,000 | **artefact** (one slot, Q5) | `tw_A21` |
| A13: check while a call is pending or under discussion | 5,385,600 | genuine candidate, missing case | `tw_A13` |
| A3: the play-on window elapses | 747,840 | genuine candidate, missing case (QP1-3 (a)) | `tw_A3` |
| A14: physical play while stopped, no check | 387,840 | candidate, needs P3 (can play happen during a stoppage?) | `tw_A14` |
| A3b: physical play after 16.2.4.1, before any "Play on" | 183,264 | genuine candidate, A3 family | `tw_A3b` |
| QP1-5: physical event, no Calls situation | 98,784 | **named frame class** (never a gap) | `tw_QP1_5` |
| A35: continuation with no pending call | 68,064 | genuine candidate, missing case (new) | `tw_A35` |
| A2: 16.2 continuation, disc hits the ground | 38,400 | genuine candidate, missing case | `tw_A2` |
| A11: contest of an injury / technical / Spirit call | 42,240 | candidate, missing case (includes A25 for Spirit) | `tw_A11` |
| A5: 16.2.4 after the pull | 0 (was 11,520) | no longer a NoResult: reading R2 (`r_16_2_4_1_pull` / `_2_pull`) fires alone on 11,520 + 11,520 inputs; under reading R1 these are NoResults. Genuine candidate, **ambiguous wording, provisional (DEC-001)** | `tw_A5`, `tw_A5b`, `tw_A5_R1` |
| QP1-5b: the throw completes during a 16.2 continuation | 19,200 | **named frame class** (16.2: play continues) | `tw_QP1_5b` |
| A15: check by a method 10.6 does not give | 12,480 | genuine candidate, missing case | `tw_A15` |
| A8: retract / incorrect for a discussion | 8,640 | genuine candidate (weak) | `tw_A8` |
| A32: warned "Disc In", team not stationary and positioned | 4,800 | genuine candidate, missing case (new) | `tw_A32` |
| A11: contest of a discussion stoppage | 2,880 | candidate, missing case | (search) |
| A34: 10.5 "Disc In" with no warning given | 1,600 | **artefact** (A12 family, reason: the event `warnedDiscIn` presupposes the 10.5 warning; with no warning given it describes a situation that does not exist, and the ordinary "Disc In" is the 10.6 event) | `tw_A34` |
| QP1-5b: a pass during a 19.1.6 continuation | 1,536 | **named frame class** | (search) |
| ART: pick-up during a 19.1.6 continuation before the disc hit the ground | 1,536 | **artefact** of the free environment (P3 sequences `discDown` before `pickUp`) | (search) |
| A33: `awaitPlayOn` with no pending call | 960 | genuine candidate, missing case (new) | `tw_A33` |

Not failures but recorded: `Meaningless_Calls` (1,923,840 inputs; no Core clause,
`meaningless_noCore`), handled by the `full` frame only.

## 7. Candidates and their classification

None is a gap (D7). "Provisional" marks dependence on an AUTO-DECISION (D5) or on remedies
that arrive in P7 (PLAN §6).

| ID | Rules | Classification | Module witness |
|---|---|---|---|
| A1 | 16.1, 16.2.1, 8.1.3, 8.3 | genuine candidate, ambiguous wording; needs P3 for the 8.3 clash | `w_A1` |
| A2 | 16.2, 19.1.6 | genuine candidate, missing case (incomplete pass during 16.2: nothing until the pick-up) | `tw_A2` |
| A3 | 16.2.4.1 | genuine candidate, missing case (QP1-3 (a)); also a D2 coverage finding | `tw_A3`, `uncovered` |
| A3b | 16.2.4.1 | genuine candidate, same family as A3: physical play after 16.2.4.1 and before any "Play on" | `tw_A3b` |
| A4 | 16.2.4.2, 16.2.4.2.1 | candidate, **provisional until P7**: after 16.2.4.2 without `claimAffected` no directive is stated; only the generic responses close the call | reading (no Total/Det failure) |
| A5 | 7.1, 16.2.3, 16.2.4, Def. "Pull", Def. "Throw" | genuine candidate, **ambiguous wording** (R1: missing case for `tw_A5`; for late calls, R1 gives the 16.1 stop instead; R2: 16.2.4 applies), **provisional (depends on DEC-001)** | `tw_A5`, `tw_A5b`, `tw_A5_R1`, `tw_A5_late`, `tw_A5_late_R1` |
| A6 | 16.3.2, 15.2 | genuine candidate, contradiction (restart with a check, play never stopped) | `w_A6` |
| A7 | 15.11, 14.2, Def. "Call" | deferred to P2/P5 (the clash is in the remedy) | — |
| A8 | 15.7, 15.9, 15.11 | genuine candidate (weak), missing case: retract / incorrect for a discussion | `tw_A8` |
| A11 | 14.2, 15.10, 13.3, 19, 1.7.4 | candidate, missing case; partly an encoding consequence of responses carrying no responder | `tw_A11` |
| A12 | 10.4, 10.5, 10.6.1.1 | reading only | — |
| A13 | 10.1, 10.6, Q4 | genuine candidate, missing case (check while a call is pending) | `tw_A13` |
| A14 | 10.7.1, 10.7.5, 8.1.3 | candidate, needs P3 (physical play while stopped) | `tw_A14` |
| A15 | 10.6, 10.7.1 | genuine candidate, missing case (wrong check method); includes two D2-uncovered events | `tw_A15`, `uncovered` |
| A16 | 10.2.2.1, 1.12, 15.9.2, 14.2 | genuine candidate (missing case + overlap in 10.2) | `restore_A16_previous`, `restore_A16_overlap` |
| A17 | 10.1, Def. "Stoppage of play" | observation | `stoppage_lists` |
| A18 | Def. "Call" | reading | — |
| A19 (a) | 16.1, 19.1.6 | genuine candidate, contradiction | `ow_A19a` |
| A19 (b) | 7.5.2, 10.1 | resolved by SpecificText (7.5.2 is the one sanctioned exit without check) | `w_A19b` |
| A20 | 16.1, 19.2.1, 19.2.3 | deferred to P6 | — |
| A21 | 15.12, Q5 | **artefact** (one slot) | `tw_A21` |
| A22 | 15.4–15.6 | genuine candidate, missing case (no consequence for a non-entitled call) | `w_A22` |
| A23 | 1.12, 15.2 | genuine candidate (weak) | `w_A23` |
| A24 | 1.12, 13.3 vs 9.5.3, 17.2.2, 17.5.3, 18.1.2.1 | deferred to P2/P7; the interface exists (`resolved … wasContested …`, G3) | — |
| A25 | 1.7.4, Def. "Spirit Stoppage" | genuine candidate, missing case (contest of a Spirit Stoppage is A11; it ends only by the generic responses) | search (A11 class) |
| A26 | 18.1.1, 18.1.2, 17.6.1.3 | genuine candidate, ambiguous wording (D1) | `ow_A26` |
| A27 | 18.1.4, 18.2.6 vs 16.2.2, 16.2.3 | genuine candidate, contradiction | `ow_A27_*` |
| A30 | 19.1.6 | reading (the stop at the end of the continuation) | — |
| **A31** (new) | 10.1, 16.2, 19.1.6 | candidate, needs P3: a new call while play is stopped awaiting a check, with a pass in the air (or a late in-air breach), lets play continue without a check | `w_A31`, `stopped_exits` |
| **A32** (new) | 10.5 | genuine candidate, missing case: "Disc In" after a delay warning "but only if the team checking the disc in are all stationary, and positioned"; the text gives no outcome otherwise. D2-uncovered events | `tw_A32`, `uncovered` |
| **A33** (new) | 16.2.4.1, 15.11, Q4 | genuine candidate, missing case: the call is retracted / accepted / resolved after 16.2.4.1 but before "Play on": status stays `awaitPlayOn`, nothing restarts play (no check, no "Play on") | `tw_A33`, `w_inv_awaitPlayOn` |
| **A34** (new) | 10.5 | **artefact** (A12 family, reason: the event `warnedDiscIn` presupposes the 10.5 warning; with no warning given it describes a situation that does not exist, and the ordinary "Disc In" is the 10.6 event) | `tw_A34` |
| **A35** (new) | 16.2, 19.1.6 | genuine candidate, missing case: the call is resolved during a 16.2 / 19.1.6 continuation; status stays `continuing` with no call, and possession ends nothing | `tw_A35` |
| ART | 19.1.6 | artefact: pick-up during a 19.1.6 continuation before the disc hit the ground (free environment) | search |
| QP1-5 | — | named frame class "physical event, no Calls situation" (never a gap) | `tw_QP1_5` |
| QP1-5b | 16.2, 19.1.6 | named frame class: the throw / a pass during a continuation (the text says play continues; nothing to change) | `tw_QP1_5b` |

`Inv_Calls` (§5, candidate invariant, G7) **fails** in three ways, each with a path:
`awaitPlayOn` without a call (`w_inv_awaitPlayOn`, A33), `after16242` without `stopped`
(`w_inv_after16242`, through 7.5.2 after a 16.2.4.2 stop), and flags not reset on entering
`clear` (`w_inv_flags`, through 7.5.2). The proved invariant is `InvG` only.
Realism caveat: `w_inv_after16242` uses a caught view (`caught .defence`) with a `discDown`
event, a combination P3 would never produce (once caught, the disc does not "hit the
ground" without first being thrown); it is a module-level observation whose realism depends
on P3. `w_inv_flags` uses the in-air pull view with `discDown`, which P3 can produce, but it
verifies (10.4) while the pull is still in the air; whether a 10.4 verification can happen
then is also P3's to confirm, so it too is a module-level observation.

## 8. Coverage (D2)

`coverage`: every A-wf event is handled by a Core clause on an env-reachable slice, except
the five of `uncoveredEvents`, which no Core clause handles in any state (`uncovered`):
- `limitExceeded playOnWindow` (A3, expected, QP1-3);
- `check defenderTouch false`, `check throwerGroundTouch true` (A15: the method 10.6 gives
  does not match the reach judgment);
- `check (warnedDiscIn false) false`, `check (warnedDiscIn false) true` (A32).

The proposal expected only the first; the other four are new D2 findings (candidates).

## 9. Alphabet (for REPORT.md)

Calls: `call`, `discuss`, `respond`, `claimAffected`, `playOn`, `limitExceeded playOnWindow`,
`verify`, `delayWarning check`, `check`, `pass`, `possessionEstablished`, `pickUp`,
`discDown` (`alphabet`, `calls_alphabet_sound`). In P1 this is every event of `Event`, so the
alphabet frame never fires yet. Named situational-frame classes: QP1-5 "physical event, no
Calls situation"; QP1-5b "the throw / a pass during a continuation"; `Meaningless_Calls`.

## 10. Deviations, decisions, questions

- **DEC-001** (revised by the arbiter: D1 then D3, option (d)): both readings of "the pass"
  for the pull are encoded (§2). A5 is re-logged as **ambiguous wording, provisional**.
  10.2: `restore10_2` takes `ThrowKind`; for `.pull` it returns both the 10.2.1 row (R1) and
  the 10.2.2 rows (R2) (`restore_pull_both_readings`). The `_late` clauses: see §2 (`held pull`).
- `Inv_Calls` (G7) is not a theorem; it fails as listed in §7.
- `stopped_exit_only_check` (§7.6) is stated as `stopped_exits` with its full exit list:
  besides 7.5.2 (A19 b), 16.2.1 (A1) and the call-time 16.2 / 19.1.6 clauses (A31) also leave
  `stopped` without a check.
- Coverage found four uncovered events beyond the expected one (§8).
- `QUESTIONS.md`: no new question (DEC-001 settled by the arbiter).
- GAP IDs: none new, none changed.
