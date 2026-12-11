# DECISIONS

Decisions made by the arbiter under DECISION_POLICY.md (format defined there). Standing
answers (PLAN.md §8, QP1-1..6, S1–S7) are not repeated here.

Deferred items (D8) are recorded as `## DEFERRED-NNN` entries at the end.

## DEC-001: Whether 16.2.4 applies after the pull, and how Calls records it (AUTO-DECISION; revised by arbiter)
- Phase: P1    Rule applied: D1 (the readings), then D3 (the type); D4 not reached
- Question: the approved Step A guard of `r_16_2_4_1` / `r_16_2_4_2` includes "not the pull"
  (16.2.4 speaks of "the pass"; Definitions "Pull": "The pull is not considered a legal
  pass"), but the approved view gives the pull flag only while the disc is in the air
  (`inAir pull`), not at `possessionEstablished` (`caught by`) or `pickUp` (`onGround`).
  The P1 implementer resolved it under D4 (b) by reading "not the pull" from
  `passInvolved`; this entry replaces that.
- Options considered: (a) add a pull flag to the view's `caught` / `onGround`; (b) reuse the
  Bool `passInvolved` (false for the pull); (c) drop the guard (H4); (d) encode both readings
  of "the pass" (D1) with a three-valued slot field and a pull flag in the view (D3).
- Decision: (d). Two readings exist. R1: the pull is not "the pass" (Definitions "Pull": "not
  considered a legal pass"), so 16.2.4 does not apply after the pull (missing case A5).
  R2: 7.1 calls the pull "a throw by the defence", Definitions "Throw": "A pass is the
  equivalent of a throw", and 16.2.4 says "the pass", not "a legal pass" (contrast 14.1
  "catches a legal pass"), so 16.2.4 does apply. Both are encoded as overlapping clauses.
  `passInvolved : Bool` becomes `throwInvolved : ThrowKind` (`none | pull | pass`), because
  10.2.1/10.2.2 ("a pass is thrown") have the same two readings and a Bool cannot keep
  "pull" apart from "nothing thrown". The view's `caught` and `onGround` carry the pull flag,
  so that a late call on a breach during the pull is recorded exactly.
- Why: D1 comes before D4. The text supports both readings, so the model must not pick one.
  D3 then applies because a Bool cannot express both readings for 16.2.4 and 10.2 at once;
  the three-valued field is more general and still bounded. Option (b) silently picked R1
  for 10.2 and, through the residue below, R2 for late calls.
- Affects: `Calls.PendingCall.passInvolved` (becomes `throwInvolved`), `Calls.DiscView`
  (`caught`, `onGround` and, per the arbiter's follow-up, `held` gain `pull : Bool`, meaning
  "the last throw was the pull", so the `_late` clauses can record `.pull`; same D1/D3 ground,
  a view fact owned by Possession rather than an event input, since it is not a judgment), `DiscView.passNow` / `inAirPass`, guards of
  `Core.r_16_2_4_1` / `Core.r_16_2_4_2` (now `= .pass`), new constructors for reading R2
  (`= .pull`), `r_16_2_1` (sets `.pass`), and the later 10.2 consumer (Infractions).
  Candidate A5 is re-logged as ambiguous wording (R1 missing case vs R2), still provisional
  (depends on DEC-001, D5). The residue of the D4 version (a foul during the pull called after
  the catch was recorded with `passInvolved = true`) is removed by the view's pull flag.

## DEC-002: Type of the "breach side at the call" for 9.5.1 / 9.5.2 / 15.9.3 / 15.11 (AUTO-DECISION)
- Phase: P2    Rule applied: D1 (the readings), then D4 (the type and owner); D3 not applicable
- Question: proposal P2 Step A, candidate S3: possession can change between a call and its
  resolution (breach while the pass is in the air, interception, 16.2.4.2 stops play). 9.5.1
  "an accepted breach by the defence", 9.5.2 "an accepted breach by the offence", and 15.9.3 /
  15.11 "as if an accepted breach has been caused by [that player]" do not say whether
  "defence" / "offence" means the side at the time of the breach (R1) or at the restart (R2).
  The proposal adds `offenceAtCall : Team` to `Stall.PendingSC`. Is that the right type?
- Options considered: (a) `offenceAtCall : Team` in StallCount's snapshot, set by
  `fact_callMade` / `fact_timeOut` from the view's `offence`, never updated; (b)
  `offenceChanged : Bool` in StallCount, flipped whenever the offence changes; (c) add the
  field to Calls' `PendingCall` and output both sides in `resolved`; (d) no field, encode only
  R2 (current offence).
- Decision: (a). Option (d) is excluded by D1: both readings are supported by the text
  (9.5 speaks of the breach, which happened under the old possession; 9.5 also speaks of the
  restart, under the new one), so both are encoded as overlapping clauses via `breachSides`,
  and 9.5.1 and 9.5.2 (and the `_def` / `_off` pairs of 15.9.3 and 15.11) both fire when the
  sides differ. R1 cannot be expressed without some record of the offence at the call, because
  Calls stores `callerTeam` absolutely and reports `callerSide` relative to the current
  offence only. Among (a)–(c), D4: (a) one owner per field: (a) is a snapshot owned and written
  only by StallCount; (b) makes StallCount track offence changes, which Possession owns
  (a second owner of the same fact); (c) changes the approved Calls slice for a fact only
  StallCount reads. (b) least state: (a) and (b) both add a factor of 2 (raw slice 77,616 as
  proposed). (c) closest to the text: "the defence" names a team, so a `Team` snapshot is the
  literal record. (a) wins on (a) and (c).
- Why: D1 decides that both readings are encoded; it does not fix the type. The readings do
  not need incompatible types (both are expressible once the at-call offence is stored), so D3
  does not apply; the remaining choice of type and owner is D4, decided by priority (a) one
  owner, then (c) literal text. Proof convenience was not considered.
- Affects: `Stall.PendingSC.offenceAtCall`, `fact_callMade`, `fact_timeOut`, `breachSides`,
  `r_9_5_1`, `r_9_5_2`, `r_15_9_3_def` / `_off`, `r_15_11_def` / `_off` (15.11 has the same
  two readings as 15.9.3, so it must also use both sides; the proposal's table marks only
  15.9.3 with S3, which the implementer must align). Provisional (D5, depends on DEC-002):
  candidate S3, and any witness of a 9.5.1 / 9.5.2, 15.9.3 `_def` / `_off` or 15.11
  `_def` / `_off` overlap that exists only through the at-call side (offence changed between
  call and resolution). S8, S2 and the other S-candidates do not depend on this field and are
  not made provisional by it.

## DEC-003: Refuted refinement theorems 1 and 3 (ii) of P2 (AUTO-DECISION)
- Phase: P2    Rule applied: D4 (criterion (c)); H1, H4 checked; D1–D3 not applicable
- Question: Q-P2-1. Theorem 1 with the six approved Δ classes and theorem 3 (ii) with the
  approved exclusions are false (`not_theorem1`, `not_thm3`, Play/RefineFindings.lean; six
  theorem 1 families and four theorem 3 (ii) counterexamples, all reachable from `start₂`
  under `full`). Step A §6.2 says a seventh class "goes back to review as a revision of this
  Step A; it is not added silently". Which revision is made?
- Options considered: (a) add Δ classes (widen Δ-checkPivot to "α phase stopped"; new
  Δ-overlappingDead, Δ-stallOutNoStop) and the matching theorem 3 exclusions; (b) strengthen
  `Canon` / `dom` to exclude stoppages begun before the pivot; (c) keep the approved statements
  and record the refutations as the result.
- Decision: (c), with (a) only as an additional, separately named statement.
  1. `Theorem1` and `Theorem3ii` stay exactly as approved. `not_theorem1` and `not_thm3` are
     the P2 refinement result and are reported as refinement findings (not GAPs): the legacy
     model, frozen under H1, cannot express a stoppage that begins before the pivot
     (one `phase` field for several simultaneous 8.1.x conditions), nor a stall-out call that
     does not stop play. `t3_markingInStoppage` is reported separately: the Play clause follows
     18.1.3 "where play has not stopped" literally, the legacy step does not; the Play guard is
     not changed (H4).
  2. The (a) classes may be added only as new definitions (`DeltaR := Delta ∨ new classes`,
     `Theorem1R`, `Theorem3iiR` with the extra exclusions), each new class with an exact guard,
     its existing `t1_*` / `t3_*` witness and a plain-language reason. `Delta`, `Theorem1`,
     `Theorem3ii` are not edited. Per Step A's own text, this is a revision of proposal P2 §6.2
     and needs rules-reviewer APPROVE before `Theorem1R` / `Theorem3iiR` are reported as
     claims; until then they are not results.
  3. Option (b) is rejected: it removes reachable states (stoppages before the pivot, which
     8.1.2 and the call rules allow) from the claim, so the refuted cases would vanish from the
     statement instead of being reported.
- Why: not a reading of rule text and the text is not silent, so D1–D3 do not apply; D4
  decides. Criteria (a) one owner and (b) least state tie (no option adds a state field; Δ,
  `Canon`, `dom` are propositions). Criterion (c) closest to the literal text picks (c): it
  keeps the approved statements and the literal Play guards (18.1.3, 8.1.2), while (b) narrows
  the claim to fit the legacy model. Proof convenience was not considered.
- Affects: Play/RefineDefs.lean (new `DeltaR`, `Theorem1R`, `Theorem3iiR` only, after review),
  Play/Refinement.lean: `reachable_abs₂` is conditional on `Theorem1`, which is refuted, so it
  is vacuous and must be labelled so (or restated on `Theorem1R` once approved);
  proposals/P2-stepB-report.md and REPORT.md: a "Refinement findings" section listing the six
  theorem 1 families and four theorem 3 (ii) counterexamples, with `t3_markingInStoppage`
  marked as a legacy deviation from 18.1.3. No GAP entry, no gap made provisional (D5 not
  triggered: no gap witness depends on this decision).

## DEFERRED-001: Legacy refinement theorem 2 (start: pull, land, pick up)
- Phase: P2    Rule applied: D8    Revisit in: P5
- Item: PLAN.md §5.1 theorem 2, "`α` applied to the new state after 'pull, land, pick up'
  equals `Legacy.start`", listed in P2's scope (PLAN §6, refinement theorems 5.1 (1–4)).
- Reason: the pull and the transition to the first pick-up belong to StartOfPlay (7, 8.1.1),
  which does not exist until P5. In P2 the start state `start₂` is a stand-in that already has
  the pull landed (`disc := onGround true`), so the theorem would only restate the stand-in's
  definition, not prove that the real pull sequence reaches the legacy start. P2 proves
  theorems 1, 3 and 4 against `start₂`; theorem 2 is proved in P5 against the real
  StartOfPlay path from the global `start`. The build is not affected (no `sorry`, H3).

## DEFERRED-002: Kernel proofs of refinement theorems 3b and 4 (and of the revised 1 / 3 (ii)) for every state
- Phase: P2    Rule applied: D8    Revisit in: P3 (after rules-reviewer decides the DEC-003
  revision), at the latest P10
- Item: PLAN.md §5.1 theorems 3b and 4 (proposal P2 §6.2) as universal statements over every
  canonical state of `Reach2 full`; and, if the DEC-003 revision is approved, `Theorem1R` and
  `Theorem3iiR` as universal statements.
- Reason: a per-state kernel check (`thm3B`, about 16 s per state by `decide`) over the 352
  legacy states of the closure does not fit the phase budget. The approved theorems 1 and
  3 (ii) are **not** deferred: they are refuted (`not_theorem1`, `not_thm3`), and the
  refutation is the P2 result (DEC-003); a false statement is a finding, not unfinished work.
  What is in the build: the executable checks with soundness lemmas (`thm3_of`, `thm3b_of`,
  `thm4_of`), theorems 3 (ii), 3b and 4 at seven anchor states (`thm3_anchors`,
  `thm3b_anchors`, `thm4_anchors`), and the exhaustive closure / bounded BFS in
  `scripts/StallSearch.lean` (`scripts/stall-search-output.txt`: 3b and 4 have no failure on
  the closure). The corollary `reachable_abs₂` is conditional on the refuted `Theorem1` and is
  vacuous until restated (DEC-003). No `sorry` (H3); the build passes.
