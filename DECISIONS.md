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

## DEC-004: Disc state after a turnover transfer when the disc was held (AUTO-DECISION)
- Phase: P3    Rule applied: D2 (excludes (a) and (c)), then D4 (type of the remaining option); H1–H6 checked, no standing answer covers it, D1 and D3 not applicable
- Question: E-P3-4 (P3 Step A round 1, escalated by rules-reviewer). `transfer` copies
  `disc = held _`, so after a called transfer (13.2.x reading (a) or (b), 13.2.1) the new
  offence "holds" the disc: `throwerTeam current` becomes the new team, `def_throw` and Calls'
  A-pass let it pass without any pick-up, and StallCount sees `held`. The text is silent on how
  the new team gets the disc: 13.1 / 13.2 "transfers possession of the disc from one team to the
  other"; Definitions, "Possession of the disc": the disc is "picked up, or is given to them".
- Options considered: (a) keep `held` (all downstream consequences provisional); (b) new
  `DiscState.awarded (pull : Bool)`: possession has passed to the team, no player of it has yet
  picked up or been given the disc, left by `pickUp`; (c) `onGround`.
- Decision: (b). `held` and `onGround` are both physical claims the text does not make: because
  `held` is read relative to `offence`, copying it is not "leaving the disc as it is" but asserting
  that a player of the new offence holds it (the act the definition requires is skipped); (c)
  asserts the disc is on the ground. Both are invented defaults, which D2 forbids in Core. (b)
  records only what the text states (team possession changed; the definition's act has not yet
  happened). D3 does not apply (no competing readings). D4 then fixes the type: (a) one owner,
  Possession; (b) least state among the admissible options: one constructor with the DEC-001 pull
  flag (2 values; DiscState 17 → 19); (c) literal: the definition's "picked up, or is given".
  The missing case stays logged (B7: no rule sequences how the new team gets the disc).
- Why: D2 is the first rule that applies and rules out (a) and (c) as invented physical defaults;
  D4 only chooses among what D2 leaves. The reviewer's D4 point that (a) adds no state is not
  reached, since D4 ranks only admissible options. Proof convenience was not considered.
- Affects:
  - `Pos.DiscState`: add `awarded (pull : Bool)`. `transfer` maps `held p ↦ awarded p` and leaves
    every other disc state unchanged (in air, caught, on ground stay physical);
    `firstPossessor := false` when the result is `awarded`.
  - Clauses whose own text puts the disc in a player's hands keep `held`: `r_13_1_2`
    (interceptor's possession), `r_1_12_disc` (13.3 / 1.12 "returned to the last non-disputed
    thrower").
  - `def_pickUp` / `r_13_5`: guard `disc = onGround p ∨ disc = awarded p` → `held p`
    (E-P3-5: `pickUp` covers "picked up (or is given)"); `firstPossessor` as proposed.
  - `throwerTeam`: `awarded` → current `none`, previous `lastThrower` (as `onGround`, B9).
  - `Calls.DiscView` (P1 touch): add `awarded (pull : Bool)`; the projection is literal. Calls'
    `isHeld` is false on it (A-pass not available); `Assume_Calls` A-pick allows `pickUp` from it.
    StallCount reads the same `DiscView`, so its `held` guards do not fire on it. P1 and P2
    verdicts are re-run (regression); any changed verdict is reported, not patched.
  - Invariants (§5.2): add `awarded` wherever `onGround` appears for "disc loose" and to
    `pivotReq ≠ none → disc ∈ {...}`.
  - Raw slice: 470,016 → 525,312 (with DEC-005: 656,640).
  - Gaps: B7 stays a missing case, witness now an `awarded` state; provisional (D5, depends on
    DEC-004), as is any gap whose witness passes through `awarded`.

## DEC-005: Owners of 13.4.2 and 13.4.3, and whether "the turnover stands" must be expressible (AUTO-DECISION)
- Phase: P3    Rule applied: D4 (a) for the owners; D1 for the order in 13.4.3; D4 (b) for the type; H1–H6 checked, no standing answer covers it, D2 does not apply (the text is not silent)
- Question: Q2 (P3 Step A round 1, escalated by rules-reviewer). P3 §1.6 assigns 13.4.1–13.4.3
  to "P2 / P7", but neither phase lists 13.4.2 / 13.4.3 (P2 did 13.4.1 only). 13.4.3's "the
  turnover stands" is a possession effect after a contest, and contest is outside Possession's
  alphabet; a later `cannotAgree` triggers `r_1_12_disc` (13.3 return). Who owns them, and must
  the types express "stands"?
- Options considered: owners Calls / Possession / Infractions (P7) / StallCount; for "stands":
  no record, a guard that blocks `r_1_12_disc`, or a one-value record in `PCall`.
- Decision:
  1. **13.4.2 → Calls** (P1 touch, done in P3). "the thrower can contest if ..." changes only
     whether a contest is open (`slot`, `wasContested`), which Calls owns. New constructor
     `Calls.Core.r_13_4_2` on `respond contest`, guard `slot.kind = turnover stallOut` and "the
     thrower made a completed pass", effect identical to `r_13_3_contest`. The thrower's belief
     ("not a stall-out" / "fast count") is the judgment carried by the `respond contest` input
     itself (CLAUDE.md 2), no new parameter. "made a completed pass" is a read-only view bit
     derived from Possession's slice (e.g. `lastThrowLate` and the pass caught by the offence);
     if it cannot be derived from existing fields, it returns to the reviewer, no new field is
     added silently.
  2. **13.4.3 → Possession.** Its effects, "the turnover stands" (`offence`) and "play restarts
     with a check" (`checkRequired`), are Possession fields. Possession reads Calls through the
     view (new derived bit `stallOutContested := slot.kind = turnover stallOut ∧ wasContested`)
     and the tier-1 outcome `contestOpened (turnover stallOut) _`; this does not put `respond`
     in Possession's alphabet. The text does not fix the order of contest and pass (D1): encode
     both, `r_13_4_3_afterContest` on the incomplete-pass events (`discDown`, interception
     `possessionEstablished`, `discOut`) when `stallOutContested`, and `r_13_4_3_afterPass` on
     `contestOpened (turnover stallOut)` when the stalled thrower's later pass is already
     incomplete; drop the second only if Step B shows it unreachable (reported). Effect:
     reading (a) path (`pcall = called13_2 true`): `offence` unchanged; reading (b) path
     (`called13_2 false`): `transfer`; both set `checkRequired := true` and
     `pcall := stallOutStands`. Overlaps with the 13.1 clauses on the same events are reported,
     not resolved.
  3. **"Stands" must be expressible.** `PCall` gains one value `stallOutStands` (4 → 5). It is
     never used as a guard that blocks `r_1_12_disc` (that would be a precedence choice in Core).
     It exists so that a later 13.3 return (`cannotAgree` → `r_1_12_disc`) reversing a turnover
     that 13.4.3 says stands is visible: predicate `clash_13_4_3_13_3` and a reachable witness,
     logged as a candidate contradiction (13.4.3 vs 13.3 / 1.12), provisional (D5, depends on
     DEC-004 / DEC-005). Without the record the reversal would happen silently.
- Why: the text is explicit, so D2 does not apply; ownership is D4 (a), one owner per state field,
  decided by which fields each clause changes (Calls' contest slot vs Possession's `offence` /
  `checkRequired`). The unordered "contests ... but also attempts a pass" is two readings (D1).
  D4 (b): one extra `PCall` value is the least state that keeps the 13.4.3 / 13.3 conflict
  visible. Proof convenience was not considered.
- Affects: P3 §1.6 row 13.4 (owners: 13.4.1 StallCount, done; 13.4.2 Calls; 13.4.3 Possession);
  §1 clause table and COVERAGE.md (13.4.2 TRANSITION `Calls.Core.r_13_4_2`; 13.4.3 TRANSITION
  `Pos.Core.r_13_4_3_afterContest`, `Pos.Core.r_13_4_3_afterPass`); `Pos.PCall`; `Pos.View`
  (`stallOutContested`); `CallsView` (completed-pass bit); raw slice ×5/4; new candidate clash
  13.4.3 vs 13.3, provisional.
- Annotation (P3 Step A review, rules-reviewer): the clause in Decision 2 "this does not put `respond` in Possession's alphabet" (and the premise in Question that contest is outside it) is wrong. `contestOpened` only arises on a `respond contest` event, so `alphabet_sound` forces `respond contest` into Possession's alphabet. Its intent, that an ordinary contest has no possession effect, is kept as the named frame class QP3-contest (listed in REPORT.md). The decision (owners, both orders, `stallOutStands`) is unchanged.

## DEC-006: 13.4.2 "the thrower made a completed pass" for a pass released before "ten" (AUTO-DECISION)
- Phase: P3    Rule applied: D4 (a), (b) (type of the field), after CLAUDE.md convention 1 excludes all three options as worded; H1–H6 checked (H4: no guard is changed to make a proof pass); no standing answer covers it (Q13 "roles, not players" fixes the vocabulary, not this fact); D1 not applicable (one reading: the condition is the completed pass, release timing is what the thrower disputes, 13.4.2 "if they believe it was not a “stall-out”"); D2 not applicable (the text is explicit); D3 not applicable (no competing readings)
- Question: Q-P3-1 (P3 Step B, returned under DEC-005 item 1). `Possession.completedPass` requires
  a recorded stall-out call (`pcall.isStallOutCall`) and `lastThrowLate`, so `Calls.r_13_4_2` never
  fires when the stalled thrower released before "ten" and the pass was caught. Options raised:
  (a) accept the partial derivation, log a limitation; (b) new field `lastPassCompleted : Bool`
  (set by `r_12_2` / `r_12_3`, cleared by `def_throw` and transfers); (c) drop the `lastThrowLate`
  test.
- Options considered: (a), (b), (c) as raised; (b') a Possession field that records the 13.4.2 fact
  itself (the pass released in the stalled count was caught by the offence).
- Decision: (b'). 13.4.2 reads "If the thrower made a completed pass"; the guard must be that
  condition (CLAUDE.md convention 1, which ranks above this policy). (a) adds the conjunct
  "released after the marker started “ten”", which is the 13.2.2 fact the thrower disputes, so it
  excludes the case 13.4.2 is written for; (c) and (b) as worded are true for the thrower of 13.4.1
  ("the thrower still has possession") whenever that thrower received the disc from a team-mate
  (held, `lastThrower = offence`, last pass caught), so they make 13.4.2 fire in 13.4.1's
  situation. All three encode a condition other than the text's. Among encodings of the text's
  condition, D4 (a) puts the field in Possession, which owns `disc`, `lastThrower` and the catch
  clauses; D4 (b) one `Bool` is the least state (raw slice 2,626,560 → 5,253,120).
- Why: CLAUDE.md convention 1 decides admissibility; D4 is the first policy rule that applies and
  only ranks admissible options (as DEC-004). That (a) and (c) add no state is not reached. Proof
  convenience was not considered; the change does not alter today's verdicts (the result equals
  `r_13_3_contest`'s).
- Affects:
  - `Pos.Slice`: new field `stalledPassCompleted : Bool`. Contract: the offence's last pass was
    caught by the offence, and the marker had started "ten" in the count on its thrower before the
    catch (so the pass belongs to the count the stall-out call ends), and no new count on the
    receiver has reached "ten" since. `false` in every start state.
  - Set: `e_r_12_2` (used by `r_12_2` and `r_12_3`) on a `.pass` flight sets it to
    `v.countAt == .ten` (it needs the view); on a pull it is `false`. Cleared (`false`) by
    `throwEff`. Copied unchanged by `transfer` / `entry` and every other effect.
  - The "no new count reached “ten”" part is enforced at the read, not by a frame update (frames
    never change state). Step B proposes the test (e.g. from `countAt` and StallCount's pending
    snapshot) and proves `completedPass_not_13_4_1` (a holder who received a completed pass and is
    then counted to a stall-out does not get `completedPass`) for rules-reviewer approval.
  - `completedPass`: drop `pcall.isStallOutCall` and `lastThrowLate` (an early release is never
    recorded in `pcall`, since `stallOutGuard` correctly fails); new form
    `completedPass (s : Slice) (stallOutPending : Bool) := stallOutPending && s.stalledPassCompleted
    && (team disjuncts as now)`. `stallOutPending` is StallCount's pending call with
    `cls = .stallOut` (read-only): Calls' `SlotKind.turnover true` merges the 13.2 kinds, so
    without it `r_13_4_2` would fire on a handover / deflection contest.
  - `P3Harness` projection: `completedPass := Possession.completedPass g.pos
    (g.stall.pending.any (·.cls == .stallOut))`. `CallsView` unchanged (already has the bit; the
    P1 search is unaffected). `P2Harness` / `CallsWitness` keep `completedPass := false`.
  - Witnesses: `w_r_13_4_2` (late release) kept; new `w_r_13_4_2_early_callInAir` and
    `w_r_13_4_2_early_callAfterCatch` (release at "nine", "ten" started in the air, caught, call
    before / after the catch). P3 search and regression re-run; changed verdicts reported, not
    patched.
  - Q-P3-1 closed. Any gap whose witness uses the new field is provisional (D5, depends on
    DEC-006).

## DEC-007: How Possession learns that a 13.4.1 fast-count claim is pending (AUTO-DECISION)
- Phase: P3    Rule applied: D4 (a), (b); H1–H6 checked (H4: the conjunct records what
  `respond accept` accepts, the 13.4.1 claim, it does not change 13.2's meaning; it is not a
  precedence choice, since 13.2 accepted-turnover never applies to this response); no standing
  answer covers it; D1 not applicable (one reading: 13.4.1 "If the thrower still has possession of
  the disc ... the play is treated as either an accepted defensive breach (9.5.1) or a contested
  stall-out (9.5.3)"; neither is a transfer; the either/or itself is StallCount's overlap, not this
  question); D2 not applicable (the text is explicit that it is not a turnover); D3 not
  applicable (no competing types)
- Question: rules-reviewer, P3 Step B round 1, on `gap007_accepted_P3`: `claimFastCount` is outside
  Possession's alphabet, so `respond accept` after a 13.4.1 claim is read as an accepted 13.2
  stall-out and fires `r_13_2_accepted` (a transfer). The reviewer requires that
  `r_13_2_accepted` and `fact_turnoverAccepted` do not fire while a 13.4.1 claim is pending, read
  from StallCount's pending state. How does Possession learn it?
- Options considered: (i) a harness-passed argument (as DEC-006's `stallOutPending`); (ii) a
  `Possession.View` field projected from StallCount's snapshot; (iii) a Possession slice field set
  on `claimFastCount` (adds the event to Possession's alphabet).
- Decision: (ii). `Possession.View` gains `fastClaimPending : Bool`, projected by
  `P3.pview` as `g.stall.pending.any (·.fastClaim)`.
- Why: D4 (a): `PendingSC.fastClaim` is owned by StallCount (`fact_claimFastCount`); (iii) would
  give the same fact a second owner. D4 (b): (i) and (ii) add no state; (iii) adds a field. (i) and
  (ii) tie on (a)–(c); (ii) is chosen because Possession already reads StallCount's snapshot only
  through `pview` (`offenceAtCall`, `stallOutContested`), so (ii) keeps one read path for that
  owner, whereas DEC-006's argument exists only because `completedPass` is computed for Calls'
  view, not for a Possession guard. Proof convenience not considered.
- Affects:
  - `PossTypes.View`: `fastClaimPending : Bool`; `P3.pview`: `fastClaimPending :=
    g.stall.pending.any (·.fastClaim)`; every other `Possession.View` constructor (witnesses,
    `PossEnv`, overlap rows) sets it explicitly; the symbolic rows quantify over it.
  - `g_r_13_2_accepted` and `g_fact_turnoverAccepted` gain the conjunct `!v.fastClaimPending`
    (they now take `v`).
  - On `respond accept` with a 13.4.1 claim pending, Possession has no Core clause (D2: no rule
    moves the disc there); under `alphabet` it has no result, under `full` the situational frame
    covers it. Report it as a frame-covered case and in the P3 search triage; do not add a clause.
    The stale `pcall` that remains is reported against Inv-P, not patched.
  - `gap007_accepted_P3` re-run; the changed verdict (no transfer) reported. Any gap whose witness
    uses `fastClaimPending` is provisional (D5, depends on DEC-007).

## DEC-008: GAP-002's two readings and DEC-006's read-time test `noNewCountTen` (AUTO-DECISION)
- Phase: P3    Rule applied: D1 then D3 (field placement by D4 (a), (b)); H1–H6 checked (H1:
  `Play/Stall*.lean` is not legacy; legacy `StallCount.lean` untouched); no standing answer covers
  it
- Question: rules-reviewer, P3 Step B round 1: in the same-marker case (GAP-002) the receiver's
  count stays at "ten"; GAP-002's readings (old count continues / fresh count) map to 13.4.1 /
  13.4.2, and `noNewCountTen (now) := now != .ten` always picks 13.4.1, non-switchably. Options:
  (a) bounded state telling "count restarted since the catch" from "count stayed at ten"
  (AUTO-DECISION); (b) a listed switchable default.
- Options considered: (a); (b); (c) keep the test as is.
- Decision: (a). StallCount slice gains `restartedSinceCatch : Bool`. In the stayed case
  (`countAt = ten`, `restartedSinceCatch = false`) `completedPass` is true, so Calls' `r_13_4_2`
  and StallCount's `r_13_4_1_*` (gated by `fastClaim`) are both enabled: the two readings overlap.
- Why: D1 applies first (two readings) and forbids picking one, which rules out (b) (a switch
  picks one reading per setting) and (c). D1 cannot be encoded with today's state: a single
  `countAt = ten` covers both the stayed case (both readings) and "a new count reached ten" (13.4.1
  only), so making `completedPass` true there would let 13.4.2 fire in the plain 13.4.1 case
  (convention 1). D3: take the type that expresses both, bounded (one `Bool`, raw StallCount slice
  ×2). Placement: D4 (a) the fact is about StallCount's count, and StallCount's `restart` is the
  single place counts restart; a Possession field would have to mirror StallCount's restarts
  (second owner). D2 is not reached (D1 is earlier). Proof convenience not considered.
- Affects:
  - `Stall.Slice` (`StallTypes.lean`): `restartedSinceCatch : Bool`, `false` in `init`.
    `Stall.restart`: also sets `restartedSinceCatch := true`. New Core constructor
    `fact_catchDisc` on `.catchDisc _`: sets it `false` (the fact the event describes); add
    `catchDisc _` to `Stall.alphabet` (REPORT.md alphabet list updated). Copied by every other
    effect. Legacy abstraction `α` drops it.
  - `Possession.noNewCountTen (now : CountAt) (restarted : Bool) : Bool :=
    now != .ten || !restarted`; `P3.cview` passes `g.stall.restartedSinceCatch`.
  - `completedPass_not_13_4_1` restated with hypothesis `g.stall.restartedSinceCatch = true`; new
    witness `gap002_13_4_overlap` (same-marker catch at "ten", stall-out call, `claimFastCount`)
    showing `r_13_4_2` and `r_13_4_1_*` both enabled; logged under GAP-002 as a new consequence,
    provisional (D5, depends on DEC-008 and DEC-006).
  - P2 / P3 searches and regression re-run; changed verdicts reported, not patched.
- Annotation (arbiter, builder query): confirmed. The field's meaning is "the count restarted
  (`count := .restartAt _`) since the catch", so every restart sets it, not only `Stall.restart`:
  the shared helper `restartCount` (used by `restart`, `r_9_4_switch`, `r_9_4_sub`,
  `r_9_4_completion`, `r_9_4_turnover` / `turnoverResult`). "`Stall.restart`" above was imprecise;
  this is DEC-008's own contract, not a new decision. `r_9_5_5_2` (`count := p.x`, the count resumes
  at the snapshot) is not a restart and must leave the field unchanged; `r_19_3_1` (unchanged state)
  likewise.

## DEC-009: Owner of 11.4's out-of-bounds turnover (AUTO-DECISION)
- Phase: P4    Rule applied: D4 (a); H1–H6 checked, no standing answer covers it, D1–D3 not applicable
- Question: E-P4-1 (P4 Step A rev. 0, accepted by rules-reviewer, logged per D4). 11.4: "The
  following are out-of-bounds turnovers, and no catch is deemed to have occurred". Who writes the
  change of team: Field (which owns Section 11) or Possession?
- Options considered: (a) Field owns all of 11.4, including the transfer; (b) Possession owns the
  transfer half (`Pos.Core.r_11_4`, from `caught (offence|both) f` on `discOut`; 11.4.1 stays P3's
  `r_13_1_3` from `inAir`), Field owns 11.4's location consequences (13.7.1, 13.8).
- Decision: (b), as proposed.
- Why: The text is unambiguous that these are turnovers (D1 no), not silent (D2 no), and no
  readings compete for a type (D3 no); the question is module ownership, which D4 names. D4 (a):
  `Possession.offence` already has one owner, and Field runs after Possession, so (a) would give
  the field a second writer. Same reasoning as DEC-005.
- Affects: new `Pos.Core.r_11_4` (P4 touch T-P2); Possession's AP-phys admits `discOut` from
  `caught`; closes P3's "`discOut` of a caught disc: P4" totality candidate (closure
  provisional, depends on DEC-009); COVERAGE rows 11.4 / 11.4.2. Provisional (D5): F22 (its
  `r_11_4` firing), F21.

## DEC-010: Disc state after 11.4's transfer (AUTO-DECISION)
- Phase: P4    Rule applied: D2 (excludes keeping `caught` and `onGround`, logs the missing case), then D4 (c) among what remains; H1–H6 checked, no standing answer covers it, D1 and D3 not applicable
- Question: E-P4-2. After `r_11_4` transfers possession from a caught disc, what is `disc`? 11.4
  says "no catch is deemed to have occurred" and nothing about how the new offence gets the disc.
- Options considered: (a) `transfer` as is (`caught defence f`); (b) `onGround`; (c)
  `awarded f.isPull` (DEC-004).
- Decision: (c), as proposed.
- Why: D2 applies first: the text is silent on the disc's route to the new team, so that stays a
  logged missing case (F21) and no physical default goes into Core. (a) asserts the catch 11.4
  denies (and a catch by a team that never touched it); (b) asserts a ground contact the text does
  not state. Both are invented defaults, as DEC-004 found for `held`. Among the admissible values,
  D4 (a) one owner (Possession), (b) no new state (`awarded` exists since DEC-004), (c) literal:
  `awarded` records only "possession has passed, no player of the team has the disc".
- Affects: `r_11_4` effect `disc := awarded f.isPull`; Field treats it as loose (13.7.1 "picked up
  by an offensive player" at the next `pickUp`). Provisional (D5, depends on DEC-010): F21
  (missing case, witness is an `awarded` state after 11.4.2), F22 (the defender's simultaneous
  catch is overwritten by `awarded`; whether it is an interception is the candidate).

## DEC-011: Turnover cause in Possession's output signal (AUTO-DECISION)
- Phase: P4    Rule applied: D4 (a), (b); H1–H6 checked, no standing answer covers it, D1–D3 not applicable
- Question: E-P4-4. Field must pick the 13.7 case ("in the case of 13.2.2 …", "the intercepting
  player", "the accepted offensive receiving foul"), but Possession's output is only `turnover`.
  How does Field learn which turnover happened?
- Options considered: (a) `PosOut.cause : Option TCause` (`stop | intercept | call13_2 (stallOut)
  | receivingFoul | stands13_4_3 | return`), computed by `causeOf e s s'`; (b) Field re-derives the
  cause from the event and views; (c) a stored cause field in Field's or Possession's slice; (d) no
  cause, every 13.7 case as a candidate on every turnover.
- Decision: (a), as proposed, with one condition (below).
- Why: The text is neither ambiguous nor silent here (13.7.x name their cases); this is an
  interface/ownership choice, so D4. (a) one owner: Possession alone decides which turnover clause
  fired; (b) duplicates that decision in Field (two owners of one fact). (b) least state: (a) is a
  signal, no stored state; (c) adds state. (d) would create overlaps the text does not contain
  (13.7.3 is only "in the case of" 13.2.2–13.2.5), so it is not closer to the text either. F1 (the
  13.7.1 / 13.7.2 scope question) is a separate D1 split and stays encoded in `tlCandidates`.
- Condition (sibling-merge rule, CLAUDE.md): `causeOf` is a function of `(e, s, s')`, so two
  Possession clauses with different causes and the same post-slice would be merged silently.
  Step B must prove, per Core clause, that `causeOf` returns that clause's cause (`causeOf_clause`),
  or else carry the cause per clause and log the collision as an overlap; never pick one.
- Affects: `Pos.PosOut` gains `cause`, `out` extended, `causeOf` (P3 touch T-P1); StallCount's
  `EnvSig` unchanged. Provisional (D5, depends on DEC-011), because Field's turnover location
  is selected by cause: F1, F2, F3, F4, F10, F18, F19, F22, F24, B6's catch case
  (`r_8_1_2_noCarry_catch` via the 13.7.2 location of an interception), and B1's P4 re-witness.
  F23 (observation) uses it too.

## DEC-012: The start of the next point is an input event `pointStarts` (AUTO-DECISION)
- Phase: P5    Rule applied: D4 (c); H1–H6 checked, no standing answer covers it (Q8 covers time limits, not this moment); D1–D3 not applicable
- Question: E-P5-1 (P5 Step A rev. 0). How is 4.5.1 "the next point starts immediately" represented?
- Options considered: (a) an input event `pointStarts`, admitted only with `newPointDue` (otherwise
  `Meaningless_Start`); (b) reset on the goal event itself; (c) treat the next arbitrary event as the start.
- Decision: (a), as proposed.
- Why: the text names the moment as its own point in time (8.1.1 "After the start of a point", 20.2
  "between the start of the point and subsequent pull") and leaves room between the goal and the next
  point (14.2 "After a contested or retracted goal call play must restart with a check"; 5.3 "after a goal
  is scored and before their team signals readiness"), so the reading is single (D1 no) and the text is not
  silent (D2 no); the choice is representation, D4. (a) owner: each module resets its own slice; (b) least
  state: an event adds none, while (b) needs Score's same-event output upstream (a pipeline cycle); (c)
  literal: (c) makes every event a reset, which no rule says. The tension between "immediately" and 14.2 is
  not resolved here; it is K1.
- Affects: `Ev.pointStarts`, `Meaningless_Start`, every `r_4_5`. Provisional (D5, depends on DEC-012):
  K1, K2, and every witness whose path contains `pointStarts` (G-goal second-point witnesses, §4.6 group 2).

## DEC-013: StartOfPlay's point stage is derived, not stored (AUTO-DECISION)
- Phase: P5    Rule applied: D4 (a); H1–H6 checked, no standing answer covers it, D1–D3 not applicable
- Question: E-P5-2. Is PLAN's "point stage" a StartOfPlay field or a definition over other modules' fields?
- Options considered: (a) derived `Start.stage` from Possession's `disc` / `offence` and Score's `goal`;
  (b) a stored stage field in StartOfPlay.
- Decision: (a), as proposed. StartOfPlay stores only `readyO`, `readyD`, `offTouched`, `prevGoal`, `fs`.
- Why: an ownership question, so D4; (a) one owner per field decides: (b) would give "pull released",
  "pull in the air" and "goal" a second owner.
- Affects: `Start.Slice`, `Start.stage`. No gap is made provisional (no witness depends on how the stage is
  stored).

## DEC-014: No same-event StartOfPlay remedy signal in P5; modules react through their own pre-state constructors (AUTO-DECISION)
- Phase: P5    Rule applied: D4 (a), (b); H1–H6 checked, no standing answer covers it (PLAN §8 D1 sibling
  merge is kept: StartOfPlay's output is quiet, so no merge is hidden), D1–D3 not applicable
- Question: E-P5-3. Does StartOfPlay emit a `Remedy` signal for 4.5 and 7.5.1, or does each module react
  through its own constructor reading the pre-state view?
- Options considered: (a) quiet output, one constructor per module, shared derived bit `newPointDue`,
  theorem `newPoint_sync`; (b) a `Remedy` signal from StartOfPlay now.
- Decision: (a), with two conditions: `newPoint_sync` is proved (not only planned); and the 7.5.1 restart,
  which also spans two modules (`SP.r_7_5_1_restart` and `SC.r_7_5_1_check`), gets the same kind of
  theorem, or every step where one fires without the other is reported as a finding (PLAN §8 D1:
  order-dependence or partial effects are findings, never hidden).
- Why: an interface question, so D4. (a) each module writes only its own slice in both options; (b) (a)
  adds no input type or state; (b) changes Possession's and StallCount's input types. Calls precedes
  StartOfPlay, so a signal could not reach it in any case.
- Affects: `Start.out_quiet`, `newPoint_sync`, the 7.5.1 sync theorem. Provisional (D5, depends on
  DEC-014): K8, K9 and any witness whose failing step is a 7.5.1 restart or an `r_4_5` reset.

## DEC-015: Untouched pull lands: retention (7.10 / 7.12) beside the 13.1.1 / 13.1.3 turnover (not an AUTO-DECISION)
- Phase: P5    Rule applied: D1; H1–H6 checked (H4/H5: `r_13_1_1` / `r_13_1_3` keep firing on a landed
  pull; B4 is re-filed as K14, not deleted); no standing answer covers it; D3/D4 not reached
- Question: E-P5-4. Is the encoding of reading R (`Pos.Core.r_7_10_land`, `r_7_12_land`: an untouched pull
  that lands stays with the receiving team) beside reading L (13.1.1 "the disc contacts the ground while it
  is not in the possession of an offensive player", a turnover) a D1 encoding of two readings, or does it
  rest on an AUTO-DECISION?
- Options considered: (a) D1, both readings as overlapping Core clauses; (b) AUTO-DECISION (D4), with
  every landing-prefix witness provisional; (c) reading L only (today's B4).
- Decision: (a). Both readings are text-backed. L: 13.1.1 is not restricted to passes (only 13.1.1.1
  mentions "a pass"). R: 7.10 "the thrower must establish a pivot point where the disc stops, even if that
  pivot point is in their defending end zone" (the pull lands toward the receivers' defending end zone, so
  "their" is the receiving team); 8.5 "after the pull, an offensive player must move ... to directly
  retrieve the disc"; Def. "Possession of the disc" "picked up ... after a turnover, pull, or stoppage" and
  "whose players may pick up the disc is considered the team in possession"; 13.1.4 names the only pull
  turnover. The owner is not a choice: `offence` / `disc` / `pivotReq` already have one owner, Possession
  (DEC-009). The effect is the event's own fact (`discDown`: `onGround true`) and 7.10 / 7.12's pivot
  requirement (`afterPull`); nothing else is set. So no D3/D4 choice is made and nothing is an
  AUTO-DECISION.
- Why: D1 is the first rule that applies; it forbids (c) and requires both readings. (b) would be a
  mislabel: D4 applies only when D1–D3 do not.
- Affects: `Pos.Core.r_7_10_land`, `Pos.Core.r_7_12_land`; K14 (= B4) is a Core determinism failure,
  contradiction, with the SpecificText row reported as its weakest layer and "stands with precedence off".
  Nothing becomes provisional on DEC-015. Witnesses through `landPrefix` / `oobPrefix` are provisional only
  through other DECs their paths use (none of DEC-012–DEC-022 is on the prefix itself).

## DEC-016: 7.8 "in-bounds or out-of-bounds": two readings (R-a, R-b)
- Phase: P5    Rule applied: D1; H1–H6 checked, no standing answer covers it
- Question: E-P5-5. Does 7.8 only add the dropped-pull turnover (R-a), or does it also imply that an
  out-of-bounds offensive touch of the pull does not end play by itself (R-b)?
- Options considered: (a) both, `r_7_8` and `r_7_8_oob`; (b) R-a only; (c) R-b only.
- Decision: (a), as proposed. `r_7_8_oob` asserts only "no turnover at this event"; it sets no location
  and no possession beyond what 7.8 says (D1: never strengthen "if" into "only if").
- Why: 7.8 "If an offensive player, in-bounds or out-of-bounds, touches the disc before it hits the ground,
  and the offensive team fails to subsequently establish possession" supports both; D1 encodes both.
- Affects: `Pos.Core.r_7_8`, `Pos.Core.r_7_8_oob`, K15 (= F25). Provisional (D5): K15 depends on DEC-009
  (`r_11_4`), as before; nothing new depends on DEC-016 (not an AUTO-DECISION).

- Annotation (arbiter, DEC-025): reading R-b is withdrawn from Core; `r_7_8_oob` is removed. R-a
  (`r_7_8`) stands. See DEC-025.

## DEC-017: 7.5.1 "as if a time-out had been called": two readings (R-full, R-proc)
- Phase: P5    Rule applied: D1; H1–H6 checked; standing answer Q1 covers the allotment part (P6)
- Question: E-P5-6. Which parts of a time-out apply after an accepted false start?
- Options considered: (a) both R-full (wait for `timeOutEnds`, then 20.3.6) and R-proc (20.3.2–20.3.6 at
  the check-in) as StallCount constructors; (b) one of them.
- Decision: (a), as proposed. Not an AUTO-DECISION (the caller's list named it D4; the text supports two
  readings, so D1 is first). Whether it is charged to the allotment stays with P6 (Q1).
- Why: 7.5.1 "play restarts as soon as possible as if a time-out had been called at that location" does not
  say which parts of 20.3 apply; "as soon as possible" leans to R-proc, "as if a time-out" to R-full.
- Affects: `SC.Core.r_7_5_1`, `SC.Core.r_7_5_1_check`; K9 (instance of GAP-003). Nothing provisional on
  DEC-017.

## DEC-018: 4.5's condition read from the stub `gameGoesOn := true` in P5
- Phase: P5    Rule applied: standing answer S2 (the Game layer is P9), then D2 (no Game clause is
  transcribed in P5); H1–H6 checked
- Question: E-P5-7. 4.5 "and the game has not been won or half time has not been reached" needs the score.
- Options considered: (a) a stub definition, constant `true`; (b) model the score now.
- Decision: (a), with the condition that the stub lives only in the harness projection of `newPointDue`,
  never as a literal `true` in a module's Core guard (Core guards read `v.newPointDue`).
- Why: S2 places 4.2 / 4.3 / 6.3 in P9; (b) would do P9's work now. The stub describes a situation the text
  allows (game not won, no half time), so witnesses through `r_4_5` are not provisional; what P5 cannot show
  is any finding that needs game end or half time (limitation K18).
- Affects: `P5.gameGoesOn`, `newPointDue` projections; K18. P9 replaces the stub and re-runs every `r_4_5`
  verdict.

## DEC-019: `AfterGoal` stays a switchable layer, extended, on by default (AUTO-DECISION for the default)
- Phase: P5    Rule applied: D2 (it stays out of Core), then D4 (c) (its default setting and extension);
  H1–H6 checked, no standing answer covers it
- Question: E-P5-8. After 4.5 is Core, what becomes of `AfterGoal`?
- Options considered: (a) switchable layer, admitting `pointStarts` and `substitute _`, on by default; (b)
  move the restriction into Core / an Assume / Meaningless; (c) drop it.
- Decision: (a), with the condition that every P5 global verdict states its `AfterGoal` setting and the
  global search reports both settings (as §6.3 plans).
- Why: 4.1 "Each point ends with the scoring of a goal" and Def. "Play" "prior to the scoring of a goal" say
  there is no play after a goal; no rule says which events may not happen. D2 keeps that unstated
  restriction out of Core (a named switchable layer only), which excludes (b). Its default and its admitted
  events are D4 (c): 4.5.1 and 5.3 "after a goal is scored" name `pointStarts` and substitutions.
- Affects: `AfterGoal`, QP5-afterGoal (META), §4.6 masked-list classification. Provisional (D5, depends on
  DEC-019): K1, and every entry placed in QP5-afterGoal or group 2 of §4.6.

## DEC-020: "The team that scored" (4.5.3) is recorded at the goal, not read from `offence` at `pointStarts` (AUTO-DECISION; proposal overruled)
- Phase: P5    Rule applied: CLAUDE.md convention 1 (admissibility, as DEC-006), then D4 (a), (b);
  H1–H6 checked, no standing answer covers it; D1 not applicable (one reading: the team whose player scored),
  D2 not applicable (the text is explicit), D3 not applicable
- Question: E-P5-9. Is "the team that scored" Possession's pre-state `offence` at `pointStarts` (no stored
  field)?
- Options considered: (a) pre-state `offence` at `pointStarts`, as proposed; (b) Score records the scoring
  team at the goal step: `Score.goal : Option Team` (`none` = no goal; `goal.isSome` replaces the old Bool);
  (c) `goal : Bool` plus a separate `scorer : Team`.
- Decision: (b). Proposal change: E-P5-9 and §1.1 row 6 read "`Pos.Core.r_4_5`: `offence := scorer.other`
  where `scorer` is Score's pre-state recorded team (via Possession's view)", not `offence.other`; Score's
  goal constructor records the team whose player established possession (pre-state `offence` and the
  catcher's side; for an interception goal, the interceptor's team).
- Why: (a) encodes a different condition from the text's, and the two differ in reachable states (the
  proposal's own K2 path: a 13.3 return after the goal changes `offence` before `pointStarts`). Convention 1
  excludes it, as DEC-006 excluded options that encoded another condition; that (a) adds no state is not
  reached. Among (b) and (c): D4 (a) Score already owns the goal fact; (b) 3 values against 4 for (c).
  Proof convenience was not considered.
- Affects: `Field.Score` slice (P4 touch: `goal : Bool` → `Option Team`; P4 verdicts re-run, changes
  reported), the `newPointDue` projection (`goal.isSome`), `Pos.Core.r_4_5`, `Possession.View`. K2 must be
  re-stated and re-witnessed under (b) (whether the 13.3 return also undoes "the team that scored" is K1's
  question, not an encoding choice); if K2's failing step disappears, that is reported as "changes", with
  this DEC as the reason. Provisional (D5, depends on DEC-020): K2 and any witness that reads the recorded
  scorer.

## DEC-021: StallCount's AS-view admits `disc = inAir _` with `pivotRequired` (AUTO-DECISION; revision of an approved P2 Assume)
- Phase: P5    Rule applied: D4 (c); H4 checked (passes, with conditions); H1 (StallCount's Play files are
  not legacy), H2, H3, H5, H6 checked; no standing answer covers it; D1–D3 not applicable
- Question: E-P5-10 (DEFERRED-003 item 5). Widen P2's AS-view (`pivotRequired → disc ∈ {held, onGround}`,
  with T-S3's `caught` / `awarded`) to admit `inAir _`? Does changing an approved Assume silently change a
  transcribed rule's meaning (H4)?
- Options considered: (a) widen, as proposed; (b) keep the Assume and restate G3 with an exclusion for the
  `inAir` states; (c) block the states in Possession (Assume_Pos or a guard).
- Decision: (a), with conditions: the approved P2 AS-view stays as a named definition and the widened one is
  a new definition (as DEC-003 kept `Theorem1`); no StallCount Core guard or effect changes; P2 verdicts are
  reported under both; every new no-result the widening exposes is logged as a candidate (D2), never closed
  by a new clause in this phase.
- Why: H4: an Assume is a hypothesis about inputs, not a transcription; widening it removes a restriction,
  so clauses fire in more situations and their guards and effects do not change. It does not make a proof
  pass by changing a rule; it makes G3 true of states the text allows (8.3 "The thrower may not transfer
  possession of the disc during dead play" with no consequence, B12; 8.1.2 after a 13.2 turnover during a
  flight, B24). D4 (a), (b) tie (no field); (c) literal: (b) and (c) would exclude text-backed reachable
  states, the narrowing rejected in DEC-003 (b).
- Affects: StallCount's AS-view (new definition), G3, Inv-P, `scripts/StallSearch.lean` output. No global
  GAP becomes provisional: a global witness does not rest on an Assume; module-only failures that exist only
  under the widened Assume stay candidates (D7) until globally witnessed.

## DEC-022: DEFERRED-003 item 2 is discharged on the P5 harness, P3 statements by projection (AUTO-DECISION)
- Phase: P5    Rule applied: D4 (c); H1–H6 checked, no standing answer covers it, D1–D3 not applicable
- Question: E-P5-11. Theorems 3 (ii), 3b, 4 at the seven anchors: on the P5 harness (`tau₅`, `Canon₅`), or
  by a separate P3 construction (`tau₃`)?
- Options considered: (a) P5 harness, P3 anchors and `tau₃` as projections; (b) a separate P3 construction.
- Decision: (a), with conditions: the projection is a proved theorem (P3's statement derived from
  `proj₃ ∘ tau₅`), not asserted; if it fails or an anchor does not fit the budget, the item is escalated
  through QUESTIONS.md before the P5 Step B report (DEFERRED-003 firm deadline), not re-deferred.
- Why: not a reading of rule text, so D4 (as DEC-003). (a), (b) tie on owner and state; (c): (a) checks the
  refinement with the real catch and pick-up events from the global start rather than stand-in events.
- Affects: `Refinement5.lean`, `tau₅`, `Canon₅`, DEFERRED-003 item 2. Nothing provisional (refinement
  findings are not gaps, DEC-003).

## DEC-023: DEFERRED-003 item 5 (G3, Inv-P) at the firm deadline: violated statements are findings now, the kernel proof of the rest is DEFERRED-005 (AUTO-DECISION)
- Phase: P5    Rule applied: DEC-003 precedent (a false statement is a finding), then D8; H1–H6 checked
  (H3: no `sorry`; H4: no Core guard or effect changes); no standing answer covers it; D1–D3 not
  applicable (no reading of rule text); D4 considered first and does not decide (no option adds state or
  changes ownership, and none encodes rule text, so (a)–(c) tie), so D8, the next applicable rule, decides
- Question: Q-P5-1. May item 5 be closed as "checked by search only" for P5 (re-dated), must the kernel
  proofs be built in P5, or is it narrowed to G3?
- Options considered: (a) accept search evidence, re-date the kernel proof to P10; (b) require the proof in
  P5; (c) narrow item 5 to G3.
- Decision: (a) with conditions, because the premise of (a) is not yet true. The arbiter checked the
  evidence: `scripts/GlobalSearch.lean` checks Inv-SP but **not** G3 or Inv-P (no `asViewP5`, no
  `invViolations`), and the only G3 / Inv-P check, `scripts/PossSearch.lean` (P3 harness, stand-in start,
  P2 AS-view), reports three violated statements (`G3: pivotReq -> held/...`, `G3: retrievalWarned ->
  pivotReq`, `Inv-P: pcall call snapshot -> Calls slot pending`). So "checked by the global search" is
  not yet a true description. Before the P5 Step B report, the builder must:
  1. Add to `scripts/GlobalSearch.lean` the G3 check (Possession's produced StallCount view `sview g'`
     satisfies `Stall.asViewP5`, plus the other two G3 lines of `PossSearch.invViolations`) and the Inv-P
     statements as restated in P3 round 3, on every reached state of every run; re-run with the same
     arguments; print "--- G3 / Inv-P violations (first path)".
  2. For each violated statement, prove a reachable witness from `start₅` (path + `decide`, as
     `wK20`) and record it as a finding: an invariant refuted, not a proof deferred (DEC-003). A violation
     that exists only on a module view is a candidate (D7). No guard, effect or invariant is edited to
     remove a violation (H4; restating an invariant is a reviewer matter, as in P3 round 3).
  3. The statements with no violation within the search bound: their inductive kernel proof over `Reach5`
     is DEFERRED-005 (D8), with the time evidence given in Q-P5-1. Item 5 of DEFERRED-003 is then closed
     with a pointer to DEC-023 / DEFERRED-005.
  4. Every module verdict stated under Assume_SC (widened) or Inv-P stays labelled "conditional on G3 /
     Inv-P (search evidence, depth k; kernel proof DEFERRED-005)".
  (b) rejected: a kernel proof cannot be attempted before it is known which statements are true. (c)
  rejected: narrowing the item would drop Inv-P from the record without a finding or deferral.
- Why: the earlier test (DEC-003) makes violations results, so those are not deferrable; for the rest D8
  applies, and the evidence meets the DEFERRED-003 annotation's standard: a measured comparable proof
  (`core_overlap`, about 2.5–3 h CPU, 10 row files, parallel build out of memory) and a size bound (six
  modules' clauses; Possession part at least `core_overlap`'s 56 × 1,144 split). Proof convenience was not
  considered.
- Affects: `scripts/GlobalSearch.lean`, `scripts/global-search-output.txt`, new witnesses (Play/P5Witness
  or PlayGaps5), DEFERRED-003 item 5 (closed), DEFERRED-005 (new), REPORT.md / P5 Step B report wording.
  No gap provisional (D5 not triggered); violations are findings or candidates, not GAPs, until classified.

## DEC-024: `tau5_proj3` refuted at the start anchor: DEFERRED-003 item 2 discharged on P5, start anchor a refinement finding (AUTO-DECISION)
- Phase: P5    Rule applied: DEC-003 precedent, then D4 (c); H1–H6 checked (H4: (b) changes τ, not a rule
  guard, but see Why); no standing answer covers it; D1–D3 not applicable
- Question: Q-P5-2. Is item 2 discharged by the P5-harness statements plus six projected anchors (the start
  anchor a refinement finding), or must P3's statement at the start anchor be obtained another way?
- Options considered: (a) discharged on P5 (seven anchors), P3 by projection at six, start anchor =
  finding; (b) restrict `tauRuns5` at the start anchor to the run through `r_8_1_2_pickUp`; (c) keep item 2
  open for P3 at the start anchor until P10.
- Decision: (a). `tau5_proj3_start` and `thm4_fails₅` stay in the build unchanged and are reported as
  refinement findings (not GAPs), with plain-language reasons: at the landed pull, the global model's
  pick-up has a second result, Possession's `r_8_1_2_noCarry_pickUp` (B6 reading I2 through FieldLoc's
  `discAtPivot`), which the P3 harness cannot produce; and τ's `check` / `pivotEstablished` runs fire Core
  clauses of modules the legacy model did not have. The report must say "P3's theorem 3 (ii) at the start
  anchor: not derived (projection refuted)", never that it holds. The builder may add a separately named
  weaker statement (e.g. `tauProj3ExB`: for each legacy successor some matching τ₅ run projects) as a new
  definition beside `tauProj3B`; it is reported as a claim only after rules-reviewer APPROVE (DEC-003 (a)).
  Annotation to DEFERRED-002: theorem 4 as a universal statement on the P5 harness is refuted by
  `thm4_fails₅` (a result, not deferred); DEFERRED-002 still covers the P2-harness universal statements.
- Why: as in DEC-003, a false refinement statement is the result. (b) filters out a result that the global
  model's Core produces under an encoded reading (D1), so the projection would hold only because the
  finding was removed from the statement, which DEC-003 (b) rejected; it also changes `tauRuns5`, on which
  the P5 theorems 3 (ii) / 3b rest. (c) is a D8 deferral, but nothing is unfinished: the check ran and
  failed. D4 (c): (a) keeps the approved statement and the literal clause set. Proof convenience was not
  considered.
- Affects: Play/Refine5Proj.lean (no change required), REPORT.md and proposals/P5-stepB-report.md
  ("Refinement findings": start-anchor projection, theorem 4 at six anchors), DEFERRED-003 item 2 (closed),
  DEFERRED-002 (annotation). Nothing provisional.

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

- Status (builder, P5 Step B, 2026-12-12): **discharged via reading R** (DEC-015). `Play/Refinement5.lean`:
  `theorem2_land` (pull, land, pick up from `start₅ ⟨A, _⟩` reaches a state whose abstraction is
  `Legacy.start`, through Possession's `r_7_10_land`), `theorem2_B` (receiver B), `theorem2_pickUp`.
  Under reading L the landing has two further successors (`t2_readingL`: offence B, projection not
  `start₄`); their abstraction is still `Legacy.start` (`theorem2_readingL`: `alpha₅` forgets the
  team), so theorem 2 holds under either reading; what needs reading R is `prefix_land`. The claim
  that reading L never reaches `posStart` is "one step proved by decide; general claim from search
  evidence, depth 4" (DEFERRED-004).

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
- Re-dated (P3 Step B): not discharged in P3, since it needs the P3 refinement (DEFERRED-003
  item 2). Revisit at P10 at the latest.
- Annotation (arbiter, DEC-024): theorem 4 as a universal statement on the P5 harness is refuted
  (`thm4_fails₅`, six anchors); that is a result, not deferred. This entry still covers the universal
  statements on the P2 harness.

## DEFERRED-003: P3 verification items not done in Step B (carried-gap translation, refinement, search, exact overlap list, G2 / G3 / Inv-P)
- Phase: P3    Rule applied: D8    Revisit in: P4 Step B (before P4's own harness work)
- Item: five items of the approved P3 Step A plan, one line each (what is missing; what the build
  has instead; what it leaves open):
  1. `Play/PlayGaps3.lean` (Step A §7.3): the P2 witnesses (`gap001` … `gap012`, `gap009_dead`,
     `gap003_injury`, `gap007_accepted`, `gap012_thrower`, `art_after_ten_gone`) re-run on the P3
     harness with a persists / changes / gone verdict. Build: the P2 witnesses rebuild unchanged on
     the P2 harness (DEC-004's regression obligation). Open: whether each carried gap persists on
     the P3 harness; no report may claim it does.
  2. `Play/Refinement3.lean` (§7.3): `alpha₃`, the seven anchors on the P3 harness, re-check of
     `not_theorem1` / `not_thm3`. Build: P2 refinement results on the P2 harness. Open: refinement
     of the P3 harness to P2 / legacy.
  3. `scripts/PossSearch.lean` and `scripts/poss-search-output.txt` (§6.1). Build: one witness per
     expected `not_total3` / `not_det3` class. Open: that the class lists are exhaustive, and the
     Inv-P checks of item 5 (Inv-P is "checked by search").
  4. `Possession.core_overlap` as an exact list (§4, §6.1). Build: a reachable witness per expected
     overlap pair (`PossWitness.lean`), `possession_G1`, `interception_dead_typeOnly`. Open: unlisted
     overlaps; the determinism verdict reads "at least these pairs".
  5. G2 (`view_assumeCalls`), G3 (StallCount's AS-view, widened by T-S3) and Inv-P (§5.2). Build:
     G1 only. Open: that Possession establishes Calls' and StallCount's assumptions; any module
     verdict stated under those assumptions is conditional until proved.
- Reason: phase budget (builder's statement in the P3 Step B report: the module, stage theorems,
  harness, witnesses, coverage and precedence layers used it). No per-item measurement is given.
  No `sorry` (H3); the build passes; no GAP entry depends on these items (D7).
- Annotation (arbiter, DEC-006 session): all five are verification artefacts, not clauses; D8
  speaks of "unfinished clauses", but DEFERRED-001 / 002 already apply it to theorems, so the
  kind of item is deferrable. D8's trigger is that the phase "cannot finish within its budget";
  unlike DEFERRED-002 (16 s per state × 352 states) this entry gives no item-specific evidence, so
  each item is a legitimate D8 deferral only if the builder adds that evidence (time or size per
  item); otherwise it is unfinished planned work. Item 3 is now larger (slice ×2, DEC-006).
  Former item 6 (DEFERRED-002 re-dated to P10) is recorded in DEFERRED-002, where it belongs. The
  arbiter does not decide whether P3 is complete; the rules-reviewer does.
- Status (builder, P3 Step B round 2, 2026-12-12), per item, with evidence:
  1. Done: `Play/PlayGaps3.lean` (builds in about 7 s). GAP-003 changes (one produced input gets
     a 9.4 result), GAP-007's accepted variant gains a 9.4 result, all others persist; notes
     appended in GAPS.md. Not re-run: `art_after_ten_gone` (needs P2 canonical states, as item 2).
  2. Partly done: `Play/Refinement3.lean` has `alpha₃`, `alpha₃_start₃`, `Theorem1₃` and
     `not_theorem1₃` (all six P2 families persist). Remaining: theorems 3 (ii), 3b, 4 at the seven
     anchors. Blocker: P2's `tau` emits P2 stand-in events and the anchors are P2 `Canon` states;
     a P3 `tau₃` (with Possession's catch / possession events) and a P3 canonical-state
     construction are new definitions, not a re-run. DEFERRED-002 depends on this.
  3. Done (bounded): `scripts/PossSearch.lean`, `lake exe posssearch`, output
     `scripts/poss-search-output.txt`: depth 5, 199,893 states, 3,236,010 edges, 6 min 38 s
     (depth 4: 38,895 states, 48 s; depth 6 is estimated at about 1 M states and over 30 min,
     not run). Remaining: triage of the 937 no-result classes against the named frame classes
     QP3-* and candidates (not done: one class at a time by hand).
  4. Done: `Possession.core_overlap` (`Play/PossOverlap.lean`, rows in `PossOverlapRows1..8`),
     symbolic over all views, slices, events and inputs. Cost: 46 rows, 35 to 155 s each (about
     48 min CPU in total, 8 files built in parallel). The list (`PossOverlapList.lean`, 45 pairs)
     is sufficient, not shown minimal; each pair is tagged search / Step A §4 / symbolic only.
  5. G2: no violation in the depth-5 search (executable, not a proof). G3 / Inv-P: the search finds
     five violated statements (first paths in `scripts/poss-search-output.txt`): pivotAfterTurnover
     with a pivot requirement; a pivot requirement with the disc in the air (handover call while
     the pull is in the air); `awarded` without `pivotReq = afterTurnover`; `firstPossessor` after
     a drop; a 13.2 call snapshot in `pcall` after the call is retracted. These are findings about
     the proposed invariants or the encoding, reported to the rules-reviewer; not proved or fixed
     in Step B (fixing them would change effects the reviewer approved). Remaining: kernel proofs
     of G2, and G3 / Inv-P as restated after review.
- Status (builder, P3 Step B round 3, 2026-12-12, after rules-reviewer round 1): item 3: the
  search now follows env-reachable edges only (Assume_Pos, Calls' Assume): depth 5, 162,865
  states, 4 min 18 s; the 975 no-result classes are triaged by script (named QP3-* 327,
  candidates 104, DEC-007 3, three unnamed buckets 541, residue 0; triage done, the unnamed
  buckets go to the reviewer). Item 4: `core_overlap` re-proved with 47 clauses (list unchanged).
  Item 5: G3 / Inv-P classified (proposals/P3-stepB-report.md, Round 3 item 4); two encoding
  defects fixed (`entry`, `fact_retracted`), one by Assume_Pos (13.2.3 call); remaining open:
  kernel proofs of G2 and of the restated invariants, and StallCount's AS-view widening for
  `inAir` with a pivot requirement (B12 / B24).
- Status (builder, P4 Step B, 2026-12-12; revisited first, as planned), per open item:
  - Item 5, G2: **done**. `Possession.view_assumeCalls` (`Play/PossG2.lean`, kernel proof by case
    split on disc and event): Assume_Pos on (slice, event, outcome) implies Calls'
    Assume on the projected view, given A-goal on that view. On the P3 harness `goalScored` is
    always false; on the P4 harness A-goal is a consequence of the `AfterGoal` layer, so Calls
    verdicts lifted through it are conditional on the layer (proposal P4 §4.2).
  - Item 5, G3 / Inv-P (restated) and StallCount's AS-view widening: **re-deferred** (D8). The
    restated invariants are statements about reachable states (they need an inductive invariant
    over `Reach3`, i.e. every Possession clause and every StallCount clause together), and the
    search shows two of them violated (P3 report, round 3), so the restatement is itself pending
    the reviewer; the AS-view widening changes an approved P2 Assume. Size evidence: the only
    comparable symbolic proof, `core_overlap`, cost about 48 min CPU over 47 clauses; an invariant
    over the P3 harness is a product of Calls (69), Possession (50) and StallCount clauses.
  - Item 2, theorems 3 (ii), 3b, 4 at the anchors: **re-deferred** (D8). Unchanged blocker: they
    need a `tau₃` and a P3 canonical-state construction (new definitions, not a re-run).
    `Refinement4.lean` adds `alpha₄`, `alpha₄_start₄` and re-checks the six theorem-1 families on
    the P4 harness (all persist).
  - Revisit in: P5 Step B (when a global `start` exists, DEFERRED-001). **Firm deadline**
    (rules-reviewer, P4 Step B round 1): items 2 and 5 are discharged, or escalated to the arbiter,
    before the P5 Step B report is handed in; no further deferral by the implementer.
- Status (builder, P5 Step B, 2026-12-12; firm deadline):
  - Item 2: **done on the P5 harness, escalated for the P3 projection at one anchor** (DEC-022's
    condition). `Play/Refine5Anchors.lean`: theorems 3 (ii) and 3b hold at all seven anchors
    (`anchors₅_ok`, `thm3_anchors₅`, `thm3b_anchors₅`; kernel `decide`, about 25 s per anchor).
    `Play/Refine5Proj.lean`: theorem 4 holds at `sTen` (`thm4_sTen`) and **fails** at the other six
    (`thm4_fails₅`, refinement finding: τ's `check` / `pivotEstablished` runs fire Core clauses of
    modules P2 did not have); `tau5_proj3` holds at six anchors (`tau5_proj3_six`, P3's theorem 3 (ii)
    derived there, `thm3_P3_anchors`) and **fails** at the start anchor (`tau5_proj3_start`: the B6
    I2 pick-up alternative, which the P3 harness cannot produce). Escalated: QUESTIONS.md Q-P5-2.
  - Item 5: **escalated** (not re-deferred): QUESTIONS.md Q-P5-1, with time evidence. In the build:
    `Stall.asViewP5`, `Stall.assumeBP5`, `Stall.reachableEnv_P2_P5` (`Play/StallAsView5.lean`);
    G3 / Inv-SP checked by the global search only.
- Arbiter (DEC-023 / DEC-024 session, 2026-12-12): item 2 **closed** by DEC-024 (discharged on the P5
  harness; P3 at six anchors by projection; the start anchor and theorem 4 at six anchors are refinement
  findings). Item 5 **closed** by DEC-023 once its steps 1–2 are done: violated G3 / Inv-P statements are
  findings with global witnesses; the kernel proofs of the rest are DEFERRED-005.

## DEFERRED-004: Kernel proof of `t2_readingL`'s general claim (reading L never reaches `posStart`)
- Phase: P5    Rule applied: D8    Revisit in: P10 (with DEFERRED-002)
- Item: proposal P5 §5.2, "Refinement finding `t2_readingL`": under reading L alone (`Step5` without the
  reading-R landings `r_7_10_land` / `r_7_12_land`), no state reachable from `start₅ c` has Possession
  slice `posStart` (the projection `start₄`), proved through an inductive invariant over `Reach5`.
- What is in the build: the one-step statement `t2_readingL` (`Play/Refinement5.lean`, `decide`: the
  landing from `airPrefix` has three successors; the two reading-L ones give the disc to the pulling
  team and do not project to `start₄`), labelled "one step proved by decide; general claim from search
  evidence, depth k". Search evidence: `scripts/global-search-output.txt`, run G-L (reading-L filter
  outside Core, from `start₅ A` and `start₅ B`, every representative event): depth 4, 285,400 states,
  no state with Possession slice `posStart` (about 80 s); depth 5 is estimated at roughly 10× the
  states (several million; memory-bound on this machine), not run. Reported as "not reached within
  depth 4", never "unreachable".
- Reason (time evidence): the invariant ("under L, `pivotReq = afterPull` only with the disc held or
  caught from a pull") must be preserved by every Possession clause (56) and every global step,
  i.e. a case split of the size of `core_overlap` (56 clauses × 1,144 events; that proof costs about
  2.5–3 h CPU over 10 row files on this machine, and a parallel build runs out of memory). This does
  not fit the P5 budget, which is already spent on DEFERRED-003's firm deadline.
- Note (Step B): theorem 2 itself does **not** depend on the reading: `alpha₅` forgets the team, so
  every landing successor abstracts to `Legacy.start` (`theorem2_readingL`, `Play/P5Witness.lean`).
  What rests on reading R is `prefix_land` (the P2–P4 stand-in starts), which this item concerns.
- Arbiter check (DEC-023 / DEC-024 session, 2026-12-12): a legitimate D8 deferral. The item is a
  verification artefact; the time evidence is item-specific (the G-L run is in
  `scripts/global-search-output.txt` line 1: depth 4, 285,400 states, no `posStart`; reading R reaches
  `posStart` at depth 2, so the bound is meaningful) and the proof-size evidence is the measured
  `core_overlap` cost. Conditions: no report states that reading L "cannot" reach `posStart`; the only
  claim resting on reading R is `prefix_land`, and it is labelled so; theorem 2 is reported as holding
  under both readings (`theorem2_readingL`).

## DEFERRED-005: Kernel proofs of G3 (widened AS-view) and Inv-P over `Reach5` (the statements not violated in the global search)
- Phase: P5    Rule applied: D8 (by the arbiter, DEC-023)    Revisit in: P10 (one proof session with
  DEFERRED-002 and DEFERRED-004)
- Item: inductive invariants over `Reach5` for G3 (Possession's produced StallCount view satisfies
  `Stall.asViewP5`) and the restated Inv-P statements that the global search (DEC-023 step 1) does not
  violate.
- What is in the build: `Stall.asViewP5`, `Stall.assumeBP5`, `Stall.reachableEnv_P2_P5`
  (`Play/StallAsView5.lean`); search evidence from `scripts/GlobalSearch.lean` (bounded depth, reported
  as "not violated within depth k", never "holds"); witnesses for every violated statement (DEC-023 step 2).
- Reason (time evidence, Q-P5-1): preservation needs every clause of Calls (53), StartOfPlay (8),
  Possession (56), FieldLoc (35), Score (2) and StallCount (36) on the invariants' fields; the Possession
  part is at least the `core_overlap` split (56 × 1,144), measured at about 2.5–3 h CPU over 10 row files
  with a parallel build running out of memory on this machine (12 cores, 15 GB). No `sorry` (H3); the
  build passes. Module verdicts that assume G3 / Inv-P stay labelled conditional.
- Step B status (P5 round 2, 2026-12-12): DEC-023 steps 1–2 done. `scripts/GlobalSearch.lean`
  (`g3InvViolations`; G-pre depth 5, G-seed / G-goal depth 4) finds five violated statements, each with a kernel witness from
  `start₅` in `Play/P5Candidates.lean`: G3 AS-view (`wG3_asView`), `pivotAfterTurnover` → no pivot
  requirement (`wG3_pAT`), `retrievalWarned` → pivot requirement (`wG3_warn`), Inv-P awarded → turnover
  pivot requirement (`wInvP_award`), Inv-P call snapshot → Calls slot pending (`wInvP_snap`). Not violated
  within the bound, and so the remaining scope of this item: `pcall = atTen → awarded`, `firstPossessor →
  held, or designated and loose`, `checkRequired → dead`.

## DEFERRED-006: Global search G-pre at depth 6 (Step A's budget)
- Phase: P5    Rule applied: D8    Revisit in: P10 (with DEFERRED-005; or earlier on a larger machine)
- Item: the bounded global search from `start₅` (`scripts/GlobalSearch.lean`, run G-pre) at Step A's
  depth 6. Done in P5: G-pre at depth 5 (layer on; the layer-off run is identical because no goal is
  reached within 5 steps, which the run checks: "goal-scored observations: 0"), G-seed and G-goal at
  Step A's depth 4, G-L at depth 4. Every claim resting on the search says "within depth k".
- Reason (time evidence, measured on this machine, one thread): G-pre has 329,804 states at depth 4
  (about 11 min) and 2,903,346 states at depth 5 (44.4 million edges; about 1 h 45 min; peak resident
  memory about 0.71 GB, i.e. about 0.25 KB per state). The growth per level is 8.8×, so depth 6 is
  about 25 million states: about 15 hours per layer setting and about 6 GB. At depth 6 goals are
  reachable (a goal needs at least six events from the start), so the layer-off run is no longer
  identical: about 30 hours in total. Memory fits (15 GB); time is the bound.
- Correction of the earlier estimate (P5 report, round 2: "about 20 h and well over 15 GB" / "about
  15 h and 15 GB per setting"): both scaled linearly from small runs (177 MB at 329,804 states, about
  0.54 KB per state including the run's fixed overhead; 950 MB at 1.9 million states) and assumed a
  tenfold growth per level. The depth-5 measurement (0.25 KB per state, growth 8.8×) replaces them.

## DEC-025: 7.8 reading R-b is not in the text: `r_7_8_oob` removed from Core (revision of DEC-016)
- Phase: P5    Rule applied: D1 (its "never strengthen 'if' into 'only if'" clause), then D2; CLAUDE.md
  convention 1; H1–H6 checked (H4, H5 see Why); no standing answer covers it
- Question: rules-reviewer escalation from the fresh refuter (proposals/P5-refutation.md, addendum,
  GAP-021). Is R-b ("a pull caught by an out-of-bounds receiver: play continues") a reading the text
  supports, or not in the text?
- Options considered: (a) keep R-b in Core (DEC-016 unchanged); (b) remove `r_7_8_oob` from Core and
  re-add it as a switchable non-Core layer; (c) remove it from Core, no layer.
- Decision: (c). `Pos.Core.r_7_8_oob`, its guard `g_r_7_8_oob` and `Clause.r_7_8_oob` are removed; `r_7_8`
  (R-a) is kept unchanged. No replacement layer.
- Why: 7.8 has one consequent: "If an offensive player, in-bounds or out-of-bounds, touches the disc ...
  and the offensive team fails to subsequently establish possession, that is a turnover". A clause whose
  effect is "no turnover, nothing changes" (`r_7_8_oob` returns `s`) can only come from reading that "if"
  as "only if", which D1 forbids, so R-b is not a second reading of 7.8 and D1 does not keep it; "in-bounds
  or out-of-bounds" only qualifies whose touch counts (cf. 7.12 "without first touching ... an offensive
  player"). No other clause says play continues after an out-of-bounds catch: 11.4 says the opposite ("out-
  of-bounds turnovers, and no catch is deemed to have occurred"), and 7.9's "nearest to where possession is
  established" is met by 11.3.2 (caught in bounds, then out), where the disc never goes out. So the text is
  silent on R-b (D2): transcribe nothing. (b) is rejected: D2 allows only silence defaults in layers, and
  here 11.4 is not silent, so a layer would be an invented rule, not a default. H4: no transcribed meaning
  changes (`r_7_8` and `r_11_4` untouched; the removed clause was an inference, not a transcription);
  removing it also removes a determinism failure, which was not considered (decided on the text alone).
  H5: GAP-021 stays; its reclassification needs D6 (refuter verdict "refuted" with quotes exists; rules-
  reviewer APPROVE still required).
- Affects: Play/Possession.lean (constructor, guard, `Clause` tag, `Clause.all`, `all_length` 56 -> 55,
  docstring list), every Possession Core/candidates/overlap file citing `r_7_8_oob` (PossOverlap*,
  PossStage, PossProps, PossWitness, Start, FieldWitness, FieldPrecedence, P5Witness, P5Precedence);
  `wK15` re-stated with the one result `[r_11_4]`, `K15_prec` and `F25_competitor_P5` withdrawn (P4's
  `F25_no_competitor` re-checked on P5); search outputs regenerated; COVERAGE.md 7.8 row drops
  `r_7_8_oob`; REPORT.md F25/K15 paragraph; GAP-021 (Lean evidence, "Provisional on" now DEC-009 and
  DEC-025, D6 note). Whether `r_7_8` should also fire on the caught-out-of-bounds pull (11.4 "no catch is
  deemed" + 7.8) is not decided here; it needs its own proposal.

## DEC-026: Calling a time-out (20.2, 20.3) does not decrement the allotment in Core; switchable layer `TOAccounting`, on by default (AUTO-DECISION for the default)
- Phase: P6    Rule applied: D2 (no Core decrement), then D4 (c) (the layer's default, DEC-019 precedent);
  H1–H6 checked (none is asked to be broken); standing answer Q1 covers only the allotment's existence (a
  parameter, logged missing case), not what uses it up; D1 checked and not applicable (see Why)
- Question: Q-P6-1 (proposals/P6-stepA.md §0.3). Does calling a time-out under 20.2 / 20.3 use up one of
  the team's time-outs?
- Options considered: (a) Core decrement on 20.2 and 20.3, defined only when > 0; (b) no Core decrement, a
  switchable layer `TOAccounting` decrements, missing case logged; (c) Core decrement for 20.3 only, 20.2
  under the layer.
- Decision: (b). `ST.Core.r_20_2` and `ST.Core.r_20_3` carry no allotment guard and no decrement. A named
  switchable layer `TOAccounting` (non-Core, listed in REPORT.md) adds the decrement of the caller's team
  on a 20.2 / 20.3 time-out when that team's count is > 0; at 0 it adds nothing (no guard, no stop, no
  no-result of its own: a restriction no rule states is not invented in the layer either). Default on;
  every P6 verdict states its `TOAccounting` setting and the global search reports both. New missing case
  (candidate, with the allotment's L1): "no rule says that calling a time-out uses one up". The 19.1.2 /
  19.2.1.2 "charge their own team with a time-out" decrements stay in Core under every setting (the
  text's own word); the 7.5.1 "as if" time-out charges nothing (D2, L21), unchanged.
- Why: no sentence of 20.1–20.4 states a decrement. 20.4 "when their team has no remaining time-outs" is a
  condition read from a count; it is unambiguous once the count is given, and says nothing about which
  events lower it, so D1 (several readings of a stated rule) does not apply: there is no sentence whose
  readings would be "decrement" and "no decrement". The text is silent on the update (D2): Core
  transcribes nothing, and the presupposed default goes into a named layer, as DEC-019 did for the
  presupposed "no play after a goal". (a) would put an inferred effect into Core; (c) has no textual basis
  for treating 20.2 and 20.3 differently (20.4's "thrower ... while play is live" restricts when 20.4
  applies, not which time-outs count). Default on is D4 (c): it is closest to the text, whose "remaining"
  presupposes that time-outs are used up. Proof convenience was not considered (under (b) 20.3 at 0
  overlaps 20.4 in Core; that overlap is reported, not avoided).
- Affects: `ST.Core.r_20_2`, `ST.Core.r_20_3` (no allotment guard; the "open (Q-P6-1)" marks in the
  proposal's rows 19, 20 and COVERAGE draft rows 20.2 / 20.3 are resolved to (b)); new layer
  `TOAccounting` (REPORT.md layer list); L3 (under (b): a 20.2 time-out at 0 fires in Core, no no-result;
  re-stated), L24 (dead-play thrower time-out at 0: `r_20_3` fires in Core, so the "no clause" form changes;
  re-stated), L25 (no decrement in Core); the `r_20_3` / `r_20_4` overlap at 0 while live (SpecificText row,
  §5.3) is a Core overlap under both settings. Provisional (D5, depends on DEC-026): every verdict or witness
  that needs a 20.2 / 20.3 decrement, i.e. holds only with `TOAccounting` on (e.g. `gap009_P6` with n = 1
  after one granted time-out).

## DEC-027: E-P6-1, the injury cause is a parameter of the injury call (AUTO-DECISION)
- Phase: P6    Rule applied: CLAUDE.md convention 2, then D4 (a), (c); H1–H6 checked; no standing answer
  covers it; D1–D3 not applicable (D3 checked: no reading needs a fourth cause value)
- Question: E-P6-1. Where does the judgment "caused by an opponent" (19.1.2 / 19.1.3) and "the result of a
  foul by an opponent" (19.1.6) enter the model?
- Options considered: (a) `CallType.injury (c : InjuryCause)`, `notByOpponent | byOpponent |
  byOpponentFoul`, ignored by Calls (`calls_ignores_injuryCause`); (b) the cause on `playerChoice`, plus a
  new event for 19.1.6; (c) two Bools.
- Decision: accepted, (a).
- Why: the cause is a judgment, so an input (convention 2). It is a fact about the injury (19.1.5 places
  the stoppage "at the time of the injury"), so the call carries it (D4 (c)); (b) needs an extra event with
  its own ordering and cannot express L8; (a) adds no slice state outside Stoppages (D4 (a)). Three values:
  a foul by an opponent that results in the injury is an injury caused by an opponent.
- Affects: `CallType.injury`, `InjuryCause`, `calls_ignores_injuryCause`, rows 3, 4, 7. Provisional (D5,
  depends on DEC-027): L8 and any witness whose failing step reads the cause.

## DEC-028: E-P6-2, the caller of an injury call is the injured player's role (AUTO-DECISION)
- Phase: P6    Rule applied: D4 (b), (c); H1–H6 checked; standing answer Q13 (roles) applies; D1–D3 not
  applicable
- Question: E-P6-2. Is the role on `call (.injury _) r` the injured player or the team-mate who calls?
- Options considered: (a) the injured player (a team-mate's call is the same event); (b) an extra role
  parameter for the caller.
- Decision: accepted, (a). The limitation (a call by an opponent of the injured player, and which
  team-mate called, are not expressible) is listed in REPORT.md.
- Why: 19.1.1 gives the same consequence whichever of "the injured player, or ... any player on the
  injured player's team" calls, and nothing in 19 depends on the caller; (b) adds event values for no
  clause (D4 (b)). Matches every earlier witness.
- Affects: row 2 (`ST.Core.r_19_1_1`). Provisional (D5): none expected; any witness that would need the
  caller to differ from the injured player is not expressible and is reported as a limitation.

## DEC-029: E-P6-3, `substitute (r : Role) (eq : Bool)` with the 19.3 equipment judgment (AUTO-DECISION)
- Phase: P6    Rule applied: CLAUDE.md convention 2, then D4 (b); standing answer Q15 (substitution is its
  own event) applies; H1 checked (frozen `Robustness.lean` untouched; the Play event is extended); D1–D3
  not applicable
- Question: E-P6-3. How does a substitution "due to illegal or faulty equipment" (19.3) reach the model?
- Options considered: (a) a Bool judgment on the substitution event; (b) an "equipment issue" field in a
  slice.
- Decision: accepted, (a); StallCount and StartOfPlay ignore it (`stall_ignores_subEq`,
  `start_ignores_subEq`).
- Why: the reason for a substitution is a judgment about that event (convention 2); (b) infers the reason
  from the state and adds state (D4 (b)).
- Affects: `Ev.substitute`, `ST.Core.r_19_3`, `r_19_3_opp`; every P5 statement mentioning `substitute` is
  re-stated over the new event (changes reported). Provisional (D5, depends on DEC-029): witnesses whose
  failing step uses `eq = true`.

## DEC-030: E-P6-4, no `Remedy` type and no `par` in P6; Stoppages' only same-event output is `granted` (AUTO-DECISION)
- Phase: P6    Rule applied: D4 (a), (b), DEC-014 precedent; PLAN §8 D1 (sibling merge) checked: no two
  non-quiet siblings exist in P6, so no merge is hidden; H1–H6 checked; D1–D3 not applicable
- Question: E-P6-4. Does Stoppages emit a `Remedy` (PLAN §2.3), or do consumers read its pre-state?
- Options considered: (a) output `granted : Bool` only, consumers read Stoppages' pre-state through their
  views, sync theorems; (b) a `Remedy` signal and `par` now.
- Decision: accepted, (a), with DEC-014's conditions: `tech_sync` and `granted_sync` are proved (not only
  planned), `seq_swap_of_ignores` is proved both ways for StartOfPlay / Stoppages, and every step where one
  side of a two-module effect fires without the other is a finding. The 20.4 "would-be count" signal is not
  built (its base is GAP-009's missing case, D2).
- Why: an interface question, so D4; (a) changes no consumer's input type and adds no state (D4 (b)); every
  P6 consumer reads the deciding fact from the pre-state, as in P5.
- Affects: `ST.out`, `granted_sync`, `tech_sync`, StallCount's `fact_timeOut` source. Provisional (D5,
  depends on DEC-030): any witness whose failing step is a 19.1.4 / 19.2.3 Possession reaction or a
  `granted` mismatch.

## DEC-031: E-P6-5, 20.3.4 / 20.3.5 are TYPE/CONST (AUTO-DECISION; deviation from PLAN §2.3)
- Phase: P6    Rule applied: D4 (b); standing answer Q7 (locations are labels) applies; CLAUDE.md
  convention 3; H1–H6 checked; D1–D3 not applicable
- Question: E-P6-5. Are 20.3.4 / 20.3.5 restart sub-steps with events, or a type-level ordering predicate?
- Options considered: (a) decidable predicate `ST.order_20_3_4_5`; (b) a `positionsSet` event and
  sub-phases (PLAN §2.3).
- Decision: accepted, (a). The deviation from PLAN §2.3 is allowed (PLAN defaults rank below the policy)
  and is stated in REPORT.md.
- Why: no rule attaches a consequence to these steps and positions are not modelled (Q7; 10.2 is
  TYPE/CONST for the same reason); (b) adds events and phases (D4 (b)) whose only effect would be
  no-results the text does not create.
- Affects: COVERAGE rows 20.3.4, 20.3.5; L15. Nothing provisional.

## DEC-032: E-P6-6, 19.2.3's judgment is a new event `affectsPlay (b : Bool)` (AUTO-DECISION)
- Phase: P6    Rule applied: CLAUDE.md convention 2, then D4 (b), (c); H1–H6 checked; standing answer
  Q17 (unknowing continuation) is used for 19.2.3's other trigger; D1–D3 not applicable
- Question: E-P6-6. How does "the call or issue did / did not affect play" (19.2.3.1 / 19.2.3.2) enter?
- Options considered: (a) new event `affectsPlay b`; (b) reuse `claimAffected` (16.2.4.2.1); (c) reuse
  `respond noEffect` (16.3).
- Decision: accepted, (a).
- Why: a judgment, so an input. (b) is a different judgment ("the calling team believes") and (c) an
  agreement of "the players involved"; reusing either would make Calls react to an event the text gives it
  no role in (D4 (c)). The text does not say who judges; the event carries only the outcome.
- Affects: `Ev.affectsPlay`, `ST.Core.r_19_2_3_1`, `r_19_2_3_2`, `Pos.Core.r_19_2_3_1`, `r_19_2_3_2`, L10.
  Provisional (D5, depends on DEC-032): witnesses whose failing step is an `affectsPlay` event.

## DEC-033: E-P6-7, one allotment n for both teams at the start (AUTO-DECISION, with a condition)
- Phase: P6    Rule applied: D4 (b); standing answer Q1 checked: it fixes a parameter with values
  {0, 1, 2} but does not say whether the two teams' values may differ, so it does not decide this;
  H1–H6 checked; D1–D3 not applicable (the allotment is a missing case, not an ambiguous text)
- Question: E-P6-7. Does `start₆` take one n for both teams, or one per team?
- Options considered: (a) `start₆ c (n : Fin 3)`, both counters n; (b) `start₆ c (nO nD : Fin 3)`.
- Decision: accepted, (a), with a condition: Step B shows (hand path or search) that unequal counter pairs
  are reachable from `start₆` (e.g. by a 19.1.2 charge, Core under every `TOAccounting` setting), or
  REPORT.md lists the unequal-start states that are not reached as a limitation. No symmetry theorem is
  claimed.
- Why: (a) adds the least (3 start states, not 9; D4 (b)); every witness needs only the caller's team's
  count; the condition keeps any lost state visible instead of silently excluded.
- Affects: `start₆`, the Q1 missing case (L1) wording. Nothing provisional beyond verdicts that rest on an
  unequal start pair not reached (reported as limitation, not gap).

## DEC-034: E-P6-8, "called while the disc is in the air" (19.2.3) is `disc.isInAir` at the technical call (AUTO-DECISION)
- Phase: P6    Rule applied: D4 (a), (c); H1–H6 checked; no standing answer covers it; D1–D3 not
  applicable
- Question: E-P6-8. Which fact is 19.2.3's "technical stoppage called while the disc is in the air"?
- Options considered: (a) Stoppages records `techAfter := disc.isInAir` at the call; (b) reuse Calls'
  `throwInvolved`.
- Decision: accepted, (a).
- Why: (b) also counts a caught disc, which "in the air" does not (D4 (c)); Stoppages owns its own record
  (D4 (a)). `isInAir` covers a pull in the air as well as a pass; 19.2.3 does not restrict to passes.
- Affects: `ST.Core.fact_technical`, `techAfter`. Provisional (D5, depends on DEC-034): witnesses whose
  failing step reads `techAfter` set at a call.

## DEC-035: E-P6-9, 19.1.4's drop is a new event `injuryDrop` (AUTO-DECISION)
- Phase: P6    Rule applied: CLAUDE.md convention 2, then D4 (b); H1–H6 checked; no standing answer covers
  it; D1–D3 not applicable
- Question: E-P6-9. How is "the player has dropped the disc due to the injury" (19.1.4) expressed?
- Options considered: (a) new event `injuryDrop` in Possession's and Stoppages' alphabets; (b) reuse
  `discDown` on a held disc.
- Decision: accepted, (a). The consequence is reported as the proposal says: 19.1.4 has no overlap with
  13.1.1 only because of this encoding (SpecificEncoding row, reported, never used to settle a verdict).
- Why: "due to the injury" is a judgment (convention 2); (b) needs `downable` on `held`, which changes an
  approved Possession guard (D4 (b): (a) adds one event and no state).
- Affects: `Ev.injuryDrop`, `Pos.Core.r_19_1_4`, `ST.Core.r_19_1_4_note`, §5.3 SpecificEncoding row.
  Provisional (D5, depends on DEC-035): any verdict about 19.1.4 against 13.1.1.
- Addendum (2026-12-13, P6 Step A round 2; rule applied: CLAUDE.md "Core rules vs frame defaults", then
  D4 (a)): revision 3 of proposals/P6-stepA.md departs from the original entry, and the departure is
  accepted. `injuryDrop` is in Possession's alphabet only, not Stoppages'. `ST.Core.r_19_1_4_note` is
  removed and `injuryDrop_sync` is dropped. Stoppages' slice stays unchanged on `injuryDrop` through the
  `alphabet` frame. Possession reads Stoppages' pre-state through the view field `injuredHolder`.
  Why: H1–H6 are not touched, and no standing answer covers this. 19.1.4's only consequent ("that player
  retains possession of the disc") is about Possession's slice and says nothing about Stoppages. A Stoppages
  Core constructor that leaves the slice unchanged would therefore be a "nothing changes" default inside
  Core, which CLAUDE.md forbids (CLAUDE.md outranks this policy). It is also not a `fact_` constructor,
  because it sets no fact. D4 (a) agrees: each state field keeps one owner, and the retention belongs to
  Possession's `r_19_1_4`. Coverage still holds because `Pos.Core.r_19_1_4` handles `injuryDrop` in a
  reachable state. The rest of the original decision is unchanged: (a) over (b), the SpecificEncoding row,
  and the provisional marking.
  Affects: `ST.Core.r_19_1_4_note` (withdrawn), `injuryDrop_sync` (withdrawn), the Stoppages alphabet in
  REPORT.md (no `injuryDrop`), and COVERAGE.md 19.1.4, which stays `Pos.Core.r_19_1_4` only.

## DEC-036: ESCALATE (P6 Step B review, round 1), non-call stop attempts (time-out, "equipment") go through 16.1 / 15.9 in Calls, as a P6 touch
- Phase: P6    Rule applied: standing answer QP1-6 (ownership), with CLAUDE.md convention 1 / S1 ruling out
  (c) because D2 does not apply; D1 for the "equipment" reading; D4 (a), (b), (c) for the type shape
  (AUTO-DECISION for the type only). H1–H6 checked: no option breaks one. H5: GAP-023 and GAP-028 (a)
  are not deleted.
- Question: 16.1: "Whenever a foul or violation call is made, or a player attempts to stop play in any
  way, play stops immediately and no turnover is possible (unless in situations specified in 15.9, 16.2,
  and 16.3)". 15.9: "After a player initiates a stoppage incorrectly ...", with 15.9.1–15.9.3. The model
  does not route non-call stop attempts through these clauses. Calls' alphabet excludes `timeOut _` and
  `equipmentFix` (CallsStage.lean:50,56), and `r_16_1_attempt` fires only on `call`. Three cases are
  affected: a refused time-out (L4: a receiver or defender after the pull; L37: the thrower with the
  pass in the air and time-outs left), a time-out with the disc loose, and "equipment" in live play
  (10.3: "active play may not be stopped for this purpose"). Should these be encoded as 16.1 attempts
  with 15.9's remedy, which needs a new slot or call kind in the approved Calls module?
- Options considered: (a) encode now, as a P6 touch to Calls; (b) defer to P7 (Infractions) and keep
  GAP-023 / GAP-028 (a) as limitation entries until then; (c) no encoding, logged as scope notes.
- Decision: (a), with the conditions below.
  1. Calls' alphabet gains `timeOut _` and `equipmentFix`. A new Core clause (or clauses) transcribes
     16.1's "a player attempts to stop play in any way, play stops immediately" for these events. The
     guard is only what 16.1 says: play is live, and the slot is free, as in `r_16_1_attempt`. The guard
     says nothing about whether the time-out is permitted, because 16.1 has no such condition. Whether
     the stoppage was "incorrect" stays the existing 15.9 input `respond (incorrect t)` (convention 2).
     It is not inferred from 20.3 inside a guard.
  2. Shape (D4): add one `SlotKind` value for a non-call stop attempt, with `isAttempt = true`. Do not
     add a slice field, and do not add a `CallType` value, because `CallType` is the parameter of the
     `call` event and a time-out is not a "Call" in the Definitions. One value is enough because 15.9
     does not distinguish sources (D4 (b)). The slot stays owned by Calls and Stoppages' slice is
     unchanged (D4 (a)). The existing `r_15_9_1` / `r_15_9_2` and StallCount's `r_15_9_3_*` then apply
     unchanged.
  3. Overlaps go through the sibling merge, never through a guard. The new clause can overlap
     Stoppages' `r_20_3` (a permitted time-out in live play), `r_20_4`, `r_10_3` and 19.2.2. Every
     overlap shows both outcomes, and each is logged. Any resolution is a precedence row (Textual /
     SpecificText / SpecificEncoding) with its layer reported.
  4. Like any touch to an approved module (P3 T-C1 precedent), the touch is reviewed before it is built.
     Every Calls statement that mentions the alphabet or `SlotKind` is re-stated, and the changes are
     reported (DEC-029 precedent).
  5. Counting: the reviewer's ruling stands. GAP-023 (a), (b), its search variant, and GAP-028 (a) are
     not counted as distinct gaps until the touch is built and the witnesses are re-run. After that,
     any residue is a candidate for re-entry under D6, such as the refuter's suggestion that nothing
     says what happens to a pass in the air when play stops on a time-out attempt. Reclassification of
     the entries themselves still needs D6. Their history stays (H5). GAP-028 (b) and (c) are not
     affected.
  6. If the touch cannot be finished within P6's budget, D8 applies. Commit what builds, log the
     touch as DEFERRED here, and keep the four items pending and uncounted. They do not become
     "limitation" entries.
- Why: The text is not silent. 16.1 covers any attempt "in any way", and the Definitions' "Stoppage of
  play" includes a "time-out", so 15.9's "initiates a stoppage incorrectly" covers a refused time-out
  literally. D2 therefore does not apply, and (c) would leave transcribable text out (convention 1,
  S1). The standing answer QP1-6 comes before D1–D8 and gives 16.1's stop rule to Calls ("Infractions
  owns only remedies"). 15.9.1 / 15.9.2 are already Calls Core (COVERAGE rows). P7's scope (15.1–15.3,
  17, 18) does not include them, so (b) would defer the rule to a module that does not own it. On
  "equipment": the Definitions do not list equipment among the causes of a stoppage. So there are two
  readings of whether 15.9 applies, and under D1 the 15.9 route is encoded. The other reading adds no
  clause; it is logged as ambiguous wording only if a witness depends on it.
- Affects: `Calls.alphabet` (CallsStage.lean), `SlotKind` (+1 value), `SlotKind.isAttempt`, a new
  `Calls.Core` 16.1 clause on `timeOut _` / `equipmentFix`, COVERAGE row 16.1 (new constructor name),
  REPORT.md's Calls alphabet, and the sibling-merge log (new overlaps with `r_20_3`, `r_20_4`, `r_10_3`).
  GAP-023 and GAP-028 (a) are pending and uncounted. Provisional (D5, depends on DEC-036): any witness
  whose failing step goes through the new `SlotKind` value.
- Addendum (2026-12-14, P6 Calls touch review round 2, item B3; rule applied: CLAUDE.md convention 2,
  then D4 (c); AUTO-DECISION for the event shape; H1–H6 checked, none broken: no frozen file is touched
  (H1), and no transcribed rule changes meaning (H4), because the clause only gains the input it reads;
  D1–D3 not applicable): `equipmentFix` becomes `equipmentFix (r : Role)`, option (a).
  Question: 15.9.3: "The stall count resumes as if an accepted breach has been caused by the player who
  initiated the stoppage incorrectly." `equipmentFix` carries no role, so on an "equipment" stop attempt
  in live play the Calls slot's `callerTeam` is `none` and 15.9.3 has nothing to compute from. Options:
  (a) add the caller's role to the event; (b) say 15.9.3 has no result on an equipment attempt and list
  that as an encoding limitation, never a gap.
  Why: 10.3 says "Any player may ...". The player who stops play is a fact that the event describes, so
  under convention 2 it is an explicit parameter of the event. It must not be left out and then reported
  as a limitation. The standing answer "roles, not players" fixes the parameter's type as `Role`, as for
  `timeOut (caller : Role)`, and DEC-029 (`substitute r eq`) is the precedent for adding a parameter.
  Option (b) would leave out a result that the text gives (15.9.3 names its subject: "the player who
  initiated the stoppage"). That is against convention 1 and S1, so (b) is rejected on the text, not
  because (a) makes proofs easier. D4 confirms the choice. On (a), both options keep one owner per
  field, because `callerTeam` already exists in the Calls slot. On (b), (a) adds no state field; it
  only enlarges the event alphabet by a bounded `Role`. On (c), (a) is closer to the literal text.
  Conditions:
  1. In the 16.1 non-call attempt clause, `callerTeam e` gives `some (team r)` for `equipmentFix r`,
     exactly as for `timeOut r`. `r_15_9_1`, `r_15_9_2` and StallCount's `r_15_9_3_*` then apply
     unchanged.
  2. Every other consumer ignores the role, and this is stated as a lemma, as with
     `stall_ignores_subEq` (DEC-029): Stoppages' `r_10_3` (dead play: "briefly extend a stoppage"),
     plus the Possession, Field and StallCount alphabets and frames. No guard reads `r` except through
     `callerTeam`.
  3. Every statement, witness, search script and enumeration that mentions `equipmentFix` is re-stated
     over the new event and re-run, and the changes are reported (DEC-029 / DEC-036 condition 4). Known
     sites: Event.lean, CallsStage.lean, CallsWitness.lean, Stop.lean, StopStage.lean, PossStage.lean,
     FieldStage.lean, StallStage.lean, P6Coverage.lean, P6Sync.lean, P6Witness.lean,
     scripts/GlobalSearch6.lean and its two output files. This is a list for the builder; this addendum
     edits none of them.
  4. The D1 reading note in the original entry still stands: "equipment" is not among the
     Definitions' causes of a stoppage. Under the other reading 15.9 does not apply and no clause is
     added. The role parameter does not choose between the two readings.
  Affects: `Ev.equipmentFix` (gains `r : Role`), `callerTeam` / `callerSide` on the new clause,
  `ST.Core.r_10_3` and `g_r_10_3` (pattern only), COVERAGE.md rows 10.3 / 16.1 (constructor names
  unchanged), and REPORT.md's alphabets (`equipmentFix _`). Provisional (D5, depends on DEC-036 and
  this addendum): any witness whose failing step uses the stall-count outcome of 15.9.3 after an
  `equipmentFix r` attempt. Such a witness is never headlined.

## DEC-037: E-P7-1, Infractions emits a same-event `Remedy` signal as a `seq` stage after Stoppages; departure from PLAN §2.2's `par` / `Merge` (AUTO-DECISION)
- Phase: P7    Rule applied: standing answer QP1-6 (ownership) first, then D4 (a), (b); standing answer
  PLAN §8 D1 (sibling merge) checked and kept (see conditions); H1–H6 checked, none broken: no frozen file
  is touched (H1) and no guard changes a transcribed rule (H4); D1–D3 not applicable (an interface
  question, not a reading of the text)
- Question: E-P7-1 (proposals/P7-stepA.md rev. 3, §0.2, §5.2, §5.5, §10). How do Infractions' remedies
  reach the tier-3 consumers (Possession, Score, FieldLoc, StallCount), and how does Infractions sit beside
  its tier-2 siblings StartOfPlay and Stoppages?
- Options considered: (a) a same-event `Remedy` signal (`quiet | fouledGains t | toThrower |
  staysWithReceiver | goalAwarded t | lastNonDisputed | asOffenceViolation | noConsequence b |
  revertToThrower`), Infractions a `seq` stage after Stoppages
  (`seq calls (seq start (seq stop (seq infr (seq pos …))))`), swap proofs both ways with StartOfPlay and
  Stoppages, no `par` / `Merge`; (b) PLAN §2.2 as written: tier 2 as `par` with a symmetric `Merge` of the
  siblings' remedies, which needs StartOfPlay and Stoppages to emit `Remedy` too; (c) the DEC-014 / DEC-030
  pre-state route: consumers read Infractions' pre-state and hold the remedy clauses themselves.
- Decision: (a).
  **Departure from PLAN §2.2, recorded:** PLAN §2.2 makes tier 2 a `par` of the three siblings, each
  producing a `Remedy`, combined by a symmetric `Merge` (`Merge.comm`) that yields both outcomes when two
  are non-quiet. P7 does not build that. Infractions is a `seq` stage after Stoppages. StartOfPlay's output
  stays `Unit` (DEC-014) and Stoppages' stays `Bool` (`granted`, DEC-030), so no two siblings emit a
  `Remedy` and PLAN §8 D1 holds vacuously for same-type outputs. The siblings' remedies (StartOfPlay's
  7.5.1 R-full / R-proc and 7.5.2, Stoppages' 19.1.6, 19.2.3.1, 19.2.3.2) stay realised through the
  pre-state, by consumer clauses that read the sibling's slice.
  Conditions:
  1. Clashes between a sibling's pre-state remedy and an Infractions remedy are made visible by the
     mechanisms of proposal §5.5, never by `Merge` and never by a guard: two results of a consumer on one
     event where both sides have consumer clauses; otherwise a stated theorem that the violated side
     asserts (`stands_19_1_6`, `stands_19_2_3_1`, `fs_restart_kept`, `brick_kept`), whose violation is a
     finding with a path; and for the cross-event pair 19.2.3.2 the two-order comparison, whose difference
     is an order-dependence finding (CLAUDE.md). N25 is a violation of `stands_19_1_6`.
  2. `seq_swap_start_infr`, `seq_swap_infr_start`, `seq_swap_stop_infr`, `seq_swap_infr_stop` are proved
     (`Ignores` both ways). If a swap fails, the order-dependence is a finding, not fixed by reordering.
  3. `remedy_sync` is proved or its counterexamples are findings with paths (DEC-014 / DEC-030 condition).
  4. `stands_19_1_6` is never deferred (proposal §9.3). If a §5.5 theorem for a cross-event pair is
     reduced to a search check under D8, the report says "checked in the search to depth k only" for that
     pair; it never says "no clash".
  5. If a later phase gives a sibling a non-quiet same-event output of the same type as Infractions',
     this entry is re-opened and PLAN §8 D1's merge applies to that pair.
- Why: QP1-6 gives the kind-specific remedies to Infractions ("Infractions owns only remedies"), so its
  Core clauses must decide them. It cannot write the consumers' slices (D4 (a), one owner per field), so a
  signal is the only route that keeps both. Option (c) would move the remedy clauses into the consumers,
  against QP1-6, which comes before D1–D8. Option (b) would add a `Remedy` output to two siblings that have
  no same-event remedy to emit and a `Merge` instance with nothing to merge (D4 (b)). PLAN defaults rank
  below the policy, so the departure is allowed; it is recorded here and must be stated in REPORT.md.
- Affects: `Remedy`, `Infr.out`, `Possession.Input := CallOutcome × Remedy`, `Stall.EnvSig.remedy`,
  FieldLoc / Score inputs, `pipeline₇`, the four swap theorems, `remedy_sync`, `Guarantee_Infr` and its
  edges, the §5.5 theorems, the `*_quiet_agree` lemmas, REPORT.md (pipeline and the departure).
  Provisional (D5, depends on DEC-037): N22, N25, every `remedy_sync` finding and every §5.5 finding.

## DEC-038: E-P7-2 / E-P7-4, the second pending-call slot, the two response readings, and 15.12 as a Textual row limited to its own scope with a call-time encoding of breach time (AUTO-DECISION for the shape and the encodings only)
- Phase: P7    Rule applied: D1 for which call a response answers (both readings in Core) and for 15.12's
  "before play stops" in dead play that is not a stoppage (part 4); CLAUDE.md (precedence never in Core or
  in the event semantics) for 15.12; D4 (a)–(c) for the slot shape and for the breach-time encoding.
  Standing answers applied: Q5 (two slots from P7), Q8 (time is event order, no clock), Q9 ("same play").
  H1–H6 checked, none broken. D3 is not invoked: the readings need no incompatible types.
- Question: E-P7-2: how is the second pending call represented, and which call does `respond r` answer
  when two are pending? E-P7-4: how is 15.12 ("If multiple breaches occur on the same play or before play
  stops, the outcomes should be resolved in reverse sequence (latest breach first, earliest breach last)")
  encoded, given that the model has no breach time, only call order? Review additions: which Calls
  statuses count as "not stopped", and how breaches called in dead play that is not a stoppage (8.1.1,
  8.1.2, 8.1.4) are treated.
- Options considered: shape: (a) `slot` (earlier) + `slot2` (later) in Calls, no new event, a slot index
  on response constructors, a new outcome `resolvedUnder`; (b) a stack where `respond` answers only the
  top call (decides 15.12 in Core; rejected by the reviewer in round 1); (c) a new `respondSecond` event
  (more events, every consumer touched, still needs both readings). 15.12: (i) Textual row over the two
  Core instances; (ii) order in the event semantics (rejected, as (b)); (iii) D3 type choice (withdrawn in
  rev. 2). Breach time: (x) breach order = call order and "before play stops" read from the status at the
  call; (y) a breach-time parameter on each call (new event values for every call).
- Decision: shape (a), 15.12 (i), breach time (x), with the following parts.
  1. **Two response readings (D1, not AUTO).** With two calls pending, `respond r` carries no target, so
     every response constructor fires once per index: `top` (the later call; outcome `resolved`) and
     `under` (the earlier call; outcome `resolvedUnder`). Both are Core. Calls' determinism fails visibly on
     every such step. On a one-slot state only `top` exists (the P6 behaviour, `calls_oneSlot_agree`).
     The two readings are a D1 pair: they are built or deferred together (proposal §9.3).
  2. **15.12 is a Textual precedence row, limited to its own scope.** `P7Prec.row_15_12` ranks the
     `top`-answering instance of a response over the `under`-answering instance of the same response on
     the same step, and only when both pending records have a breach kind (`CallType.fine? ≠ none`:
     foul, infraction, violation, 15.1–15.3) and either (same play) both records carry the same non-`none`
     `play` (Calls' `throwInvolved` at the call, Q9) or (before play stops) both records have
     `beforeStop = true` (part 3). Quotation: 15.12 as above. Every other two-call pair is ranked by
     nothing under every layer (N30, part 5). The row is never a guard and never part of the event
     semantics.
  3. **Breach-time encoding (AUTO, D4 (b), (c)).** The row's "latest breach" is the later call (Q8: time
     is event order). "Before play stops" is read at each call and recorded per record as `beforeStop`.
     Every verdict resting on the row names its weakest layer "Textual (with the Q8 breach-time
     encoding)". **Statuses:** `beforeStop` can be true only when Calls' status at the call is `clear`,
     `continuing` or `awaitPlayOn`. `continuing` is not stopped by text (16.2 "play continues until
     possession has been established"; 19.1.6). `awaitPlayOn` is not stopped by text (16.2.4.1 "Play can
     continue without a stoppage if ... 'Play on'": no stoppage has occurred yet). `stopped` gives
     `beforeStop = false`.
  4. **Dead play that is not a stoppage (D1).** Calls' `clear` also covers dead play under 8.1.1 (before
     the pull is released), 8.1.2 (carrying the disc to the pivot) and 8.1.4 (disc on the ground). These
     are not a "Stoppage of play" (Definitions: "Any halting of play due to a foul, violation, discussion,
     contested call, injury or time-out, that requires a check to restart play"), but play is "dead" (8.1)
     and not "live" (8.2). The proposal does not settle this. Two readings: R-pre, play has not stopped,
     so a breach called then is "before play stops"; R-live, "before play stops" presupposes running
     (live) play, so it is not. Core is unaffected (both response instances exist anyway). The row ranks
     only where both readings put the pair in 15.12's scope, which keeps both results visible wherever the
     readings differ:
     `beforeStop := (status ∈ {clear, continuing, awaitPlayOn}) ∧ ¬(dead_8_1_1 ∨ dead_8_1_2 ∨ dead_8_1_4)`,
     read from the pre-state view at the call (the `Live.lean` predicates; Infractions' view gains a
     read-only projection if it lacks them, no new slice field). The same-play branch is independent of
     this (Q9 decides it). A pair that is in scope only under R-pre is unranked, has two results under
     every layer, and is in N30 (b) as ambiguous wording of 15.12. This narrows the proposal's §3.2
     comment ("Calls' status was not `stopped`"); Step B builds this definition.
  5. **N30 is split into two subsets.**
     - **N30 (a), outside 15.12 by its text:** at least one of the two pending calls is not a breach
       (15.1–15.3 define fouls, infractions, violations): an injury (19.1), technical (19.2) or spirit
       (1.7.4) call, a `discuss` (15.7), or the DEC-036 attempt slot (a time-out is not a breach; the
       Definitions list it beside foul and violation as a cause of a stoppage). Witnesses `wN30_attempt`
       (note-3 path; also provisional on DEC-036), `wN30_injury`. Candidate (missing case: nothing says
       which is resolved first); a gap only with a global witness (D7).
     - **N30 (b), excluded only by the encoding:** both calls are breaches, and the row does not apply
       only because of what is recorded at the call: `beforeStop = false` on a record (called while
       `stopped`, or in dead play under part 4), or different / `none` `play`, where the breach itself may
       have occurred on the same play or before play stopped (delayed calls 17.8.1.1, 18.3.1.1; a 16.2.3
       breach that "occurs when the disc is in the air"). Witness `wN30_diffPlay` and any of its kind.
       **Provisional (D5, depends on DEC-038). Not counted as a gap, and not headlined, until a refutation
       pass addresses the call-time encoding of breach time (and, for dead-play pairs, part 4's two
       readings) on that witness, and the rules-reviewer approves.**
  6. **Same-play check (condition).** `play` is a throw kind, not a throw identity. Step B proves (decided
     lemma on reachable states) that two pending records with equal non-`none` `play` belong to the same
     release, or lists the pairs where they do not. Such pairs are not ranked by the same-play branch;
     they fall to the before-stop branch or to N30 (b).
- Why: the event does not say which call is answered and 15.12 only says the order "should" be reverse,
  so both answers are readings and D1 requires both in Core; CLAUDE.md puts precedence only in a layer,
  and 15.12 is quoted, so the layer is Textual, limited to the text's own condition ("multiple breaches",
  "on the same play or before play stops"). For the shape, D4: (a) Calls stays the only owner of the
  slots; (b) no new event (the existing uses of `respond` keep their meaning on one-slot states) and one
  Bool per record for the encoding, against (y)'s new event values; (c) players answer one call at a
  time. Part 4 is D1, which comes before D4: two readings of "before play stops" exist, so the row must not
  pick one; ranking only where both agree is the D1 outcome for a precedence layer (Core keeps both
  instances in every case).
- Affects: `CallsSlice.slot2`, `Inv_slots`, `SlotIx`, `slotAt`, `push`, `popAt`, `depth`, `admits2`,
  the restated call-opening / response / continuation constructors, `CallOutcome.resolvedUnder`,
  `resolvedAt?`, `under_needs_two`, `calls_oneSlot_agree`, `Infr.Rec.beforeStop`, `Infr.Rec.play`,
  `P7Prec.row_15_12`, `layers_acyclic₇`, COVERAGE row 15.12, the §4.4 restated statements, witnesses
  `w_twoReadings`, `w_15_12_row`. Provisional (D5, depends on DEC-038): N6, N18 (shape part), N21, N27,
  N29, N30 (b) (as above), every witness with two calls pending, and every verdict whose weakest layer is
  "Textual (with the Q8 breach-time encoding)". N30 (a) depends on DEC-038 only through the shape.

## DEC-039: E-P7-3, turnover and goal calls never take the second slot; N18, N19, N21 and single-record (L33-type) items are limitations only (AUTO-DECISION)
- Phase: P7    Rule applied: D4 (b), (c); H1–H6 checked, none broken (H5: A21 was an artefact class, not a
  gap; nothing is deleted); D1–D3 not applicable (which calls may share a slot is a modelling bound, not a
  reading)
- Question: E-P7-3. Which calls may open slot 2? And how are the items that follow from the slot bound and
  from the call-time encoding reported?
- Options considered: (a) every call that opens a slot today may open slot 2; (b) every such call except
  turnover calls and goal calls (`discuss`, 15.7, still opens none).
- Decision: (b). The following are **reported only as limitations** in REPORT.md (listed with the
  limitation witnesses), never as candidates or gaps:
  - N18: a third call while two are pending (class A21-2, Q5);
  - N19: a turnover or goal call while another call is pending (class A21, e.g. a stall-out call during a
    pending fast-count infraction), `w_A21_turnover`;
  - N21: a delayed call of an earlier breach (17.8.1.1, 18.3.1.1) or a 16.2.3 breach called after a later
    call: both orders are in Core, and the 15.12 row, ordering by call time, ranks the instance 15.12 would
    put second. This is a limitation of DEC-038's breach-time encoding, stated with the row; whether it
    shows a rule gap is not claimed;
  - L33-type items: single-record / single-snapshot bounds (Stoppages' single injury record, L33;
    FieldLoc's single 13.7 call snapshot with a receiving foul in slot 2 over a slot-1 turnover call,
    E-P7-14 (iii); Possession's single `pcall`).
- Why: (a) would need a second Possession `pcall` and a second FieldLoc 13.7 snapshot (D4 (b)). (b) is
  also closer to the text (D4 (c)): 15.12 speaks of "breaches", and Def. "Turnover" says "A turnover is not
  considered a violation". The excluded cases are bounds of the model, so they are limitations.
- Affects: `admits2`, `r_13_3_call`, `r_13_2_stop`, `r_14_2_call` (keep `s.slot = none`),
  `CallsEnv.assumeB` / `meaninglessB` (A21 restated), `tw_A21_2`, `w_A21_turnover`, `wN21`, REPORT.md
  limitations list. Provisional (D5, depends on DEC-039): any verdict whose path would need a turnover or
  goal call in slot 2.

## DEC-040: E-P7-6, remedy judgments are parameters of the foul call (`FoulKind` restructure) (AUTO-DECISION)
- Phase: P7    Rule applied: CLAUDE.md convention 2 (judgments are inputs), then D4 (c); DEC-027 precedent;
  H1–H6 checked, none broken; D1–D3 not applicable
- Question: E-P7-6. How do "would have been a goal" (17.3.2, 17.5.2), the force-out ground (17.5.1.1 /
  17.5.1.2), "whichever is applicable" (17.4.1), "the most relevant foul" (17.1.1) and simultaneous contact
  (17.9.2) reach the model?
- Options considered: (a) parameters of the foul kind on the `call` event (`strip (wouldBeGoal)`,
  `forceOut (g)`, `blocking (asReceiving)`, `dangerous (as : DangerAs)` with `noneRelevant`, new
  `simultaneous`); (b) separate judgment events after the call; (c) inferring them from state.
- Decision: (a). `CallType` 45 → 59 values, events 1,207 → 1,543. Calls ignores the parameters
  (`calls_ignores_foulParams`; StallCount likewise, `stall_ignores_foulParams`).
- Why: each is a judgment, so an input (convention 2); (c) would let the model decide it. It is a fact
  about the breach, known when it is called (DEC-027 put the injury cause on the call for the same
  reason), so (a) is closest to the text (D4 (c)); (b) adds events with their own ordering.
- Affects: `ForceOutGround`, `DangerAs`, `FoulKind`, `CallType.all` / `all_length`, `FoulKind.treatedAs`,
  `isReceivingClass`, `StallClass.ofCallType`, `FoulKind.toP6`, every P1–P6 statement over call values.
  Provisional (D5, depends on DEC-040): N1, N2, N20, and every witness whose failing step uses a new foul
  value's parameter.

## DEC-041: E-P7-9, 17.9.1's memory `accFoul : Option Team`; "same play" by Q9 (AUTO-DECISION for the field)
- Phase: P7    Rule applied: standing answer Q9 for "same play"; D4 (a), (b) for the field; H1–H6 checked,
  none broken; D1 also applies to "the last non-disputed thrower" (E-P7-8, not AUTO, both Q3 values)
- Question: E-P7-9. How does 17.9.1 ("offsetting fouls ... on the same play") know that a foul by the other
  team was accepted, and what is "the same play"?
- Options considered: (a) Infractions keeps `accFoul : Option Team`, set when a foul is accepted while the
  other call is still pending, and 17.9.1 fires at the second acceptance; same play = both records carry
  the same non-`none` `throwInvolved` (Q9), subject to DEC-038 part 6; (b) a per-record history in Calls.
- Decision: (a).
- Why: Q9 fixes "same play". The field is a fact about the calls' history, and Infractions owns the fine
  kinds (D4 (a)); one `Option Team` is the least state (D4 (b)).
- Affects: `Infr.Slice.accFoul`, `Infr.Core.r_17_9_1`, `fact_resolvedQuiet`. Provisional (D5, depends on
  DEC-041): N5, `gap011_P7_two`, `w_17_9_1`.

## DEC-042: E-P7-11 (field only), StallCount's `thrResolved : Bool` for 9.5.5.1's thrower-first order (AUTO-DECISION)
- Phase: P7    Rule applied: D4 (a), (b) for the field; the readings of 9.5.5.1 (narrow / wide, both
  orders) are D1 and not part of this entry; H1–H6 checked, none broken
- Question: E-P7-11. When the call involving the thrower is resolved before the receiving breach, how does
  StallCount know this at the receiving breach's resolution, so that `r_9_5_5_1_after` can keep the
  thrower call's count?
- Options considered: (a) a StallCount `Bool` `thrResolved`; (b) reading Calls' or Infractions' history
  through a view.
- Decision: (a). Set by the thrower call's resolution while the receiving-breach snapshot is pending.
  Reset to `false` when that snapshot is popped (by `r_9_5_5_1_after` or any other clause popping it), at
  the check-in, and by `r_4_5`. `stall_oneSlot_agree` has `thrResolved = false` among its hypotheses.
- Why: StallCount owns its snapshots (D4 (a)); one Bool is the least state (D4 (b)); (b) would need a
  history field in another module only for StallCount.
- Affects: `Stall.Slice.thrResolved`, `Stall.Core.r_9_5_5_1_after`, `restart`, `stall_oneSlot_agree`.
  Provisional (D5, depends on DEC-042): N27, `wN27`, `wN27_claim`.

## DEC-043: E-P7-13, Infractions records the per-call facts (`passAtt`, `passRes`, `beforeStop`, `play`, the travel window) (AUTO-DECISION)
- Phase: P7    Rule applied: D4 (a), (b); H1–H6 checked, none broken; D1–D3 not applicable
- Question: E-P7-13. Who records the facts that 18.1.5, 18.1.2.1, 18.2.6, 17.9.1 and 15.12 read: a pass
  attempted with the call pending, its result, whether play had stopped at the call, the play the call
  belongs to, the 18.2.6 travel window?
- Options considered: (a) Infractions, per record (`passAtt`, `passRes`, `beforeStop`, `play`) plus
  `travelOpen` / `travelCompleted`, set from Possession's and Calls' pre-state views on `pass`,
  `possessionEstablished`, `discDown`, `pivotEstablished` and at the call; (b) Possession's `pcall`
  extended; (c) Calls' slots extended.
- Decision: (a). `beforeStop` is defined by DEC-038 parts 3 and 4; `play` is Calls' `throwInvolved` at the
  call (Q9, DEC-038 part 6).
- Why: these are facts about pending calls, whose fine kinds Infractions owns (D4 (a)); (b) would make
  `pcall` a second record of the same calls, and (c) would put remedy facts into Calls, against QP1-6's
  split. (a) adds a few Bools per record (D4 (b)).
- Affects: `Infr.Rec` (`passAtt`, `passRes`, `beforeStop`, `play`), `travelOpen`, `travelCompleted`,
  `fact_kindMade`, `fact_passAttempted`, `fact_passResult`, `r_18_2_5_1`. Provisional (D5, depends on
  DEC-043): N11, N12, N13, `w_18_1_2_1`, `w_18_1_5`, `w_18_2_6`; for `beforeStop` and `play`, also
  DEC-038's provisional list.

## DEC-044: E-P7-14, re-targeting the call snapshots: `PCall.receiving` to Infractions, StallCount's `cls` kept (AUTO-DECISION)
- Phase: P7    Rule applied: D4 (a), (b); H1–H6 checked, none broken; D1–D3 not applicable
- Question: E-P7-14. P2 (E-2) and P3 (E-P3-7) planned to remove StallCount's `cls` and re-target
  Possession's `pcall` receiving part at P7. What is done?
- Options considered: (a) Possession drops `PCall.receiving` and reads the answered call's fine kind from
  Infractions' view (`receivingFoulTop`), `fact_callMade` only for slot-1 calls; StallCount keeps `cls`
  (it also holds `stallOut`, `timeOut`, which Infractions does not own), gains `offsetting` and a second
  snapshot `pending2`; FieldLoc's 13.7.5 snapshot also fires on receiving-class fouls, its single
  `callSnap` a limitation; (b) remove `cls` as planned, with a view for the non-breach classes.
- Decision: (a). P2's plan for `cls` is not carried out, and this is reported.
- Why: once Infractions stores the fine kind, Possession's copy is a second owner (D4 (a)); for `cls`,
  (b) would add a view and still keep a field for the classes Infractions does not own (D4 (b)).
- Affects: `PCall`, `Pos.Core.r_13_2_1`, `Pos.Core.fact_callMade`, `pos_quiet_agree`, `overlap_transfer`,
  `PossOverlapRows12` / `13`, `Stall.Slice.pending2`, `StallClass.offsetting`, `g_r_13_7_5_call`.
  Provisional (D5, depends on DEC-044): the Δ⁻-pcall class of R7-2, every 13.2.1 witness, the FieldLoc
  single-snapshot limitation (DEC-039).

## DEC-045: E-P7-15, P6 review note 1 is a modelling artefact; `Stall.Core.fact_attemptMade` (AUTO-DECISION for the shape)
- Phase: P7    Rule applied: CLAUDE.md convention 1 (no rule changes), then D4 (a); H1–H6 checked, none
  broken (H5: `wAttemptClose` was never counted under GAP-009, so nothing is deleted or reclassified);
  D1–D3 not applicable
- Question: E-P7-15. StallCount has no result on 15.9 after a refused stop attempt (`wAttemptClose`):
  gap or artefact?
- Options considered: (a) artefact: no snapshot is taken for a non-granted attempt; add a `fact_`
  snapshot (class `other`) on Calls' `made .attempt _ true` when Stoppages did not grant a time-out;
  (b) count it under GAP-009.
- Decision: (a). The residue (9.6.1 "prior to the call" when the stoppage is not a "Call") is S9 on
  15.9.3, candidate N23, provisional on DEC-036. The `wAttemptClose` doc comment's GAP-009 citation is
  corrected in Step B.
- Why: the missing result comes from a missing snapshot, not from the text: 15.9.3's 9.5.1 branch needs
  no number and its 9.5.2 branch has a referent under the reading P2 already encodes; a `fact_` snapshot is
  9.6.1 / 15.9.3 bookkeeping, not a rule (convention 1). StallCount owns its snapshots (D4 (a)).
- Affects: `Stall.Core.fact_attemptMade`, `wAttemptClose_P7`, the Δ-snap class of R7-1 / Δ⁻-snap of R7-2.
  Provisional (D5, depends on DEC-045 and DEC-036): `wAttemptClose_P7`, N23.

## DEC-046: E-P7-16, 17.2.2's count sentence is TYPE/CONST, with the P4 limitation (AUTO-DECISION)
- Phase: P7    Rule applied: D4 (b); H1–H6 checked, none broken; D1–D3 not applicable
- Question: E-P7-16. "If, after the check, 14.3 applies, the stall count can not be started until a pivot
  point is established at the nearest location on the goal line" (17.2.2): a StallCount guard or a
  constant?
- Options considered: (a) TYPE/CONST `Infr.countBlocked_17_2_2` plus the existing P4 limitation
  (StallCount reads no FieldLoc field); (b) a conjunct in `mayCount` for 17.2.2 alone.
- Decision: (a).
- Why: (b) would link StallCount to the pivot for 17.2.2 only, while 9.3.1, 9.3.2 and 8.5.2.1 are not
  linked either (P4 limitation); (a) adds no state (D4 (b)) and keeps the treatment uniform. The
  limitation is stated in REPORT.md.
- Affects: `Infr.countBlocked_17_2_2`, COVERAGE row 17.2.2 (note). Provisional: none (no witness rests on
  it; listed as a limitation).

## DEC-047: E-P7-19, 2.7's caller in `Calls.entitled` as a judgment (AUTO-DECISION)
- Phase: P7    Rule applied: CLAUDE.md convention 2, then D4 (c); H1–H6 checked, none broken; D1–D3 not
  applicable
- Question: E-P7-19. 2.7: "any obstructed player or thrower in possession may call 'Violation'". How is
  the caller's entitlement encoded?
- Options considered: (a) `Calls.entitled` gains `violation obstruction` with `.judgment` for any role
  (whether the player was obstructed is a judgment); (b) restrict to the thrower in possession.
- Decision: (a). A22's "no consequence for a non-entitled call" is unchanged.
- Why: whether a player was obstructed is a judgment, so an input (convention 2); (b) drops "any
  obstructed player" (D4 (c)).
- Affects: `Calls.entitled` (a Calls touch), COVERAGE row 2.7. Provisional (D5, depends on DEC-047): N15
  (the 2.7 part).
