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
