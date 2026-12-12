# GAPS

Gaps, contradictions and ambiguities in the WFDF Rules of Ultimate 2025-2028
(`refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`), found by formalisation.
Quotations are verbatim from that PDF.

## Section 9 (stall count): 11 gaps, 2 observations

| Type | Gaps | Strength |
|---|---|---|
| Real conflicts: rules apply and disagree | GAP-006 (three-way), GAP-011, GAP-010 | strong, strong, moderate |
| Ambiguous wording: the text admits two readings | GAP-007, GAP-012 | moderate, moderate |
| Missing cases: the text gives no answer | GAP-003, GAP-008, GAP-009, GAP-005, GAP-013 | strong, strong, strong, weak, weak |
| Unstated assumption | GAP-002 | weak |
| Observations (not counted) | GAP-001, GAP-004 | — |

Strength reflects the independent review (below): **strong** = no textual counter-argument
succeeds; **moderate** = a plausible reading resolves it, but the text does not state that
reading; **weak** = narrow residue, or a sensible default the text nearly states.

Each gap except GAP-013 has one minimal counterexample, a compiled Lean theorem
`gapNNN_*` in `UltimateLEAN/StallCount.lean`, on a state **proved reachable** from the start
of play by an explicit path (`reachable_path ... (by decide)`). GAP-013 was found by reading
and is outside what the model can represent.

### Method

- `Core` holds the transcribed rule clauses (one constructor per clause). `Frame` holds
  three "nothing changes" defaults, kept separate and switched by a flag:
  `Rules frames s e s' := Core s e s' ∨ (frames ∧ Frame s e s')`.
  `rules_iff : Rules frames s e s' ↔ s' ∈ candidates frames s e` is proved.
- `Reachable frames s`: reachable from `start` (pull landed, pivot not yet established)
  through `Rules`. `Total frames` and `Deterministic frames` quantify over reachable states
  only. `not_total` and `not_deterministic` are proved for **both** settings of `frames`.
- `scripts/Search.lean` does a BFS over all reachable states (456 of the 1056 in the type)
  and checks every event, with frames on and off; every failure falls into a named family
  (gap, observation, artefact or frame case), none unclassified.
  Output: `scripts/search-output.txt`. Run with `lake build search && ./.lake/build/bin/search`.
- An independent reviewer (a fresh agent that saw only `refs/` and this file, not the Lean
  code) tried to refute each entry from the rule text. Its strongest counter-argument is
  quoted in each entry. It confirmed every quotation in this file word for word. A second
  review of the same kind covered GAP-011 and GAP-012 (added after the first) and suggested
  GAP-013.

### What the filters showed

- **Reachability removed no gap.** Every family below occurs in reachable states.
- **Two modelling artefacts** (not gaps):
  - *Counting after "ten".* Reaching "ten" stops play (`r_13_2_2`, transcribing 13.2's
    "results in a stoppage of play"). It stays reachable by one path only: "ten" → stoppage
    → check *with no stall-out call at all* (`art_after_ten_reach`), which 13.3 forbids
    ("they must make the appropriate call immediately"). Calls and checks are independent
    inputs in the model; removing the path needs a "call pending" field.
  - *Retracting offsetting fouls.* Offsetting fouls are two calls; the model has one event,
    so a retraction has no single caller (`art_offsetting_retracted`).
- **The frame defaults cover up exactly three reachable situations**, none of them a gap or
  observation (`frame_covers_*`): establishing a pivot when none is required, a delay
  warning outside 8.5, a check when play is not stopped.
- `fact_markerReturns` / `fact_positioning` stay in `Core`: they set the positional fact the
  event describes (9.3.2 / 9.3.3), not a no-op.

Other modelling choices:
- A pick is not encoded as anyone's breach (see GAP-004).
- Calls are modelled as already resolved (`accepted | contested | retracted | noEffect |
  incorrect`); the contest-then-agree lifecycle is not modelled.
- Continuation after a pass (16.2, 18.1.5, 18.2.6, 13.4.2-3, 9.5.5.1) is out of scope; so is
  the change of possession caused by turnover *calls* (the model applies 9.5 to them
  literally).

### Precedence: does "specific overrides general" resolve anything?

Introduction: "Many of these rules are general in nature and cover most situations, however
some rules cover specific situations and override the general case." `Precedence.lean` turns
this into three separately switchable layers of (higher, lower) clause pairs; a clause fires
only if no applicable clause outranks it (`RulesP`).

| Layer | Pairs | Basis |
|---|---|---|
| Textual | 9.5.4 over every other call clause | 16.3 "This rule is not superseded by any other rule." (reading step: "This rule" = 16.3, and 9.5.4 is its stall-count consequence) |
| SpecificText | none | guard inclusion **and** a quotation showing narrower scope. The search finds exactly one strictly nested overlapping pair, and it is encoding-only. |
| SpecificEncoding | 19.3.1 over 9.4 | 19.3.1's guard (`markerSwitch true`) is strictly inside 9.4's (`markerSwitch _`) only because substitution is a flag on a marker change (`r_19_3_1_inside_r_9_4`) |

Results (`Precedence.lean`, `Robustness.lean`, search over states reachable under each
configuration):
- **Acyclic:** every layer and every union of layers is acyclic (`acyclic_*`, via a rank
  function). No cross-layer cycle.
- **No new totality failures:** the totality families are identical under all
  configurations.
- **Determinism still fails under every configuration** (`not_deterministicP`, via GAP-011).

| Gap | none | Textual | +SpecificText | +SpecificEncoding | weakest layer a resolution depends on | Play model (P2, StallCount layers: none / Textual) |
|---|---|---|---|---|---|---|
| GAP-006 substituted marker | stands | stands | stands | **resolved** (19.3.1) | SpecificEncoding; **stands under all layers in encoding B** | stands / stands (`gap006_stands_all`) |
| GAP-011 offsetting fouls | stands | stands | stands | stands | — | deferred to P7 |
| GAP-007 13.4.1 either/or | stands | partly (only the "no effect" case) | partly | partly | Textual | stands / stands at the witness (`gap007_T_stands`); no-effect instances not separately checked |
| GAP-010 check violation | stands | partly (only the "no effect" case) | partly | partly | Textual | stands / stands at the witness (`gap010_T_stands`); no-effect instances not separately checked |
| GAP-012 injury time-out | stands | partly (only the "no effect" case) | partly | partly | Textual | stands / stands at the witness (`gap012_T_stands`); no-effect instances not separately checked |
| GAP-003, 008, 009, 005 (missing) | stands | stands | stands | stands | — (precedence only removes options) | stands / stands (no result; frame cover under `full` only) |
| GAP-013 (missing, reading only) | not modelled | | | | — | deferred to P6 |
| GAP-002 (unstated) | stands | stands | stands | stands | — | stands / stands (no result; frame cover under `full` only) |
| GAP-004 residual (observation) | stands | partly (only the "no effect" case) | partly | partly | Textual | stands / partly (`gap004_T_stands`, `textual_noEffect`) |

"partly" = the Textual layer removes only the case where both teams agree the call had no
effect (9.5.4 wins); every accepted / contested / retracted / incorrect instance stands
(`gap007_TSE`, `gap010_TSE`, `gap012_TSE`, `gap004_TSE`; `textual_noEffect_T`).

**Robustness (GAP-006).** The main model encodes substitution as
`markerSwitch (bySubstitution : Bool)`. Re-encoding substitution as its own event for any role
(19.3.1's own scope, "Substitute players ..."), with 9.4 applying to any change of marker,
makes the two guards incomparable: a substituted thrower is 19.3.1-only, a plain marker change
is 9.4-only (`Robustness.incomparableB`). No Specific* pair is then admissible, so the verdict
changes from "resolved under SpecificEncoding" to "stands under every layer"
(`gap006_verdict_changes`). The only resolution the specificity principle produced is an
artefact of the event encoding.

**P2 (full model, 2026-12-12): frame cover.** Under `full` mode, StallCount's situational frame
("no clause applies, so the count is unchanged") gives a result for the failing steps of
GAP-001, 002, 003, 005, 008 (a) and 009, so the P2 composite has a result there; the Core
relation has none (`NoResultWitness.noCore`, `frameCovers`). The legacy frames covered none of
these. This is a consequence of the frame convention (PLAN §4.5); it changes no gap's Type or
Strength. The "Play model" column above uses the StallCount layers of
`Play/StallPrecedence.lean` (Textual: 9.5.4 over every other resolution clause; no Specific*
pairs).

---

## Real conflicts

### GAP-006: Substituted marker: restart at one (9.4), take on the count (19.3.1), or max six (9.5.5)?

- Rules involved: 9.4, 19.3.1, 9.5.5, Definitions ("Call")
- Type: contradiction (three-way)
- Strength: strong
- Situation: At "Stalling five", the marker is injured (not by an opponent) and play stops;
  the marker is substituted.
- What the text says: 9.4: "If ... a different player becomes the marker, the stall count
  must be restarted at “Stalling one (1)”." 19.3.1: "Substitute players take on the full
  state (location, possession, stall count etc) of the player they are substituting and may
  make a call on their behalf." Definitions, "Call": "A clearly communicated statement that a
  foul, infraction, violation, turnover or injury has occurred." So the injury stoppage is a
  call, and 9.5.5 "After all other calls, including “pick”, the stall count restarts at
  maximum six (6)" applies. Three candidate answers: "one" (9.4); "six" (9.5.5); "five", the
  count the substituted player had, if 19.3.1 is read as freezing it.
- Reviewer's strongest counter-argument: by the Introduction ("some rules cover specific
  situations and override the general case"), 19.3.1 is specific and overrides 9.4. Why it
  fails: 20.3.6 ("if the marker has been switched, the stall count restarts at “Stalling one
  (1)”") shows the authors treat a change of marker as a reset, and each rule is specific
  along a different axis (substitution vs change of marker), so specificity does not rank
  them.
- Lean evidence (reachable, frames on and off): `gap006_substitute_marker`: path
  `counted 5 ++ [injury call]` (9.5.5 sets the restart to six), then `markerSwitch true` has
  two successors: "one" (9.4) and "six" (19.3.1 keeping the current state). The "freeze at
  five" reading is not a separate constructor, since 9.5.5 has already applied in the model.
  `not_deterministic` uses this witness.
- Possible resolutions: (a) 19.3.1 overrides 9.4 (then: does it also override 9.5.5?);
  (b) 9.4 applies to substitutions too; (c) clarify in 19.3.1 which "stall count" is taken
  on.
- P2 (full model, 2026-12-12): persists, **verdict change (reported, not a reclassification)**. `UltimateLEAN.Play.P2.gap006`: path `counted 5 ++ [call injury marker, respond accept]` (α = `sInjured`, `p006_alpha`), then `substitute marker`: "one" (`r_9_4_sub`) vs "six" (`r_19_3_1`). Per mode: alphabet fails; full fails. The Play model uses encoding B (substitution is its own event, PLAN §8), so the gap **stands under every StallCount layer** (`gap006_stands_all`, `gap006_encodings`); legacy encoding A stays resolved under TSE. Also the witness of `not_det2_full` / `not_det2_alphabet`.
- P2 refutation pass (2026-12-12, proposals/P2-refutation.md; verdicts not applied as reclassifications, D6; Type and Strength unchanged): **stands**. 19.3.1 vs 20.3.6: the scopes cross (any role vs any cause), so "stands under every layer" is textually sound.
- P4 (Field, 2026-12-12; candidate harness from the stand-in `start₄`, D7): **persists**, with the `AfterGoal` layer on and off (`gap006_P4`, `Play/PlayGaps4.lean`). In the model, StallCount reads no FieldLoc / Score field (`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot, and this link is not yet modelled (known limitation, REPORT.md).

### GAP-011: Offsetting fouls are accepted breaches by both teams

- Rules involved: 17.9.1, 17.9.2, 9.5.1, 9.5.2, 15.12, 16.2.4.1
- Type: contradiction
- Strength: strong (independent review: stands)
- Situation: The thrower releases a pass at "Stalling five". While the disc is in the air, a
  receiver and their defender each call a foul on the other (or collide while both make a
  play on the disc, 17.9.2). Both fouls are accepted, and the disc goes back to the thrower.
  What count does the thrower restart at?
- What the text says: 17.9.1: "If accepted fouls are called by offensive and defensive
  players on the same play, these are offsetting fouls, and the disc must be returned to the
  last non-disputed thrower." 17.9.2: "If there is non-minor contact that is caused by two or
  more opposing players moving towards a single point simultaneously, this must be treated
  as offsetting fouls." 9.5.1: "After an accepted breach by the defence the stall count
  restarts at “Stalling one (1)”." 9.5.2: "After an accepted breach by the offence the stall
  count restarts at maximum nine (9)." Both apply; 17.9.1 settles possession only.
- Reviewer's strongest counter-arguments: (1) against the earlier thrower/marker scenario
  (now replaced): contact between thrower and marker before the release is a Defensive
  Throwing Foul, 17.6.1.2 ("there is non-minor contact resulting from the thrower and the
  defender both vying for the same unoccupied position, prior to the thrower releasing the
  pass"), so 17.9.2 does not reach it. (2) For fouls in sequence on the same play, 15.12
  orders them: "If multiple breaches occur on the same play or before play stops, the
  outcomes should be resolved in reverse sequence (latest breach first, earliest breach
  last)." Why they do not settle it: (1) only removed the example; the receiver/defender case
  above is clean. (2) applying 9.5.2 then 9.5.1 gives "one", the other order leaves 9.6.1's x
  undefined, and 15.12 is silent when the contact is simultaneous (17.9.2). "Offsetting" might
  be read as cancelling (both fouls void, so 9.5.5 "all other calls", max six), but 17.9 does
  not say so, and that would be a third answer.
- Lean evidence (reachable, frames on and off): `gap011_offsetting`: path `counted 5` (the
  thrower's count when the pass was released; 9.6.1's x is the last number before the call),
  event `call offsettingFouls accepted` has two successors, "one" (9.5.1) and "six" (9.5.2).
  The pass in flight is not itself modelled. Stands under every precedence configuration
  (`gap011_TSE`, `not_deterministicP`).
- Related (reading): 16.2.4.1 ("If the team that called the foul or violation gains or
  retains possession as a result of the pass, the play stands.") presupposes one calling team;
  with offsetting fouls both teams called.
- Possible resolutions: (a) offsetting fouls restart at "Stalling one" (defence breach
  dominates); (b) max nine; (c) treat as an "other call" (max six); state it in 17.9 or 9.5.
- P2 (full model, 2026-12-12): witness deferred to P7 (two pending calls; the real scenario is both fouls while the pass is in the air). The legacy witness `gap011_offsetting` stands unchanged.

### GAP-010: A check violation that is also an accepted breach (or agreed no effect, etc.)

- Rules involved: 9.5.5.2, 9.5.1, 9.5.2, 9.5.4, 15.9.3, 15.11, 10.7
- Type: contradiction
- Strength: moderate
- Situation: After a restart, the marker has said "six"; the defence calls a check violation
  because an offensive player was moving before the check (10.7.3), and the offence accepts.
- What the text says: 9.5.5.2: "If there is a violation called related to The Check
  (Section 10.), the stall count resumes at the same count that was determined prior to
  that violation." 9.5.2: "After an accepted breach by the offence the stall count restarts
  at maximum nine (9)." 9.5.5.2 is introduced by "However:" under 9.5.5, so it clearly
  overrides 9.5.5 (the model encodes this), but nothing says it overrides 9.5.1/9.5.2/9.5.4
  or 15.9.3/15.11.
- Reviewer's strongest counter-argument: specific overrides general (Introduction): check
  violations are a subset of 9.5.2's "accepted breach by the offence", and 10.7.5 gives them
  their own possession rule too. Why it only partly succeeds: the subset argument is strong,
  but nesting 9.5.5.2 under 9.5.5's "However:" is textual evidence that its scope is limited
  to 9.5.5, and the Introduction gives no ranking method.
- Lean evidence (reachable, frames on and off): `gap010_check_violation`: path
  `pathCheckViolation` (at "seven" an offensive foul is contested, restart at six, check,
  marker says "six"), then an accepted check violation by the offence has two successors:
  "seven" (9.5.2) and "same count" (9.5.5.2). If the violation is called *before* the marker
  says anything after the check, 9.5.2 has no x (GAP-003) and only 9.5.5.2 applies.
- Possible resolutions: (a) 9.5.5.2 applies to every check violation; (b) only to those not
  covered by 9.5.1-9.5.4; (c) move 9.5.5.2 out of 9.5.5 to make its scope explicit.
- P2 (full model, 2026-12-12): persists. `UltimateLEAN.Play.P2.gap010`: path `counted 7 ++ [call (foul receiving) marker, respond contest, respond (cannotAgree current), check defenderTouch true, utter, call (violation check) marker]` (α = `sLive (uttered 6)`), then `respond accept`: "seven" (9.5.2) vs the snapshot "six" (9.5.5.2). Per mode: alphabet fails; full fails. Stands under Textual (`gap010_T_stands`).
- P2 refutation pass (2026-12-12, proposals/P2-refutation.md; verdicts not applied as reclassifications, D6; Type and Strength unchanged): **stands** (moderate). 9.5.5.2 sits under 9.5.5 "However:", and 9.6 lists only "9.5.2, 9.5.5, or 20.3.6". Side note: a receiving foul by the marker at "seven" in the P2 path is barely plausible under 17.2.1.
- P4 (Field, 2026-12-12; candidate harness from the stand-in `start₄`, D7): **persists**, with the `AfterGoal` layer on and off (`gap010_P4`, `Play/PlayGaps4.lean`). In the model, StallCount reads no FieldLoc / Score field (`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot, and this link is not yet modelled (known limitation, REPORT.md).

---

## Ambiguous wording

### GAP-007: Stall-out with an unanswerable fast count: "either" 9.5.1 "or" 9.5.3

- Rules involved: 13.4.1, 9.5.1, 9.5.3, 15.10
- Type: ambiguous wording
- Strength: moderate
- Situation: The marker counts "...eight-nine-ten" too fast for the thrower to call fast
  count; the stall-out stops play while the thrower still holds the disc.
- What the text says: 13.4.1: "If the thrower still has possession of the disc, but they
  believe a fast count occurred in such a manner that they did not have a reasonable
  opportunity to call fast count before a stall-out, the play is treated as either an
  accepted defensive breach (9.5.1) or a contested stall-out (9.5.3)." No criterion says
  which, or who chooses; the outcomes are "Stalling one" vs "Stalling eight".
- Reviewer's strongest counter-argument: the two options are named by call outcomes
  ("accepted ..." / "contested ..."), and 15.10 defines contesting ("If the player against
  whom the foul, infraction or violation has been called disagrees that it occurred, or does
  not think it is a correct call, they may call “Contest”."), so the natural reading is 9.5.1
  if the defence accepts the fast-count claim, 9.5.3 if it contests. Why it only partly
  succeeds: that criterion is strongly implied by how calls work everywhere else, but
  13.4.1 never states it, and "treated as either" could also mean a choice.
- Lean evidence (reachable, frames on and off): `gap007_either`: path `counted 10` (the
  tenth number is "ten": stall-out, play stops, 13.2.2), event `call (stallOut true)
  contested` has two successors, "one" and "eight".
- Possible resolutions: (a) 9.5.1 if the defence agrees there was a fast count, 9.5.3 if
  not; (b) the thrower chooses; (c) one fixed outcome.
- P2 (full model, 2026-12-12): persists. `UltimateLEAN.Play.P2.gap007`: path `counted 10 ++ [call (turnover stallOut) marker]` (α = `sTen`, `p007_alpha`), then `claimFastCount, respond contest`, then `respond (cannotAgree current)`: "one" vs "eight" (9.5.3 / 13.4.1). Per mode: alphabet fails; full fails. Stands under Textual (`gap007_T_stands`). The legacy artefact "counting after ten" is gone (`art_after_ten_gone`, S4).
- P2 refutation pass (2026-12-12, proposals/P2-refutation.md; verdicts not applied as reclassifications, D6; Type and Strength unchanged): **weakened at the contested witness.** `gap007` (claim contested, no agreement) is weakened (refuter, 9.5.3 "contested stall-out"): 15.10 settles that case as "a contested stall-out (9.5.3)", i.e. eight. New witness: `UltimateLEAN.Play.P2.gap007_accepted` (path `p007 ++ [claimFastCount]`, then `respond accept`): "one" (`r_13_4_1_defBreach`, 9.5.1) vs "eight" (`r_13_4_1_contested`); alphabet fails, full fails.
- P3 (Possession, 2026-12-12; candidate harness from `start₃`, D7): **persists**. `UltimateLEAN.Play.P3.gap007_P3` (contested claim) and `gap007_accepted_P3` (accepted claim: 9.5.1 vs 9.5.3). The first P3 run also reported a 9.4 result on the accepted claim; that was an encoding artefact (13.2 reading (b), `r_13_2_accepted`, fired on the accepted 13.4.1 fast-count claim, which 13.4.1 treats as "an accepted defensive breach (9.5.1) or a contested stall-out (9.5.3)", neither a transfer; refutation addendum in proposals/P3-refutation.md). Since DEC-007 Possession sees the pending claim and has no clause on that acceptance (frame-covered under `full`), so there is no 9.4 result. Provisional (D5, DEC-007).
- P4 (Field, 2026-12-12; candidate harness from the stand-in `start₄`, D7): **persists**, with the `AfterGoal` layer on and off (`gap007_P4`, `gap007_accepted_P4` (no 9.4 result), `Play/PlayGaps4.lean`). In the model, StallCount reads no FieldLoc / Score field (`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot, and this link is not yet modelled (known limitation, REPORT.md).

### GAP-012: What does "charge their own team with a time-out" bring with it?

- Rules involved: 19.1.2, 19.2.1.2, 20.1, 20.3, 20.3.6, 9.5.5, Definitions ("Call",
  "Stoppage of play")
- Type: ambiguous wording
- Strength: moderate (independent review: weakened as a contradiction)
- Situation: At "Stalling seven", an offensive player is injured (not by an opponent) and
  chooses to charge their team with a time-out instead of being substituted. Does the restart
  follow the injury stoppage (9.5.5, max six) or the time-out rule (20.3.6, max nine)?
- What the text says: 19.1.2: "If the injury was not caused by an opponent, the player must
  choose either to be substituted, or to charge their own team with a time-out." The injury
  is a "Call" (Definitions: "...turnover or injury has occurred"), so 9.5.5 gives "maximum
  six (6)". If the charged time-out is a 20.3 time-out, 20.3.6 gives "The stall count restarts
  at maximum nine (9)." 19.1.2 never says what charging a time-out involves (the 75 seconds,
  20.3's positioning, 20.3.6's count). 19.2.1.2 uses the same wording for bleeding wounds:
  "they must choose either to be substituted, or to charge their own team with a time-out."
- Reviewer's strongest counter-argument: a charged time-out is probably not a 20.3 time-out.
  20.3's consequences apply "After such a time-out", i.e. one that "only a thrower with
  possession of the disc may call", and "The time-out starts when the “T” is formed" (20.1:
  "The player calling a time-out must form a "T""); an injury stoppage has no "T". 19.1.2 says
  "charge", not "call". The Definitions list them separately: "Stoppage of play: Any halting of
  play due to a foul, violation, discussion, contested call, injury or time-out". On that
  reading only 9.5.5 applies. Why it only partly succeeds: no sentence says a charged time-out
  lacks 20.3's consequences; the conflict needs the unstated premise that it is a 20.3
  time-out, and the opposite reading is equally unstated. (The earlier version of this entry
  said "with its 75 seconds"; those come from 20.2 / 20.3, not from 19.1.2.)
- Lean evidence (reachable, frames on and off): `gap012_injury_timeout`: path `counted 7`,
  event `call (injury offence true) accepted` has two successors, "six" (9.5.5) and "eight"
  (20.3.6 via 19.1.2). This encodes the 20.3 reading as one option; the model takes no side.
- Possible resolutions: (a) state in 19.1.2 that a charged time-out only reduces the team's
  allowance (then 9.5.5); (b) state that it is a full 20.3 time-out (then 20.3.6); (c) the
  same clarification for 19.2.1.2.
- P2 (full model, 2026-12-12): persists. `UltimateLEAN.Play.P2.gap012`: path `counted 7 ++ [call injury receiver, injuryChoiceTO]`, then `respond accept`: "six" vs "eight". Per mode: alphabet fails; full fails. Stands under Textual (`gap012_T_stands`). Candidate S10 (P6 ordering) noted in the P2 report.
- P2 refutation pass (2026-12-12, proposals/P2-refutation.md; verdicts not applied as reclassifications, D6; Type and Strength unchanged): **weakened at the receiver witness.** `gap012` is weakened (refuter, 20.3 "After the pull only a thrower with possession of the disc may call a time-out"): an injured receiver cannot charge a time-out, so 20.3.6 is out of reach. New witness: `UltimateLEAN.Play.P2.gap012_thrower` (path `counted 7 ++ [call injury thrower, injuryChoiceTO]`, then `respond accept`: "six" (9.5.5) vs "eight" (20.3.6 via 19.1.2); alphabet fails, full fails).
- P4 (Field, 2026-12-12; candidate harness from the stand-in `start₄`, D7): **persists**, with the `AfterGoal` layer on and off (`gap012_P4` (receiver and thrower), `Play/PlayGaps4.lean`). In the model, StallCount reads no FieldLoc / Score field (`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot, and this link is not yet modelled (known limitation, REPORT.md).

---

## Missing cases

### GAP-003: "Maximum n" is undefined when no number has been uttered

- Rules involved: 9.6.1, 9.5.2, 9.5.5, 20.3.6 (also via 15.9.3 / 15.11 → 9.5.2; 7.5.1 → 20.3.6)
- Type: missing case
- Strength: strong
- Situation: The pivot is established but the marker has not yet said "one" (or play has
  just restarted after a call), and the offence commits an accepted foul / a contested call
  happens / the thrower takes a time-out. A false start (7.5.1: "play restarts ... as if a
  time-out had been called") always hits this case: no count exists before the pull.
- What the text says: 9.6.1: "If “x” is the last agreed number fully uttered prior to the
  call, then the stall count resumes at “Stalling (x plus one)” or “Stalling n”, whichever
  of those two numbers is lower." With no number fully uttered, x does not exist.
- Reviewer's strongest counter-argument: read 9.1 "counting from one (1)" as an implied
  x = 0; or, literally, with no x, "Stalling n" is the only defined option. Why it fails: the
  two readings give opposite answers ("one" vs "six"/"nine") and neither is stated; the 1.12
  / 13.3 fallbacks ("returned to the last non-disputed thrower") settle possession, not the
  count.
- Lean evidence (reachable, frames on and off): `gap003_no_x`: path `counted 0` (pivot
  established, nothing said yet), event accepted offensive foul has no successor.
- Possible resolutions: (a) treat "no number uttered" as x = 0 (resume at "Stalling one");
  (b) carry the previously determined restart value forward; (c) say so explicitly in 9.6.
- P2 (full model, 2026-12-12): persists. `UltimateLEAN.Play.P2.gap003`: path `base ++ [call (foul receiving) marker]`, then `respond accept`: 9.5.2 has no x (no number uttered before the call; snapshot E-2). Per mode: alphabet fails; full covered by situational frame (Core: fails). S9 (time-out x) noted in the P2 report.
- P2 refutation pass (2026-12-12, proposals/P2-refutation.md; verdicts not applied as reclassifications, D6; Type and Strength unchanged): **stands; P2 witness weakened.** `gap003` is weakened (refuter, 15.4 / 13.2.1): the marker claims a receiving foul (15.4 "Only the player fouled may claim a foul"), and an accepted offensive receiving foul is a turnover with stoppage (13.2.1, 17.2.2), so 9.4 may apply instead of 9.5.2. New witness with no turnover: `UltimateLEAN.Play.P2.gap003_injury` (path `base ++ [call injury thrower]`, then `respond accept`: 9.5.5 "maximum six" has no x; alphabet fails, full covered by situational frame, Core fails). A time-out with nothing uttered (S9) is a further instance.
- P3 (Possession, 2026-12-12; candidate harness from the stand-in `start₃`, D7): **witness changes**. `UltimateLEAN.Play.P3.gap003_P3_changes`: on the P3 harness Possession decides the stand-in's optional turnover. Under the 13.2.1 reading (`r_13_2_1`, transfer) StallCount's 9.4 gives "one" (`r_9_4_turnover`); under the 8.1 reading (`r_8_1`, no transfer, candidate B2) the 9.5.2 no-result persists. `gap003_injury_P3` persists unchanged. The "9.4 gives one" step is shaky: 9.1 "counting from one (1)" and 17.2.2 "the stall count can not be started" ground a count from one better than 9.4 does (refutation addendum, non-blocking).
- P4 (Field, 2026-12-12; candidate harness from the stand-in `start₄`, D7): **persists**, with the `AfterGoal` layer on and off (`gap003_P4_changes` (same form as on the P3 harness), `gap003_injury_P4`, `Play/PlayGaps4.lean`). In the model, StallCount reads no FieldLoc / Score field (`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot, and this link is not yet modelled (known limitation, REPORT.md).

### GAP-008: 18.1.3 "minus one" can be undefined, or produce "zero"

- Rules involved: 18.1.3, 9.1, 18.1.1.1.2, 18.2.5.3
- Type: missing case
- Strength: strong
- Situation: (a) The marker has said nothing yet when the thrower calls "Straddle".
  (b) The marker has said "Stalling one" when the thrower calls "Disc space".
- What the text says: 18.1.3: "After all marking infractions listed in 18.1.1 and where
  play has not stopped, the marker must resume the stall count with the number last fully
  uttered before the call, minus one (1)." In (a) there is no such number; in (b) the result
  is zero, but 9.1 counts "from one (1) to ten (10)". It also does not say whether the
  marker must say "Stalling" again (18.1.1.1.2 calls it a fast count to "not start or
  restart the stall count with “Stalling”"; 18.2.5.3 exempts only travel).
- Reviewer's strongest counter-argument: none succeeds; "where play has not stopped" and the
  separate contact rule (17.6.1.3, "resume ... at one") remove other overlaps, but nothing
  defines x with no number uttered, and "zero" conflicts with 9.1.
- Lean evidence (reachable, frames on and off): `gap008_nothing`: path `counted 0`, accepted
  straddle has no successor. `gap008_zero`: path `counted 1`, accepted straddle gives a
  compiled transition to "Stalling zero".
- Possible resolutions: (a) floor at "Stalling one"; (b) x = 0 when nothing was uttered;
  (c) say whether "Stalling" must be repeated.
- P2 (full model, 2026-12-12): persists, both parts. (a) `UltimateLEAN.Play.P2.gap008a`: path `base ++ [call (infraction straddle) thrower]`, then `respond accept`: no result (alphabet fails; full covered by situational frame, Core: fails). (b) `gap008b`: after one utterance, the accepted infraction is a Core transition to "Stalling zero" (`r_18_1_3`) in every mode; the gap is the value.
- P2 refutation pass (2026-12-12, proposals/P2-refutation.md; verdicts not applied as reclassifications, D6; Type and Strength unchanged): **stands** (both parts). (a) 18.1.3 "resume the stall count" presupposes a running count, but this is not stated; (b) no counter: "one" minus one is zero.
- P4 (Field, 2026-12-12; candidate harness from the stand-in `start₄`, D7): **persists**, with the `AfterGoal` layer on and off (`gap008a_P4`, `gap008b_P4`, `Play/PlayGaps4.lean`). In the model, StallCount reads no FieldLoc / Score field (`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot, and this link is not yet modelled (known limitation, REPORT.md).

### GAP-009: Time-out with none remaining: base count undefined, and "seconds" added to a count

- Rules involved: 20.4, 20.3.6, 9.5
- Type: missing case
- Strength: strong (the part about attempts during dead play: weak)
- Situation: At "Stalling five", the thrower calls a time-out, but their team has none
  left. (Also: the same attempt during a stoppage, when play is not live.)
- What the text says: 20.4: "If the thrower attempts to call a time-out while play is live
  and when their team has no remaining time-outs, play is stopped. The marker must add two
  (2) seconds to the stall count they would have restarted play on before restarting play
  with a check. If this results in a stall count of ten (10) or above, this is a "stall-out"
  turnover." "the stall count they would have restarted play on" is not defined: it is not
  a granted time-out (20.3.6, max 9), and a time-out is not a "Call" in the Definitions
  (9.5.5). "Two seconds" is added to a count of numbers.
- Reviewer's strongest counter-argument: play stops, so 9.5 governs; "two seconds" can be
  read as two numbers given 9.1's one-second intervals; during dead play the restart
  already runs under 9.5, so "nothing extra" is defensible. Why it mostly fails: the base
  count still points to no rule.
- Lean evidence (reachable, frames on and off): `gap009_no_timeouts`: path `counted 5`,
  event `timeOut false false` has no successor; there is no constructor for 20.4.
- Possible resolutions: (a) base = 20.3.6 value, + 2; (b) base = 9.5.5 value, + 2;
  (c) base = last number uttered, + 2; and state what happens when play is dead.
- P2 (full model, 2026-12-12): persists. `UltimateLEAN.Play.P2.gap009`: path `counted 5`, then `timeOut thrower` not granted: no StallCount result (alphabet fails; full covered by situational frame, Core: fails). **New:** the dead-play part (the same after a stopping call) has its first witness, `gap009_dead` (path `counted 5 ++ [call (foul receiving) marker]`).
- P2 refutation pass (2026-12-12, proposals/P2-refutation.md; verdicts not applied as reclassifications, D6; Type and Strength unchanged): **stands**; the dead-play part is weak: `gap009_dead` is weak because 20.4 applies only "while play is live", so the attempt in dead play plausibly has no effect.
- P4 (Field, 2026-12-12; candidate harness from the stand-in `start₄`, D7): **persists**, with the `AfterGoal` layer on and off (`gap009_P4` (live and dead), `Play/PlayGaps4.lean`). In the model, StallCount reads no FieldLoc / Score field (`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot, and this link is not yet modelled (known limitation, REPORT.md).

### GAP-005: Retracting a travel or contact call, or a marking infraction with no pass

- Rules involved: 15.2, 15.9.3, 15.11, 9.5, 18.1.2.1, 18.1.3, 17.6.1.3, 18.2.5
- Type: missing case
- Strength: weak
- Situation: At "Stalling five", the defence calls "Travel" and then calls "Retracted". Same
  for a thrower who calls "Contact", or "Straddle" with no pass thrown, and retracts.
- What the text says: 15.11: "If a player making any call subsequently determines that
  their call was incorrect, they can retract the call, by calling "Retracted". Play resumes
  as if an accepted breach has been caused by that player." 15.2: "Infractions do not stop
  play." 9.5 only applies "After a stoppage in play". 18.1.2.1 covers one case: "If a pass
  has been completed, a contested or retracted marking infraction must be treated as a
  violation by the offence, and the disc must be returned to the thrower." Not covered:
  retracted travel and contact infractions, and retracted marking infractions where no pass
  was completed. 15.9.3 presupposes a stoppage, which an infraction does not cause.
- Reviewer's strongest counter-argument: infractions do not stop play, so "Play resumes" has
  nothing to resume; 9.1/9.3 then say the marker simply continues, and the travel pause
  (18.2.5.2) ends at once because the pivot was correct. Why it only partly succeeds: that
  default gives a count, but it makes 15.11's "as if an accepted breach" sentence empty for
  infractions, and leaves open whether a minus-one already applied under 18.1.3 is undone.
- Lean evidence (reachable, frames on and off): `gap005_retracted_travel`: path
  `counted 5`, event `call travel retracted` has no successor.
- Possible resolutions: (a) the count simply continues; (b) apply 9.5.1/9.5.2 values
  without stopping play; (c) restrict 15.11's "as if an accepted breach" to calls that
  stopped play.
- P2 (full model, 2026-12-12): persists. `UltimateLEAN.Play.P2.gap005`: path `counted 5 ++ [call (infraction travel) marker true]`, then `respond retract`: no result. Per mode: alphabet fails; full covered by situational frame (Core: fails).
- P2 refutation pass (2026-12-12, proposals/P2-refutation.md; verdicts not applied as reclassifications, D6; Type and Strength unchanged): **stands** (weak). 15.2 "Infractions do not stop play" and 9.5 apply only "After a stoppage in play", so after a retracted travel the count may simply continue; this leaves 15.11 with nothing to do for infractions, as the entry says.
- P4 (Field, 2026-12-12; candidate harness from the stand-in `start₄`, D7): **persists**, with the `AfterGoal` layer on and off (`gap005_P4`, `Play/PlayGaps4.lean`). In the model, StallCount reads no FieldLoc / Score field (`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot, and this link is not yet modelled (known limitation, REPORT.md).

### GAP-013: Injured player who must "choose" a time-out the team no longer has

- Rules involved: 19.1.2, 19.2.1.2, 20.4
- Type: missing case
- Strength: weak
- Found by: reading (independent review); no Lean witness. The model has no record of how
  many time-outs a team has left, so it cannot represent this situation without new state.
- Situation: A player is injured, not by an opponent, and wants to stay on; their team has
  no time-outs left.
- What the text says: 19.1.2: "If the injury was not caused by an opponent, the player must
  choose either to be substituted, or to charge their own team with a time-out." With no
  time-outs left only substitution remains, but the text does not say so, nor what happens if
  the player charges a time-out anyway. 20.4's penalty does not reach this: "If the thrower
  attempts to call a time-out while play is live and when their team has no remaining
  time-outs, play is stopped." (an injury stoppage is not live play, and the player need not
  be the thrower). 19.2.1.2 (bleeding wound) has the same structure.
- Strongest counter-argument (mine): "must choose either A or B" with B unavailable plainly
  leaves A, so the player must be substituted. Why it only partly succeeds: that settles the
  intended outcome, but not the consequence if the player stays on and charges a time-out
  the team does not have, which is the case 20.4 handles for throwers.
- Possible resolutions: (a) state that substitution is mandatory when no time-outs remain;
  (b) extend 20.4's penalty to this case.
- P2 (full model, 2026-12-12): deferred to P6 (time-out accounting). No P2 witness; the entry is unchanged.

---

## Unstated assumption

### GAP-002: A completed pass where the same defender marks the new thrower

- Rules involved: 9.1, 9.3.1, 9.4, 12.2, 18.1.1.1.5
- Type: unstated assumption (not a contradiction: every player assumes a new thrower gets a
  fresh count; the text never says so in this case)
- Strength: weak
- Situation: At "Stalling five", the thrower completes a pass, and the same defender who
  was marking now marks the new thrower (e.g. a switch-heavy zone).
- What the text says: 9.1: the stall count is administered "on the thrower"; 12.2 "After
  establishing possession, that player becomes the thrower." The only reset rule is 9.4:
  "If the marker moves beyond the appropriate three (3) metre radius, or a different player
  becomes the marker, the stall count must be restarted at “Stalling one (1)”." Covered
  cases (now in the model): after a turnover the marker is necessarily a different player
  (the defence changes), so 9.4 restarts the count (`turnover_restarts`); after a completed
  pass to a thrower with a different marker, 9.4 applies too. Only the same-marker case has
  no reset rule.
- Reviewer's strongest counter-argument: 9.3.1 speaks of *starting* a count, 9.1 says a
  count runs "from one (1)", 18.1.1.1.5 ("does not start the stall count from the correct
  number") presupposes a start number, and 9.5 "resumed" presupposes the same thrower. Why
  it only partly succeeds: these strongly imply a fresh count for a new thrower, but none of
  them says when an old count ends.
- Lean evidence (reachable, frames on and off): `gap002_same_marker`: path `counted 5`,
  event `pass completeSameMarker` has no successor. `not_total` uses this witness.
- Possible resolutions: (a) a new thrower always starts at "Stalling one"; (b) state that
  the count belongs to the thrower and ends when the thrower releases the disc.
- P2 (full model, 2026-12-12): persists. `UltimateLEAN.Play.P2.gap002`: path `counted 5 ++ [pass, catch offence]`, then `possessionEstablished false`: no StallCount result; Calls has no clause either (`gap002_calls`, QP1-5). Per mode: alphabet fails; full covered by situational frame (Core: fails). Also the StallCount-stage witness of `not_total_stall_alphabet`. Candidate S6 (P3) may extend this gap.
- P2 refutation pass (2026-12-12, proposals/P2-refutation.md; verdicts not applied as reclassifications, D6; Type and Strength unchanged): **stands** (weak), with a counter the entry omitted: 9.4, a marker who "moves beyond the appropriate three (3) metre radius" restarts at one; following the disc almost always leaves the radius, so only a short pass with the marker inside both radii escapes 9.4.
- P3 (Possession, 2026-12-12; candidate harness from `start₃`, D7; **provisional**, D5: depends on DEC-006 and DEC-008): **new consequence**. In the same-marker case GAP-002's two readings map to 13.4.1 and 13.4.2. `UltimateLEAN.Play.P3.gap002_13_4_overlap`: the stalled thrower's pass, released before the marker reached "ten", is caught; the same defender marks the receiver (no 9.4 restart, the count stays at "ten"); the marker calls a stall-out and the receiver claims a fast count. Calls' `r_13_4_2` (13.4.2 "If the thrower made a completed pass") and StallCount's `r_13_4_1_defBreach` / `r_13_4_1_contested` (13.4.1 "If the thrower still has possession of the disc") are both enabled. If a new thrower always starts a fresh count (resolution (a) of GAP-002), the "ten" belonged to the stalled thrower, who made a completed pass, so 13.4.2 applies; if the count carries over to the receiver, the receiver is the thrower at "ten" and still has possession, so 13.4.1 applies (DEC-008: old count continues / fresh count map to 13.4.1 / 13.4.2).
- P4 (Field, 2026-12-12; candidate harness from the stand-in `start₄`, D7): **persists**, with the `AfterGoal` layer on and off (`gap002_P4`, `Play/PlayGaps4.lean`). In the model, StallCount reads no FieldLoc / Score field (`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot, and this link is not yet modelled (known limitation, REPORT.md). This limitation matters most for this entry (rules-reviewer, P4 Step B round 1).

---

## Observations

### GAP-001: No resulting state when the marker counts illegally

- Rules involved: 9.1, 9.3, 18.1.1.1.1
- Type: observation (modelling note, not a rule gap)
- Situation: The marker is 5 m from the thrower (or a teammate is double-teaming, or the
  count is paused after a travel) and says the next number anyway.
- What the text says: 9.3: "The marker may only start and continue a stall count when:
  9.3.1. Play is live, or once a pivot point is established after a turnover; 9.3.2. They
  are within three (3) metres of the thrower’s pivot point, or the pivot location if the
  thrower is not at that location; and 9.3.3. All defenders are legally positioned (Section
  18.1)." 9.3 is a prohibition; it does not say what the count is after an illegal
  utterance. The remedy is a call, 18.1.1.1.1 "starts or continues the stall count
  illegally".
- Reviewer's strongest counter-argument (accepted, hence the move): each situation has a
  rule (9.4 for leaving the radius, 9.3.3 with 18.1.3.1 "must not resume counting until any
  illegal positioning has been corrected", 18.2.5.2 for the pause), and the text consistently
  treats the number actually said as the count: 13.2.2 "first starts to say the word “ten”",
  9.6.1 "last agreed number fully uttered", 18.1.3 "number last fully uttered". Illegality
  only gives the thrower a call.
- Lean evidence: `gap001_illegal_count` (path `[pivotEstablished, markerLeaves]`, `utter`
  has no successor). The model could adopt the reviewer's reading (uttered numbers count).
- Possible resolutions: model illegal utterances as counting, with the fast-count call as
  the only consequence.
- P2 (full model, 2026-12-12): persists. `UltimateLEAN.Play.P2.gap001` (Play/PlayGaps.lean): from `start₂`, path `[pickUp, pivotEstablished true, markerLeaves]`, then `utter`: the StallCount stage has no result under `alphabet` (and `coreOnly`) on every produced input; α of the state = the legacy witness. Per mode: alphabet fails; full covered by StallCount's situational frame (Core: fails). Witness given the P2 stand-in contract (D7).
- P2 refutation pass (2026-12-12, proposals/P2-refutation.md; verdicts not applied as reclassifications, D6; Type and Strength unchanged): **stands** (observation). In the P2 path `markerLeaves` already triggers 9.4; under `full` the frame's "count unchanged" differs from the reading that uttered numbers count (18.1.3 "number last fully uttered"; 13.2.2).
- P4 (Field, 2026-12-12; candidate harness from the stand-in `start₄`, D7): **persists**, with the `AfterGoal` layer on and off (`gap001_P4`, `Play/PlayGaps4.lean`). In the model, StallCount reads no FieldLoc / Score field (`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot, and this link is not yet modelled (known limitation, REPORT.md). This limitation matters most for this entry (rules-reviewer, P4 Step B round 1).

### GAP-004: Pick: resolved by 9.5.5; residual: whose breach is a pick?

- Rules involved: 9.5.5, 18.3.1, 18.3.2, 9.5.4, 15.9.3, 15.11
- Type: observation (the original "pick is both an accepted breach and an other call"
  conflict is resolved)
- What the text says: 9.5.5: "After all other calls, including “pick”, the stall count
  restarts at maximum six (6)." The Introduction: "some rules cover specific situations and
  override the general case." 18.3.1 allows obstruction "by another player" of either team,
  and the only remedy is positional (18.3.2: "the obstructed player may move to the agreed
  position they would have otherwise occupied if the obstruction had not occurred").
- Reviewer's verdict (accepted): refuted at its core. 9.5.5 names pick itself, and the
  conflict with 9.5.1/9.5.2 only appeared because the model assumed the obstructor's team
  "breached". Residual: no rule says whose breach a pick is. The model now encodes a pick
  as no one's breach.
- Remaining overlap in the model: a *retracted* pick (15.11, "as if an accepted breach" by
  the caller → "one") vs 9.5.5 "including pick" ("six"); similarly 9.5.4 and 15.9.3. The
  reviewer judged these weaker still ("all other" = not covered by 9.5.1-9.5.4).
- Lean evidence: `gap004_retracted_pick` (path `counted 7`, retracted pick: "one" vs "six").
- P2 (full model, 2026-12-12): residual persists. `UltimateLEAN.Play.P2.gap004`: path `counted 7 ++ [call (violation pick) marker]`, then `respond retract`: "one" (15.11) vs "six" (9.5.5), two Core results under alphabet and full; composite has two successors. Per mode: alphabet fails; full fails. Precedence: stands under the StallCount Textual layer (`gap004_T_stands`); the no-effect instance is resolved by Textual (`textual_noEffect`).
- P2 refutation pass (2026-12-12, proposals/P2-refutation.md; verdicts not applied as reclassifications, D6; Type and Strength unchanged): **stands** (weak observation). "After all other calls" in 9.5.5 may mean calls not covered by 9.5.1–9.5.4; a retracted pick then resumes "as if an accepted breach" (15.11) under 9.5.1.
- P4 (Field, 2026-12-12; candidate harness from the stand-in `start₄`, D7): **persists**, with the `AfterGoal` layer on and off (`gap004_P4`, `Play/PlayGaps4.lean`). In the model, StallCount reads no FieldLoc / Score field (`stall_ignores_field`); 9.3.1, 9.3.2, 17.2.2 and 8.5.2.1 tie the count to the pivot, and this link is not yet modelled (known limitation, REPORT.md).

---

## Noted while reading, not yet exercised in Lean

These came up while reading the rules for the stall count, but no Lean model exercises
them yet.
- 9.2 "The stall count must be clearly communicated to the thrower." has no remedy; it is
  not among the fast-count cases of 18.1.1.1.
- 9.3.3 stops the count while any defender is illegally positioned, but does not say
  whether the number pauses or resets (18.1.3.1 covers only the case where an infraction is
  called).
- 8.5.2.1 lets the marker count before anyone has possession, but 13.2.2 defines stall-out
  as "the thrower has not released the pass".
- 9.5.3 "contested stall-out" assumes the contest is the end of the matter; 13.3 / 15.10 /
  15.11 allow discussion, agreement or retraction afterwards.
- "Accepted" (9.5) and "not contested" (17.6.1.3) are used for apparently the same
  outcome; "Contact" is called an infraction although 15.2 limits infractions to Marking and
  Travel breaches.
- 15.7: a discussion with no call is "deemed to have been made" as a call of unspecified
  kind, so it falls to 9.5.5 by default (reviewer's note).
- 9.5.5.1 (call involving the thrower plus a separate receiving breach) needs two
  simultaneous calls and is still a TODO in the model.
- P4 refutation pass (2026-12-12, proposals/P4-refutation.md), related candidates found while
  reading (candidates, not gaps; refuter's suggestions 2 and 3; suggestion 1 is folded into
  candidate F4 of proposals/P4-stepB-report.md):
  - 7.12 "without first touching the playing field or an offensive player", read against 11.2
    ("everything in contact with it [the out-of-bounds ground]" is out-of-bounds area): an
    out-of-bounds offensive player is part of the out-of-bounds area, so a pull touching only
    such a player may fall under 7.12 or not.
  - A return that changes the team in possession (1.12 / 10.2.x): is it a "turnover" (Def.
    "Turnover") for 9.3.1 ("once a pivot point is established after a turnover") and 8.5.1?
    This is the residual of candidate F2.
