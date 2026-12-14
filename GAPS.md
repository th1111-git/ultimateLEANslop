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
- P5 (StartOfPlay, 2026-12-12): **persists** from the **global start** `start₅ ⟨A, _⟩` (no stand-in; path via `catchBase`, the pull caught and possession established, no reading of K14), with the `AfterGoal` layer on and off; failing step re-stated on StallCount with the P5 views and inputs (`gap006_P5`, `Play/PlayGaps5.lean`). Related candidate: the same two StallCount results occur on a substitution of the marker before the pull (`wK6`, K6, now GAP-015).
- P6 (Stoppages, 2026-12-14): **persists** with the real Stoppages module (`gap006_P6`, `Play/PlayGaps6.lean`: the injured marker, not by an opponent, chooses to be substituted and is substituted; StallCount `r_9_4_sub` vs `r_19_3_1`). Stoppages adds only the other team's 19.3 right (`r_19_3`, `oppMay`); 19.3.1 is now fully mapped (`P6.sub_roles_19_3_1`).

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
- P5 (StartOfPlay, 2026-12-12): not re-witnessed (still deferred to P7, two pending calls); the entry is unchanged.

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
- P5 (StartOfPlay, 2026-12-12): **persists** from the **global start** `start₅ ⟨A, _⟩` (no stand-in; path via `catchBase`, the pull caught and possession established, no reading of K14), with the `AfterGoal` layer on and off; failing step re-stated on StallCount with the P5 views and inputs (`gap010_P5`, `Play/PlayGaps5.lean`).
- P6 (Stoppages, 2026-12-14): **persists** from `start₆ ⟨A, _⟩ 1` (`gap010_P6`, `Play/PlayGaps6.lean`).

---

### GAP-020: Untouched pull lands: 13.1.1 turnover vs 7.10 / 7.12 retention

- Rules involved: 13.1.1, 13.1.3, 13.1.4, 7.10, 7.12, Introduction
- Type: contradiction (stands only with precedence off)
- Strength: weak (refuter: weakened)
- Found: in Lean (P3 candidate B4, P5 K14)
- Provisional on: none (DEC-015 encodes both readings, not an AUTO-DECISION)
- Weakest precedence layer that resolves it: SpecificText (`K14_prec`, `Play/P5Precedence.lean`)
- Situation: The pull is released and nobody touches it. It lands in the central zone and
  stops there (or goes straight out of bounds).
- What the text says: 13.1.1: a turnover occurs when "the disc contacts the ground while it is
  not in the possession of an offensive player (a “down”)", and 13.1.4 ("during the pull, the
  offence touches the disc before it hits the ground, and subsequently fails to establish
  possession of the disc") shows that 13.1 applies during the pull. 7.10: "If the disc initially
  contacts the playing field and never becomes out-of-bounds, the thrower must establish a pivot
  point where the disc stops, even if that pivot point is in their defending end zone." 7.12:
  "If the disc contacts the out-of-bounds area without first touching the playing field or an
  offensive player, the thrower may establish a pivot point either at the brick mark closest to
  their defending end zone, or at the location on the central zone closest to where the disc
  went out-of-bounds (Section 11.8)." Read literally, the landing is both a "down" (the
  disc goes to the pulling team) and the start of the receivers' 7.10 / 7.12 procedure.
- Refuter's verdict (proposals/P5-refutation.md): **weakened**. 7.10 deals with exactly this
  case, and the Introduction says "some rules cover specific situations and override the
  general case". The conflict stands only with precedence off.
- Lean evidence (reachable from `start₅ ⟨A, _⟩`, `AfterGoal` on and off): `wK14`: on
  `airPrefix`, `discDown central` gives Possession `[r_13_1_1, r_7_10_land]` (two results), and
  `discOut` gives `[r_13_1_3, r_7_12_land]`. `K14_prec`: SpecificText keeps only the 7.10 / 7.12
  results. Note: `prefix_land` and every P2–P4 result stated from the stand-in starts
  (`start₄`, `posStart`) rest on reading R (the receivers keep the disc); `theorem2_readingL`
  shows theorem 2 holds under either reading.
- Possible resolutions: (a) state in 13.1.1 that an untouched pull landing is not a "down";
  (b) rely on the Introduction ("some rules cover specific situations and override the
  general case") for 7.10 / 7.12 over 13.1.
- P5 (StartOfPlay, 2026-12-12): entered from the P5 Step B report (proposed GAP-023).
- P5 review (2026-12-12, rules-reviewer round 2; refuter verdict in proposals/P5-refutation.md + reviewer APPROVE, so D6 is satisfied): the refuter's further quotes, appended: 13.6 "If the player in possession after a turnover, or
  after a pull that has already hit the ground, intentionally drops the disc"; 8.5 "After a turnover,
  and after the pull, an offensive player must move at walking pace or faster to directly retrieve the
  disc and establish a pivot point"; 8.1.2 "When the disc must be carried to the pivot location after
  the pull or a turnover, until a pivot point is established"; Definitions, "Possession": "A player
  can also establish possession when a disc that has already hit the ground is picked up, or is given
  to them, after a turnover, pull, or stoppage." These treat "after the pull" as its own case beside
  "after a turnover", which supports 7.10 / 7.12. Type stays contradiction (fully literal reading,
  precedence off only); Strength stays weak; not a headline finding.

### GAP-025: 19.2.3.1 "the completion or turnover stands" after 8.1 withheld the turnover; 19.2.3.2's "the thrower" after the pass landed

- Rules involved: 19.2.1, 19.2.3, 19.2.3.1, 19.2.3.2, 8.1, 8.1.3, 16.1, Definitions ("Thrower")
- Type: contradiction ((a), candidate); missing case ((b))
- Status: proposed in P6 Step B (2026-12-14, `proposals/P6-stepB-report.md`); pending the P6 refutation pass and the reviewer's family map (proposal P6 §6). Type and Strength are proposals.
- Strength: (a) moderate (proposed); (b) weak (proposed)
- Found: in Lean (P6 L10 = earlier candidate A20; L39)
- Provisional on: DEC-030 (Possession reads Stoppages' pre-state), DEC-032 (`affectsPlay`), DEC-034 ("in the air" = `isInAir`)
- Weakest precedence layer that resolves it: none (no row; A20 reading (ii), "play continues as 19.1.6", is not encoded)
- Situation: (a) A technical stoppage is called while a pass is in the air; the pass comes down
  during the stopped play; the players agree the call did not affect play. (b) As (a), and the
  players agree the call did affect play.
- What the text says: 19.2.1: "Play must stop immediately." 8.1: "Play is “dead”, and no turnover
  is possible:" 8.1.3: "After a call which stops the play or any other stoppage, until the disc is
  checked in". 19.2.3: "After a technical stoppage called while the disc is in the air, or if play
  has continued unknowingly:" 19.2.3.1: "If the call or issue did not affect play, the completion
  or turnover stands, and play restarts there;" So (a) a turnover that 8.1 says is not possible
  "stands". 19.2.3.2: "If the call or issue did affect the play, the disc goes back to the
  thrower." Definitions, "Thrower": "The offensive player in possession of the disc, or the player
  who has just thrown the disc prior to when the result of the throw has been determined." In (b)
  the result of the throw has been determined (the disc is down), so no player is "the thrower".
- Lean evidence (reachable from `start₆ ⟨A, _⟩ 1`, `AfterGoal` and `TOAccounting` on): `wL10`
  (path `pTechAir` = `catchBase6 ++ [pass, call technical marker, discDown central]` on 8.1's
  withheld branch: team A keeps the disc on the ground; `affectsPlay false`: Stoppages
  `[r_19_2_3_1]`, Possession `[r_19_2_3_1]` (`tech_sync_1`), and every successor gives the disc to
  team B); `wL39` (same path, `affectsPlay true`: Stoppages `[r_19_2_3_2]`, Possession has no
  result, a one-sided firing stated by `tech_sync_2`).
- Possible resolutions: (a) state that 19.2.3.1 overrides 8.1 (the play's result is applied after
  the stoppage); (b) state that play continues after a technical called with the disc in the air
  (as 19.1.6); (c) for 19.2.3.2, name the player ("the player who threw the pass").
- P6 (Stoppages, 2026-12-14): entered from the P6 Step B report (L10, L39).
- P6 Step B review round 1 (2026-12-14; D6: refuter verdicts in the Step B review, reviewer CHANGES; classification above kept, this line records the verdicts): (a) **weaker**; proposed Type now "ambiguous wording", Strength weak: 19.2.3.1 is the specific rule for this situation (Introduction: "some rules cover specific situations and override the general case"), not 16.3; DEC-032 keeps `affectsPlay` apart from a 16.3 agreement. **Weakest precedence layer (corrected): no Lean row exists, because the clash is across events** (8.1 on `discDown`, 19.2.3.1 on `affectsPlay`), not between two clauses on one step. (b) **artefact**: it came from the unapproved `throwerTeam current` guard; with the passer reading of "the thrower" (Q3, `Pos.r_19_2_3_2_passer`) the disc goes back on 8.1's withholding branch (`wL39`). Residual (not counted): on 8.1's transferring branch no thrower is known under either reading (`wL39`, second part).
- P6 review round 2 (2026-12-14; DEC-036 Calls touch built; provisional on DEC-036, D5): the residual case of (b) is split (review round 2, A1): **8.1's transferring branch** (`wL39`, second part) is a **modelling artefact, a limitation of Possession's state** (the 13.1.1 transfer clears `lastThrower`, though the text has a referent), tied to the `(r_13_1_1, r_8_1)` overlap pair; not a candidate and not residue of this entry. **A technical called before the pull with play continued unknowingly** (`wL39_prePull`, from `start₆`): a pull "is not considered a legal pass" (Definitions), so there may be no thrower for 19.2.3.2: kept as a **weak candidate** (L39 (b)).

## Ambiguous wording

### GAP-021: A pull caught out of bounds: where to restart (7.9 vs 13.8)

- Rules involved: 7.8, 7.9, 11.4.1, 11.6, Definitions ("Receivers")
- Type: ambiguous wording: where to restart after an out-of-bounds pull catch (7.9 vs 13.8) (formerly: contradiction, stands only with precedence off)
- Strength: weak (formerly: medium; refuter: stands, then refuted for R-b)
- Found: in Lean (P4 candidate F25, P5 K15)
- Provisional on: DEC-009 (owner of 11.4's turnover), DEC-025 (7.8 reading R-b removed) (formerly: DEC-009, DEC-016)
- Weakest precedence layer that resolves it: none needed in Core (formerly: SpecificText, `K15_prec`, now withdrawn)
- Situation: A receiver catches the pull while standing out of bounds (or lands out of bounds
  first after catching it in the air).
- What the text says: 11.4: "The following are out-of-bounds turnovers, and no catch is deemed
  to have occurred: 11.4.1. any part of an offensive receiver is out-of-bounds when they contact
  the disc"; 11.6: "A disc that has been caught by an offensive player has the same
  in/out-of-bounds status as that player." Definitions, "Receivers": "All offensive players
  other than the thrower." 7.8: "If an offensive player, in-bounds or out-of-bounds, touches the
  disc before it hits the ground, and the offensive team fails to subsequently establish
  possession, that is a turnover (a “dropped pull”)." 7.9: "If an offensive player catches the
  pull and subsequently establishes possession, they must establish a pivot point at the
  location on the playing field nearest to where possession is established". Reading R-b of
  7.8 ("in-bounds or out-of-bounds") lets the out-of-bounds touch continue the play; 11.4.1
  makes it a turnover.
- Refuter's verdict (proposals/P5-refutation.md): **stands (conflict)**. 7.8 covers only a
  failed catch; 7.9 "nearest to where possession is established" suggests an out-of-bounds catch
  is legal; "Receivers" includes the pull catcher. Note: 7.8 reading R-b is itself contestable,
  so the SpecificText ranking (7.8 over 11.4) is too.
- Lean evidence (reachable from `start₅ ⟨A, _⟩`, `AfterGoal` on and off): `wK15`: on
  `airPrefix ++ [catchDisc offence]`, `discOut` gives Possession `[r_11_4, r_7_8_oob]` (two
  results). `K15_prec`: SpecificText keeps `r_7_8_oob`; `F25_competitor_P5` (P4's
  `F25_no_competitor` no longer holds on the P5 model).
- Possible resolutions: (a) state that 11.4 applies to the pull (an out-of-bounds catch is a
  turnover); (b) state that 7.8 / 7.9 govern the pull and an out-of-bounds catch is kept.
- P5 (StartOfPlay, 2026-12-12): entered from the P5 Step B report (proposed GAP-024).
- P5 review (2026-12-12, rules-reviewer round 2; refuter verdict in proposals/P5-refutation.md + reviewer APPROVE, so D6 is satisfied): reclassified from contradiction to ambiguous wording. The contradiction existed only under the
  former reading R-b of 7.8 (play continues after an out-of-bounds catch), which DEC-025 removed
  from Core as not in the text (it reads 7.8's "if" as "only if"). What remains: 11.4 makes the catch
  an out-of-bounds turnover, and the restart location is either 7.9's "the location on the playing
  field nearest to where possession is established" or 13.8's "the location on the central zone
  nearest to where the disc went out-of-bounds (Section 11.8)". Lean evidence (updated): `wK15` now
  shows the single Possession result `[r_11_4]` (no determinism failure); `K15_prec` and
  `F25_competitor_P5` are withdrawn; P4's `F25_no_competitor` holds again on the P5 model
  (`FieldPrecedence.lean`). The Lean evidence text above is the round-2 history. Former title: "A pull
  caught out of bounds: 7.8 vs 11.4.1".
- P6 Step B (2026-12-14): "Possible resolutions (b)" ("state that 7.8 / 7.9 govern the pull and an out-of-bounds catch is kept") assumed 7.8's reading R-b, which DEC-025 removed; it is **superseded by DEC-025**: what remains open is only where to restart (7.9 vs 13.8).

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
- P5 (StartOfPlay, 2026-12-12): **persists** from the **global start** `start₅ ⟨A, _⟩` (no stand-in; path via `catchBase`, the pull caught and possession established, no reading of K14), with the `AfterGoal` layer on and off; failing step re-stated on StallCount with the P5 views and inputs (`gap007_P5`, `gap007_accepted_P5` (no 9.4 result), `Play/PlayGaps5.lean`). Provisional as before (DEC-007).
- P6 (Stoppages, 2026-12-14): **persists** from `start₆ ⟨A, _⟩ 1` (`gap007_P6`, `Play/PlayGaps6.lean`).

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
- P5 (StartOfPlay, 2026-12-12): **persists** from the **global start** `start₅ ⟨A, _⟩` (no stand-in; path via `catchBase`, the pull caught and possession established, no reading of K14), with the `AfterGoal` layer on and off; failing step re-stated on StallCount with the P5 views and inputs (`gap012_P5` (receiver and thrower), `Play/PlayGaps5.lean`). Provisional P6 (the path uses the stand-in event `injuryChoiceTO`).
- P6 (Stoppages, 2026-12-14): **persists**, no longer on a stand-in. The two readings are now two Stoppages clauses (`r_19_1_2_charge`, `r_19_1_2_chargeTO`; wound twins `r_19_2_1_2_charge`, `r_19_2_1_2_chargeTO`). Primary witness (cause-free, not provisional): `gap012c_P6` (19.2.1.2, the wound: two global successors on `playerChoice chargeTO`). `gap012_P6` / `gap012_receiver_P6` (the injury, **provisional, depends on DEC-027**: the charge needs cause `notByOpponent`): after the charge, the acceptance gives StallCount "six" (9.5.5) and "eight" (20.3.6 via 19.1.2). L5 (the receiver's charge) folds in; logged: L7 (the choice after the acceptance gives only 9.5.5's count, `wL7`) and L30 (after the R-full charge StallCount has no 20.3.6 snapshot).
- P6 Step B review round 1 (2026-12-14; D6: refuter verdicts in the Step B review, reviewer CHANGES; classification above kept, this line records the verdicts): the receiver witness (`gap012_receiver_P6`) is **weaker** (as in P2: 20.3 "only a thrower with possession of the disc may call a time-out"); the thrower witness `gap012_P6` and the wound witness `gap012c_P6` are primary.

---

### GAP-014: Contested goal call: what is "disputed" (1.12), and does 4.5 wait for the dispute?

- Rules involved: 14.2, 1.12, 4.5, 4.5.1, 10.1, 14.4
- Type: ambiguous wording
- Strength: weak (refuter: weakened)
- Found: by reading (the Lean witnesses are state witnesses only)
- Provisional on: DEC-012 (`pointStarts` is an input event), DEC-019 (`AfterGoal` layer),
  DEC-020 (the scoring team is recorded at the goal)
- Weakest precedence layer that resolves it: none
- Situation: A receiver catches the disc in the attacking end zone and calls "goal". The defence
  contests the call. After discussion the players cannot agree.
- What the text says: 14.2: "If a player believes a goal has been scored, they may call “goal”
  and play stops. After a contested or retracted goal call play must restart with a check and
  the call is deemed to have been made when the player established possession." 1.12: "If after
  discussion players cannot agree, or it is not clear and obvious: ... the disc must be returned
  to the last non-disputed thrower." 10.1 lists a "contested goal" among the stoppages that
  restart "with a check". 4.5: "After a goal is scored, and the game has not been won or half
  time has not been reached: 4.5.1. the next point starts immediately". 14.2 places the restart
  at the catch ("deemed to have been made when the player established possession"); 1.12 sends
  the disc to "the last non-disputed thrower". Who restarts with the disc is not stated.
- Refuter's verdict (proposals/P5-refutation.md): **weakened**. 4.5 applies only "After a goal
  is scored"; a contested goal is not established, so 4.5.1 does not compete with 14.2. The
  residue is 14.2 vs 1.12.
- Lean evidence (reachable from `start₅ ⟨A, _⟩`, state witnesses only): `wK1` (the goal is
  recorded by Score, the contested goal call is pending, `pointStarts` is admitted and Calls'
  `r_4_5` discards the call); `wK2` (after `cannotAgree previous`, Score's goal is still
  recorded and `pointStarts` still gives the pull to the other team). The model reads 4.5's
  "After a goal is scored" as Score's fact (14.1); the reading as an undisputed goal is not
  encoded, which is why the model can start the next point.
- Possible resolutions: (a) say who restarts after a contested goal call (the catcher, as 14.2's
  "deemed" time suggests, or the last non-disputed thrower, 1.12); (b) say that 4.5 waits until
  the goal is no longer disputed.
- P5 (StartOfPlay, 2026-12-12): entered from the P5 Step B report (proposed GAP-014, reframed by
  the reviewer).
- P5 review (2026-12-12, rules-reviewer round 2; refuter verdict in proposals/P5-refutation.md + reviewer APPROVE, so D6 is satisfied): former title "After a contested goal call, who restarts and how: 14.2 vs 1.12 (vs 4.5.1)"; Type
  (ambiguous wording) and Strength (weak) unchanged. The residue is rewritten: 14.2 says when the call
  counts ("the call is deemed to have been made when the player established possession") and 1.12 says
  who restarts ("the disc must be returned to the last non-disputed thrower"), so they do not compete.
  What stays open: which thrower is "disputed" after a contested goal (the catcher, or the one who
  threw the disputed pass), and whether 4.5 ("After a goal is scored") waits until the dispute is
  settled. The Situation above was garbled (the defence "calling goal in dispute") and is corrected:
  the catcher calls, the defence contests. Lean: `wK1` / `wK2` re-proved with the offence's goal call
  (`goalCall` = the thrower, i.e. the catcher) and the defence's contest; the verdict is unchanged
  (the goal is recorded, the contested call is pending, `pointStarts` discards it; after `cannotAgree
  previous` the goal is still recorded and the next pull goes to team B).

### GAP-024: What 19.3 covers: a wound, a substitution that is itself after an injury, a substitution with no right

- Rules involved: 19.3, 19.2.1.2, 19.1.2, 19.1.3, 20.3.1, 20.3.3, 5.3
- Type: ambiguous wording
- Status: proposed in P6 Step B (2026-12-14, `proposals/P6-stepB-report.md`); pending the P6 refutation pass and the reviewer's family map (proposal P6 §6). Type and Strength are proposals.
- Strength: weak (proposed)
- Found: in Lean (P6 L11, L32, L19, L13)
- Provisional on: DEC-029 (`substitute r eq`)
- Weakest precedence layer that resolves it: none (two readings of one text are never ranked)
- Situation: (i) A player with a bleeding wound is substituted after the 70 seconds. (ii) The
  opposing team uses its 19.3 substitution for a player who has faulty equipment. (iii) During a
  point a player is substituted with no injury, wound, equipment issue or 19.3 right. (iv) After a
  20.3 time-out the injured thrower is substituted.
- What the text says: 19.3: "If a player is substituted after an injury, or due to illegal or
  faulty equipment, the opposing team may also choose to substitute one player." 19.2.1.2 calls the
  wound "an issue regarding an open or bleeding wound", not an injury. 20.3.1: "Substitutions are
  not allowed, except for injury." 20.3.3: "The thrower must remain the same." 5.3 allows
  substitutions only "after a goal is scored and before their team signals readiness for the pull".
  Not said: (i) whether a wound is "an injury"; (ii) whether a 19.3 substitution can itself start
  a new 19.3 right; (iii) what follows a substitution no rule permits; (iv) which of 20.3.1 and
  20.3.3 governs.
- Lean evidence (reachable from `start₆ ⟨A, _⟩ 1`): `wL11` (`pWound`: `substitute thrower`
  gives Stoppages `[r_19_3_wound, r_19_2_1_2_subbed]`, two global successors); `wL32` (`pL32`:
  `substitute marker true` gives `[r_19_3, r_19_3_opp]`, two successors); `wL19` (a substitution
  during a foul stoppage: no Stoppages result); `wL13` (`pL13`: `r_19_3` fires while
  `throwerSame_20_3_3` is false).
- Possible resolutions: (a) state whether 19.3 covers 19.2.1.2's wound; (b) state that a 19.3
  substitution gives no further right; (c) state the consequence of a substitution outside 5.3,
  19.1–19.3; (d) state which of 20.3.1 / 20.3.3 governs an injured thrower.
- P6 (Stoppages, 2026-12-14): entered from the P6 Step B report (L11, L32, L19, L13; L14 is the
  scope of 20.3.1, reported in REPORT.md).
- P6 Step B review round 1 (2026-12-14; D6: refuter verdicts in the Step B review, reviewer CHANGES; classification above kept, this line records the verdicts): (iii) **weaker** (a substitution outside 5.3 / 19.1–19.3: 5.3 only permits, and no rule makes it a breach); (i), (ii) and (iv) **stand, weak**.
- P6 review round 2 (2026-12-14; DEC-036 Calls touch built; provisional on DEC-036, D5): (iv)'s witness `wL13` changes path: the granted time-out's attempt slot blocks the injury call until it closes (A21); 16.3's agreement closes it before the call (`pL13`).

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
- P5 (StartOfPlay, 2026-12-12): **persists** from the **global start** `start₅ ⟨A, _⟩` (no stand-in; path via `catchBase`, the pull caught and possession established, no reading of K14), with the `AfterGoal` layer on and off; failing step re-stated on StallCount with the P5 views and inputs (`gap003_P5` (same changed form as on the P3 / P4 harness: one produced input has no result, the other gets 9.4), `gap003_injury_P5`, `Play/PlayGaps5.lean`). Further instance found (candidate, not a reclassification): the 7.5.1 restart "as if a time-out had been called" after a false start, when no number has been uttered, has no 20.3.6 value (`wK9`, `fs_sync_b_converse_fails`, `Play/P5Witness.lean`; provisional, DEC-014 / DEC-017).
- P6 (Stoppages, 2026-12-14): **persists** from `start₆ ⟨A, _⟩ 1` (`gap003_P6`, `gap003_injury_P6` with the injury cause `notByOpponent`, `Play/PlayGaps6.lean`). The 7.5.1 instance (K9): `pK9` itself persists (`wK9_P6`); its reading-R-full continuation **changes (QP6-fsTO)**: `timeOutEnds` now has no Stoppages result (the P4/P5 stand-in always admitted it), so under `alphabet` there is no global successor; under `full` there is one (`wK9_P6`). New instance on the L20 path: at the end of a real time-out called inside 7.5.1, StallCount's 20.3.6 has no number to restart from (`wL20`).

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
- P5 (StartOfPlay, 2026-12-12): **persists** from the **global start** `start₅ ⟨A, _⟩` (no stand-in; path via `catchBase`, the pull caught and possession established, no reading of K14), with the `AfterGoal` layer on and off; failing step re-stated on StallCount with the P5 views and inputs (`gap008a_P5`, `gap008b_P5`, `Play/PlayGaps5.lean`).
- P6 (Stoppages, 2026-12-14): **persists** (part (a): `gap008a_P6`, `Play/PlayGaps6.lean`).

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
- P5 (StartOfPlay, 2026-12-12): **persists** from the **global start** `start₅ ⟨A, _⟩` (no stand-in; path via `catchBase`, the pull caught and possession established, no reading of K14), with the `AfterGoal` layer on and off; failing step re-stated on StallCount with the P5 views and inputs (`gap009_P5` (live and dead), `Play/PlayGaps5.lean`). Related candidate: a time-out by the thrower after both teams signalled readiness, before the pull (`wK5`, provisional P6).
- P5 review (2026-12-12): the related candidate `wK5` is now entered as GAP-016 (no time-out rule between both readiness signals and the pull); GAP-009 itself is unchanged.
- P6 (Stoppages, 2026-12-14): live part **persists** with the real allotment. Primary witness `gap009_P6` (n = 0, the disc **held**, not provisional): Stoppages gives `[r_20_3, r_20_4]` (DEC-026: `r_20_3` has no allotment guard; this overlap is candidate L36, a Core overlap that no layer resolves only because SpecificText needs full guard inclusion, never headlined), and on `r_20_4`'s branch StallCount has no result. At n = 1 after one granted time-out (`gap009_P6_n1`, **provisional, depends on DEC-026**: reaching 0 needs `TOAccounting` on). Extra witness with the pass in the air (`gap009_P6_air`, n = 0): only `r_20_4` fires and StallCount's no-result stands alone. The "provisional P6" mark is answered by this line. Dead-play part **changes** (D6: dated line only): with none left in dead play `r_20_3` grants the time-out (`wL24`), so there is no no-result; what remains is proposed GAP-022 (L24).
- P6 review round 2 (2026-12-14; DEC-036 Calls touch built; provisional on DEC-036, D5): on `r_20_4`'s branch Calls now also opens an attempt slot on the same step (`gap009_P6_touch`); 20.4's "before restarting play with a check" is the check-in, which closes the slot and Stoppages' `stopped20_4`. StallCount: 9.5.5 does not apply to the attempt (a time-out is not a "Call", which this entry rests on), so 9.5's head applies with no sub-rule: this entry's missing case, unchanged. The dead-play part (`wL24`) **changes (QP1-noAttempt)**: Calls has no result under `alphabet`.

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
- P5 (StartOfPlay, 2026-12-12): **persists** from the **global start** `start₅ ⟨A, _⟩` (no stand-in; path via `catchBase`, the pull caught and possession established, no reading of K14), with the `AfterGoal` layer on and off; failing step re-stated on StallCount with the P5 views and inputs (`gap005_P5`, `Play/PlayGaps5.lean`).
- P6 (Stoppages, 2026-12-14): **persists** from `start₆ ⟨A, _⟩ 1` (`gap005_P6`, `Play/PlayGaps6.lean`).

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
- P5 (StartOfPlay, 2026-12-12): still deferred to P6 (time-out accounting); no witness; the entry is unchanged.
- P6 (Stoppages, 2026-12-14): **first Lean witness** (supersedes "no Lean witness" above). Primary (cause-free, not provisional): `gap013w_P6` (n = 0, the wound: `playerChoice chargeTO` and `playerChoice stay` have no Stoppages result; no global successor under `alphabet`). Injury versions, **provisional, depends on DEC-027**: `gap013_P6` (n = 0), `gap013_P6_n1` (n = 1 after one earlier 19.1.2 charge).
- P6 Step B review round 1 (2026-12-14; D6: refuter verdicts in the Step B review, reviewer CHANGES; classification above kept, this line records the verdicts): the "stay" half of `gap013w_P6` / `gap013_P6` is an **artefact** (19.1.2 / 19.2.1.2 do not offer "stay"; class QP6-option) and is dropped from the evidence; the charge half stands (weak). n = 0 is the standing Q1 parameter (n ∈ {0, 1, 2}).

---

### GAP-015: Breaches before the pull (7.2, 7.1.1, 5.3) are violations (15.3) with no stated remedy

- Rules involved: 7.2, 7.1.1, 5.3, 15.3, 15.6, 16.1, 8.1.1, 8.5.2, 5.1
- Type: missing case
- Strength: medium (refuter: weakened, residue stands)
- Found: in Lean (P5 K3, K4, K6)
- Provisional on: none
- Weakest precedence layer that resolves it: none
- Situation: (a) the defence pulls before both teams have raised a hand; (b) a team takes far
  too long to get ready for the pull; (c) the receiving team substitutes a player after it has
  signalled readiness.
- What the text says: 7.2: "The pull may be made only after both teams have signalled their
  readiness by having the puller and a player on offence raise a hand above their head." 7.1.1:
  "Teams must prepare for the pull without unreasonable delay." 5.3: "A team may make unlimited
  substitutions after a goal is scored and before their team signals readiness for the pull."
  15.3: "Every other breach of the rules is a violation." 16.1: "Whenever a foul or violation
  call is made, or a player attempts to stop play in any way, play stops immediately and no
  turnover is possible". 8.1.1: play is dead "After the start of a point, until the pull is
  released". No rule states a remedy (no re-pull, no thrower to return the disc to). By
  contrast, 8.5.2 gives a remedy for delay after the pull: "If the offence breaches 8.5, or
  8.5.1, the defence may give a warning".
- Refuter's verdict (proposals/P5-refutation.md): proposed GAP-015, 016 and 018 each
  **weakened**: each breach is a violation under 15.3, but no remedy is stated (one root). For
  (c) before the first point of the game, choosing the line is arguably not a substitution
  (5.1: "Each team will put a maximum of seven (7) players and a minimum of five (5) players on
  the field during each point."), and half time follows a goal (4.3), so 5.3 covers it.
- Lean evidence (reachable from `start₅ ⟨A, _⟩`, `AfterGoal` on and off): `wK3` (the pull with
  no readiness signal: StartOfPlay has no result under `alphabet`, no global successor), `wK4`
  (`limitExceeded pullPrep`: no Core clause in any module; `uncovered₅`), `wK6` first conjunct
  (a substitution after the receivers' signal: StartOfPlay has no result). `wK6` second conjunct
  (a substitution before the first point) is subject to the refuter's 5.1 objection above.
- Possible resolutions: (a) state a remedy for each pre-pull breach (e.g. a re-pull, a warning);
  (b) state that the 15.3 violation has no effect before the pull.
- P5 (StartOfPlay, 2026-12-12): entered from the P5 Step B report (proposed GAP-015, 016 and 018,
  merged by the reviewer).
- P5 review (2026-12-12, rules-reviewer round 2; refuter verdict in proposals/P5-refutation.md + reviewer APPROVE, so D6 is satisfied): part (c) (a substitution after the readiness signal) is **weak**: 5.3 ("A team may make
  unlimited substitutions after a goal is scored and before their team signals readiness for the pull")
  only permits substitutions in that window; it does not say a later one is a breach, so 15.3 is not
  shown to apply. Parts (a) and (b) stand. Cross-reference: for (a) (the pull made before both
  signals) see also GAP-019, which covers touching the pull against 7.5.2 / 7.7 (the other pre-catch
  breaches without a remedy). New instance (d), merged from GAP-016: a time-out between both readiness
  signals and the pull (20.2, 20.3, 20.4; `wK5`; pending P6).
- P6 (Stoppages, 2026-12-14): instance (d) **persists with the real module**: after both signals, `timeOut r` has no Stoppages result for every role (`wL2`, `Play/P6Witness.lean`). The "pending P6" mark is answered by this line; the merge stands.
- P6 review round 2 (2026-12-14; DEC-036 Calls touch built; provisional on DEC-036, D5): instance (d) (`wL2`) **changes (QP1-noAttempt)**: before the pull play is dead, so the time-out has two module no-results under `alphabet` (Calls, in the named class QP1-noAttempt, and Stoppages, L2). Not reclassified.

### GAP-016: No time-out rule covers the time between both readiness signals and the pull

- Rules involved: 20.2, 20.3, 20.4
- Type: missing case
- Status: merged into GAP-015 (as instance (d)); pending P6
- Strength: medium (refuter: weakened, reframed as a missing case)
- Found: in Lean (P5 K5)
- Provisional on: P6 (time-outs are not yet modelled; StallCount's stand-in only)
- Weakest precedence layer that resolves it: none
- Situation: Both teams have raised a hand. Before the pull, a player calls a time-out.
- What the text says: 20.2: "After the start of a point and before both teams have signalled
  readiness, a player from either team may call a time-out." 20.3: "After the pull only a
  thrower with possession of the disc may call a time-out." 20.4 covers only an attempt "while
  play is live and when their team has no remaining time-outs". Between the two signals and the
  pull no rule allows, forbids or gives a consequence for a time-out.
- Refuter's verdict (proposals/P5-refutation.md): **weakened (reframe)**: 20.2 and 20.3 do not
  overlap here, so this is a missing case, not a conflict.
- Lean evidence (reachable from `start₅ ⟨A, _⟩`): `wK5` (path `rdy`, both signals; `timeOut
  thrower` has no StallCount result under `alphabet` for every produced input).
- Related candidate (not part of this gap): a time-out called by the thrower inside the 7.5.1
  procedure (after a false start is accepted and before the pivot): `wFsSyncA_timeOut`
  (`Play/P5Candidates.lean`); P6 family.
- Possible resolutions: (a) extend 20.2 up to the pull; (b) state that no time-out is
  possible in that window.
- Cross-reference: GAP-009's P5 line names this witness (`wK5`) as a related candidate.
- P5 (StartOfPlay, 2026-12-12): entered from the P5 Step B report (proposed GAP-017, reframed).
- P5 review (2026-12-12, rules-reviewer round 2; refuter verdict in proposals/P5-refutation.md + reviewer APPROVE, so D6 is satisfied): merged into GAP-015 as instance (d) (the same root: a pre-pull situation with no stated rule).
  This entry is kept (H5) with Status "merged into GAP-015; pending P6"; Type and Strength above are
  its history.
- P6 (Stoppages, 2026-12-14): **persists** as GAP-015 (d) with the real module (`wL2`); "pending P6" answered; the merge stands.

### GAP-017: A call made before the release: 16.1's "play stops" during dead play (8.1.1), 7.8 vs 8.1.3, and 10.2.1 / 15.9

- Rules involved: 7.5, 7.8, 16.1, 8.1, 8.1.1, 8.1.3, 10.2.1, 15.9, Definitions ("Play")
- Type: (i) missing case; (ii) settled by the text (7.5 "(7.8 still applies)"); Textual (formerly: contradiction, stands with precedence off)
- Strength: medium (refuter: stands)
- Found: in Lean (P5 K7 (i), K7 (ii)); the 10.2.1 / 15.9 part by reading (refuter's related gap)
- Provisional on: none
- Weakest precedence layer that resolves it: (i) none; (ii) Textual: the approved row `textualK7`
  (`K7ii_prec`, `Play/P5Precedence.lean`); with precedence off it stands (layer verdict kept)
- Situation: (i) After both teams signal readiness, the defence calls a false start before the
  pull is released; the pull is then released. (ii) As (i), and a receiver touches the pull and
  drops it.
- What the text says: 7.5: "If a team breaches 7.3 (“false start”) or 7.4 (“offside”) the
  opposing team may call the relevant violation. This must be called before the offence touches
  the disc (7.8 still applies)." 16.1: "Whenever a foul or violation call is made, or a player
  attempts to stop play in any way, play stops immediately and no turnover is possible". 8.1.1:
  play is dead "After the start of a point, until the pull is released"; Definitions, "Play":
  "The time after the Pull has commenced and prior to the scoring of a goal." So 16.1's "play
  stops" has nothing to act on before the release, and nothing says when stopped play restarts.
  8.1: "Play is “dead”, and no turnover is possible:" 8.1.3: "After a call which stops the play
  or any other stoppage, until the disc is checked in". 7.8: "If an offensive player, in-bounds
  or out-of-bounds, touches the disc before it hits the ground, and the offensive team fails to
  subsequently establish possession, that is a turnover (a “dropped pull”)." In (ii) 8.1.3 says
  no turnover is possible and 7.8 (which 7.5 says "still applies") says it is a turnover. The
  refuter's related gap: 10.2.1 ("If play stops before a pass is thrown, all players must return
  to the location they held when the call was made.") and 15.9 ("After a player initiates a
  stoppage incorrectly ...", 15.9.2 "the disc must be returned to the last non-disputed thrower")
  presuppose live play and a thrower, neither of which exists before the pull.
- Refuter's verdict (proposals/P5-refutation.md): **stands** (proposed GAP-019). Related gap
  suggested: 8.1.1 vs 16.1, 10.2.1 and 15.9, included here.
- Lean evidence (reachable from `start₅ ⟨A, _⟩`, `AfterGoal` on and off): `wK7i` (path `rdy ++
  [falseStart call]`: Calls is stopped; `pullReleased` puts the pull in the air while Calls stays
  stopped, and nothing restarts play); `wK7ii` (path `pK7ii`: `discDown` gives Possession
  `[r_13_1_1, r_13_1_4, r_8_1, r_7_8]`, two different results); `K7ii_prec` (the
  `textualK7` row resolves it; without it, it stands).
- Possible resolutions: (a) state that a 7.5 call before the release stops nothing until the
  pull lands, then 7.5.1 / 7.5.2 apply; (b) state whether 7.8 or 8.1.3 governs a dropped pull
  with a 7.5 call pending.
- P5 (StartOfPlay, 2026-12-12): entered from the P5 Step B report (proposed GAP-019).
- P5 review (2026-12-12, rules-reviewer round 2; refuter verdict in proposals/P5-refutation.md + reviewer APPROVE, so D6 is satisfied): (i) **stands** (missing case). (ii) is reclassified from "contradiction" to "settled by the text
  (7.5 '(7.8 still applies)'); Textual": 7.5's parenthesis ranks 7.8 over the stop, so `textualK7` is
  text-backed and is now an approved Textual row; the layer verdict "stands with precedence off" is
  kept. This entry absorbs GAP-018 (a): a false start called and accepted before the release (`wK20`,
  residue R2 `wRes_start`; provisional DEC-014) is an instance of (i), a call made before the release.

### GAP-018: 7.5.1's remedy when none of 7.9–7.12 can apply (narrowed: the false start resolved after a dropped pull)

- Rules involved: 7.5, 7.5.1, 7.8, 7.9, 7.10, 7.11, 7.12, 13.7
- Type: missing case
- Strength: strong (refuter: stands)
- Found: in Lean (P5 K20, K8; search residue R2; related K16)
- Provisional on: DEC-014 (no same-event StartOfPlay remedy signal)
- Weakest precedence layer that resolves it: none
- Situation: (a) Both teams signal readiness, the defence calls a false start and the receiving
  team accepts it before the pull is released. (b) The defence calls a false start while the
  pull is in the air; a receiver touches the pull and drops it (a dropped pull); the call is then
  accepted.
- What the text says: 7.5.1: "If the defence chooses to call a false start, the thrower must
  establish a pivot point as per 7.9, 7.10, 7.11, or 7.12 and then play restarts as soon as
  possible as if a time-out had been called at that location". 7.9–7.12 each describe a pull
  that has been caught or has landed (7.9 "If an offensive player catches the pull", 7.10 "If
  the disc initially contacts the playing field", 7.12 "If the disc contacts the out-of-bounds
  area"). In (a) there is no thrower and no pulled disc, so none of 7.9–7.12 can apply. In (b)
  7.5 says "(7.8 still applies)": the dropped pull is a turnover, the pulling team now has the
  disc, and 7.9–7.12 do not cover that location.
- Refuter's verdict (proposals/P5-refutation.md): **stands** (proposed GAP-020, whose quotation
  of 7.5.1 was wrong and is corrected here). The two cases above are the refuter's.
- Lean evidence (reachable from `start₅ ⟨A, _⟩`, `AfterGoal` on and off): `wK20` (primary; path
  `rdy ++ [falseStart call]`, then `accept`: StartOfPlay records the remedy (`fs := awaitPivot`)
  with the disc not in play; Possession and StallCount have no result); `wK8` (path `pK8pre`:
  Start and Possession have no result on the acceptance). K8's missing result comes from reading
  the caller's side relative to the current offence (roles, not players, Q13): after the
  turnover the calling team is the offence, so 7.5.1's "the defence chooses" no longer matches.
  Follow-on: `wRes_start` (a further `accept` after (a): no Calls clause, no StartOfPlay
  result). Related: `wK16` (after the dropped pull, "the offence" in 7.5 is the pulling team).
- Possible resolutions: (a) state that a false start accepted before the release leads to a
  re-pull or to the receivers starting at a stated place; (b) state how 7.5.1 combines with a
  dropped pull.
- P5 (StartOfPlay, 2026-12-12): entered from the P5 Step B report (proposed GAP-020 with K16).
- P5 review (2026-12-12, rules-reviewer round 2; refuter verdict in proposals/P5-refutation.md + reviewer APPROVE, so D6 is satisfied): narrowed to (b): a false start resolved after a dropped pull (7.5 "(7.8 still applies)" makes
  it a turnover; 7.9–7.12 do not cover the new location). Type missing case; it **stands**; witness
  `wK8` (and `wK16`). Former scope (a) (accepted before the release, `wK20`, residue R2) is recorded as
  merged into GAP-017 (i), still provisional DEC-014.

### GAP-019: Touching the pull against 7.5.2 or 7.7: the 16.2 remedies speak of "the pass" and "the thrower"

- Rules involved: 7.5.2, 7.7, 16.2.3, 16.2.4.1, 16.2.4.2.1, 13.1.2, 13.1.3, 15.3, Definitions
  ("Pull", "Thrower")
- Type: missing case
- Strength: medium (refuter: weakened, residue stands)
- Found: in Lean (P5 K10, K12; search residue R1)
- Provisional on: DEC-001 (whether 16.2.4 applies after the pull) for the K10 part
- Weakest precedence layer that resolves it: none
- Situation: (a) The receiving team calls offside while the pull is in the air and then catches
  it anyway. (b) A defender catches the untouched pull. (c) A defender catches the untouched
  pull (or a pass) and the disc then goes out of bounds before possession is established.
- What the text says: 7.5.2: "If the offence chooses to call offside, they must let the disc
  hit the ground untouched and then resume play as if a brick has been called (no check is
  required)." 7.7: "No player on the defensive team may touch the disc after a pull until a
  member of the offensive team contacts the disc or the disc hits the ground." 16.2.3: "is
  called or occurs when the disc is in the air, ... then play continues until possession has been
  established." 16.2.4.1: "If the team that called the foul or violation gains or retains
  possession as a result of the pass, the play stands." 16.2.4.2.1: "the disc will be returned
  to the thrower for a check". Definitions, "Pull": "The pull is not considered a legal pass."
  13.1.2: a turnover when "a defensive player establishes possession of a pass (an
  “interception”)". The remedies speak of "the pass" and "the thrower"; whether they fit the
  pull (and the puller) is not stated.
- Refuter's verdict (proposals/P5-refutation.md): proposed GAP-021 and GAP-022 **weakened**:
  touching the pull against 7.5.2 or 7.7 is a violation (15.3); 16.2.4.2.1 returns the disc "to
  the thrower", which is the puller (Def. "Thrower"); 13.1.2 covers "a pass" only. If 7.5.2
  governs, the catch is a violation with no remedy.
- Lean evidence (reachable from `start₅ ⟨A, _⟩`, `AfterGoal` on and off): `wK10` (path `pK10`:
  the catch is an ordinary catch with the offside call still pending); `wK12` (path `pK12`: no
  Possession result when the defender establishes possession; StartOfPlay has no result on the
  catch); `wRes_pos` (residue R1: after the defender's catch of the pull, or of a pass,
  `discOut` has no Calls or Possession clause).
- Possible resolutions: (a) state a remedy for touching the pull against 7.5.2 / 7.7 (e.g. the
  receiving team's choice, a re-pull); (b) state that 16.2 applies to the pull, with its "pass" meaning the
  pull and "the thrower" the puller.
- P5 (StartOfPlay, 2026-12-12): entered from the P5 Step B report (proposed GAP-021 and 022, plus
  residue R1).
- P5 review (2026-12-12, rules-reviewer round 2; refuter verdict in proposals/P5-refutation.md + reviewer APPROVE, so D6 is satisfied): (a) and (b) **stand, weakened**. Definitions, "Interception": "When a player on the defensive
  team establishes possession of a throw by a player on the offensive team." The pull is thrown by
  the defence, so a defender's catch of the pull is not an interception either. (c) is **downgraded to
  a modelling artefact**: 11.2 says the out-of-bounds area excludes "defensive players, who are always
  considered “in-bounds”", so a defender holding the caught disc is never out of bounds, and the
  no-result in `wRes_pos` (an out-of-bounds event right after a defender's catch) shows an encoding
  omission, not a rule gap. Residue R1 moves to the candidates / artefacts list in
  REPORT.md.

### GAP-022: The time-out allotment, and what uses one up, are never stated

- Rules involved: 20.2, 20.3, 20.4, 19.1.2, 19.2.1.2, 7.5.1
- Type: missing case
- Status: proposed in P6 Step B (2026-12-14, `proposals/P6-stepB-report.md`); pending the P6 refutation pass and the reviewer's family map (proposal P6 §6). Type and Strength are proposals.
- Strength: moderate (proposed)
- Found: in Lean (P6 L1, L31; instances L3, L24, L25; reading note L21)
- Provisional on: the parameter n (standing answer Q1; DEC-033: one n for both teams); DEC-026
  (no Core decrement; layer `TOAccounting`)
- Weakest precedence layer that resolves it: none
- Situation: A team calls time-outs during a game. How many does it have, and when is one used
  up?
- What the text says: 20.4: "If the thrower attempts to call a time-out while play is live and
  when their team has no remaining time-outs, play is stopped." 19.1.2: "the player must choose
  either to be substituted, or to charge their own team with a time-out." Both presuppose a number
  of time-outs per team; no rule in this edition states it, its period (game or half), or that
  calling a 20.2 / 20.3 time-out uses one. With none left: before the pull 20.2 still says "a
  player from either team may call a time-out" (L3); in dead play after the pull 20.3 still allows
  the thrower's time-out, since 20.4 needs live play (L24, GAP-009's dead-play part); a time-out
  called during a running time-out is allowed again (L25). Whether 7.5.1's "as if a time-out had
  been called" uses one is not stated (L21).
- Lean evidence (reachable): `allot_matters` (`catchBase6 ++ [timeOut thrower]`: Stoppages
  `[r_20_3, r_20_4]` at n = 0, `[r_20_3]` at n = 1, 2); `noDecrement_core` (`pTO`, layer off:
  `toLeftA` stays 1; on: 0); `wL3` (n = 0: `r_20_2` grants); `wL24` (n = 0, dead play: `r_20_3`
  alone); `wL25` (a second `r_20_3`).
- Possible resolutions: (a) state the allotment per team and period (e.g. in an appendix); (b)
  state that calling a time-out uses one; (c) state what a time-out called with none left does
  before the pull and in dead play.
- P6 (Stoppages, 2026-12-14): entered from the P6 Step B report (L1, L31, L3, L24, L25, L21).
- P6 Step B review round 1 (2026-12-14; D6: refuter verdicts in the Step B review, reviewer CHANGES; classification above kept, this line records the verdicts): (L1, L31) stand. L25 **weaker** (it folds into L1: with no stated allotment, a time-out during a time-out has nothing to count against). L21 **weaker** (a reading note on 7.5.1, not a missing case). L24 is GAP-009's dead-play part (cross-reference; GAP-009's P6 line).

### GAP-023: No time-out rule for a thrower whose pass is in the air, or for a receiver or defender after the pull

- Rules involved: 20.3, 20.4, Definitions ("Thrower"), 15.3
- Type: missing case
- Status: proposed in P6 Step B (2026-12-14, `proposals/P6-stepB-report.md`); pending the P6 refutation pass and the reviewer's family map (proposal P6 §6). Type and Strength are proposals.
- Strength: weak (proposed)
- Found: in Lean (P6 L37, L4; the search's variant: the thrower role with the disc loose after the pull)
- Provisional on: none
- Weakest precedence layer that resolves it: none
- Situation: (a) The thrower has just released a pass and, with time-outs left, forms a "T"
  while the pass is in the air. (b) After the pull, a receiver or a defender calls a time-out.
- What the text says: 20.3: "After the pull only a thrower with possession of the disc may call a
  time-out." 20.4 covers only an attempt "when their team has no remaining time-outs". Definitions,
  "Thrower": "The offensive player in possession of the disc, or the player who has just thrown the
  disc prior to when the result of the throw has been determined." So in (a) the player is the
  thrower but not "with possession", and has time-outs left: neither 20.3 nor 20.4 applies. In (b)
  20.3 says "only a thrower"; no consequence is stated for anyone else.
- Lean evidence (reachable from `start₆ ⟨A, _⟩ 1`): `wL37` (`catchBase6 ++ [pass]`, then `timeOut
  thrower`: Stoppages has no result, no global successor under `alphabet`; the `thrower` role is
  the releaser: Possession's current thrower is the releaser's team); `wL4` (`catchBase6`, then
  `timeOut receiver` / `timeOut marker`: no Stoppages result). The global search also finds
  `timeOut thrower` with the disc on the ground after the pull (no player in possession): no
  Stoppages result (`scripts/global6-search-output.txt`, bucket "L4 (no player in possession …)").
- Possible resolutions: (a) state that a time-out attempt without possession has no effect, or
  apply 20.4's penalty; (b) state the consequence of a non-thrower's time-out after the pull (a
  violation, 15.3?).
- P6 (Stoppages, 2026-12-14): entered from the P6 Step B report (L37, L4).
- P6 Step B review round 1 (2026-12-14; D6: refuter verdicts in the Step B review, reviewer CHANGES; classification above kept, this line records the verdicts): (a) and (b) **weaker**. Rules involved add 16.1 and 15.9. What the text says, added: 16.1: "Whenever a foul or violation call is made, or a player attempts to stop play in any way, play stops immediately and no turnover is possible (unless in situations specified in 15.9, 16.2, and 16.3)"; 15.9: "After a player initiates a stoppage incorrectly ..."; Definitions, "Stoppage of play" includes a "time-out". Restated: **the model does not route non-call stop attempts (a refused time-out, a time-out with the disc loose) through 16.1 / 15.9 (a coverage limitation)**; refuter: WEAKER. DEC-036 (option (a)) routes them through Calls as a P6 touch (design note `proposals/P6-calls-touch.md`, to be reviewed before it is built). Until the touch is built and the witnesses re-run, (a), (b) and the search variant are **not counted as distinct gaps** (DEC-036 condition 5).
- P6 review round 2 (2026-12-14; DEC-036 Calls touch built; provisional on DEC-036, D5): **(a) and (b) reclassified (D6) to the named situational class QP6-attempt** with this evidence: in live play the time-out attempt is a 16.1 attempt in Calls (`Calls.Core.r_16_1_attempt_noCall`: play stops, 15.9 on `respond incorrect`), and Stoppages' no-result is the class QP6-attempt (`wL37`, `wL4`). Leftovers, **pending** (DEC-036 condition 5): (a) nothing says what happens to the pass in the air when play stops on a time-out attempt (`wL37`); the search variant (the thrower role with the disc loose after the pull) is dead play, so Calls has no clause (QP1-noAttempt) and Stoppages none: still pending.

### GAP-026: The injured player's choice is not tied to the restart or the next point, and some causes have no choice

- Rules involved: 19.1.2, 19.1.3, 19.1.6, 19.2.1.2, 10.1, 4.5.1
- Type: missing case
- Status: proposed in P6 Step B (2026-12-14, `proposals/P6-stepB-report.md`); pending the P6 refutation pass and the reviewer's family map (proposal P6 §6). Type and Strength are proposals.
- Strength: weak (proposed)
- Found: in Lean (P6 L27 (a), L34 (a), L29, L8)
- Provisional on: DEC-027 (the cause is a parameter of the injury call) for (c) and (d); (a) and
  (b) hold for every cause and for wounds
- Weakest precedence layer that resolves it: none
- Situation: (a) Play is about to restart with a check while the injured player has not chosen
  (or chose to be substituted and the substitution has not happened). (b) A receiver is injured
  while the pass is in the air, catches it for a goal, and the next point is due before the
  choice. (c) The injury was caused by an opponent and the player charges a time-out. (d) The
  injury in the air was the result of a foul by an opponent.
- What the text says: 19.1.2: "the player must choose either to be substituted, or to charge their
  own team with a time-out." 19.1.3: "If the injury was caused by an opponent, the player may choose
  to stay or to be substituted." 10.1: "play must restart as quickly as possible with a check."
  4.5.1: "the next point starts immediately". 19.1.6: "If the injury is not the result of a foul by
  an opponent, the completion or turnover stands, and play restarts there after the stoppage." No
  rule orders the choice against the check or the next point; 19.1.3 offers no time-out; 19.1.6
  says nothing for a foul by an opponent.
- Lean evidence (reachable): `wL27` (the check-in with the choice pending, and with `subChosen`:
  no Stoppages result); `wL34` (`pInjGoal`: the goal is recorded, `pointStarts` has no Stoppages
  result with `AfterGoal` on and off: L34 (a); with the layer on `playerChoice` has no successor
  after the goal: L34 (b), a layer effect, not part of this gap); `wL29`; `wL8`.
- Possible resolutions: (a) state that the choice is made before the check (or the next point);
  (b) state what 19.1.3 allows for a time-out; (c) state what follows a foul by an opponent in
  19.1.6 (17.x).
- P6 (Stoppages, 2026-12-14): entered from the P6 Step B report (L27 (a), L34 (a), L29, L8).
- P6 Step B review round 1 (2026-12-14; D6: refuter verdicts in the Step B review, reviewer CHANGES; classification above kept, this line records the verdicts): (a) **weaker** (10.4: the check needs the players "ready"; it also absorbs R-P6-1's first half, a choice while 19.1.6's play continues). (b) = L34 (a) **weaker**: an ordering finding only, since the no-result comes from the `r_4_5` guard ("no choice pending"). (c) = L29 **refuted**: 19.1.3 does not offer a charge; the case is class QP6-option, not a gap. (d) = L8 **weaker**, deferred to P7's foul route.

### GAP-027: A check-in while a time-out runs, or before the 19.2.3 judgment; the judgment after the call is resolved

- Rules involved: 10.1, 20.2, 20.3, 19.2.3, 8.1.3
- Type: missing case
- Status: proposed in P6 Step B (2026-12-14, `proposals/P6-stepB-report.md`); pending the P6 refutation pass and the reviewer's family map (proposal P6 §6). Type and Strength are proposals.
- Strength: weak (proposed)
- Found: in Lean (P6 L35, L27 (b), L40 (search residue))
- Provisional on: none
- Weakest precedence layer that resolves it: none
- Situation: (a) During the 75 seconds of a time-out, a foul is called and accepted, and the disc
  is checked in. (b) After a technical stoppage called while the pass was in the air, the disc is
  checked in before the players have said whether the call affected play. (c) As (b), but the
  technical call is accepted (resolved) first, and the players then agree it did not affect play.
- What the text says: 20.3: "The time-out starts when the “T” is formed, and lasts seventy-five
  (75) seconds." 10.1: "play must restart as quickly as possible with a check." 19.2.3: "After a
  technical stoppage called while the disc is in the air, or if play has continued unknowingly:"
  19.2.3.1 / 19.2.3.2 decide the restart by the judgment. No rule says whether a check may end a
  running time-out, or come before the judgment, nor how the judgment relates to the resolution of
  the technical call.
- Lean evidence (reachable from `start₆ ⟨A, _⟩ 1`): `wL35` (`pL35`: the check-in has no
  Stoppages result); `wL27` third part (`pTechAir ++ [respond accept]`, then the check-in: no
  Stoppages result); `wL40` (`pTechAir ++ [respond accept]`, then `affectsPlay false`: neither
  Stoppages nor Possession has a result, while the 19.2.3 judgment is still pending).
- Possible resolutions: (a) state that a time-out runs to its end before any check; (b) state that
  the 19.2.3 judgment precedes the check and is part of resolving the technical call.
- P6 (Stoppages, 2026-12-14): entered from the P6 Step B report (L35, L27 (b), L40).
- P6 Step B review round 1 (2026-12-14; D6: refuter verdicts in the Step B review, reviewer CHANGES; classification above kept, this line records the verdicts): (a) **weaker** (10.1: "at the completion of a time-out" places the check after the 75 s). (b) **weaker**. (c) = L40 **artefact** of the earlier "technical call pending" guard, which 19.2.3 does not state; the guard is removed and both modules now fire (`wL40`).
- P6 review round 2 (2026-12-14; DEC-036 Calls touch built; provisional on DEC-036, D5): (a)'s witness `wL35` changes: the granted time-out also opens Calls' attempt slot, so the check-in during the 75 s is a check-in directly (10.1 closes the attempt slot) and Stoppages has no clause (`phase = running`); the old path's foul call now finds the slot occupied (A21).

### GAP-028: Equipment (10.3) and a wound (19.2.1.2) outside the stoppage they extend

- Rules involved: 10.3, 8.1.1, 8.1.2, 8.1.4, 16.1, 19.2.1, 19.2.1.2, 19.2.2
- Type: missing case
- Status: proposed in P6 Step B (2026-12-14, `proposals/P6-stepB-report.md`); pending the P6 refutation pass and the reviewer's family map (proposal P6 §6). Type and Strength are proposals.
- Strength: weak (proposed)
- Found: in Lean (P6 L17, L38, L12)
- Provisional on: none
- Weakest precedence layer that resolves it: none
- Situation: (a) During live play a player calls "equipment". (b) Before the pull (dead play, no
  stoppage) a player calls "equipment". (c) During a foul stoppage, a player's bleeding wound needs
  more than 70 seconds.
- What the text says: 10.3: "Any player may briefly extend a stoppage of play to fix faulty
  equipment (“equipment”), but active play may not be stopped for this purpose." No consequence is
  stated for (a) (16.1 "a player attempts to stop play in any way, play stops immediately"; 19.2.2
  is the thrower's exception); in (b) play is not active but there is no stoppage to extend.
  19.2.1.2 sits under 19.2.1 (a technical stoppage); (c) has no technical stoppage.
- Lean evidence (reachable): `wL17_L38` (`catchBase6` and the start: `equipmentFix` has no
  Stoppages result); `wL12` (a foul stoppage: `limitExceeded (wound thrower)` has no Stoppages
  result).
- Possible resolutions: (a) state the consequence of an "equipment" call in live play; (b) allow
  10.3 in any dead play; (c) state that 19.2.1.2 applies in any stoppage.
- P6 (Stoppages, 2026-12-14): entered from the P6 Step B report (L17, L38, L12).
- P6 Step B review round 1 (2026-12-14; D6: refuter verdicts in the Step B review, reviewer CHANGES; classification above kept, this line records the verdicts): (a), (b) and (c) **weaker**. (a): Rules involved add 16.1 and 15.9; What the text says, added: 16.1 "or a player attempts to stop play in any way, play stops immediately" and 15.9 "After a player initiates a stoppage incorrectly ...". Restated: **the model does not route an "equipment" call in live play through 16.1 / 15.9 (a coverage limitation)**; refuter: WEAKER; DEC-036 routes it through Calls (to be reviewed before it is built); not counted as a distinct gap until then. (c) = L12: the technical-only guard read 19.2.1.2's "if" as "only if" (D1); a second reading `r_19_2_1_2_limit_any` (any stoppage) is added, the two are not ranked, and L12 is restated as **ambiguous wording** (`wL12`). (b) is not affected by DEC-036.
- P6 review round 2 (2026-12-14; DEC-036 Calls touch built; provisional on DEC-036, D5): **(a) reclassified (D6) to QP6-attempt** with this evidence: an "equipment" call in live play is a 16.1 attempt in Calls (`equipmentFix r` carries its caller, DEC-036 addendum; `wL17_L38`); 15.9.3 after `equipmentFix r` is provisional and never headlined. The other reading (equipment is not a "stoppage" in the Definitions, so 15.9 does not apply) adds no clause and no witness depends on it. (b) and (c) unaffected.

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
- P5 (StartOfPlay, 2026-12-12): **persists** from the **global start** `start₅ ⟨A, _⟩` (no stand-in; path via `catchBase`, the pull caught and possession established, no reading of K14), with the `AfterGoal` layer on and off; failing step re-stated on StallCount with the P5 views and inputs (`gap002_P5`, `Play/PlayGaps5.lean`).
- P6 (Stoppages, 2026-12-14): **persists** from `start₆ ⟨A, _⟩ 1` (`gap002_P6`, `Play/PlayGaps6.lean`).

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
- P5 (StartOfPlay, 2026-12-12): **persists** from the **global start** `start₅ ⟨A, _⟩` (no stand-in; path via `catchBase`, the pull caught and possession established, no reading of K14), with the `AfterGoal` layer on and off; failing step re-stated on StallCount with the P5 views and inputs (`gap001_P5`, `Play/PlayGaps5.lean`).
- P6 (Stoppages, 2026-12-14): **persists** from `start₆ ⟨A, _⟩ 1` (the real Stoppages module, no stand-in; `AfterGoal` and `TOAccounting` on; path via `catchBase6`): `gap001_P6`, `Play/PlayGaps6.lean`.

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
- P5 (StartOfPlay, 2026-12-12): **persists** from the **global start** `start₅ ⟨A, _⟩` (no stand-in; path via `catchBase`, the pull caught and possession established, no reading of K14), with the `AfterGoal` layer on and off; failing step re-stated on StallCount with the P5 views and inputs (`gap004_P5`, `Play/PlayGaps5.lean`).
- P6 (Stoppages, 2026-12-14): **persists** from `start₆ ⟨A, _⟩ 1` (`gap004_P6`, `Play/PlayGaps6.lean`).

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
