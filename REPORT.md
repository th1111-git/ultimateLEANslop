# Where the stall-count rules do not determine the outcome

*A machine-checked reading of Section 9 of the WFDF Rules of Ultimate 2025-2028*

All rule numbers and quotations refer to `refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`.
"The text does not determine" means the written rules either give no answer or give more
than one answer. It is a claim about the text, not about how games are played or how the
rules are meant.

## 1. Summary

We transcribed the stall-count rules (Section 9) and the calls that interact with the count
into Lean 4, a proof assistant. We then checked two properties over every reachable game
situation in the model. **Totality:** the text always says what the count becomes.
**Determinism:** it never gives two different answers. Both fail. Every failure falls into
one of 11 gaps and 2 observations (`GAPS.md`):

- 3 conflicts, where two or three rules apply and disagree (GAP-006, 011, 010);
- 2 cases of ambiguous wording (GAP-007, 012);
- 5 missing cases, where no rule gives an answer (GAP-003, 008, 009, 005, 013);
- 1 unstated assumption (GAP-002).

An independent reviewer tried to refute each gap from the rule text alone. That review
moved two entries to "observations" (GAP-001, GAP-004) and downgraded others.

We then formalised the rulebook's own conflict-resolution principle: "some rules cover
specific situations and override the general case" (Introduction). It resolves one gap,
GAP-006, and only because of how substitution is encoded. Under an equally faithful
encoding it resolves none. It also resolves the "both teams agree it had no effect"
variants of four entries, but that relies on a precedence the text states outright (16.3),
not on specificity. GAP-011 (offsetting fouls) survives every configuration.

## 2. Background

**For readers who don't play ultimate.** In ultimate the player holding the disc (the
*thrower*) may not run. One defender, the *marker*, counts aloud: "Stalling one, two, ...
ten" (9.1). If the thrower has not released the disc when the marker starts to say "ten",
possession passes to the other team (a *stall-out*, 13.2.2). There are no referees:
players make *calls* (fouls, violations, infractions), and the opponent either *accepts* or
*contests* them (15.4-15.10). After play stops, the count must restart at a number fixed by
the rules (9.5). For example, it restarts at one after an accepted breach by the defence
(9.5.1), and at "maximum six" after most other calls (9.5.5). "Maximum n" means one more
than the last number said, capped at n (9.6.1). Most of the gaps concern which restart
number applies.

**For readers who don't use Lean.** Lean is a programming language in which definitions and
proofs are checked by a small trusted kernel. If the project builds (`lake build`), every
theorem stated in it has been mechanically checked. There are no unproved assumptions: the
build contains no `sorry`, no `axiom` and no `native_decide`. We use Lean in two ways: to
state the rules exactly, and to prove facts about concrete game situations. Typical facts
are "this situation can arise" and "in this situation the rules allow two different
results".

## 3. Method

**State and events.** The model state records only what Section 9 needs:
- the phase of play: live, stopped, or waiting for a pivot after a turnover (8.1, 8.2);
- the count: either the next number to be said, or the last number said;
- whether the count is paused after a travel (18.2.5.2);
- whether the marker is within 3 m (9.3.2);
- whether all defenders are legally positioned (9.3.3);
- whether a delay warning has been given (8.5.2).

Every field is bounded, which gives 1,056 states in all. *Events* are the things that
happen: the marker says a number, leaves the 3 m radius, is replaced; a pivot is
established; a pass is completed or not; a call is made and resolved; a check; a time-out.
That is 167 events in all, 150 of them call-and-resolution pairs.

**Judgment calls are inputs.** Anything the rules leave to a player's opinion is a parameter
of the event, never something the model decides. That covers whether a foul is accepted,
contested, retracted, agreed to have had no effect (16.3), or an incorrect stoppage (15.9),
and whether an injured player charges a time-out.

**Rules as a relation.** `Core s e s'` reads "in state `s`, event `e` may lead to state
`s'`". It has one constructor per rule clause, named after the rule (`r_9_5_2`), with the
clause's text in a comment above it. A transition exists only where some clause says so.
Where a clause is unclear, we encode only what it says and log the problem.

**Two properties.** *Total*: for every reachable state and every event there is at least one
successor. *Deterministic*: there is at most one. A failure of either is a concrete
counterexample: a state and an event that a reader can check against the rulebook.

**Exhaustive search and witnesses.** A search program (`scripts/Search.lean`) tries every
state and event. It assigns each failure to a named family and records the shortest path
from the start of play to it. For each family we then state a Lean theorem about one
realistic situation, for example "at 'Stalling five' ...". Each theorem proves both that the
situation is reachable, by an explicit sequence of events, and that it has no successor or
two different ones. We also prove that the relation and the executable candidate function
the search uses agree exactly (`rules_iff`), so the search and the proofs talk about the
same rules.

**Independent review.** Twice, a fresh language-model agent that could see only the rulebook
and `GAPS.md` tried to refute each gap: with a rule elsewhere in the book, a precedence
clause, or a misreading. Its verdicts (stands / weakened / refuted) and its strongest
counter-argument are recorded in every entry. We applied its corrections and did not hide
its disagreements.

## 4. Four layers

The model is built in four layers. Each layer can be switched on or off, so we can measure
its effect on the results.

1. **Core:** the transcribed clauses only.
2. **Frames:** three "nothing changes" defaults for events no rule mentions in that
   situation:
   - establishing a pivot when none is required;
   - a delay warning outside 8.5;
   - a check when play is not stopped.

   These are reasonable, but they are defaults the text does not state, so they live
   outside `Core`. All results are reported with frames on and off. The frames cover up
   exactly those three situations, none of which is a stall-count gap. Because they never
   change the state, they also never change which situations are reachable
   (`reachable_frames_iff`).
3. **Reachability:** the properties are checked only for states reachable from the start
   of play (after the pull, before the pivot is established; 8.1.2). Failures that occur
   only in impossible states are modelling artefacts, not gaps. 456 of the 1,056 states are
   reachable. No gap disappeared under this filter. It did help expose an artefact; see §7.
4. **Precedence:** the Introduction says "some rules cover specific situations and override
   the general case". We encode this as three separately switchable layers of
   (higher clause, lower clause) pairs. A clause fires only if no applicable clause outranks
   it.
   - **Textual:** the text itself ranks the clauses. The only instance is 16.3, "This rule
     is not superseded by any other rule", applied to 9.5.4, its stall-count consequence.
     Even that involves a reading step: "this rule" literally means 16.3.
   - **SpecificText:** one clause's situations are a strict subset of another's (proved),
     *and* the rule text shows the narrower scope.
   - **SpecificEncoding:** the subset relation holds only because of how events were
     modelled.

   Every layer and every combination of layers is proved free of cycles (`acyclic_*`). A
   cycle would itself have been a finding. Precedence can only remove options, so it cannot
   repair a missing case, and the search confirms it creates no new totality failures.

## 5. Results

Each cell says whether the gap's conflict survives under that configuration. Columns are
cumulative.

| Gap | Type | No precedence | Textual | + SpecificText | + SpecificEncoding |
|---|---|---|---|---|---|
| GAP-006 substituted marker (9.4 / 19.3.1 / 9.5.5) | conflict | stands | stands | stands | resolved* |
| GAP-011 offsetting fouls (9.5.1 / 9.5.2) | conflict | stands | stands | stands | stands |
| GAP-010 check violation (9.5.5.2 / 9.5.2) | conflict | stands | partly | partly | partly |
| GAP-007 stall-out after fast count (13.4.1) | ambiguous | stands | partly | partly | partly |
| GAP-012 injury charged as time-out (19.1.2) | ambiguous | stands | partly | partly | partly |
| GAP-003, 008, 009, 005 | missing | stands | stands | stands | stands |
| GAP-013 | missing (reading only) | not modelled | | | |
| GAP-002 | unstated | stands | stands | stands | stands |

\* Only under the main model's substitution encoding; see §6. "Partly": only the variant
where both teams agree the call had no effect is resolved (9.5.4 wins by 16.3). Every
accepted, contested, retracted or incorrect variant still stands. The SpecificText layer is
empty: the search found exactly one pair of overlapping clauses where one strictly contains
the other, and that pair is encoding-only.

Determinism fails under every combination of layers and frames (`not_deterministicP`, via
GAP-011). Totality fails with frames on and off (`not_total`, via GAP-002); under
precedence this is shown by the search (identical totality failures in every configuration)
rather than by a separate theorem. The strongest entries:

- **GAP-011, offsetting fouls.** A receiver and defender call fouls on each other while a
  pass is in the air; both are accepted; the disc returns to the thrower (17.9.1). Both
  "After an accepted breach by the defence ... “Stalling one (1)”" (9.5.1) and "After an
  accepted breach by the offence ... maximum nine (9)" (9.5.2) apply. 17.9.1 decides who
  gets the disc, not the count. 15.12 (resolve breaches in reverse order) does not settle
  simultaneous contact (17.9.2).
- **GAP-006, substituted marker.** 9.4 restarts the count at one when "a different player
  becomes the marker". 19.3.1 has a substitute "take on the full state (location,
  possession, stall count etc)". An injury is itself a "Call" (Definitions), so 9.5.5 also
  applies.
- **GAP-003, no last number.** "Maximum n" is defined from "the last agreed number fully
  uttered prior to the call" (9.6.1). If the call comes before the marker has said "one", or
  after a false start (7.5.1 restarts "as if a time-out had been called"), there is no such
  number.

## 6. Specificity depends on the encoding

The specificity principle resolved one gap, GAP-006. In the main model, substitution is a
flag on a marker change: `markerSwitch (bySubstitution : Bool)`. 9.4 applies to every
marker change and 19.3.1 to those with the flag set. So 19.3.1's situations are strictly
contained in 9.4's, and "specific overrides general" lets 19.3.1 win.

But 19.3.1 is about substitutes in general ("Substitute players take on the full state
..."), not only substituted markers. `Robustness.lean` re-encodes substitution as its own
event for any player (marker, thrower, other). 9.4 then applies whenever "a different
player becomes the marker": a plain change of marker, or a substituted marker. The two
clauses still overlap (a substituted marker) and still disagree there. Now neither contains
the other, though: a substituted thrower falls only under 19.3.1, and a plain marker change
only under 9.4. No specificity pair can be justified, and GAP-006 stands under every layer.

The lesson is general. Whether one rule is "more specific" than another, measured
mechanically, depends on choices the modeller makes about how to split events. That is why
precedence pairs that rest on such a choice are kept in their own layer
(`SpecificEncoding`), and why every verdict is reported with the weakest layer it depends
on.

## 7. Limitations

**Artefacts.** Two failure families come from the model, not the rules, and are not counted
as gaps.
- *Counting after "ten".* Once 13.2.2's "results in a stoppage of play" was transcribed,
  this case shrank to a single path: play is restarted with a check after "ten" without any
  stall-out call. 13.3 forbids that ("they must make the appropriate call immediately"),
  but the model treats calls and checks as independent inputs.
- *Retracting offsetting fouls.* 17.9.1 involves two calls, which the model represents as
  one event.

**Not modelled.**
- What happens while a pass is in flight (16.2), simultaneous separate calls (9.5.5.1),
  player positions, which team has possession, and time-outs remaining (hence GAP-013 has
  no witness).
- The discussion that can follow a contest (15.10, 13.3). Calls arrive already resolved.
- The change of possession caused by turnover calls. The model applies 9.5 to those calls
  literally.

**Modelling choices that affect results.**
- A pick is not encoded as anyone's breach, because 18.3 does not say whose it is (GAP-004).
- The model encodes the 20.3 reading of a charged time-out as one option alongside 9.5.5,
  without taking a side (GAP-012).
- The frames (§4).

**Reading-found vs Lean-found.** Ten gaps have Lean witnesses. GAP-013 and the "noted while
reading" items in `GAPS.md` come from reading only. Lean-found means the transcription
yields no answer or two answers in a reachable situation; that is only as faithful as the
transcription. The first review checked every quotation then in `GAPS.md` word for word
against the PDF; the second checked those in GAP-011 and GAP-012; quotations added later
were checked against the extracted PDF text by script.

**Reviews.** The reviewer was a language model with access only to the rulebook and
`GAPS.md`. It is independent of the modelling, but it is not a rules committee. Strengths
are judgments.

**One edition, one section.** Only the 2025-2028 WFDF edition, and only the stall count and
the calls that touch it.

## 8. Future work

- **A "call pending" state.** Record that a stoppage's call has not yet been resolved, and
  forbid a check until it is. This should remove the "counting after ten" artefact, and it
  is needed to model the contest-then-agree lifecycle (15.10, 13.3) behind GAP-007.
- **Pass rules.** Model the pass in flight and continuation after a call (16.2, 18.1.5,
  18.2.6, 13.4.2-3, 9.5.5.1). GAP-011's real scenario happens during a pass, and several
  "noted while reading" items need it.
- **Time-out accounting.** Track time-outs remaining, so that GAP-013 and the dead-play
  part of GAP-009 can get witnesses.
- **USA Ultimate comparison.** Transcribe the corresponding USA Ultimate rules with the
  same Core/Frames/Reachability/Precedence structure. Then check which gaps occur in both
  rulebooks, which occur in only one, and whether either rulebook's wording resolves the
  other's gaps. That rulebook is not in `refs/` yet, and nothing here relies on it.
- **Other sections.** The same method applies to fouls (Section 17) and turnovers
  (Section 13). Section 13 also defines possession changes the stall count depends on.

## 9. Refinement findings (P2; DEC-003, DEFERRED-002)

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

## 10. Module alphabets (P1–P3)

An event outside a module's alphabet leaves its slice unchanged under the `alphabet` and
`full` frame modes ("frames off" in this report means `alphabet`).

- **Calls** (`UltimateLEAN.Play.Calls.alphabet`): `call ..`, `discuss`, `respond _`,
  `claimAffected`, `playOn`, `limitExceeded playOnWindow`, `verify _`,
  `delayWarning check _`, `check ..`, `pass`, `possessionEstablished _`, `pickUp _`,
  `discDown _`. Outside since P3: `delayWarning retrieval _`, `delayWarning preStall _`,
  `catchDisc _`, `catchLost`, `discOut`, `intentionalDrop _`, `handover`,
  `unknowingContinuation` (`new_events_outside_calls`).
- **StallCount** (`UltimateLEAN.Play.Stall.alphabet`): `utter`, `markerLeaves`,
  `markerReturns`, `markerSwitch`, `substitute _`, `positioning _`, `pivotEstablished _`,
  `possessionEstablished _`, `discDown _`, `call ..`, `discuss`, `claimFastCount`,
  `timeOut _`, `timeOutEnds`, `respond _`, and since P3 (T-S1) `discOut`, `claimAffected`.
  `respond contest` joined in P3 (`r_9_4_turnover` on reading (b) of 13.4.3); `catchDisc _`
  joined in P3 (DEC-008, `fact_catchDisc`).
- **Possession** (`UltimateLEAN.Play.Possession.alphabet`, P3): `pass`, `intentionalDrop _`,
  `handover`, `catchDisc _`, `catchLost`, `possessionEstablished _`, `pickUp _`, `discDown _`,
  `discOut`, `pivotEstablished _`, `delayWarning retrieval _`, `delayWarning preStall _`,
  `call ..`, `discuss`, `respond _`, `claimAffected`, `playOn`, `check ..`,
  `unknowingContinuation`, `utter`. Outside: `markerLeaves`, `markerReturns`, `markerSwitch`,
  `substitute _`, `positioning _`, `claimFastCount`, `timeOut _`, `timeOutEnds`, `verify _`,
  `delayWarning check _`, `limitExceeded _`.

Named situational-frame classes of Possession (never gaps): QP3-pivot, QP3-transfer, QP3-res,
QP3-report, QP3-stallOut, QP3-utter, QP3-contest (`proposals/P3-stepA.md` §5.4), and since P3
Step B round 2 (rules-reviewer) QP3-checkNotIn (a `check` that Calls does not turn into a
check-in) and QP3-callNotOpened (a call Calls does not open): the triggering signal belongs to
Calls, so Calls' verdict owns those cases. Candidate, not a class: a defence delay warning outside
8.5.2's situation (no pivot pending; 8.5.2's scope, the text states no consequence). The
`respond contest` no-result class under `alphabet` exists in both Possession (QP3-contest) and
StallCount (T-S1, no turnover signal): `w_respondContest_noResult`. Also frame-covered under
`full` (no Possession clause, D2): `respond accept` while a 13.4.1 fast-count claim is pending
(DEC-007).

**Since P4 (Field).** The events added in P4 (`discRolls _`, `discContact _ _`,
`requestContactPoint _`, `pivotDispute`, `signalBrick`, `signalGoalLine`, `fake`, `stayOrMove _`,
`turnoverLocationIn _`) are outside Calls, StallCount and Possession
(`Field.new_events_outside_calls`, `_stall`, `_pos`); `possessionEstablished` gained two
parameters (`spot`, `goalContacts`) that Calls and StallCount ignore (`calls_ignores_spot`,
`stall_ignores_spot`) and Possession reads only in `r_8_1_2_noCarry_catch` (B6 reading I2).

- **FieldLoc** (`UltimateLEAN.Play.Field.Loc.alphabet`, P4): `discDown _`, `discRolls _`,
  `discContact _ _`, `discOut`, `pickUp _`, `possessionEstablished _ _ _`, `pass`,
  `intentionalDrop false`, `turnoverLocationIn _`, `signalBrick`, `signalGoalLine`, `fake`,
  `stayOrMove _`, `requestContactPoint _`, `pivotDispute`, `pivotEstablished _`,
  `unknowingContinuation`, `call ..`, `respond _`, `claimAffected`, `utter`. Outside:
  `intentionalDrop true`, `catchDisc _`, `catchLost`, `handover`, `discuss`, `playOn`, `check ..`,
  `verify _`, `delayWarning ..`, `limitExceeded _`, `markerLeaves`, `markerReturns`,
  `markerSwitch`, `substitute _`, `positioning _`, `claimFastCount`, `timeOut _`, `timeOutEnds`.
- **Score** (`UltimateLEAN.Play.Field.Score.alphabet`, P4): `possessionEstablished _ _ _` only.

Named situational-frame classes of Field (never gaps; `proposals/P4-stepA.md` §4.5):
QP4-noTurnover (`call ..`, `respond _`, `claimAffected`, `utter` with no turnover signal and no
13.7 snapshot); QP4-lateSignal (`signalBrick` / `signalGoalLine` after the pick-up or outside the
7.12 / 13.11 situation); QP4-act (`fake` outside a pending 13.11 choice, and `stayOrMove _` outside
a pending 13.11 choice **while play is not dead**; `Field.QP4_act`); QP4-noScore (Score:
`possessionEstablished` without the 14.1 inputs); `Field.QP4_move` (8.1.5, META: a movement event,
`stayOrMove _`, `markerLeaves`, `markerReturns`, `markerSwitch`, `positioning _`, in dead play with
no Core result in the receiving module; `stayOrMove _` outside a pending 13.11 choice **in dead
play** is in this class and not in QP4-act, `QP4_move_act_disjoint`). `Field.QP4_move` also names
the dead-play no-results of these events in StallCount (`markerLeaves`, `markerReturns`,
`markerSwitch`, `positioning _` are in its alphabet). Candidates, not classes: a turnover with cause
`returned` (F2), `unknowingContinuation` with no turnover-location candidate (F19), a `pickUp`
while a 13.7.4 / 13.7.5 zone is pending. The `AfterGoal` layer (P4 harness) is a switchable
stand-in for 4.1 / 4.5 (P5), never a frame class.

**Known limitation (P4, rules-reviewer round 1).** In the model, StallCount reads no FieldLoc /
Score field (`Field.stall_ignores_field`). The text ties the count to the pivot: 9.3.1 "once a
pivot point is established after a turnover", 9.3.2 "within three (3) metres of the thrower's
pivot point, or the pivot location", 17.2.2 "the stall count can not be started until a pivot
point is established at the nearest location on the goal line", and 8.5.2.1. This link is not
yet modelled; it matters most for GAP-001 and GAP-002.

**P4 candidates: refutation labels** (`proposals/P4-refutation.md`; labels, not
reclassifications, D6; all remain candidates, D7):
- F2: weakened: likely echo of B18 (a return modelled as a 13.x transfer) plus 10.2.x
  unencoded. Residual (reading-found): is a return that changes possession a "turnover" for
  9.3.1 / 8.5.1?
- F3: folded into F4 (11.8.1 + Def. "Possession" fix the out-of-bounds point).
- F4: the open question is 13.8 vs 11.3.2.1 beside an end zone (`w_F4_besideEZ`,
  `w_F4_besideAttackEZ`); the central-spot witness `w_F4` carries a label-equality artefact
  risk.
- F6: stands.
- F12: artefact risk (the model fixes the 14.1.1 judgment as fact while allowing
  `cannotAgree`).
- F25: stands only with precedence off. No encoded layer removes it
  (`F25_no_competitor`); the SpecificText reading "7.8 / 7.9 over 11.4" (narrower scope,
  `F25_pull_incl`) has no competing Core clause to rank. **P5:** in round 2, 7.8's reading R-b
  (`r_7_8_oob`) competed with `r_11_4` (`F25_competitor_P5`, `K15_prec`). DEC-025 removed R-b from
  Core (not in the text), so both are withdrawn and `F25_no_competitor` holds again on the P5 model;
  F25 = K15 is now GAP-021, reclassified as ambiguous wording (where to restart: 7.9 vs 13.8).
- F26: weakened, close to refuted: 11.2 + Def. "Possession" suggest 11.6 cannot fire; admitted
  only by DEC-009's widened AP-phys (provisional). The same label applies to the `discOut` from
  a defensive catch residue bucket of `scripts/poss-search-output.txt`.
- **P5 residue R1 (artefact, rules-reviewer P5 round 2):** a defender catches the untouched pull
  (or a pass) and the disc then goes out before possession is established: no Calls or Possession
  clause (`wRes_pos`, `Play/P5Candidates.lean`). 11.2 ("except for defensive players, who are always
  considered “in-bounds”") makes this an encoding omission, not a rule gap (formerly GAP-019 (c)).

**Since P5 (StartOfPlay and the global start).** New events: `signalReady _`, `pullReleased`,
`pointStarts`, `limitExceeded pullPrep` (1,144 event values).

- **StartOfPlay** (`UltimateLEAN.Play.Start.alphabet`, P5): `pointStarts`, `signalReady _`,
  `pullReleased`, `substitute _`, `respond _`, `check ..`, `pivotEstablished _`, `catchDisc _`,
  `discContact _ _`, `pickUp _`, `possessionEstablished _ _ _`, `limitExceeded pullPrep`.
  Everything else is outside.
- **Additions to the others:** Calls `pointStarts`; Possession `pullReleased`, `pointStarts`;
  FieldLoc `pointStarts`; Score `pointStarts`; StallCount `pointStarts` **and `check ..`** (Step B
  deviation: `SC.r_7_5_1_check` fires on a check, so `check ..` must be in StallCount's alphabet;
  under `alphabet` a `check` with no StallCount clause is now a no-result instead of an alphabet
  frame; under `full` it is a situational frame, class QP5-noFS). `signalReady _` and
  `pullReleased` are outside Calls, FieldLoc, Score and StallCount; `limitExceeded pullPrep` is
  outside every module but StartOfPlay (K4).

Named situational-frame classes of StartOfPlay (never gaps; `proposals/P5-stepA.md` §4.3):
QP5-ready (`signalReady` after the release; also Meaningless by AS-phys), QP5-noFS (`respond`,
`check`, `pivotEstablished` with no false-start situation; also StallCount's `check` without a
7.5.1 restart), QP5-touch (a contact event with no pull to touch, or the touch already recorded),
QP5-sub (`substitute` during the point). Meaningless (every module with `pointStarts`):
`pointStarts` without `newPointDue` (`P5.meaninglessPointStarts`, `P5.meaningless_agree`).
**QP5-afterGoal** (META, provisional DEC-019): a play event after a goal and before
`pointStarts` (`P5.qp5AfterGoal`); it is admitted only with the `AfterGoal` layer off.
Not classes (gaps): `pullReleased` without both readiness signals (K3), `substitute` after the
readiness signal (K6 a) and `limitExceeded pullPrep` (K4) are GAP-015.

## 11. P5 findings: refinement, assumptions, synchronisation (P5 Step B)

These are findings about the model and its proofs, not rule gaps (the P5 rule gaps are GAP-014 to
GAP-021 in GAPS.md). Details: `proposals/P5-stepB-report.md`.

- **Refinement (DEFERRED-003 item 2, DEC-024).** On the P5 harness, theorems 3 (ii) and 3b hold
  at all seven anchors (`anchors₅_ok`). **Theorem 4 on the P5 harness is refuted**
  (`thm4_fails₅`, `Play/Refine5Proj.lean`): it holds at `sTen` and fails at six anchors, because
  the legacy "nothing happens" step for a check-in or a pivot is matched only by global runs in
  which a newer module's rule fires (Possession records the check-in, FieldLoc the pivot
  location). P3's theorem 3 (ii) is derived at six anchors (`thm3_P3_anchors`). **P3's theorem 3
  (ii) at the start anchor: not derived (projection refuted)** (`tau5_proj3_start`: at the landed
  pull, the global pick-up has a second result, Possession's `r_8_1_2_noCarry_pickUp`, which the P3
  harness cannot produce).
- **Possession's G1 at `pointStarts`** (K19): `possession_G1` is restated with `e ≠ pointStarts`;
  `possession_G1_pointStarts` is the counterexample (a turnover signal on an event outside
  `turnoverEvent₃`).
- **Conditional verdicts (DEC-023).** StallCount's verdicts quantified over env-reachable slices
  under `Assume_SC` (P2, widened by DEC-021: `Stall.assumeB_P5`, `Stall.reachableEnv_P2_P5`) and
  Possession's verdicts stated under Inv-P (P3) are **conditional on G3 / Inv-P (search evidence,
  G-pre depth 5, G-seed / G-goal depth 4; kernel proof DEFERRED-005)**. The verdicts concerned: StallCount's `Stall.not_det`,
  `Stall.not_total`, `P2.coverage_P2` (`Play/StallEnv.lean`, over `ReachableEnv` / `EnvP`) and Possession's `Possession.not_det`, `Possession.not_total`
  (`Play/PossEnv.lean`, over `EnvP`: Possession's Assume with Inv-P). Their witnesses are also global (re-witnessed
  from `start₅`), so the failures stand; what is conditional is the claim that the env-reachable
  slice set covers every slice the global model reaches.
- **G3 / Inv-P violated** (the global search, every reached state; kernel witnesses from `start₅`
  in `Play/P5Candidates.lean`):
  1. G3, AS-view (`wG3_asView`): a handover turnover called before the pull; Possession's
     `r_13_2_3` fires with the disc not in play, so StallCount sees "pivot required" and no disc.
  2. G3, `pivotAfterTurnover` → no pivot requirement (`wG3_pAT`): the same pre-pull call, a pivot,
     then the pull lands.
  3. G3, `retrievalWarned` → a pivot requirement (`wG3_warn`): the pull lands, the defence warns
     for slow retrieval, the pick-up takes the B6 reading-I2 successor; the warning flag stays.
  4. Inv-P, awarded → turnover pivot requirement (`wInvP_award`): the pull is caught, the disc goes
     out, the pivot is set at an incorrect location.
  5. Inv-P, a 13.2 call snapshot only with Calls' slot pending (`wInvP_snap`): the pre-pull
     handover call answered "incorrect".
  Not violated within the bound (kernel proof DEFERRED-005): `pcall = atTen → awarded`,
  `firstPossessor → held, or designated and loose`, `checkRequired → dead`.
- **Synchronisation.** `newPoint_sync`, `fs_sync_a` (guard equality) and `fs_sync_b` (one
  direction) are theorems. In the global search with the `AfterGoal` layer on, `fs_sync` (b)'s
  converse **is** violated (G-seed, depth 4: a landed or out-of-bounds pull, a false start
  accepted, a pivot, then a check): StartOfPlay restarts and StallCount has no clause, the K9
  case (`fs_sync_b_converse_fails`, GAP-003's 7.5.1 instance); in G-pre (depth 5) the same converse
  occurs in a GAP-017 (i) (K20) state. The depth-3 report "never violated with the layer on" was wrong
  at depth 4. The earlier `fs_sync` (a) reports came from a search proxy, now replaced by the guard
  equality and a firing check, neither violated in any run (`wFsSyncA_timeOut`: StallCount's
  `r_7_5_1` fires there). Search: `scripts/global-search-output.txt` (G-pre depth 5, the rest depth
  4); depth 6 is DEFERRED-006.

