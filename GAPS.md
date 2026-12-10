# GAPS

Gaps, contradictions and ambiguities in the WFDF Rules of Ultimate 2025-2028
(`refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`), found by formalisation.
Quotations are verbatim from that PDF.

## Section 9 (stall count): 9 gaps, 1 observation

| Type | Gaps |
|---|---|
| Real conflicts: two rules apply and disagree | GAP-004, GAP-006, GAP-007, GAP-010 |
| Missing cases: the text gives no answer | GAP-003, GAP-008, GAP-009, GAP-005 |
| Unstated assumption: everyone "knows" it, the text never says it | GAP-002 |
| Observation (modelling note, not a rule gap) | GAP-001 |

Each gap has one minimal counterexample, a compiled Lean theorem `gapNNN_*` in
`UltimateLEAN/StallCount.lean`, on a state **proved reachable** from the start of play
by an explicit path (`reachable_path ... (by decide)`).

### Method

- `Core` holds the transcribed rule clauses (one constructor per clause). `Frame` holds
  three "nothing changes" defaults, kept separate and switched by a flag:
  `Rules frames s e s' := Core s e s' ∨ (frames ∧ Frame s e s')`.
  `rules_iff : Rules frames s e s' ↔ s' ∈ candidates frames s e` is proved.
- `Reachable frames s`: reachable from `start` (pull landed, pivot not yet established)
  through `Rules`. `Total frames` and `Deterministic frames` quantify over reachable states
  only. `not_total` and `not_deterministic` are proved for **both** settings of `frames`.
- `scripts/Search.lean` does a BFS over all reachable states (456 of the 1056 in the type)
  and checks every event, with frames on and off; every failure falls into a named family,
  none unclassified. Output: `scripts/search-output.txt`.

### What the filters showed

| | all states | reachable states |
|---|---|---|
| frames off | all 10 families + after-ten + 3 frame cases | all 10 families + after-ten + 3 frame cases |
| frames on  | all 10 families + after-ten | all 10 families + after-ten |

- **Reachability removed no gap.** All 10 families (9 gaps + GAP-001) occur in reachable states.
- **"Counting after ten" (formerly part of GAP-001) is a modelling artefact, and is no
  longer counted as a gap.** Reachability alone did not remove it. What removed most of it
  was transcribing 13.2.2's "results in a stoppage of play" (`r_13_2_2`), which the first
  version had missed: reaching "ten" now stops play. It stays reachable by one path:
  "ten" → stoppage → check *with no stall-out call at all* (`art_after_ten_reach`).
  13.3 forbids that path ("they must make the appropriate call immediately"), but the model
  treats calls and checks as independent inputs. The count it restarts with is really the
  unanswered GAP-002 question. Removing the path completely needs a "call pending" field.
- **The frame defaults cover up exactly three reachable situations**, none of them one of
  the 10 families (`frame_covers_*`): establishing a pivot when none is required, a delay
  warning outside 8.5, a check when play is not stopped. Without frames these have no
  successor; with frames they are no-ops. Whether these deserve rule text is a separate
  question; they are not stall-count gaps.
- `fact_markerReturns` / `fact_positioning` stay in `Core`. They are not no-ops: they set
  the positional fact the event describes (9.3.2 / 9.3.3).

Other modelling choices that could hide or create gaps:
- Who breached on a pick is an input (see GAP-004).
- Calls are modelled as already resolved (`accepted | contested | retracted | noEffect |
  incorrect`); the contest-then-agree lifecycle is not modelled.
- Continuation after a pass (16.2, 18.1.5, 18.2.6, 13.4.2-3, 9.5.5.1) is out of scope.
- Calls are inputs at any time, so the *shortest* BFS counterexamples can be odd (e.g. a
  stall-out call before any count). The witnesses below were picked as short reachable
  situations that occur in real play.

---

## Real conflicts

### GAP-004: "Pick" is both an "accepted breach" and an "other call"

- Rules involved: 9.5.1, 9.5.2, 9.5.4, 9.5.5, 15.9.3, 15.11, 18.3.1
- Type: contradiction (and ambiguous wording: whose breach is a pick?)
- Situation: At "Stalling seven", a defender is obstructed by an offensive player and calls
  "Pick"; the offence accepts.
- What the text says: 9.5.2: "After an accepted breach by the offence the stall count
  restarts at maximum nine (9)." 9.5.5: "After all other calls, including “pick”, the stall
  count restarts at maximum six (6)." 18.3.1: "If a defensive player is guarding one
  offensive player and they are prevented from moving towards/with that player by another
  player, that defensive player may call “Pick”." 18.3 is titled "“Pick” Violations"
  and 15.3 makes every non-foul, non-infraction breach a violation, so an accepted pick
  reads as an accepted breach (by the obstructor's team, which can even be the defence)
  while 9.5.5 names it explicitly as an "other call". The same clash occurs with 9.5.4
  (agreed no effect), 15.11 (retracted) and 15.9.3 (incorrect stoppage).
- Lean evidence (reachable, frames on and off): `gap004_pick`: path `counted 7`, event `call (pick offence) accepted` has two successors, "Stalling eight" (9.5.2) and "Stalling six" (9.5.5). (Model choice: the obstructor's team is taken as the breaching team, an input; see `Call.breacher`.)
- Possible resolutions: (a) 9.5.5's explicit mention wins (pick is always max 6); (b) pick
  is a breach and 9.5.1/9.5.2 apply, and "including pick" is dropped; (c) state that a pick
  is not a breach by anyone.

### GAP-006: Substituting the marker: restart at one (9.4) or keep the count (19.3.1)?

- Rules involved: 9.4, 19.3.1
- Type: contradiction
- Situation: At "Stalling five", the marker is injured and substituted.
- What the text says: 9.4: "If ... a different player becomes the marker, the stall count
  must be restarted at “Stalling one (1)”." 19.3.1: "Substitute players take on the full
  state (location, possession, stall count etc) of the player they are substituting and may
  make a call on their behalf."
- Lean evidence (reachable, frames on and off): `gap006_substitute_marker`: path `counted 5`, event `markerSwitch true` has two successors (restart at one / keep five). `not_deterministic` uses this witness.
- Possible resolutions: (a) 19.3.1 is specific and overrides 9.4; (b) 9.4 applies and
  "stall count" in 19.3.1 means the thrower's side only; (c) clarify in either rule.

### GAP-007: Stall-out with an unanswerable fast count: "either" 9.5.1 "or" 9.5.3

- Rules involved: 13.4.1, 9.5.1, 9.5.3
- Type: ambiguous wording
- Situation: The marker counts "...eight-nine-ten" too fast for the thrower to call fast
  count; the defence calls stall-out while the thrower still holds the disc.
- What the text says: 13.4.1: "If the thrower still has possession of the disc, but they
  believe a fast count occurred in such a manner that they did not have a reasonable
  opportunity to call fast count before a stall-out, the play is treated as either an
  accepted defensive breach (9.5.1) or a contested stall-out (9.5.3)." No criterion says
  which, or who chooses; the outcomes are "Stalling one" vs "Stalling eight".
- Lean evidence (reachable, frames on and off): `gap007_either`: path `counted 10` (the tenth number is "ten": stall-out, play stops, 13.2.2), event `call (stallOut true) contested` has two successors, "Stalling one" and "Stalling eight".
- Possible resolutions: (a) 9.5.1 if the defence agrees there was a fast count, 9.5.3 if
  not; (b) the thrower chooses; (c) one fixed outcome.

### GAP-010: A check violation that is also an accepted breach (or agreed no effect, etc.)

- Rules involved: 9.5.5.2, 9.5.1, 9.5.2, 9.5.4, 15.9.3, 15.11, 10.7
- Type: contradiction
- Situation: At the restart after a stoppage, the thrower moves before the check; the
  defence calls a check violation (10.7.3) and the offence accepts.
- What the text says: 9.5.5.2: "If there is a violation called related to The Check
  (Section 10.), the stall count resumes at the same count that was determined prior to
  that violation." 9.5.2: "After an accepted breach by the offence the stall count restarts
  at maximum nine (9)." 9.5.5.2 is introduced by "However:" under 9.5.5, so it clearly
  overrides 9.5.5 (the model encodes this), but nothing says it overrides 9.5.1/9.5.2/9.5.4
  or 15.9.3/15.11. Read narrowly (a sub-case of "all other calls"), it would apply only to
  check violations that are *not* accepted breaches; read on its own wording, it applies to
  every check violation.
- Lean evidence (reachable, frames on and off): `gap010_check_violation`: path `pathCheckViolation` (at "seven" an offensive foul is contested, restart at six, check, marker says "six"), then an accepted check violation by the offence has two successors: "Stalling seven" (9.5.2) and "same count" (9.5.5.2). Note: if the violation is called *before* the marker says anything after the check, 9.5.2 has no x (GAP-003) and only 9.5.5.2 applies, so the conflict needs at least one number to have been said.
- Possible resolutions: (a) 9.5.5.2 applies to every check violation; (b) only to those not
  covered by 9.5.1-9.5.4; (c) move 9.5.5.2 out of 9.5.5 to make its scope explicit.

---

## Missing cases

### GAP-003: "Maximum n" is undefined when no number has been uttered

- Rules involved: 9.6.1, 9.5.2, 9.5.5, 20.3.6 (also via 15.9.3 / 15.11 → 9.5.2; 7.5.1 → 20.3.6)
- Type: missing case
- Situation: The marker has just said "Stalling" (or has restarted after a call and not yet
  said "one"), and the offence commits an accepted foul / a contested call happens / the
  thrower takes a time-out. A false start (7.5.1: "play restarts ... as if a time-out had
  been called") always hits this case: no count exists before the pull.
- What the text says: 9.6.1: "If “x” is the last agreed number fully uttered prior to the
  call, then the stall count resumes at “Stalling (x plus one)” or “Stalling n”, whichever
  of those two numbers is lower." With no number fully uttered, x does not exist.
- Lean evidence (reachable, frames on and off): `gap003_no_x`: path `counted 0` (pivot established, nothing said yet), event accepted offensive foul has no successor.
- Possible resolutions: (a) treat "no number uttered" as x = 0 (resume at "Stalling one");
  (b) carry the previously determined restart value forward (so a second call during a
  stoppage reuses it); (c) say so explicitly in 9.6.

### GAP-008: 18.1.3 "minus one" can be undefined, or produce "zero"

- Rules involved: 18.1.3, 9.1, 18.1.1.1.5
- Type: missing case
- Situation: (a) The marker has said only "Stalling" (or has just restarted) when the
  thrower calls "Straddle". (b) The marker has said "Stalling one" when the thrower calls
  "Disc space".
- What the text says: 18.1.3: "After all marking infractions listed in 18.1.1 and where
  play has not stopped, the marker must resume the stall count with the number last fully
  uttered before the call, minus one (1)." In (a) there is no such number; in (b) the result
  is zero, but 9.1 counts "from one (1) to ten (10)". It also does not say whether the
  marker must say "Stalling" again (18.1.1.1.2 calls it a fast count to "not start or
  restart the stall count with “Stalling”"; 18.2.5.3 exempts only travel).
- Lean evidence (reachable, frames on and off): `gap008_nothing`: path `counted 0`, accepted straddle has no successor. `gap008_zero`: path `counted 1`, accepted straddle gives a compiled transition to "Stalling zero".
- Possible resolutions: (a) floor at "Stalling one"; (b) x = 0 when nothing was uttered;
  (c) say whether "Stalling" must be repeated.

### GAP-009: Time-out with none remaining: base count undefined, and "seconds" added to a count

- Rules involved: 20.4, 20.3.6, 9.5
- Type: ambiguous wording / missing case
- Situation: At "Stalling five", the thrower calls a time-out, but their team has none
  left. (Also: the same attempt during a stoppage, when play is not live.)
- What the text says: 20.4: "If the thrower attempts to call a time-out while play is live
  and when their team has no remaining time-outs, play is stopped. The marker must add two
  (2) seconds to the stall count they would have restarted play on before restarting play
  with a check. If this results in a stall count of ten (10) or above, this is a "stall-out"
  turnover." "The stall count they would have restarted play on" is not defined: it is not
  a granted time-out (20.3.6, max 9), and not a call (9.5.5, max 6). "Two seconds" is added
  to a count of numbers. The attempt when play is not live is not covered at all.
- Lean evidence (reachable, frames on and off): `gap009_no_timeouts`: path `counted 5`, event `timeOut false false` has no successor; there is no constructor for 20.4.
- Possible resolutions: (a) base = 20.3.6 value, + 2; (b) base = 9.5.5 value, + 2;
  (c) base = last number uttered, + 2; and state what happens when play is dead.

### GAP-005: Retracting (or wrongly making) an infraction call has no stall-count outcome

- Rules involved: 15.2, 15.9.3, 15.11, 9.5, 18.1.3, 17.6.1.3, 18.2.5
- Type: missing case
- Situation: At "Stalling five", the defence calls "Travel"; then the caller realises it
  was wrong and calls "Retracted". Same for a thrower who calls "Straddle" or "Contact"
  and retracts.
- What the text says: 15.11: "If a player making any call subsequently determines that
  their call was incorrect, they can retract the call, by calling "Retracted". Play resumes
  as if an accepted breach has been caused by that player." 15.2: "Infractions do not stop
  play." 9.5 only applies "After a stoppage in play", and the infraction rules (18.1.3,
  17.6.1.3, 18.2.5) cover only the infraction itself, not "an accepted breach" by the
  caller. 15.9.3 ("The stall count resumes as if an accepted breach has been caused by the
  player who initiated the stoppage incorrectly.") presupposes a stoppage, which an
  infraction does not cause.
- Lean evidence (reachable, frames on and off): `gap005_retracted_travel`: path `counted 5`, event `call travel retracted` has no successor.
- Possible resolutions: (a) the count simply continues; (b) apply 9.5.1/9.5.2 values
  without stopping play; (c) restrict 15.11's "as if an accepted breach" to calls that
  stopped play.

---

## Unstated assumption

### GAP-002: Nothing says what happens to the count when the thrower changes

- Rules involved: 9.1, 9.4, 12.2, 13.1, 9.5.5
- Type: unstated assumption (not a contradiction: every player assumes a new thrower gets a
  fresh count; the text never says so)
- Situation: At "Stalling five", the thrower completes a pass. Or the pass is incomplete
  (turnover). What count does the next thrower face?
- What the text says: 9.1: the stall count is administered "on the thrower"; 12.2 "After
  establishing possession, that player becomes the thrower." The only reset rule is 9.4:
  "If the marker moves beyond the appropriate three (3) metre radius, or a different player
  becomes the marker, the stall count must be restarted at “Stalling one (1)”." The reset
  is tied to the *marker* changing, not the thrower. If the same defender marks the new
  thrower, no rule restarts the count. Related: for calls that change possession with a
  stoppage (accepted stall-out, turnover, goal), 9.5.5 "After all other calls ... the stall
  count restarts at maximum six (6)" applies literally, so after an accepted stall-out at
  ten the *new* offence's thrower would restart at "Stalling six".
- Lean evidence (reachable, frames on and off): `gap002_pass`: path `counted 5` (pivot, marker says one to five), event `pass .complete` has no successor; there is no `pass` constructor. Literal consequence: `gap002_stallout_six` (accepted stall-out at "ten" → restart at six).
- Possible resolutions: (a) a new thrower always starts at "Stalling one"; (b) state that
  the count belongs to the thrower and ends when the thrower releases the disc; (c) exclude
  possession-changing calls from 9.5.

---

## Observations

### GAP-001: No resulting state when the marker counts illegally

- Rules involved: 9.1, 9.3, 18.1.1.1.1
- Type: observation (moved out of the gaps: the rules consistently treat the uttered
  number as the count, e.g. 13.2.2 "first starts to say the word “ten”", 9.6.1 / 18.1.3
  "fully uttered", and make illegality a matter for a fast-count call; only a state model
  needs the reading spelled out)
- Situation: The marker is 5 m from the thrower (or a teammate is double-teaming, or the
  count is paused after a travel) and says the next number anyway.
- What the text says: 9.1: "The marker administers a stall count on the thrower by
  announcing “Stalling” and then counting from one (1) to ten (10)." 9.3: "The marker may
  only start and continue a stall count when: 9.3.1. Play is live, or once a pivot point is
  established after a turnover; 9.3.2. They are within three (3) metres of the thrower’s
  pivot point, or the pivot location if the thrower is not at that location; and 9.3.3. All
  defenders are legally positioned (Section 18.1)." 9.3 is a prohibition: it never says
  what the count *is* after an illegal utterance (does the number count? 9.6.1 and 18.1.3
  refer to numbers "fully uttered", legal or not). The remedy is a separate call,
  18.1.1.1.1 "starts or continues the stall count illegally".
- Lean evidence (reachable, frames on and off): `gap001_illegal_count` on the reachable state of path `[pivotEstablished, markerLeaves]` (marker out of range); event `utter` has no successor.
- Possible resolutions: (a) illegally uttered numbers still count (so 9.6.1/18.1.3 use
  them); (b) they are void and the count stays where it was; (c) declare this out of scope
  for a state model, since the only consequence is the availability of a fast-count call.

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
- 19.1.2: an injury charged as a team time-out could fall under 20.3.6 or 9.5.5.
- 9.5.5.1 (call involving the thrower plus a separate receiving breach) needs two
  simultaneous calls and is still a TODO in the model.
