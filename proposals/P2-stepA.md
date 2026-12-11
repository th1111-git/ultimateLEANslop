# P2 Step A: StallCount port onto the shared state, plus refinement (proposal, no Lean), revision 2

Revision 2 applies rules-reviewer round 1 (CHANGES 1–10 and the non-blocking notes) and the
arbiter's DEC-002 and DEFERRED-001. Summary of changes:

| # | Change | Where |
|---|---|---|
| 1 | Witness mode is option (a): the state is reached under `full`; the failing step is shown on the StallCount stage under `alphabet`, with the Calls output of the real `full` step. No new frame mode. | §6.3 |
| 2 | τ prepends `pickUp` whenever the disc is on the ground, so `pivotEstablished` and later events start from a held disc. | §6.2 |
| 3 | 9.3.1's second disjunct gets its own constructor and view field; candidate S13. | §1.1, §3.2, §4 |
| 4 | 17.2.2's count restriction is added (owner P4 for the fact, P7 for the remedy). | §1.2 |
| 5 | The stand-in is nondeterministic wherever P3–P7 own the outcome: possession during a 16.2 call; a time-out that is not granted (live: stops, per 20.4; dead: left open); `substitute marker` during a time-out. | §3.6 |
| 6 | DEC-002 referenced; S3 and the at-call-only overlaps marked provisional (D5); 15.11 aligned with 15.9.3. | §0, §2, §4 |
| 7 | Δ is a fixed list of six classes, each with an exact guard. | §6.2 |
| 8 | Theorem 2 deferred to P5 (DEFERRED-001). | §6.2 |
| 9 | 9.2 and 18.2.5.3 stay UNMAPPED, with notes. | §1, §7 |
| 10 | GAP-008(b) has a verdict per mode. | §6.3 |
| nb | `cls` copy justified; `r_9_5_5_2` gets the 9.5 "stopped" guard; frame cover is listed only in the frame-cover list. | §3.1, §4, §6.3 |

Scope (PLAN.md §2.3 "StallCount", §5, §6 row P2): port the frozen legacy stall-count model
(`UltimateLEAN/StallCount.lean`, 31 constructors) onto the Play pipeline as the last stage after
Calls. Prove the refinement theorems of PLAN §5.1 (1–4) and carry over the witnesses of
GAP-001..013 (§5.2). The legacy files `Basic.lean`, `StallCount.lean`, `Precedence.lean`
and `Robustness.lean` are read and imported, never edited (H1).

All quotations below were checked against a fresh `pdftotext -layout` extraction of
`refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`. Every rule number cited exists in that file.

**No open questions.** Every choice below is settled by a standing answer (§0) or is an
encoding choice put to the reviewer (§0.2). If the reviewer disputes an encoding choice, it
goes to the arbiter under D4. Nothing is written to `QUESTIONS.md`.

---

## 0. Standing answers applied, and encoding choices

### 0.1 Standing answers

| Item | Rule | Effect here |
|---|---|---|
| Call split into `call` + `respond` | PLAN §3.3, QP1-1, Q4 | 9.5, 15.9.3, 15.11, 13.4.1, 17.6.1.3, 18.1.3, 18.2.5.2 and 19.1.2 fire on the **resolution** (`CallOutcome.resolved …`), not on the call. "Accepted" = `res = accepted` (Q4). "Contested" = `wasContested = true` at the resolution (QP1-1). Where a "contested"-worded rule and an agreement-worded rule both fire, both outcomes are kept (QP1-1, old G5; candidate S8). |
| Substitution is its own event | Q15 | `substitute (r : Role)` replaces legacy `markerSwitch true`. GAP-006 stands under every precedence layer (encoding B, `Robustness.lean`). The verdict change is reported prominently (§6.3). |
| Time-out allotment | Q1 | Stoppages (P6) owns the allotment. In P2 the stand-in environment (§3.6) supplies "has remaining" per `timeOut` event, as the legacy input did. The n ∈ {0,1,2} accounting and GAP-013 are P6. |
| Time limits as inputs | Q8 | 9.1's one-second interval stays an input (the fast-count call, 18.1.1.1.3). |
| Roles, not players | Q13 | "A different player becomes the marker" is an event (`markerSwitch`, `substitute marker`), or an event parameter (§0.2 E-1). |
| One pending-call slot until P7 | Q5 | 9.5.5.1 and 17.9 (GAP-011) need two calls, so they are P7 (§2, §5.2). |
| Unknowing continuation | Q17 | No StallCount clause depends on it. |
| Ordinary physical events | QP1-5 | Calls has no Core clause on an ordinary `pass` / `possessionEstablished` / `discDown` / `pickUp`. Under `alphabet` mode the **composite** therefore has no result on them (named frame class). The composite theorems are stated for `full`, and the `alphabet` content is stated on the StallCount stage (§6.2, §6.3). By analogy, StallCount names one class of its own: `pivotEstablished` with no pause. This is the legacy `frame_pivot` situation. The reviewer should confirm the analogy; otherwise it is a candidate. |
| Provisional remedies | PLAN §6 | Count rules that read a call's kind are provisional until P7, where 17/18 remedies and the fine kind arrive. |
| DEC-002 (D1 then D4, AUTO-DECISION) | DECISIONS.md | `PendingSC.offenceAtCall : Team` is kept. `breachSides` and the caller side are computed under both readings, for 9.5.1 / 9.5.2, 15.9.3 and **15.11**. Provisional (D5, depends on DEC-002): candidate S3, and any witness of a 9.5.1 / 9.5.2, 15.9.3 `_def` / `_off` or 15.11 `_def` / `_off` overlap that exists only through the at-call side. |
| DEFERRED-001 (D8) | DECISIONS.md | Refinement theorem 2 is proved in P5, against the real StartOfPlay path. P2 proves theorems 1, 3 and 4 against `start₂`. |
| D7 | DECISION_POLICY | P2 has no global `start`: P3–P7 do not exist yet, and a stand-in environment replaces them (§3.6). **New** failures found in P2 are therefore candidates. The existing GAP-001..013 keep their IDs and their legacy (global) witnesses. Their P2 witnesses show that they persist in the Play model, given the stand-in contract (§5.2). |

### 0.2 Encoding choices put to the reviewer (no DEC entry unless disputed)

- **E-1. The marker change at a completed pass is a parameter: `possessionEstablished
  (newMarker : Bool)`.** This mirrors the reviewed legacy split `pass completeNewMarker |
  completeSameMarker`, and it keeps GAP-002 at its legacy scope.
  - Alternative (b): no parameter, with 9.4 applied on a later `markerSwitch`. Then every
    completed pass has no StallCount result at the possession event, under `alphabet` mode.
    That widens GAP-002 to "the text never says what a new thrower's count is until a marker
    arrives", and it breaks theorem 3 for `pass completeNewMarker` under `alphabet`.
  - Neither option adds state. (a) is closer to the reviewed encoding (D4 (c)).
  - Calls ignores the parameter. This is a **P1 touch** (§3.8).
- **E-2. A stall-count snapshot of the pending call.** StallCount records the count at the
  moment of the call, because:
  - 9.6.1 reads "the last agreed number fully uttered prior to the call";
  - 18.1.3 reads "the number last fully uttered before the call";
  - with the call/response split, the marker can still count between a non-stopping call
    and its resolution.

  The snapshot also records three more things:
  - the stall class of the call (pick / check violation / stall-out / time-out / other);
  - the 13.4.1 claim;
  - the offence at the time of the call.

  This follows the P1 precedent: Calls keeps its own projection `SlotKind`, and the fine
  kind stays with Infractions. StallCount keeps its own projection.

  **Why `cls` is copied rather than read from Calls' slot** (reviewer's note, D4 (a)).
  Calls' slot cannot answer the question:
  - `SlotKind` merges pick and check violation into `violation other`, and the stall-out
    with the other 13.2 kinds into `turnover true`;
  - 9.5.5 ("including pick"), 9.5.5.2 (check) and 9.5.3 / 13.4.1 (stall-out) need exactly
    those distinctions.

  Adding them to Calls' approved slice for a fact only StallCount reads is the option DEC-002
  rejected for `offenceAtCall`, on the same grounds. `cls` has one writer, StallCount
  (`fact_callMade`). It is copied from the event's `CallType`, so no second owner of a Calls
  field exists. At P7, `cls` is removed and re-targeted to a view of Infractions' fine kind.
- **E-3. A stand-in environment for P2 (`Play.P2.Env`).** The facts owned by P3–P7 are
  produced by a stage that is labelled as a stand-in and contains no rules. These facts are:
  disc status, pivot required, the 8.5 warning, time-out status, the injury choice and the
  turnover signal. The stage sits between Calls and StallCount. Its contract (§3.6) is a
  list of proof obligations that P3–P7 must discharge as their Guarantees. A few physical
  events do not exist yet (catch, 8.5 warning, injury choice). For these the P2 harness has
  stand-in environment events. They touch only the stand-in slice and are not members of
  `Event`.

---

## 1. Clause list

Legend:
- **C** = Core constructor in `Play.Stall` (name given);
- **F** = `fact_` constructor (sets the fact the event describes);
- **S** = type / constant / derived predicate;
- **J** = judgment (event parameter);
- **D(Pn)** = owned by phase n;
- **X** = excluded.

### 1.1 Section 9 (Stall Count)

| # | Rule | Paraphrase (checked against the PDF) | Class |
|---|---|---|---|
| 1 | 9.1 | The marker announces "Stalling" and counts from one to ten, starting each number at least one second apart. | **C `r_9_1`** (event `utter`). Unlike the legacy model, it covers "ten": the stall-out itself is 13.2.2, owned by P3, and the stop is Calls' `r_13_2_stop` on the call. The interval is J (fast-count call). |
| 2 | 9.2 | The count must be clearly communicated to the thrower. | **UNMAPPED** (P10). It is a requirement with no stated consequence; it is not among the fast-count cases of 18.1.1.1. `utter` has no parameter, and a "clearly communicated" flag would be read by no clause. Noted while reading. |
| 3 | 9.3 (head) | The marker may only start and continue a count when 9.3.1–9.3.3 hold. | guard `mayCount` of `r_9_1`. No "only if" is strengthened into a sufficient condition beyond the legacy encoding (D1). |
| 4 | 9.3.1 | Play is live, or once a pivot point is established after a turnover. | first disjunct: guard `live` of **C `r_9_1`** (§3.5). Second disjunct: **C `r_9_1_pivotAfterTurnover`**, guard `pivotAfterTurnover ∧ ¬live` (view field owned by P3) and the other 9.3 conditions. Kept as a separate constructor so the second disjunct is visible by name (candidate S13). |
| 5 | 9.3.2 | Within 3 m of the thrower's pivot point, or of the pivot location if the thrower is not there. | guard `markerInRange`; **F `fact_markerReturns`** |
| 6 | 9.3.3 | All defenders are legally positioned (18.1). | guard `defenceLegal`; **F `fact_positioning`** |
| 7 | 9.4 | If the marker moves beyond 3 m, or a different player becomes the marker, restart at "Stalling one". | **C `r_9_4_leave`** (`markerLeaves`), **C `r_9_4_switch`** (`markerSwitch`), **C `r_9_4_sub`** (`substitute marker`, Q15), **C `r_9_4_completion`** (`possessionEstablished true` by a receiver, E-1), **C `r_9_4_turnover`** (turnover signal: the defence changes, so the marker is necessarily a different player) |
| 8 | 9.5 (head) | "After a stoppage in play the stall count is resumed as follows:" | guard "after a stoppage" on the 9.5.x constructors = the Calls status in the pre-state is `stopped` (§4) |
| 9 | 9.5.1 | After an accepted breach by the defence: "Stalling one". | **C `r_9_5_1`** |
| 10 | 9.5.2 | After an accepted breach by the offence: maximum nine. | **C `r_9_5_2`** |
| 11 | 9.5.3 | After a contested stall-out: "Stalling eight". | **C `r_9_5_3`** (wasContested, stall-out class) |
| 12 | 9.5.4 | After continuation of play under 16.3.2: "Stalling one". | **C `r_9_5_4`** (resolution `noEffect` with directive `playStands`, which is Calls' `r_16_3_2`) |
| 13 | 9.5.5 | After all other calls, including "pick": maximum six. "However:" | **C `r_9_5_5`** (legacy guard `g_9_5_5`: not covered by 9.5.1–9.5.4 / 15.9.3 / 15.11, or a pick; not a check violation) |
| 14 | 9.5.5.1 | A call involving the thrower plus a separate receiving breach, disc returned to the thrower: resume on the outcome of the thrower's call. | D(P7) (two slots, Q5) |
| 15 | 9.5.5.2 | A violation called related to the Check: resume at the count determined prior to that violation. | **C `r_9_5_5_2`** (count := the snapshot) |
| 16 | 9.6 | "Maximum n" with n from 9.5.2, 9.5.5 or 20.3.6 means: | S (`UltimateLEAN.maxN?`, the legacy definition reused unchanged) |
| 17 | 9.6.1 | x = last agreed number fully uttered prior to the call; resume at the lower of x+1 and n. | S `maxN?` applied to the **snapshot** count (E-2) |

### 1.2 Other clauses that the StallCount module owns or reads

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 18 | 8.1 (head) | Play is dead, and no turnover is possible, in 8.1.1–8.1.4. | S `Play.dead` (disjunction, one definition per disjunct, PLAN §2.3) |
| 19 | 8.1.1 | Dead after the start of a point until the pull is released. | S `Play.dead_8_1_1`, reading the stand-in (`disc = notInPlay`); D(P5) owner |
| 20 | 8.1.2 | Dead while the disc must be carried to the pivot location after the pull / a turnover, until a pivot is established. | S `Play.dead_8_1_2`, reading the stand-in (`pivotRequired`); D(P3) owner |
| 21 | 8.1.3 | Dead after a call that stops play, or any other stoppage, until the check. | S `Play.dead_8_1_3` (Calls `status = stopped` ∨ stand-in `otherStoppage`) |
| 22 | 8.1.4 | Dead after the disc hits the ground until the appropriate team establishes possession. | S `Play.dead_8_1_4`, reading the stand-in (`disc = onGround _`); D(P3) owner |
| 23 | 8.1.5 | Players may move during dead play (unless specified otherwise). | D(P3) for the mapping; **read here** for candidate S2 |
| 24 | 8.2 | Play that is not dead is live. | S `Play.live` |
| 25 | 8.5.2.1 | After a warning, if the offence continues to breach 8.5 / 8.5.1, 9.3.1 does not apply and the marker may start the count. | guard of `r_9_1` (view `retrievalWarned`, owned by P3) |
| 26 | 13.2.2 | Stall-out: the thrower has not released the pass before the marker first starts to say "ten". | D(P3) (Possession reads StallCount's pre-state, PLAN §2.2). StallCount's part is `r_9_1` reaching `uttered 10`. |
| 27 | 13.4 (head) | "After a “stall-out” call:" | guard of the 13.4.1 constructors |
| 28 | 13.4.1 | The thrower still has possession but believes a fast count left no reasonable chance to call it: treated as either an accepted defensive breach (9.5.1) or a contested stall-out (9.5.3). | **F `fact_claimFastCount`** (new event `claimFastCount`, the thrower's judgment, E-2). **C `r_13_4_1_defBreach`**, **C `r_13_4_1_contested`** fire on the resolution. |
| 29 | 13.4.2 | With a completed pass, the thrower can contest if they believe it was not a stall-out or there was a fast count immediately before. | D(P7) (who may contest, and on what grounds) |
| 30 | 13.4.3 | The thrower contests a stall-out but also attempts a pass, which is incomplete: the turnover stands, restart with a check. | D(P3/P7) |
| 31 | 15.9.3 | The count resumes as if an accepted breach was caused by the player who initiated the stoppage incorrectly. | **C `r_15_9_3_def`**, **C `r_15_9_3_off`** |
| 32 | 15.11 (count part) | Retracted: play resumes as if an accepted breach was caused by that player. | **C `r_15_11_def`**, **C `r_15_11_off`** (Calls' `r_15_11` is the call part) |
| 33 | 17.6.1.3 (count part) | After an uncontested contact infraction, play does not stop and the marker resumes the count at one. | **C `r_17_6_1_3`** (Calls' `r_17_6_1_3` is the stop part) |
| 33b | 17.2.2 (count part) | After an accepted receiving foul, if 14.3 applies after the check, "the stall count can not be started until a pivot point is established at the nearest location on the goal line". | D(P4 for the fact "14.3 applies, goal-line pivot not yet established"; P7 for the 17.2.2 remedy). It becomes a further conjunct of `mayCount`, read from a Field view field, when P4 exists. Read here: 9.3 "may only … when" is a necessary condition, so a further restriction outside 9.3 is consistent with it (not a candidate). |
| 34 | 17.9.1 | Accepted fouls by both teams on the same play are offsetting; the disc returns to the last non-disputed thrower. | D(P7) (two slots); GAP-011 (§5.2) |
| 35 | 18.1.1.1 (.1–.5) | Fast count: starts or continues illegally; no "Stalling"; intervals under one second; does not reduce / reset correctly; wrong starting number. | D(P7) (J, infraction kinds); read for GAP-001 and GAP-008 |
| 36 | 18.1.3 | After the 18.1.1 marking infractions, where play has not stopped: resume at the number last fully uttered before the call, minus one. | **C `r_18_1_3`** (snapshot, guard "play has not stopped" = pre-status ≠ `stopped`) |
| 37 | 18.1.3.1 | The marker must not resume counting until illegal positioning is corrected; doing so is a subsequent marking infraction. | guard of `r_9_1` (`defenceLegal`, the same fact as 9.3.3); the infraction is a call (J) |
| 38 | 18.1.5 | A marking infraction or violation, and the thrower also attempts a pass: the call has no consequences (unless 18.1.2.1). | D(P7) (overrides 18.1.3, precedence) |
| 39 | 18.2.5.2 | Any count is paused, and the thrower may not throw, until a pivot is established at the correct location. | **C `r_18_2_5_2`** (pause on an accepted travel), **C `r_18_2_5_2_resume`** (`pivotEstablished true`) |
| 40 | 18.2.5.3 | The marker need not say "Stalling" before resuming. | **UNMAPPED** (P7). It is an exception to the fast-count kind 18.1.1.1.2 ("does not start or restart the stall count with “Stalling”"), so it belongs with that infraction kind in Infractions. `utter` carries no "Stalling" flag. |
| 41 | 19.1.2 (count part) | Injury not caused by an opponent: choose to be substituted or to charge a time-out. | **C `r_19_1_2_timeOut`** (on the resolution of an injury call, with the stand-in view `injuryChargedTO`: 20.3.6's maximum nine, as in the legacy model). The choice itself is D(P6). |
| 42 | 19.3.1 (count part) | Substitutes take on the full state (location, possession, stall count, …) and may call on the substituted player's behalf. | **C `r_19_3_1`** (`substitute r`, slice unchanged); the rest is D(P6) |
| 43 | 20.3.6 | Restart at maximum nine; if the marker has been switched, at "Stalling one". | **F `fact_timeOut`** (snapshot on `timeOut thrower`, when the stand-in says a time-out remains). **C `r_20_3_6`**, **C `r_20_3_6_switch`** on `timeOutEnds` (switched = the stand-in view `markerSwitchedInTO`). |
| 44 | 20.4 | Thrower attempts a time-out while live with none remaining: play stops; the marker adds two seconds to the count they "would have restarted play on"; ten or more is a stall-out. | count part: **no constructor** (GAP-009 stays); stop part D(P6) |
| (Def) | "Marker", "Thrower", "Pre-stall" | The marker may call the count on the thrower; the thrower includes the player who has just thrown, until the result is determined; a pre-stall is a time-limit warning at 20 / 10 / 5 s. | S (`Role.marker`), read for S5; pre-stall D(P3) |

**Count.** 45 numbered clauses (17.2.2 added), +3 Definitions. **33 Core constructors** in
`Play.Stall`:
- 28 rule clauses (`r_9_1_pivotAfterTurnover` added);
- 5 `fact_`: `fact_markerReturns`, `fact_positioning`, `fact_callMade`, `fact_claimFastCount`,
  `fact_timeOut`.

`fact_callMade` records the 9.6.1 snapshot at the call (E-2). It fires on every event on which
Calls opens a slot: Calls' outcome `made`, `continues` or `possessionResult` on a `call` or
`discuss` event.

Not found in the PDF: nothing in scope is missing.

### 1.3 Where each legacy constructor goes

| Legacy (`UltimateLEAN.Core.*`) | Play counterpart |
|---|---|
| `r_9_1` | `Stall.r_9_1` (now also reaches "ten") |
| `r_13_2_2` | `Stall.r_9_1` (count) + Calls `r_13_2_stop` (stop, at the stall-out call) + P3 (turnover). Delta S4 |
| `r_9_4_leave`, `fact_markerReturns`, `fact_positioning`, `r_9_4_switch` | same names in `Stall` |
| `r_19_3_1` | `Stall.r_19_3_1` on `substitute r` (encoding B) |
| (none) | `Stall.r_9_4_sub` (`substitute marker`); in the legacy model this case was `markerSwitch true` under `r_9_4_switch` |
| `r_8_1_2` | P3 (8.1.2 is Possession's). In P2 the stand-in clears `pivotRequired` on `pivotEstablished true`. |
| `r_8_5_2` | P3. In P2 it is the stand-in event `warn85`. |
| `r_18_2_5_2_resume`, `r_18_2_5_2` | same names in `Stall` (resume now needs `correct = true`) |
| `r_9_4_pass_newMarker` | `Stall.r_9_4_completion` |
| `r_9_4_turnover` | `Stall.r_9_4_turnover` (turnover signal); the phase is the stand-in's |
| `r_9_5_1` … `r_9_5_5_2`, `r_19_1_2_timeOut`, `r_13_4_1_*`, `r_15_9_3_*`, `r_15_11_*`, `r_17_6_1_3`, `r_18_1_3` | same names in `Stall`, firing on the resolution |
| `r_10_1` | Calls `r_10_5_discIn` / `r_10_6_*` (10.1 is Calls') |
| `r_20_3_6`, `r_20_3_6_switch` | same names in `Stall`, on `timeOutEnds` |

---

## 2. Flagged ambiguities and candidates

None of these gets a GAP ID in P2 (D7). "S" numbers avoid clashing with P1's "A" numbers.

| ID | Rules | Type (candidate) | Situation and text | Existing GAP IDs |
|---|---|---|---|---|
| S1 | 18.1.3, 9.3, 9.6.1 | ambiguous wording | 18.1.3 "the marker must **resume** the stall count" presupposes that the count halted at the infraction call. 9.3 lists no such halt, so under the call/response split the marker may keep counting until the call is accepted. The snapshot (E-2) makes both 18.1.3 and 9.6.1 read "prior to the call", whatever was said in between. | GAP-008 unchanged |
| S2 | 9.4, 8.1.5, 9.5 | contradiction (order-dependent) | During a stoppage the marker moves beyond 3 m: players may move in dead play (8.1.5), and 9.4 says restart at one. When the call is resolved, 9.5 sets the count from the snapshot. Moving before the resolution gives 9.5's value; moving after gives "one". The text does not say whether 9.4 applies during dead play. The same holds for `markerSwitch` and `substitute marker` during a stoppage. | new; related to GAP-006 |
| S3 | 9.5.1, 9.5.2, 15.9.3, 15.11, 16.2 | ambiguous wording (D1); **provisional (D5, depends on DEC-002)** | Possession changes between the call and the resolution (a breach in the air, then an interception, then 16.2.4.2 stops play). "Breach by the defence", and "caused by the player" in 15.9.3 / 15.11, can mean the side at the time of the call or at the restart. Both readings are encoded (DEC-002): breach and caller sides are computed from the snapshot's `offenceAtCall` and from the current offence. When they differ, both 9.5.1 and 9.5.2 fire, and so do both `_def` and `_off` of 15.9.3 and of 15.11. | new |
| S4 | 13.2, 13.2.2, 13.3 | refinement delta, not a gap | P1 puts the stall-out stop on the call (`r_13_2_stop`). So "ten" said with no call yet is live play, which the legacy model reached only through its artefact path. A further `utter` is `Meaningless_SC` (9.1: there is no number after ten). The legacy artefact "counting after ten" is gone (§5.2). | ART (legacy) |
| S5 | 9.1, 9.3, 13.2.2, Def. "Thrower", 8.5.2.1 | observation | Counting while the pass is in the air or the disc is on the ground. 9.3 does not forbid it. 8.5.2.1 even allows counting before possession, while 13.2.2 needs "the thrower has not released the pass". `r_9_1` fires on `mayCount` alone. "Ten" said while the disc is not held is not a stall-out (P3). This makes the "noted while reading" item (8.5.2.1 vs 13.2.2) checkable. | GAP-001 unchanged |
| S6 | 9.4, 9.5, 13.2, 13.3 | contradiction, **provisional (P3)** | Resolution of an accepted 13.2 turnover call that also transfers possession (stand-in turnover signal on the same event). 9.5 (e.g. 9.5.5, max six) and 9.4 (new marker: one) both fire. The legacy comment "what count the new offence faces is GAP-002" anticipated this. | may extend GAP-002; decided at P3 |
| S7 | 9.5 (head), 16.2.4.1, 13.3, 15.11 | missing case | A call resolved **without** a stoppage, for which no count rule exists. Examples: "Play on" closes nothing in StallCount; an accepted non-stopping turnover call; a retraction or acceptance during a 16.2 continuation. 9.5 needs "after a stoppage". No count clause fires, so there is no result under `alphabet` mode. The retraction instances are the GAP-005 family. | GAP-005 family (unchanged ID); the rest new |
| S8 | 9.5.2 / 9.5.3 / 9.5.5 vs 18.2.5.2, 13.4.1 | contradiction (QP1-1, old G5) | A travel infraction is contested (play stops, 18.2.8) and then accepted. 9.5.2 sets the count (stopped) and 18.2.5.2 pauses it (accepted travel): two successors. Also: a stall-out contested and then agreed-accepted. | new instance of P1's A24 |
| S9 | 20.3.6, 9.6.1, Def. "Call" | ambiguous wording (weak) | 9.6.1's x is "prior to the call", but a time-out is not a "Call" in the Definitions. Read as "prior to the time-out call" (20.1 "the player calling a time-out"), via the snapshot at `timeOut`. | GAP-003 (20.3.6 also lacks an x) unchanged |
| S10 | 19.1.2, 9.5.5, 20.3.6 | ordering, **provisional (P6)** | GAP-012 needs the charge-a-time-out choice known at the resolution of the injury call. If P6 lets the choice come **after** the resolution, 20.3.6 would overwrite 9.5.5 in sequence and the conflict would be hidden. P6 must keep both outcomes visible. | GAP-012 unchanged |
| S11 | 18.2.5.2 | missing case, **provisional (P3)** | A pivot established at an incorrect location (`pivotEstablished false`) while the count is paused: no clause. This is also a D2 coverage finding until P3 (travel, 18.2.4.1). | new |
| S13 | 9.3.1, 8.1.2, 8.1.3 | ambiguous wording | "or once a pivot point is established after a turnover". Reading R-a: redundant, because establishing the pivot ends 8.1.2's dead play, so play is live. Reading R-b: an extra permission that holds even when play is dead for another reason, e.g. a stoppage after the turnover pivot. `r_9_1_pivotAfterTurnover` fires only where `live` is false, so R-b's extra counting is visible by clause name, and R-a corresponds to that clause having no result (D1). | new |
| S12 | 9.5.4, 16.3.1 | observation | 9.5.4 now fires only after 16.3.2 (`playStands`), not after 16.3.1 (goal stands). The legacy model had no goal. | — |

Effect on existing GAP IDs:
- **GAP-006**: the verdict changes (stands under every layer, Q15). This is reported, not a
  reclassification.
- **GAP-011**: witness deferred to P7.
- **GAP-013**: deferred to P6.
- All other IDs are unchanged.
- No new GAP ID is created in P2.

---

## 3. Types

### 3.1 Slice `Stall.Slice` (owned by StallCount)

```
StallClass := pick | check | stallOut | timeOut | other         -- 9.5.5, 9.5.5.2, 9.5.3, 20.3.6
PendingSC  := { x : UltimateLEAN.StallCount   -- count at the call (9.6.1, 18.1.3)
              , cls : StallClass
              , fastClaim : Bool              -- 13.4.1 claim made (only with cls = stallOut)
              , offenceAtCall : Team }        -- S3
Slice      := { count : UltimateLEAN.StallCount   -- legacy type reused (restartAt n | uttered x, Fin 11)
              , paused : Bool                     -- 18.2.5.2
              , markerInRange : Bool              -- 9.3.2
              , defenceLegal : Bool               -- 9.3.3
              , pending : Option PendingSC }      -- E-2
```

- Raw size: 22 · 2 · 2 · 2 · (1 + 22·5·2·2) = 176 · 441 = **77,616**.
- `Stall.init`: `restartAt 1`, not paused, in range, legal, no pending.
- These are the legacy `start` fields without `phase` and `delayWarned` (PLAN §2.3).
- Class of a call type: `violation pick` → pick; `violation check` → check;
  `turnover stallOut` → stallOut; anything else, and `discuss`, → other.
- The namespace is `UltimateLEAN.Play.Stall`, so it does not clash with the legacy type
  `UltimateLEAN.StallCount`.

### 3.2 View `Stall.View` (read-only, pre-state)

| Field | Owner | Used by |
|---|---|---|
| `callsStatus : Calls.PlayStatus` | Calls (real in P2) | "after a stoppage" (9.5), "play has not stopped" (18.1.3), `dead_8_1_3` |
| `disc : Calls.DiscView` | P3 (stand-in in P2) | 13.4.1 "still has possession" (`held`), 8.1.1 / 8.1.4, 20.3 "thrower with possession" |
| `offence : Team` | P3 | S3, breach side |
| `pivotRequired : Bool` | P3 | `dead_8_1_2` |
| `retrievalWarned : Bool` | P3 | 8.5.2.1 |
| `pivotAfterTurnover : Bool` | P3 | 9.3.1, second disjunct (S13) |
| `otherStoppage : Bool` | P6 (= Calls' `checkPendingElsewhere`) | `dead_8_1_3` "any other stoppage" |
| `injuryChargedTO : Bool` | P6 | 19.1.2 |
| `markerSwitchedInTO : Bool` | P6 | 20.3.6 "if the marker has been switched" |

4 · 11 · 2 · 2⁶ = **5,632** views.

### 3.3 Input signal

The input is `(Unit × Calls.CallOutcome) × P2.EnvSig`.

- From Calls (the P1 interface, `proposals/P1-stepB-report.md`):
  - `made` / `continues` / `possessionResult` on a `call` or `discuss` event trigger
    `fact_callMade`;
  - `resolved k callerSide wasContested res d` triggers every resolution clause;
  - all other outcomes are ignored.
- `EnvSig := { turnover : Bool, timeOutAvailable : Bool }` is the stand-in for Possession's
  turnover output (P3) and Stoppages' allotment (P6). When those modules arrive, it is
  replaced by their real signals, with `Guarantee ⇒ Assume_SC` re-proved.

### 3.4 Breach side (helper, no state)

Breach side of a resolved call, given the call's kind, class and the caller's side:
- foul: `callerSide.other` (15.4, the fouled player claims);
- violation: `callerSide.other` (15.6), except `pick`, which is no one's breach (GAP-004,
  as in the legacy model);
- infraction: marking / contact → defence; travel → offence (18.1.1, 17.6.1, 18.2.4);
- turnover, goal, injury, technical, Spirit, discussion: none.

`breachSides` returns a list: the side under the current offence, plus the side under
`offenceAtCall` when the two differ (S3, D1).

### 3.5 Derived predicates (`Play/Live.lean`)

- `dead_8_1_1 v := v.disc = notInPlay`
- `dead_8_1_2 v := v.pivotRequired`
- `dead_8_1_3 v := v.callsStatus = stopped ∨ v.otherStoppage`
- `dead_8_1_4 v := v.disc = onGround _`
- `dead := ∨` of the four; `live := ¬dead`.

Each disjunct is a separate definition (PLAN §2.3). The disjuncts that read the stand-in are
re-targeted when their owners arrive.

`mayCount v s := (live v ∨ v.retrievalWarned) ∧ s.markerInRange ∧ s.defenceLegal ∧ ¬s.paused`.
This is the legacy `mayCount`, with `phase` replaced by `live` and `delayWarned` by the P3 view.

`mayCountPT v s := v.pivotAfterTurnover ∧ ¬live v ∧ s.markerInRange ∧ s.defenceLegal ∧ ¬s.paused`
is the guard of `r_9_1_pivotAfterTurnover` (S13).

### 3.6 Stand-in environment (`Play/P2Harness.lean`; no rules)

`P2.EnvSlice` has the fields:
- `disc`, `offence`, `goalScored`, `otherStoppage` (these give Calls' `CallsView`);
- `pivotRequired`, `retrievalWarned`, `pivotAfterTurnover`, `injuryChargedTO`,
  `markerSwitchedInTO`;
- `pivotFromTurnover` (false at `start₂`, where the pull set the pivot).

**Principle (revision 2).** The stand-in is deterministic only where the text itself fixes
the outcome. Where an owning module (P3–P7) must decide, the stand-in allows every candidate
outcome as alternatives. Each alternative is a Guarantee obligation on the owner, so no
outcome owned by P3–P7 is fixed in P2.

Stand-in events (`P2.EnvEvt`, outside `Event`; they change only `EnvSlice`):
- `catch (by : Side)`: `inAir p` → `caught by p`. Stands in for P3's catch.
- `warn85`: `retrievalWarned := true`, only while `pivotRequired`. Stands in for P3's 8.5.2
  warning.
- `injuryChoiceTO`: `injuryChargedTO := true`, only with an injury call pending. Stands in for
  P6.

**Contract on real events** (each row is a Guarantee that P3 / P5 / P6 / P7 must discharge):

| Event | Stand-in effect | Signal |
|---|---|---|
| `pass` | `held p` → `inAir false`; `pivotAfterTurnover := false` | — |
| `possessionEstablished b` | `caught s p` → `held p`. **No 16.2 / 19.1.6 call pending** (Calls status ∉ {continuing, awaitPlayOn}): if `s = defence`, `offence := other` and `retrievalWarned := false`. **A 16.2 / 19.1.6 call pending: nondeterministic** (P3 / P7). Either the turnover happens (as above) or it does not (offence unchanged). | **with no call pending:** `turnover := (s = defence)`; **with a call pending:** either value, matching the chosen alternative |
| `discDown z` | `inAir false` / `caught _ false` → `onGround false`. **No 16.2 / 19.1.6 call pending:** if a pass was in the air, `offence := other`, `pivotRequired := true`, `pivotFromTurnover := true`, `retrievalWarned := false`. **A call pending: nondeterministic** (turnover with those effects, or none; 16.1, 16.2, 19.1.6 are P3 / P6 / P7's). | `turnover` matches the chosen alternative |
| `pickUp` | `onGround p` → `held p` | — |
| `pivotEstablished c` | if `c`: `pivotRequired := false`, `retrievalWarned := false`, `pivotAfterTurnover := pivotFromTurnover`, `pivotFromTurnover := false`. If `¬c`: nondeterministic (P3, travel 18.2.4.1): unchanged, or the effects of `c`. | — |
| `timeOut thrower` | **granted** (`timeOutAvailable`): `otherStoppage := true`. **Not granted, play live:** `otherStoppage := true` (20.4: "play is stopped"). **Not granted, play dead:** left open (nondeterministic: unchanged, or `otherStoppage := true`); P6 decides. | `timeOutAvailable` is chosen by the stand-in (the legacy `hasRemaining`) |
| `markerSwitch` | if a time-out is open: `markerSwitchedInTO := true` | — |
| `substitute marker` | if a time-out is open: **nondeterministic** (`markerSwitchedInTO := true`, or unchanged). Whether a substitution "switches" the marker in 20.3.6's sense is P6's; both alternatives keep the 9.4 / 19.3.1 / 20.3.6 interplay visible whatever the event order. | — |
| `timeOutEnds` | `markerSwitchedInTO := false`; `otherStoppage` stays until the check | — |
| `check …` with Calls `checkedIn` | `otherStoppage := false` | — |
| `call injury …` | `injuryChargedTO := false` | — |
| `respond` resolving a turnover-kind call | may swap `offence` and set `pivotRequired` (nondeterministic, P3 decides) | `turnover` accordingly |
| every other event | unchanged | `turnover := false` |

The stand-in never produces `disc = notInPlay` or `inAir true` (the pull). Those need P5
events.

### 3.7 Events (additions to `Play.Event`)

| Event | Parameters | Note |
|---|---|---|
| `utter` | — | 9.1 |
| `markerLeaves`, `markerReturns` | — | 9.4, 9.3.2 |
| `markerSwitch` | — | 9.4 (the legacy `bySubstitution` flag is dropped, Q15) |
| `substitute (r : Role)` | 4 | 19.3.1, 9.4 (Q15); Stoppages (P6) adds its clauses later |
| `positioning (legal : Bool)` | 2 | 9.3.3 |
| `pivotEstablished (correct : Bool)` | 2 | 18.2.5.2 (PLAN §3.3) |
| `claimFastCount` | — | 13.4.1 (E-2) |
| `timeOut (caller : Role)` | 4 | 20.3 / 20.4; P6 adds its clauses |
| `timeOutEnds` | — | 20.3.6 (PLAN §3.3) |
| **changed:** `possessionEstablished (newMarker : Bool)` | 2 | E-1 |

There are 18 new event values and one changed constructor, so `Event` grows from 1,065 to
1,084 values.

Expected D2 coverage findings (no Core clause handles them in P2):
- `pivotEstablished false` (S11, P3);
- `timeOut r` for `r ≠ thrower` (20.2 before the pull, P5/P6; after the pull 20.3 allows
  only the thrower).

### 3.8 P1 touches (mechanical; P1 semantics unchanged)

- `Event.lean`: the new constructors, and the parameter of `possessionEstablished`.
- `CallsStage.alphabet`: the new events are **outside** the Calls alphabet. `alphabet_all`
  becomes `alphabet_iff` (an exact list). `rules_iff` and `step_alphabet_iff_coreOnly` are
  re-proved; the latter is restricted to Calls-alphabet events.
- `Calls.lean`, `CallsEnv.lean`, `CallsWitness.lean`, `scripts/CallsSearch.lean`: patterns
  `.possessionEstablished` become `.possessionEstablished _`.
- New lemma `calls_ignores_newMarker`: the Calls step does not depend on the flag. It lets
  the Calls search keep using one value, so `scripts/calls-search-output.txt` must stay
  **byte-identical**. This is checked as part of P2's regression.

### 3.9 Output and alphabet

- **Output:** `Unit` (StallCount is last, PLAN §2.3). Possession reads the count from the
  pre-state for 13.2.2.
- **Alphabet** (`Stall.alphabet`, listed in REPORT.md): `utter`, `markerLeaves`,
  `markerReturns`, `markerSwitch`, `substitute _`, `positioning _`, `pivotEstablished _`,
  `possessionEstablished _`, `discDown _`, `call ..`, `discuss`, `respond r` for
  r ≠ `contest`, `claimFastCount`, `timeOut _`, `timeOutEnds`.
- **Not in the alphabet:** `pass`, `pickUp`, `playOn`, `check`, `verify`, `delayWarning`,
  `claimAffected`, `limitExceeded`, `respond contest`. A contest has no count consequence;
  the count waits for the resolution (QP1-1).
- The clauses that read the turnover signal include the event class
  (`discDown` / `possessionEstablished` / `respond`) in their guards, so `AlphabetSound` holds
  for every input.

---

## 4. Constructor guards and effects

Conventions:
- "resolved(k, cs, wc, res, d)" is Calls' outcome on this event.
- "stopped" means the view's `callsStatus = stopped` in the pre-state (9.5 head).
- `x` = `pending.x`. Every resolution clause also sets `pending := none`.
- Unmentioned fields are copied.
- `n` comes from `maxN? n x`. When it is `none`, there is no result (GAP-003).

| Constructor | Event / input | Guard | Effect |
|---|---|---|---|
| `r_9_1` | `utter` | `mayCount`, `nextUtter? count = some y` | `count := uttered y` (y ≤ 10) |
| `r_9_1_pivotAfterTurnover` | `utter` | `mayCountPT`, `nextUtter? count = some y` | `count := uttered y` (S13) |
| `r_9_4_leave` | `markerLeaves` | — | `markerInRange := false`, `restartAt 1` |
| `fact_markerReturns` | `markerReturns` | — | `markerInRange := true` |
| `r_9_4_switch` | `markerSwitch` | — | `restartAt 1` |
| `r_9_4_sub` | `substitute marker` | — | `restartAt 1` |
| `r_19_3_1` | `substitute r` | — | unchanged |
| `fact_positioning` | `positioning b` | — | `defenceLegal := b` |
| `r_9_4_completion` | `possessionEstablished true` | `disc = caught offence _` | `restartAt 1` |
| `r_9_4_turnover` | `discDown _` / `possessionEstablished _` / `respond _`, `sig.turnover` | — | `restartAt 1` |
| `r_18_2_5_2_resume` | `pivotEstablished true` | `paused` | `paused := false` |
| `fact_callMade` | `call ..` / `discuss` with outcome `made` / `continues` / `possessionResult` | — | `pending := some {x := count, cls, fastClaim := false, offenceAtCall := offence}` |
| `fact_claimFastCount` | `claimFastCount` | `pending.cls = stallOut`, `disc = held _` | `fastClaim := true` |
| `r_9_5_1` | resolved, `res = accepted` | stopped, `defence ∈ breachSides` | `restartAt 1` |
| `r_9_5_2` | resolved, `accepted` | stopped, `offence ∈ breachSides` | `restartAt n`, n = maxN? 9 x |
| `r_9_5_3` | resolved | stopped, `cls = stallOut`, `wc` | `restartAt 8` |
| `r_9_5_4` | resolved, `noEffect`, `d = playStands` | no pre-status guard. 9.5's "after a stoppage" is met by 16.3.2 itself: Calls' `r_16_3_2`, the only clause that emits this outcome, sets `stopped` on the same event ("restart play with a check"). A pre-status guard would wrongly exclude the infraction case (P1's A6). | `restartAt 1` |
| `r_9_5_5` | resolved | stopped, `(¬coveredElsewhere ∨ cls = pick) ∧ cls ≠ check` (legacy `g_9_5_5`) | `restartAt n`, n = maxN? 6 x |
| `r_9_5_5_2` | resolved | stopped, `cls = check` (any res) | `count := x` |
| `r_19_1_2_timeOut` | resolved, `k = injury` | `injuryChargedTO` | `restartAt n`, n = maxN? 9 x |
| `r_13_4_1_defBreach` | resolved | `cls = stallOut`, `fastClaim`, `disc = held _` | `restartAt 1` |
| `r_13_4_1_contested` | same | same | `restartAt 8` |
| `r_15_9_3_def` / `_off` | resolved, `incorrect` | stopped, defence / offence ∈ `callerSides` (now and at the call; S3, DEC-002) | `restartAt 1` / `restartAt n`, n = maxN? 9 x |
| `r_15_11_def` / `_off` | resolved, `retracted` | stopped, defence / offence ∈ `callerSides` (now and at the call; S3, DEC-002) | `restartAt 1` / `restartAt n`, n = maxN? 9 x |
| `r_17_6_1_3` | resolved, `accepted`, `k = infraction contact` | `¬wc` | `restartAt 1` |
| `r_18_1_3` | resolved, `accepted`, `k = infraction marking` | ¬stopped, `minusOne? x = some n` | `restartAt n` |
| `r_18_2_5_2` | resolved, `accepted`, `k = infraction travel` | — | `paused := true` |
| `fact_timeOut` | `timeOut thrower`, `sig.timeOutAvailable` | `disc = held _` | `pending := some {x := count, cls := timeOut, …}` |
| `r_20_3_6` | `timeOutEnds` | `pending.cls = timeOut`, `¬markerSwitchedInTO` | `restartAt n`, n = maxN? 9 x |
| `r_20_3_6_switch` | `timeOutEnds` | `pending.cls = timeOut`, `markerSwitchedInTO` | `restartAt 1` |

`coveredElsewhere` is the legacy definition:
- 9.5.1 / 9.5.2 / 9.5.3 / 9.5.4 applies;
- or `res ∈ {retracted, incorrect}`.

**No constructor** (deliberate, with `-- GAP:` comments):
- `timeOut` with none remaining (GAP-009, live or dead);
- `possessionEstablished false` by a receiver (GAP-002);
- `utter` with `¬mayCount` (GAP-001);
- an infraction retracted without a stoppage (GAP-005).

**Expected Core overlaps** (each will be a witnessed determinism failure, or proved to give the
same successor):
- 9.4_sub / 19.3.1 (GAP-006);
- 9.5.2 / 9.5.5.2 (GAP-010);
- 9.5.5 / 19.1.2 (GAP-012);
- 13.4.1 pair, with 9.5.3 (GAP-007);
- 15.11_def / 9.5.5 on a pick (GAP-004 residual);
- 9.5.4 / anything (Textual);
- 9.5.1 / 9.5.2, 15.9.3 `_def` / `_off` and 15.11 `_def` / `_off` when the sides differ
  (S3; provisional, depends on DEC-002);
- `r_9_1` / `r_9_1_pivotAfterTurnover` are disjoint by guard (`live` vs `¬live`), so they
  never overlap;
- 9.5.x / 18.2.5.2 (S8);
- 9.5.x / 9.4_turnover (S6).

---

## 5. Assume / Guarantee, invariants, frames

**`Assume_SC (v, e, (oc, sig))`** (decidable):
- AS-oc: `oc` is an outcome Calls can give on `e`. Proved from Calls' `Core` by cases
  (`calls_outcome_shape`), so the edge `Guarantee_Calls ⇒ Assume_SC` is a theorem.
- AS-turn: `sig.turnover` only on `discDown`, on `possessionEstablished` with
  `disc = caught defence _`, or on `respond` with a resolved turnover-kind call.
- AS-int: not `possessionEstablished false` with `disc = caught defence _`. Definitions,
  "Defensive player": after an interception the old marker is an offensive player.
- AS-to: `sig.timeOutAvailable` is relevant only on `timeOut`.
- AS-view: the Calls view constraints `assumeB`; `pivotRequired → disc ∈ {held, onGround}`;
  `retrievalWarned → pivotRequired`; `pivotAfterTurnover → ¬pivotRequired`.

**`Meaningless_SC`** (its own class, never a gap):
- `utter` with `count = uttered 10` (9.1: no number after ten; S4);
- `claimFastCount` with no pending stall-out, or with the disc not held;
- `timeOutEnds` with no pending time-out snapshot;
- a resolution with `pending = none`. This is a cross-slice mismatch that the composite
  invariant `Inv_CS` rules out.

**`Guarantee_SC`**: the output is `Unit`. Slice invariants:
- `Inv_SC`: `fastClaim → cls = stallOut`;
- every resolution clause leaves `pending = none`.

**`Inv_CS`** (composite, P2 harness): a non-discussion Calls slot implies
`pending = some p` with a class consistent with the slot. It is checked by the bounded search
before being proved.

**Frames:**
- `alphabet`: an event outside §3.9 leaves the slice unchanged.
- `full` adds the situational frame: an alphabet event with no Core clause leaves the slice
  unchanged.
- Named situational class: `pivotEstablished` with no pause (legacy `frame_pivot`, §0.1).

---

## 6. Theorems planned (Step B)

### 6.1 Module level (as in P1)

For `m ∈ {coreOnly, alphabet, full}`:
- `Stall.core_iff`, `rules_iff`, `alphabet_sound`, `mono`, factor lemmas for the search;
- `ReachableEnv_SC` (free views and inputs under `Assume_SC`);
- **Total** (fails under `coreOnly` / `alphabet`; classes with module witnesses) and
  **Deterministic** (fails; overlap list exact, by case analysis over constructor pairs as
  P1's `core_overlap`);
- the `full`-mode totality and the list of what it covers up;
- coverage of every new event, with the expected exceptions of §3.7.

The search `scripts/StallSearch.lean` (lake exe `stallsearch`) runs over env-reachable
slices. It uses representative views and inputs justified by factor lemmas. The target run
time is under 15 minutes.

### 6.2 Refinement (PLAN §5.1), `Play/Refinement.lean`

**Setting.**
- P2 composite state: `G2 := P2.EnvSlice × Calls.CallsSlice × Stall.Slice`.
- Events: `E2 := Event ⊕ P2.EnvEvt`.
- Pipeline: `seq Calls (seq Env Stall)`, built with `Framework.Step`. Stand-in events change
  only `EnvSlice`.
- Start state `start₂`:
  - env: `disc := onGround true` (the pull has landed), `offence := A`,
    `pivotRequired := true`, every other flag false;
  - `Calls.init`, `Stall.init`.
- `Reach2 m` = `Reachable (Step2 m) start₂`.

**Which modes are meaningful for the composite.** Calls has no Core clause on an ordinary
`pickUp`, `pass`, `possessionEstablished` or `discDown` (QP1-5). So under `alphabet`, the
composite has no result at the first such event, and `Reach2 alphabet` contains only states
before the first pick-up. Hence:
- theorems 1, 3 and 4 are stated for `m = full`;
- the `alphabet` information that matters (which StallCount steps are Core steps) is stated on
  the **StallCount stage** along `full`-mode paths (3b below, and §6.3).

No new frame mode is introduced.

**Abstraction** `α : G2 → UltimateLEAN.State`:
- `phase`:
  - `stopped` if `dead_8_1_3`;
  - else `awaitingPivot` if `dead_8_1_2 ∨ dead_8_1_4`;
  - else `live`;
- `count`, `paused`, `markerInRange`, `defenceLegal` are copied from `Stall.Slice`;
- `delayWarned := retrievalWarned`.

`dom g := disc ∉ {notInPlay, inAir true}`. This excludes the time before the pull and the
pull in the air (P5). Lemma: `dom` is closed under `Step2` (the stand-in never produces
these values).

**Frame correspondence** `legacyFrames full = true`.

#### Theorem 1: soundness, with a fixed list of deltas

```
refines : Reach2 full g → Step2 full g e g' → dom g →
  α g' = α g ∨ (∃ e₀, UltimateLEAN.Rules true (α g) e₀ (α g')) ∨ Delta g e
```

`Delta g e` is the disjunction of the **six classes below, fixed now**. Each class has:
- an exact guard on the event `e` and the pre-state `g`;
- a reachable witness `delta_*` whose step has no legacy match;
- a plain-language reason.

If the Step B proof needs a seventh class, that is a finding. It goes back to review as a
revision of this Step A; it is not added silently. The guards may include matched steps (a
disjunction only weakens the claim), and the Step B report lists, per class, which of its
steps really lack a legacy match.

| Class | Guard (event `e`, pre-state `g`) | Why there is no legacy step |
|---|---|---|
| Δ-ten | `e = inl utter` ∧ `nextUtter? g.stall.count = some 10` ∧ `g.calls.status ≠ stopped` ∧ ¬`otherStoppage` | "Ten" leaves play live until the stall-out call (S4). The legacy model stops at the utterance. |
| Δ-snapshot | `e ∈ {inl (respond _), inl timeOutEnds}` ∧ `g.stall.pending = some p` ∧ `p.x ≠ g.stall.count` | The count changed after the call (9.4 during a stoppage, S2; utterances during a pending infraction, S1). The new model uses the snapshot; the legacy model has no call/response gap. |
| Δ-continuation | `g.calls.status ∈ {continuing, awaitPlayOn}` (any `e`) | 16.2 / 19.1.6 continuations have no legacy counterpart (the legacy `pass` is atomic). |
| Δ-checkPivot | `e = inl (check _ _)` ∧ `g.calls.status = stopped` ∧ (`pivotRequired` ∨ `disc = onGround _`) | After the check, play is still dead under 8.1.2 / 8.1.4. The legacy check (`r_10_1`) always makes play live. |
| Δ-deadCount | `e = inl utter` ∧ `α g`.phase ≠ `live` ∧ ¬(`α g`.phase = `awaitingPivot` ∧ `retrievalWarned`) | Counting in dead play through `r_9_1_pivotAfterTurnover` (S13), or under 8.5.2.1 during a stoppage. The legacy `mayCount` allows only live play, or `awaitingPivot` with a warning. |
| Δ-deadTransfer | `e ∈ {inl (discDown _), inl (possessionEstablished _)}` ∧ `α g`.phase ≠ `live` | A throw released in dead play (8.3; P1's A14). Resetting `retrievalWarned` and keeping `stopped` match no single legacy step. |

Removed from revision 1's list:
- Δ-turnoverCall: the stand-in either swaps possession, which matches `r_9_4_turnover`, or
  changes nothing, which is a stutter.
- Δ-S8: `r_9_5_2` and `r_18_2_5_2` from `stopped` each match a legacy constructor.

Both remain in theorem 3's exclusions where they apply.

**Corollary** `reachable_abs₂`: on `Reach2 full` paths that stay in `dom` and take no
`Delta` step, `α` of every state is legacy-reachable. It is proved with
`Transition.reachable_abs`, applied to the restricted relation.

**Proof method:** case analysis over the StallCount constructor that fired, the Calls status
change, and the stand-in contract row. It is not proved by enumerating `G2`.

#### Theorem 2: start (deferred)

**DEFERRED-001**: proved in P5, against the real StartOfPlay path. P2 keeps only the base
lemma `alpha_start₂ : α start₂ = UltimateLEAN.start` (by `decide`), as the base case of
theorem 3. It is not presented as theorem 2.

#### Theorem 3: completeness on the fragment (`m = full`)

- `Corr g s := Reach2 full g ∧ dom g ∧ α g = s ∧ Canon g`. `Canon g` means:
  - the Calls slot is empty, or holds the stall-out call that τ made after "ten";
  - `pending` matches;
  - status ∈ {clear, stopped};
  - no time-out is open;
  - `disc ∈ {held _, onGround _}`.
- (i) `Corr start₂ UltimateLEAN.start` (from `alpha_start₂`).
- (ii) For every legacy step `s₀ —e₀→ s₁` (a `Core` step, or a `Frame` step for theorem 4)
  that is not excluded:
  `Corr g s₀ → ∃ g', Steps (Step2 full) g (τ g e₀) g' ∧ Corr g' s₁`.
- Corollary: every legacy state reachable without excluded steps is `α` of a
  `Reach2 full` state.
- **3b (Core to Core, the `alphabet` content).** Along each τ path, every legacy `Core`
  constructor except `r_8_1_2`, `r_8_5_2` and `r_10_1` is matched by a StallCount step that
  fires a **Core** clause (flag `true`): that StallCount step is also a step under
  `alphabet` mode. The three exceptions moved to P3 or Calls; they are matched by the
  stand-in, or by a Calls Core clause. The other τ steps are Calls or StallCount frames
  (`pickUp`, `pass`, …). So the "frames off" legacy behaviour of the count is all reproduced
  by StallCount Core clauses, even though the composite needs `full` to get through
  QP1-5 events.

**τ (depends on `g`).** If the disc is on the ground, τ starts with `pickUp`:
`τ g e₀ := (if g.disc = onGround _ then [pickUp] else []) ++ τ₀ e₀`. This fixes revision 1,
where `pivotEstablished` from `start₂`, or after `pass incomplete`, left the disc on the ground
and `α` at `awaitingPivot` (8.1.4). `pickUp` is a stutter: Calls and StallCount take frames,
and `α` stays `awaitingPivot` because `pivotRequired` still holds.

`τ₀`:
- `utter`, `markerLeaves`, `markerReturns`, `positioning b`, `markerSwitch false` ↦ the same
  event;
- `utter` that reaches "ten" ↦ `[utter, call (turnover stallOut) marker false plain]`;
- `markerSwitch true` ↦ `[substitute marker]` (the stand-in alternative that leaves
  `markerSwitchedInTO` alone; no time-out is open);
- `pivotEstablished` ↦ `[pivotEstablished true]`;
- `delayWarning` ↦ `[inr warn85]`;
- `pass completeNewMarker / completeSameMarker` ↦
  `[pass, inr (catch offence), possessionEstablished true / false]`;
- `pass incomplete` ↦ `[pass, discDown central]` (no call pending, so the stand-in's
  turnover is forced);
- `call c res` ↦ `[call (type c) (role c) (against c) plain] ++ resp res`:
  - `resp accepted = [respond accept]`;
  - `resp contested = [respond contest, respond (cannotAgree current)]`;
  - `resp retracted = [respond retract]`;
  - `resp noEffect = [respond noEffect]`;
  - `resp incorrect = [respond (incorrect current)]`;
  - a `stallOut true` call adds `claimFastCount`; `injury _ true` adds `inr injuryChoiceTO`;
  - call types: `marking k` ↦ `infraction k`; `markingViolation` ↦
    `violation (marking none)`; `contact` / `travel` ↦ `infraction`; `pick` ↦
    `violation pick`; `stallOut` ↦ `turnover stallOut`; `checkViolation b` ↦
    `violation check`; `foul b` ↦ `foul receiving`; `violation b` ↦ `violation generic`;
    `turnover c` ↦ `turnover handover` (a 13.2 kind; non-13.2 turnover calls do not stop
    play in P1); `goal`, `injury`, `technical` ↦ the same;
  - the caller is a role on the side the legacy `Call.caller` gives;
  - the stand-in takes the "no turnover" alternative at the resolution;
- `check` ↦ `[check defenderTouch true]`;
- `timeOut true sw` ↦ `[timeOut thrower] ++ (if sw then [markerSwitch]) ++ [timeOutEnds]`. After `timeOutEnds`, `otherStoppage` is still set until the check, so `α` is stopped, as in the legacy `stopAt`;
- `timeOut false _` ↦ `[timeOut thrower]`, not granted. The StallCount stage has no result on
  either side (GAP-009). That is "matched" only in the sense that both have no result; it is
  stated as a separate lemma, not as a (ii) step.

**Excluded legacy steps**, each reported as a delta with its reason:
- `call offsettingFouls _` (P7, two slots);
- contested injury / technical calls (P1's A11: no contest clause);
- from `sTen`, any event except the stall-out responses and `markerLeaves` /
  `markerReturns` / `positioning`. A check without a call is the legacy artefact, now gone;
  another call is A21 (one slot);
- `pass _` from phase `stopped` or `awaitingPivot` (8.3; A14, P3).

#### Theorem 4: frame correspondence (`m = full`)

- Legacy `frame_check` ↦ `[check defenderTouch true]` from a non-stopped canonical state.
  Calls takes its situational frame (no `checkPhase`); StallCount takes its alphabet frame.
  `α` is unchanged.
- Legacy `frame_pivot` ↦ `τ g pivotEstablished` from a live, unpaused (or stopped) state.
  StallCount takes its situational frame (the named class); the stand-in's effect on
  `pivotRequired` is a no-op there. `α` is unchanged.
- Legacy `frame_delayWarning` ↦ `[inr warn85]` outside `pivotRequired`, a stand-in no-op. It
  is re-stated in P3, where the warning becomes a Possession event.

Every τ step fires no Core clause (flag `false`).

### 6.3 Carried gaps (§5.2): `Play/PlayGaps.lean`

**Witness form (option (a) of the review).**
1. The witness state `g` is reached under `full`: `Reach2 full g`, by `decide` on the harness
   `runPath2`.
2. The failing step is then shown **on the StallCount stage under `alphabet`**, with the view
   of `g` and the input `(oc, sig)` that Calls and the stand-in actually produce from `g`
   under `full` on that event.
   - Calls' part is a Core step, or a frame step under `full`; the Step B lemma names which.
   - "Fails" means `NoResult Stall.rel alphabet …`, or `TwoResults Stall.rel alphabet …`.
3. For two-result gaps the composite also has two successors under `full`, since they differ
   in `Stall.Slice`.
4. `α g` equals the legacy witness state, and the failing event is τ of the legacy event.

The verdict column below is the StallCount stage's (Type and Strength of each gap are
unchanged).

| Gap | Path under `full` from `start₂` (after `[pickUp, pivotEstablished true]`) | Failing step (StallCount stage) | Legacy projection | `alphabet` | `full` |
|---|---|---|---|---|---|
| 001 | `markerLeaves` | `utter`: no result | `gap001_illegal_count` | fails | covered by situational frame (Core: fails) |
| 002 | `utter×5, pass, inr catch offence` | `possessionEstablished false`: no result | `gap002_same_marker` | fails | covered by situational frame (Core: fails) |
| 003 | `call (foul receiving) marker` | `respond accept`: 9.5.2 has no x | `gap003_no_x` | fails | covered by situational frame (Core: fails) |
| 004 (residual) | `utter×7, call (violation pick) marker` | `respond retract`: "one" (15.11) vs "six" (9.5.5) | `gap004_retracted_pick` | fails | fails |
| 005 | `utter×5, call (infraction travel) marker true` | `respond retract`: no result | `gap005_retracted_travel` | fails | covered by situational frame (Core: fails) |
| 006 | `utter×5, call injury marker, respond accept` | `substitute marker`: "one" vs "six" | `gap006_substitute_marker` (α = `sInjured`) | fails | fails; **stands under every precedence layer (Q15 delta)** |
| 007 | `utter×10, call (turnover stallOut) marker, claimFastCount, respond contest` | `respond (cannotAgree current)`: "one" vs "eight" | `gap007_either` (α = `sTen`) | fails | fails |
| 008 (a) | `call (infraction straddle) thrower` | `respond accept`: no result | `gap008_nothing` | fails | covered by situational frame (Core: fails) |
| 008 (b) | `utter, call (infraction straddle) thrower` | `respond accept`: a Core transition to "Stalling zero" (`r_18_1_3`). This is not a totality or determinism failure; the gap is the value. | `gap008_zero` | transition to zero (Core) | transition to zero (Core; frames play no part) |
| 009 | `utter×5` | `timeOut thrower`, not granted: no result. **New:** the dead-play part (the same after a stopping call) gets its first witness. | `gap009_no_timeouts` | fails | covered by situational frame (Core: fails) |
| 010 | `utter×7, call (foul receiving) marker, respond contest, respond (cannotAgree current), check defenderTouch true, utter, call (violation check) marker` | `respond accept`: "seven" (9.5.2) vs the snapshot "six" (9.5.5.2) | `gap010_check_violation` | fails | fails |
| 011 | — | **deferred to P7** (two slots; the real scenario is both fouls while the pass is in the air) | legacy witness stands | — | — |
| 012 | `utter×7, call injury receiver, inr injuryChoiceTO` | `respond accept`: "six" vs "eight" | `gap012_injury_timeout` | fails | fails |
| 013 | — | **deferred to P6** (time-out accounting) | — | — | — |
| ART after ten | — | `art_after_ten_gone`: in `Reach2 full`, no `check` fires while a call is pending (P1's A13), and every check needs `checkPhase`. "Live at ten" is reached only before the call, where `utter` is `Meaningless_SC`. | legacy `art_after_ten_reach` | — | gone (expected, PLAN §5.2) |
| ART retracted offsetting fouls | — | P7 | — | — | — |

In the `full` column, "fails" means the step fails under `full` too. "covered by situational
frame (Core: fails)" means StallCount's situational frame gives a result under `full`, while the
Core relation has none (see the frame-cover list).

**Frame-cover list** (the only place frame cover is stated). Under `full`, StallCount's
situational frame gives "unchanged" for the failing steps of GAP-001, 002, 003, 005,
008 (a) and 009, so the composite under `full` has a result there. The legacy frames covered
none of these. This is a reported consequence of the Q14 frame convention (PLAN §4.5). It
changes no gap's Type or Strength.

Further theorems:
- `not_total_stall_alphabet`: via GAP-002, on the StallCount stage at a `Reach2 full` state.
- `not_det` for `alphabet` and `full`: via GAP-006, both on the stage and on the composite.

These are the Play counterparts of the legacy `not_total` / `not_deterministic`.

**Step B notes (round 2).**
- Composite results that differ **only in the stand-in's slice** (`P2.EnvSlice`), for example the
  nondeterministic turnover / no-turnover alternatives, form a named class of their own:
  "stand-in alternatives". This class is never a candidate. The search and `not_det` report a
  determinism failure only when results differ in `Stall.Slice` or in the Calls slice.
- S13 stays a **visible candidate** in the Step B report and REPORT.md. Reading R-a shows up
  in the model only as "no constructor" (the absence of `r_9_1_pivotAfterTurnover`'s result),
  so it must be stated explicitly rather than inferred.

Provisional (D5): no carried witness above depends on DEC-002 (no possession change between
call and resolution on any path). Any S3 witness is marked "provisional (depends on DEC-002)".

### 6.4 Precedence and robustness

`Play/StallPrecedence.lean` has its own local layers. They merge into the global `Clause`
enum at P8.
- **Textual**: `r_9_5_4` over every other resolution clause. 16.3: "This rule is not
  superseded by any other rule". This is the legacy reading step.
- **SpecificText**: none.
- **SpecificEncoding**: none. `r_9_4_sub` and `r_19_3_1` are incomparable: a substituted
  thrower is 19.3.1 only, and a plain `markerSwitch` is 9.4 only.
- Acyclicity is proved by `decide`.
- Verdict theorems mirror `gap007_TSE`, `gap010_TSE`, `gap012_TSE`, `gap004_TSE` and
  `textual_noEffect_T`. New: `gap006_stands_all`.

`Play/PlayRobustness.lean`: `gap006_encodings` = legacy encoding A is resolved under TSE
(`gap006_TSE`), while Play encoding B stands under every layer. The verdict change is stated
in GAPS.md's precedence table as a new column ("Play model"), not as a reclassification.

### 6.5 Regression

- `scripts/regress.sh` (legacy hashes, forbidden terms, legacy search byte-identical);
- `lake build`;
- `scripts/coverage.sh`;
- `scripts/calls-search-output.txt` unchanged (§3.8).

---

## 7. COVERAGE.md entries moved off UNMAPPED in P2

Prefixes:
- `K.` = `UltimateLEAN.Play.Stall.Core.`;
- `E.` = `UltimateLEAN.Play.Event.`;
- `P.` = `UltimateLEAN.Play.`;
- `L.` = `UltimateLEAN.` (legacy definitions, imported, not edited).

Step B writes fully-qualified names.

| Rule | Category | Target | Note |
|---|---|---|---|
| 8.1 | TYPE/CONST | `P.dead` | disjunction of the 8.1.x definitions |
| 8.1.3 | TYPE/CONST | `P.dead_8_1_3` | Calls status + other stoppage |
| 8.2 | TYPE/CONST | `P.live` | |
| 8.5.2.1 | TRANSITION | `K.r_9_1` | guard (`retrievalWarned`, P3 view) |
| 9.1 | TRANSITION | `K.r_9_1` | interval is J (fast count) |
| 9.3 | TRANSITION | `K.r_9_1` | guard `mayCount` |
| 9.3.1 | TRANSITION | `K.r_9_1`, `K.r_9_1_pivotAfterTurnover` | first disjunct: guard `live`; second disjunct: separate constructor (S13) |
| 9.3.2 | TRANSITION | `K.r_9_1`, `K.fact_markerReturns` | |
| 9.3.3 | TRANSITION | `K.r_9_1`, `K.fact_positioning` | |
| 9.4 | TRANSITION | `K.r_9_4_leave`, `K.r_9_4_switch`, `K.r_9_4_sub`, `K.r_9_4_completion`, `K.r_9_4_turnover` | |
| 9.5 | TRANSITION | `K.r_9_5_1`, `K.r_9_5_2`, `K.r_9_5_3`, `K.r_9_5_4`, `K.r_9_5_5` | head: "after a stoppage" guard |
| 9.5.1 | TRANSITION | `K.r_9_5_1` | |
| 9.5.2 | TRANSITION | `K.r_9_5_2` | |
| 9.5.3 | TRANSITION | `K.r_9_5_3` | |
| 9.5.4 | TRANSITION | `K.r_9_5_4` | |
| 9.5.5 | TRANSITION | `K.r_9_5_5` | |
| 9.5.5.2 | TRANSITION | `K.r_9_5_5_2` | |
| 9.6 | TYPE/CONST | `L.maxN?` | legacy definition reused |
| 9.6.1 | TYPE/CONST | `L.maxN?`, `P.Stall.PendingSC.x` | snapshot (E-2) |
| 13.4 | TRANSITION | `K.r_13_4_1_defBreach`, `K.r_13_4_1_contested` | head |
| 13.4.1 | TRANSITION | `K.fact_claimFastCount`, `K.r_13_4_1_defBreach`, `K.r_13_4_1_contested` | |
| 15.9.3 | TRANSITION | `K.r_15_9_3_def`, `K.r_15_9_3_off` | |
| 18.1.3 | TRANSITION | `K.r_18_1_3` | |
| 18.1.3.1 | TRANSITION | `K.r_9_1` | guard `defenceLegal` (same fact as 9.3.3) |
| 18.2.5.2 | TRANSITION | `K.r_18_2_5_2`, `K.r_18_2_5_2_resume` | |
| 19.1.2 | TRANSITION | `K.r_19_1_2_timeOut` | partial: the choice itself is P6 |
| 19.3.1 | TRANSITION | `K.r_19_3_1` | partial: location / possession / "call on their behalf" P6 |
| 20.3.6 | TRANSITION | `K.r_20_3_6`, `K.r_20_3_6_switch` | |

**Counts: 28 rows** leave UNMAPPED: TRANSITION 23, TYPE/CONST 5, INPUT 0, META 0, EXCLUDED 0.

Revision 1 also mapped 9.2 and 18.2.5.3 as INPUT to `E.utter`. That was withdrawn because
`utter` has no parameter that could carry the judgment (review item 9). Both rows stay
UNMAPPED with notes:
- 9.2: P10; no consequence stated;
- 18.2.5.3: P7; an exception to fast-count kind 18.1.1.1.2.

**Re-targeted P1 rows** (targets appended, category unchanged):
- 15.11: + `K.r_15_11_def`, `K.r_15_11_off`; the note "partial: count P2" is removed.
- 17.6.1.3: + `K.r_17_6_1_3`; the note "partial: stall reset P2" is removed.
- 18.2.5: only the note changes, to "18.2.5.1 and 18.2.5.3 UNMAPPED (P7); 18.2.5.2 mapped in P2".

No other P1 row needs re-targeting.

Optional extras: `Def:Marker` TYPE/CONST `P.Role.marker`; `Def:Pre-stall` stays absent (P3).

**Left UNMAPPED**, with owner:
- 8.1.1 (P5); 8.1.2, 8.1.4, 8.1.5, 8.5.x except 8.5.2.1 (P3);
- 9.5.5.1 (P7);
- 13.2.1–13.2.7 including 13.2.2 (P3);
- 13.4.2 (P7), 13.4.3 (P3 / P7);
- 17.9.x (P7);
- 9.2 (P10); 17.2.2 (P4 fact / P7 remedy);
- 18.1.1.x (P7), 18.1.5 (P7), 18.2.5.1 (P7), 18.2.5.3 (P7);
- 19.3 (P6);
- 20.1–20.3.5 (P6);
- 20.4 (P6; count part GAP-009, no constructor).
