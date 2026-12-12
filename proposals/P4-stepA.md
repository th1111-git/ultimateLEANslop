# P4 Step A: Field (proposal, no Lean), revision 2

Revision 2 applies rules-reviewer round 1 (CHANGES) and the arbiter's DEC-009, DEC-010 and DEC-011.
The arbiter has recorded all three in DECISIONS.md and confirmed the choices. Changes:

| # | Change | Where |
|---|---|---|
| 1 | E-P4-1 / E-P4-2 / E-P4-4 are now DEC-009 (11.4 ownership), DEC-010 (`awarded` after 11.4) and DEC-011 (`PosOut.cause`). Provisional on DEC-011: F1–F4, F10, F18, F19, F24, B6's catch case and B1's re-witness. Provisional on DEC-009 / DEC-010: F21, F22, F25. DEC-011's obligation is planned in Step B: `causeOf_clause`, or the cause carried per clause | §0, §1, §2, §5, §7, §8 | §0, §1, §2, §8 |
| 2 | 8.1.5 is META, the named frame class `Field.QP4_move`, no longer EXCLUDED | §1.3, §4.5, §8 |
| 3 | New F25: 11.4.1 vs 7.12 / 7.11.1 (a pull caught by an out-of-bounds receiver). `r_11_4`'s guard is kept literal | §1.2, §2 |
| 4 | `afterGoalFilter` becomes the switchable layer `AfterGoal`, with its exact event list. A Step B search runs with it off; failures found only then are reported as "masked pending P5". Calls verdicts lifted through A-goal are conditional on it. F12's witness is stated under it | §4.2, §5, §7 |
| 5 | F12 records the risk that it is an artefact (it treats the disputed 14.1.1 judgment as fact) and is sent to the refutation pass | §2 |
| 6 | `Meaningless_Field` gains `goalContacts = true` with `spot` in the catcher's defending end zone | §4.1 |
| n | The binders `at` / `by` (Lean keywords) are renamed `spot` / `side`. The text says when `base` resets `callSnap`. The refuter is asked whether F2 echoes B18's encoding. F6's first case needs a realistic path in Step B. E-P4-8 is confirmed (not a discrepancy) | throughout |

Scope (PLAN.md §2.3 "Field", §6 row P4): 11, 13.7–13.11, 14.1, 14.3, 14.4, 8.5.4, 11.9 and the
zone types of Section 2. Also the P3 deferrals 8.1.5, 8.4, 8.4.1 and 8.5.4 (P3 Step A §1.6, §8). The
13.12 location effect was deferred from P3 as well, and so was B6's second reading.

Field is the second tier-3 stage (PLAN §2.2), between Possession and StallCount. It reads Calls'
`CallOutcome`, Possession's output signal on the same event, and the pre-state of every module
through its view. It replaces the P4 facts of the P3 stand-in (`P3Harness.Env3.goalScored`) and is
re-checked against P1–P3 (§7).

All quotations were checked against a fresh `pdftotext -layout` extraction of
`refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`. Every rule number cited exists in that file. **Exception:**
the dimensions of Figure 1 (2.1) are part of an image. pdftotext extracts only the caption
"Figure 1", so the numbers below were read from the rendered page 3 of the same PDF: 100 m, 37 m,
18 m, 64 m, and 18 m from the goal line to the brick mark.

**No QUESTIONS.md entry.** Every choice below is settled by a standing answer (Q3, Q6, Q7, Q8,
Q10, Q13, Q17, QP1-1, QP1-5), by D1–D4 applied as stated, or by DEC-001…DEC-008. Three encoding
choices applied D4. The arbiter has turned them into AUTO-DECISIONs: DEC-009 (E-P4-1), DEC-010
(E-P4-2) and DEC-011 (E-P4-4). The candidates that depend on them are marked provisional below (D5).

---

## 0. Standing answers applied, and encoding choices

### 0.1 Standing answers

| Item | Rule | Effect here |
|---|---|---|
| Zones relative to the offence | Q6 | Every stored zone is relative to the **current** offence. A zone parameter of an event is relative to the offence **before** the event. When Possession signals a turnover, Field applies `Zone.swap` to every stored zone and to the event's zone (`Zone.ofAbs_other`, Types.lean). Theorem `Field.swap_consistent`: an absolute shadow (`AbsZone`, `End`) driven by the same steps agrees with the relative slice through `Zone.ofAbs`. |
| Locations are labels | Q7 | "Nearest location on the goal line", "where the disc first crossed the perimeter line", "the location on the central zone nearest to where the disc went out-of-bounds", "brick mark", "midpoint" are values of `PivotLoc`, not points. A label carries a zone only where the text fixes it (for example, the goal line is in the central zone, 2.4). The model cannot ask whether a midpoint lies on the field (F9). |
| No clock | Q8 | The 3 m of 11.9 is a judgment ("more than three (3) metres from the pivot location"). There are no time limits in Field's clauses. |
| Roles, not players | Q13 | "The thrower", "the intercepting player", "the offensive player" (13.7.x) are roles. Player positions are not state (8.1.5, §1.3). |
| Catch and possession are two states | Q10 | Field uses Possession's `caught` state to recognise the 14.1 catch, and the `possessionEstablished` event to fix the time of the goal (14.4). |
| Unknowing continuation | Q17 (a) | The 13.12 location half fires on `unknowingContinuation` (P3 owns the possession half). |
| Contest / resolution | QP1-1, Q4 | A goal call is Calls' (14.2). Field's goal fact comes from the 14.1 inputs, not from the call (F12). |
| Ordinary physical events | QP1-5 | Location events with no pivot consequence are a named class. Most of them are covered by the Core `fact_location` (§3.6), and the rest by the situational classes QP4-* (§5.4). |
| DEC-001 | DECISIONS.md | 14.1 says "catches **a legal pass**", and Definitions "Pull" says "The pull is not considered a legal pass". So 14.1 excludes the pull without a D1 split. DEC-001 itself contrasts 16.2.4 with "14.1 catches a legal pass". |
| DEC-004 | DECISIONS.md | After a transfer, a held disc is `awarded`. Field treats `awarded` as "loose": a later `pickUp` is 13.7.1's "picked up by an offensive player". The same rationale is applied to 11.4 (DEC-010). |
| DEC-005, DEC-006, DEC-007, DEC-008 | DECISIONS.md | Unchanged. 13.4.3 path (b) is a turnover cause (`stands13_4_3`), whose turnover location is the stall-out's (13.7.3). |
| DEFERRED-001 | DECISIONS.md | There is still no StartOfPlay, so no global `start`. Every P4 failure is a **candidate** (D7). |
| DEFERRED-003 | DECISIONS.md | Revisited first in P4 Step B, before P4's own harness work (§7.5). |
| Provisional remedies | PLAN §6 | 17.2.2's "if, after the check, 14.3 applies", 17.3.2 and 17.5.2 ("a goal is awarded") are P7. Field supplies the predicate `Field.applies_14_3` and will accept a tier-2 `Remedy` "goal awarded" from P7. Nothing in P4 reads the `Remedy`, which is still quiet. |

### 0.2 Encoding choices put to the reviewer

- **E-P4-1 = DEC-009. Who owns the out-of-bounds transfer of 11.4.** (D4 (a), the DEC-005 precedent.) 11.4 says
  "The following are out-of-bounds turnovers". A turnover changes `Possession.offence`, and Field
  runs after Possession, so Field cannot write it. The transfer half of 11.4 is therefore a new
  Possession constructor (`Pos.Core.r_11_4`, P4 touch T-P2). Field transcribes 11.4's location
  consequences (13.7.1, 13.8). 11.4.1 (any part of the receiver out-of-bounds when they contact the
  disc) is P3's `discOut` from `inAir` (`r_13_1_3`): no catch state ever arises, which is what "no
  catch is deemed to have occurred" requires. 11.4.2 (an airborne catch whose first contact is
  out-of-bounds) is `discOut` from `caught offence _`. P3 left that case to P4 ("discOut of a caught
  disc: P4", P3 §5.4); `r_11_4` now covers it.
- **E-P4-2 = DEC-010. The disc after 11.4's transfer.** (D2, then the DEC-004 rationale.) 11.4: "no catch is
  deemed to have occurred". Keeping `caught` (P3's `transfer` would flip it to `caught defence`)
  asserts the catch that 11.4 denies, and `onGround` is an invented physical default. `r_11_4` sets
  `awarded (f.isPull)`: possession has passed to the team and no player of it has picked the disc up
  yet, which is DEC-004's own meaning. Anything that depends on it is provisional (D5, DEC-010).
- **E-P4-3. Where the catcher ends up is a parameter of `possessionEstablished`.** 14.4: "The time at
  which a goal is deemed to have been scored is when the player established possession". So the 14.1
  facts must be known **at** `possessionEstablished`; a separate later event would contradict 14.4.
  The event becomes `possessionEstablished (newMarker : Bool) (spot : Spot) (goalContacts : Bool)`
  (P1/P2/P3 touch T-E1):
  - `spot : Spot` is where the catching player is when they come to a stop after the catch, including
    the deceleration of 18.2.1. Values are `field z` (z a playing-field zone) or `outside via` (the
    player left the playing field across the perimeter line of zone `via` while keeping the catch,
    11.3.2; or, for a defender, stands on out-of-bounds ground and is still "in-bounds", 11.2).
  - `goalContacts` is the 14.1.1 judgment: "all their ground contacts are entirely within their
    attacking end zone, or for an airborne player, all of their first simultaneous points of ground
    contact after catching the disc are entirely within their attacking end zone". It is relative to
    the **catcher's** attacking end zone ("their"), so a defender's catch is judged against the end
    zone that defender attacks (the Callahan case).
  - Abstraction, stated rather than hidden: the model does not separate "where possession is
    established" (7.9) from "where the player stops" (13.7.2, 14.3 "ends up"). Definitions, "Where
    the disc stops", already identifies the first with a stopping place. A pull catcher who
    decelerates from one zone into another is the only case this loses (noted under F6).

  Calls, StallCount and Possession ignore `spot` and `goalContacts`. The exception is Possession's
  B6-I2 clause (§1.6), which reads `spot`. Lemmas `calls_ignores_spot` and `stall_ignores_spot` state
  this.
- **E-P4-4 = DEC-011. The turnover cause is a field of Possession's output.** (D4 (a) and (b); PLAN §2.3
  anticipated it: "P4 will add the turnover cause".) `PosOut` gains `cause : Option TCause`, computed
  by one function `causeOf e s s'` of the event and the pre- and post-slice, like `out`. Two
  clauses with the same post-slice therefore never differ in output. Without it, Field cannot tell
  a 13.1.1 down from a 13.4.3 stall-out that "stands" on the same `discDown`. Those two have
  different turnover locations (13.7.1 vs 13.7.3), and the alternatives would combine spuriously.
  `TCause := stop | intercept | call13_2 (stallOut : Bool) | receivingFoul | stands13_4_3 | return`.
  StallCount reads only `turnover` (its `EnvSig` is unchanged). Anything that depends on the cause is
  provisional (D5, DEC-011). **Step B obligation (DEC-011):** prove `causeOf_clause`: for every
  Possession Core clause, `causeOf e s s'` returns that clause's own cause. If two clauses with the
  same post-slice have different causes, the cause is instead carried per clause, and the collision
  is logged as an overlap. One of them is never picked.
- **E-P4-5. Field is two sub-stages, `FieldLoc` then `Score`.** The goal (14.1) and the pivot location
  (13.8–13.11, 14.3) are independent facts that can arise on the same event: an interception in the
  interceptor's attacking end zone is both a goal and a 13.10 turnover location. In one slice, two
  constructors with disjoint effects would show as a spurious overlap (P2's S6 lesson). As two
  stages of the pipeline, each with its own slice, they compose by `seq`. Neither reads the other's
  output, so `seq_swap_of_ignores` is proved for the pair. "Field" in REPORT.md means both.
- **E-P4-6. When the pivot-location clauses fire.** 13.8–13.11 and 7.9–7.12 state standing
  obligations ("the thrower must establish a pivot point at …"). Each constructor fires on the
  events that make its condition newly true, or that change its inputs. These are the location
  events, the turnover events, and `turnoverLocationIn`. Its effect is the shared location update
  `base` (deterministic, like P3's `transfer`) followed by its label. `fact_location` covers a
  location event on which no pivot clause fires, and its guard is the complement of theirs (the P3
  `fact_callMade` pattern). The label persists until a later firing changes it. A determination by an act
  (13.11.3 "cannot be reversed"; 7.12 "binding"; 8.4.1 under the binding reading) sets
  `determined`. The 13.9 / 13.10 / 13.11 / 7.x recomputations are guarded by `¬determined`, which is
  13.11.3's own text and not a precedence choice. 13.8 is **not** guarded by it (F24).
- **E-P4-7. 13.7 is a set-valued definition.** `tlCandidates : Slice → List Zone` has one disjunct
  definition per sub-clause (`tl_13_7_1` … `tl_13_7_5`), as 8.1's disjuncts are. 13.8–13.11 fire
  once for each candidate zone that satisfies them. Under F1's two readings (D1) the list can hold
  two zones, and then 13.9 and 13.10, for example, both fire visibly. The recording of the
  facts 13.7 reads is done by constructors (`r_13_7_3_call`, `r_13_7_4_call`, `r_13_7_5_call`), by
  `base` on the turnover event, and by the input `turnoverLocationIn z` where the model has no zone
  for the 13.7 location.
- **E-P4-8. Scope: 7.9–7.12 are in P4.** PLAN §2.3 lists 7.9–7.12 under Field ("StartOfPlay … Calls
  into: … Field (pivot rules 7.9–7.12)"). §6's row P4 omits them, and P3 §1.6 assigned their pivot
  location to P4. The pull flight and landing already exist (Possession's `inAir (pull _)`,
  `start₃air`). Without these clauses, 8.1.2's "carried to the pivot location after the pull" would
  have no location in Field. This is plan scope, not interpretation. The reviewer confirmed it in round 1 (§2.3 lists the
  rules, so there is no discrepancy). Formerly: if the reviewer preferred, the
  five rows move to P5 unchanged, and F6, F7 and F10 move with them.

---

## 1. Clause list

Legend:
- **C** = Core constructor in `Play.Field` (`FieldLoc` unless marked **Score**);
- **C(Pos)** = Possession constructor (P4 touch);
- **F** = `fact_`;
- **S** = type / constant / derived predicate;
- **J** = judgment (event parameter);
- **M** = META;
- **D(Pn)** = owned by phase n;
- **X** = excluded.

### 1.1 Section 2 (types and constants, S4)

| # | Rule | Paraphrase (checked against the PDF) | Class |
|---|---|---|---|
| 1 | 2.1 | The playing field is a rectangle with the dimensions and zones of Figure 1, essentially flat, free of obstructions, reasonably safe. | S `AbsZone` (zones); constants `Field.fieldLength = 100`, `fieldWidth = 37`, `endZoneDepth = 18`, `centralLength = 64` (from the rendered figure, see header); lemma `dims_consistent : centralLength + 2 * endZoneDepth = fieldLength` (`decide`). "Flat, free of obstructions, safe" has no state (note) |
| 2 | 2.2 | The perimeter lines surround the field: two sidelines along the length, two endlines along the width. | S `Field.PerimeterLine := sideline \| endline`, `perimeterLineCount = 4` |
| 3 | 2.3 | The perimeter lines are not part of the playing field. | S `AbsZone.out` / `Zone.out` (Types.lean already quotes 2.3) |
| 4 | 2.4 | The goal lines separate the central zone from the end zones and are part of the central zone. | S `Zone.central` (Types.lean quotes 2.4); `PivotLoc.goalLine` has zone `central` |
| 5 | 2.5 | Brick marks: two crossed 1 m lines in the central zone, one end-zone length from each goal line, midway between the sidelines. | S `PivotLoc.brick` (zone `central`); constants `brickDistance = endZoneDepth`, `brickLineLength = 1` |
| 6 | 2.6 | Eight brightly coloured flexible objects mark the corners of the central zone and the end zones. | S constant `coneCount = 8` |
| — | 2.7 | Obstruction by non-players or objects within 3 m of the perimeter: a "Violation" call. | D(P7) (violation and remedy); stays UNMAPPED |

### 1.2 Section 11 (out-of-bounds)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 7 | 11.1 | The whole playing field is in-bounds; perimeter lines and all non-players are out-of-bounds. | S `Zone.out`; the classification is J of `discOut` / `discDown out` |
| 8 | 11.2 | The out-of-bounds area is the ground that is not in-bounds and everything in contact with it, except defensive players, who are always "in-bounds". | J (`discOut` never comes from a defender's contact; `possessionEstablished … (outside _)` by a defender is in-bounds); F3, F22 |
| 9 | 11.3 | An offensive player who is not out-of-bounds is in-bounds. | J (classification carried by `discOut` and the `Spot` parameter) |
| 10 | 11.3.1 | An airborne player keeps their status until they contact the field or the out-of-bounds area. | J (as 11.3) |
| 11 | 11.3.2 | A catcher who contacts the field and then the out-of-bounds area is still in-bounds if they keep the catch until they establish possession. | J `Spot.outside via` on `possessionEstablished` (the catcher is in-bounds: no `discOut`) |
| 12 | 11.3.2.1 | If they leave the playing field, they must establish a pivot where they crossed the perimeter line, unless 14.3 is in effect. | **C `r_11_3_2_1`** (`possessionEstablished … (outside via) _`: `pivotLoc := crossing`); "unless 14.3": F5 |
| 13 | 11.3.3 | A thrower who contacts the out-of-bounds area is in-bounds until they make a pass. | J (the held disc never becomes out-of-bounds through its thrower: `Assume_Field` AF-held excludes `discOut` from `held`, as P3's AP-phys already does) |
| 14 | 11.3.4 | Contact between players does not transfer in/out status. | J (as 11.3) |
| 15 | 11.4 | These are out-of-bounds turnovers, and no catch is deemed to have occurred: | **C(Pos) `r_11_4`** (DEC-009, DEC-010) + P3's `r_13_1_3` |
| 16 | 11.4.1 | any part of an offensive receiver is out-of-bounds when they contact the disc; | `r_13_1_3` (`discOut` from `inAir`: the contact with the out-of-bounds receiver) and `r_11_4` (from `caught offence`, if the input recorded a catch) |
| 17 | 11.4.2 | after an airborne catch, the receiver's first contact is out-of-bounds while still touching the disc. | **C(Pos) `r_11_4`** (`discOut` from `caught offence f` or `caught both f`, F22). The guard admits `f = pull _`, because 11.4 and 11.4.1 say "an offensive receiver" and "the disc", not "a pass" (contrast 13.1.1.1, 13.1.2 and 14.1, which say "a pass"). That makes a pull caught out-of-bounds a turnover to the pulling team, which clashes with 7.12 / 7.11.1: F25. No guard is narrowed (H4; a narrowing would be a precedence choice in Core) |
| 18 | 11.5 | A disc is in-bounds once play is live, or when play starts or restarts. | S `Field.discInBounds` (derived: live, or a restart). F14 (a restart with `discZone = out`) |
| 19 | 11.6 | A disc becomes out-of-bounds when it first contacts the out-of-bounds area or an out-of-bounds offensive player; a caught disc has its offensive catcher's status; caught simultaneously by several offensive players, one of them out, it is out. | **C `r_11_6`** (`discOut`, `discDown out`: `discZone := out`; `touchedOB := true` after a turnover (13.8); the pull history `pull := fieldThenOut` / `outFirst`). The status itself is J |
| 20 | 11.7 | The disc may fly outside a perimeter line and return; players may go out-of-bounds to play the disc. | J (flight over the out-of-bounds area is not `discOut`, which needs contact) |
| 21 | 11.8 | The place where the disc went out-of-bounds is where, before contacting the out-of-bounds area or player, the disc was most recently: | S `PivotLoc.centralNearestOB` (the only use of the place is "the location on the central zone nearest to" it, 7.12, 13.8) |
| 22 | 11.8.1 | partly or wholly over the playing field; or | S (as 11.8; the point is not modelled, Q7) |
| 23 | 11.8.2 | contacted by an in-bounds player. | S (as 11.8); F3 (a place that does not exist) |
| 24 | 11.9 | If the disc is out-of-bounds and more than 3 m from the pivot location, non-players may retrieve it; the thrower must carry it the last 3 m to the field. | S `Field.retrievalRadius = 3`, `Field.nonPlayerMayRetrieve (s) (far : Bool)` (`far` is J). No consequence is stated for either sentence (F16) |

### 1.3 Section 8 (deferred from P3)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 25 | 8.1.5 | Players may move during dead play unless specified otherwise. | **M** named situational-frame class `Field.QP4_move`. It is a predicate on (pre-state, event): a movement event while play is dead (`dead`, 8.1) that no clause of the receiving module gives a consequence. The movement events are `stayOrMove _`, `markerLeaves`, `markerReturns`, `markerSwitch` and `positioning _`. In each module whose alphabet holds one of them, a dead-play no-result in that class is "movement allowed, nothing changes" (8.1.5), never a gap. **The exceptions are not in the class**, because the text gives them a consequence: 13.11.2 / 13.11.3 ("Immediate movement … determines where to establish a pivot point and cannot be reversed": `r_13_11_2` fires); 7.3 / 7.4 (P5); 10.2.3 ("remain stationary … until the disc is checked in": P1 / P7); 8.5.3 (P7); 9.4 / 9.3.2 (the marker's movement restarts the count: StallCount's clauses fire). Lemma `QP4_move_noCore`: on every input in the class, the module has no Core result. |
| 26 | 8.4 | Any player may try to stop a disc rolling or sliding after it has hit the ground. | **C `r_8_4`** (new event `discContact side alters`: the disc stops there (Definitions, "Where the disc stops": "where the disc is stopped from rolling or sliding"); `altered := some side` if `alters`; `offContact := true` if `side = offence` (7.11.1)) |
| 27 | 8.4.1 | If, in doing so, a player significantly alters the disc's position, the opposition may request the pivot at the contact location. | "Significantly alters" is J (`alters`). **C `r_8_4_1`** (reading binding: `requestContactPoint giver`, `altered = some giver.other` → `pivotLoc := contactPoint`, `determined := true`) and **C `r_8_4_1_unstated`** (reading "the text states no effect of the request": unchanged); F8 |
| 28 | 8.5.4 | If players cannot agree on the correct pivot location, the relevant midpoint between the two proposed pivot locations must be used. | **C `r_8_5_4`** (new event `pivotDispute`: `pivotLoc := midpoint`); F9 |

### 1.4 Section 7 (pivot after the pull, E-P4-8)

"After the pull" is read from Possession's pre-state: the flight or the loose disc carries the pull
flag (DEC-001), together with `pivotReq = afterPull` or the landing event itself. None of these
guards mentions a turnover (F10).

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 29 | 7.9 | An offensive player who catches the pull and establishes possession must pivot at the playing-field location nearest to where possession is established, even in their defending end zone. | **C `r_7_9`** (`possessionEstablished … spot _`, disc `caught (offence\|both) (pull _)`: `pivotLoc := possessionPoint`) |
| 30 | 7.10 | If the disc first contacts the playing field and never becomes out-of-bounds, the thrower pivots where the disc stops, even in their defending end zone. | **C `r_7_10`** (fires at the landing `discDown z`, z a field zone, from `inAir (pull _)`, and again at `discRolls` / `discContact` while `pull = field`: `pivotLoc := discStop`). "Never becomes out-of-bounds" is honoured by replacement: if the disc later goes out, 7.11 / 7.11.1 overwrite the label (E-P4-6) |
| 31 | 7.11 | If it first contacts the field and then becomes out-of-bounds without contacting an offensive player, pivot where it first crossed the perimeter line, or at the nearest central-zone location if that would be in their defending end zone. | **C `r_7_11`** (the `discOut` with `pull = field`, `offContact = false`: `pivotLoc := crossing`, or `centralNearestCrossing` if the pre-event `discZone = defendEZ`; the crossing zone is the zone the disc lay in, rolling) |
| 32 | 7.11.1 | If it contacts an offensive player before becoming out-of-bounds: pivot where it first crossed, even in their defending end zone. | **C `r_7_11_1`** (as `r_7_11` with `offContact = true`: `crossing`) |
| 33 | 7.12 | If the disc contacts the out-of-bounds area without first touching the field or an offensive player, the thrower may pivot at the brick mark nearest their defending end zone or at the central-zone location nearest where it went out (11.8). The binding brick option must be signalled before the pick-up, by an arm fully extended overhead; they should call "brick". | **C `r_7_12_options`** (the `discOut` / `discDown out` from `inAir (pull false)`: `pivotLoc := choice7_12`, `pull := outFirst`); **C `r_7_12_signal`** (new event `signalBrick`, disc not yet picked up, `pull = outFirst`: `pivotLoc := brick`, `determined := true`); at `pickUp` with no signal, two readings (F7): **C `r_7_12_open`** (unchanged, `choice7_12`; Definitions "Pivot": "the pivot point is not determined until they pivot") and **C `r_7_12_closed`** (`centralNearestOB`). "Should call brick" is not a condition (no consequence) |

### 1.5 Section 13.7–13.11 and 13.12 (turnover location and pivot)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 34 | 13.7 | After a turnover, the turnover location is where: | S `Field.tlCandidates` (E-P4-7) |
| 35 | 13.7.1 | the disc has come to a stop or is picked up by an offensive player; or | S `tl_13_7_1` (the current `discZone` while the disc is loose, or at the `pickUp`); F1 (scope) |
| 36 | 13.7.2 | the intercepting player stops; or | S `tl_13_7_2` (`tlZone`, recorded by `base` from `possessionEstablished … spot _` with cause `intercept`; `outside _` gives `out`: F3, F4) |
| 37 | 13.7.3 | the thrower was located at the time of the call, for 13.2.2–13.2.5; or | **C `r_13_7_3_call`** (calls `turnover (stallOut\|handover\|deflection\|selfCatch)`: `callSnap := thrower discZone`; under reading (a0) the transfer has already happened, so the call fills `tlZone` directly, F18) + S `tl_13_7_3` |
| 38 | 13.7.4 | the offensive player was located, for 13.2.6 and 13.2.7; or | **C `r_13_7_4_call`** (calls `turnover (assist\|objectAssist)`: `callSnap := offPlayer`); the zone is J of new event `turnoverLocationIn z` (`fact_tlZone`); F20 |
| 39 | 13.7.5 | the accepted offensive receiving foul occurred. | J `turnoverLocationIn z` (`fact_tlZone`, guard: `tlKind = foul`, zone pending) + **C `r_13_7_5_call`** (`call (foul receiving)`: `callSnap := foul`) |
| 40 | 13.8 | If the turnover location is out-of-bounds, or the disc touched the out-of-bounds area after the turnover, pivot at the central-zone location nearest where the disc went out-of-bounds (11.8). | **C `r_13_8`** (`out ∈ tlCandidates ∨ touchedOB`: `pivotLoc := centralNearestOB`); F3 |
| 41 | 13.8.1 | If 13.8 does not apply, the pivot follows 13.9, 13.10 or 13.11. | **M** Textual pairs `r_13_8` over `r_13_9`, `r_13_10`, `r_13_11`, `r_13_11_*` (quoted). Not put into the 13.9–13.11 guards (CLAUDE.md, "never put a precedence choice into a Core guard"; P3 did the same with 13.1.1.1's "however") |
| 42 | 13.9 | Turnover location in the central zone: pivot at that location. | **C `r_13_9`** (`central ∈ tlCandidates`: `pivotLoc := atTL`) |
| 43 | 13.10 | In the offence's attacking end zone: pivot at the nearest goal-line location. | **C `r_13_10`** (`attackEZ ∈ tlCandidates`: `goalLine`) |
| 44 | 13.11 | In the offence's defending end zone: the thrower may choose where to pivot: | **C `r_13_11`** (`defendEZ ∈ tlCandidates`, `¬determined`: `pivotLoc := choice13_11`) |
| 45 | 13.11.1 | at the turnover location, by staying there or faking a pass; or | **C `r_13_11_1_stay`** (new event `stayOrMove false`), **C `r_13_11_1_fake`** (new event `fake`, disc held): `pivotLoc := atTL`, `determined := true` |
| 46 | 13.11.2 | at the nearest goal-line location to the turnover location, by moving away from it. | **C `r_13_11_2`** (`stayOrMove true`: `goalLine`, `determined := true`) |
| 47 | 13.11.2.1 | The intended thrower may, before picking up the disc, signal the goal-line option with an arm fully extended overhead. | **C `r_13_11_2_1`** (new event `signalGoalLine`, disc loose (`onGround` / `awarded`), `choice13_11`: `goalLine`, `determined := true`) |
| 48 | 13.11.3 | Immediate movement, staying, faking or signalling determines where to pivot and cannot be reversed. | Carried by the four determining constructors (#45–#47) and by the `¬determined` guard of every recomputation (E-P4-6). F15 |
| — | 13.12 | (P3: possession half) "… the disc is returned to the turnover location, players resume their positions at the time the turnover occurred …" | **C `r_13_12_loc`** (re-target; `unknowingContinuation` with the Possession view's `acceptedTurnover ∨ uncalledTurnover`: `discZone := ` each turnover-location candidate). Players' positions are not state (8.1.5); F19 |

### 1.6 Section 14 (scoring) and B6 (8.1.2, second reading)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 49 | 14.1 | A goal is scored if an in-bounds player catches a legal pass and: | **C Score `r_14_1`** (`possessionEstablished nm spot true`, with the disc caught `pass` (not the pull, Definitions "Pull") by `offence`, `both` or `defence`: `goal := true`). "In-bounds": defenders always are (11.2); an offensive catcher whose first contact was out-of-bounds produced `discOut` instead (11.4.2) |
| 50 | 14.1.1 | all their ground contacts are entirely within their attacking end zone (airborne: the first simultaneous contacts after the catch), and | J `goalContacts` (E-P4-3) |
| 51 | 14.1.2 | they then establish possession and keep the catch through all ground contact related to it (note 12.1, 12.1.1). | **C Score `r_14_1`** (the `possessionEstablished` event *is* this; `catchLost` is the failure, P3) |
| 52 | 14.3 | A player in possession who ends up in the end zone they attack without scoring per 14.1 must pivot at the nearest goal-line location. | **C `r_14_3`** (`possessionEstablished … (field z) gc` or `pickUp`, the holder's post-event zone `attackEZ` relative to the post-event offence, and not `goal_14_1` on this event: `pivotLoc := goalLine`); **C `r_14_3_crossed`** (reading R2 of F5: `outside via` with `via` the attacking end zone). Shared predicate `Field.applies_14_3` (for P7's 17.2.2) |
| 53 | 14.4 | The goal is deemed scored when the player established possession. | **C Score `r_14_1`** (14.4 fixes its event: `possessionEstablished`, E-P4-3) |
| — | 8.1.2 (B6) | "When the disc must be carried to the pivot location after the pull or a turnover, until a pivot point is established" | Re-target (P3 encodes reading I1). Reading I2 ("only when carrying is needed") becomes expressible now: **C(Pos) `r_8_1_2_noCarry_pickUp`** (`pickUp _` while the view's new bit `discAtPivot` (Field pre-state: the pivot location is where the disc lies: `atTL` with a `tl_13_7_1` candidate, `discStop`, or `choice13_11`'s stay option) holds: as `def_pickUp` / `r_13_5` but `pivotReq := none`) and **C(Pos) `r_8_1_2_noCarry_catch`** (`possessionEstablished … spot _` that enters `afterPull` (7.9) or `afterTurnover` (interception): `pivotReq := none` when the pure helper `Field.catchAtPivot spot cause` holds: `spot = field z` and (pull: 7.9 always; interception: z, swapped, is `central` (13.9) or `defendEZ` (13.11.1's stay option))). These overlap with `def_pickUp` / `r_13_5` / `r_12_2` / `r_13_1_2`, so B6 is visible as nondeterminism. The catch case uses a "would-be" helper of the event and Field's pre-state (the 20.4 pattern, PLAN §2.2), because Field's post-state on the same event comes after Possession. That is not a cycle. |

### 1.7 Definitions used

| Term | Text used | Class |
|---|---|---|
| Central zone | "The area of the playing field including the goal lines but excluding the end zones and the perimeter lines." | S `Zone.central` / `FieldZone.central` |
| End zone | "One of the two areas at the end of the playing field where teams can score a goal by catching the disc there." | S `AbsZone.endZone`, `Zone.attackEZ`, `Zone.defendEZ` |
| Attacking / Defending end zone | "… in which the team in question is currently attempting to score / … to prevent the opposition from scoring." | S `Zone.attackEZ`, `Zone.defendEZ` (Q6; Types.lean quotes them) |
| Goal line | "The line separating the central zone from each end zone. It is not part of the end zone" | S `PivotLoc.goalLine` (zone `central`) |
| Out-of-bounds (OB) | "Everything that is not part of the playing field, including the perimeter lines." | S `Zone.out` |
| Perimeter lines | "Lines separating the central zone or end zone from the out-of-bounds area. They are not part of the playing field." | S `Field.PerimeterLine` |
| Playing Field | "The area including the central zone and the end zones, but excluding the perimeter lines." | S `Field.FieldZone` |
| Line | "A boundary defining the playing areas. On an unlined field … imaginary line between two field markers …" | J (which side of a line a contact is on is the event giver's judgment) |
| Ground | "all substantial solid objects, including … non-players …" | J (`discDown`) |
| Pivot Location | "The point on the playing field where the thrower is required to establish a pivot point after a turnover, after the pull, after a time-out, after leaving the central zone, or where a pivot point has already been established." | S `Field.PivotLoc`; **C `def_pivotLoc_established`** (`pivotEstablished c`: `pivotLoc := established`; `discZone :=` the zone of the old label when `c` and that zone is known, else `none`). "After a time-out": P6. "After leaving the central zone": F11 |
| Pivot | "… If a thrower has multiple options for a pivot point, the pivot point is not determined until they pivot." | resolves `choice7_12` / `choice13_11` at `def_pivotLoc_established`; reading of `r_7_12_open`; F15 |
| Where the disc stops | "the location where a player establishes possession, the disc comes to rest naturally, or where the disc is stopped from rolling or sliding." | S `PivotLoc.discStop` / `possessionPoint`; `r_8_4` |

**Count:** 34 FieldLoc constructors, 1 Score constructor and 3 Possession constructors:
- FieldLoc:
  - location: `fact_location`, `r_11_6`, `r_8_4`;
  - 7.x pivot: `r_7_9`, `r_7_10`, `r_7_11`, `r_7_11_1`, `r_7_12_options`, `r_7_12_signal`,
    `r_7_12_open`, `r_7_12_closed`;
  - 13.7 recording: `r_13_7_3_call`, `r_13_7_4_call`, `r_13_7_5_call`, `fact_tlZone`;
  - 13.8–13.11: `r_13_8`, `r_13_9`, `r_13_10`, `r_13_11`, `r_13_11_1_stay`, `r_13_11_1_fake`,
    `r_13_11_2`, `r_13_11_2_1`;
  - other: `r_11_3_2_1`, `r_14_3`, `r_14_3_crossed`, `r_8_4_1`, `r_8_4_1_unstated`, `r_8_5_4`,
    `r_13_12_loc`, `def_pivotLoc_established`, `fact_turnover` (a turnover event on which no other
    Field clause fires: `base` only, the swap and the 13.7 kind).
- Score: `r_14_1`.
- Possession (T-P2): `r_11_4`, `r_8_1_2_noCarry_pickUp`, `r_8_1_2_noCarry_catch`.

### 1.8 PDF hits for field and location terms, and their owners

The grep covered: in-bounds, out-of-bounds, bounds, end zone, goal line, perimeter, sideline,
endline, brick, location, central zone, playing field, midpoint, "three (3) metres", line(s),
zone, field, pivot. Every hit outside §1.1–1.7:

| Clause(s) | Term | Owner / reason |
|---|---|---|
| 1.5.2 | "sideline" (checking in on the sideline) | P10 (Spirit conduct, S5) |
| 1.9 | "on-field arbitration" | P10 (S5) |
| 2.7 | "within three (3) metres of the perimeter line" | P7 (violation) |
| 4.5.2, 6.1.2 | "switch the end zone that they are defending", "which end zone they will initially defend" | P5 / P9 (absolute ends; Field's relative zones relate to them via `Zone.ofAbs`) |
| 5.1 | "on the field" | P9 (S4 constants) |
| 7.3, 7.4 | "defending goal line", "goal line" (positioning at the pull) | P5 (player positions are judgments of 7.5's calls) |
| 7.5.1, 7.5.2 | "pivot point as per 7.9 … at that location", "as if a brick has been called" | P5 / P7 (they reuse Field's labels `brick` and `PivotLoc`) |
| 7.8 | "in-bounds or out-of-bounds" offensive player touching the pull | P5 (status irrelevant by its own text) |
| 8.1.2 | "pivot location" | P3 (done); B6 I2 here (§1.6) |
| 8.5, 8.5.1, 8.5.1.1, 8.5.1.2 | "establish a pivot point", "did not become out-of-bounds", "central zone", "end zone" | P3 (J of `delayWarning`, Q8). Field's `discZone` / `touchedOB` now exist but are not put into the guard: the limit is the warning giver's judgment (re-target note only) |
| 8.5.3 | "establishing a pivot point" | P7 |
| 9.3.1, 9.3.2 | "pivot point", "three (3) metres", "pivot location" | P2 (done; the range is J of `markerLeaves` / `markerReturns`) |
| 10.2.1–10.2.3 | "location they held" | P1 (players' positions are not state; restore point) |
| 12.5 | "any position on the field" | P7 (J of foul calls) |
| 13.1.3 | "out-of-bounds" | P3 (done); 11.6 is J; `discOut` from `caught` is now `r_11_4` |
| 15.7 | "echo calls on the field" | P1 (done) |
| 17.2.2 | "location of the breach, even if … in an end zone … If, after the check, 14.3 applies … nearest location on the goal line" | P7 (remedy); uses `Field.applies_14_3` and Field's labels |
| 17.5.1.1, 17.5.1.2, 17.5.2, 17.5.3 | "out-of-bounds instead of in-bounds", "central zone instead of their attacking end zone", "it is a goal", "became out-of-bounds" | P7 (remedy; a "goal awarded" `Remedy` for Score) |
| 17.3.2 | "would otherwise have been a goal … a goal is awarded" | P7 (as 17.5.2) |
| 18.1.1.2, 18.1.1.4, 18.1.1.5 | "line between … feet", "thrower's pivot point", "three (3) metres" | P7 (J) |
| 18.2.1–18.2.6 | "pivot point", "incorrect location", "specified location", "correct location", "location occupied" | P7 (travel). `pivotEstablished correct` stays a J (P2) |
| 18.3.3.1 | "adjust their locations" | P7 |
| 19.3.1 | "full state (location, …)" | P6 |
| 20.3.2, 20.3.4, 20.3.5 | "restarted at the pivot location", "at any location" | P6 (reads `Field.Slice.pivotLoc`) |
| Def "Best perspective" | "line markers" | EXCLUDED at P10 (conduct) |
| Def "Guarding" | "within three metres" | P7 |
| Def "Making a play on the disc" | "the place they expect to make contact" | P7 (J) |

---

## 2. Flagged ambiguities and candidates

None is a gap (D7: there is no global `start` before P5). "Types?" says whether the proposed types
can express every reading. "Prov." lists what the candidate depends on (D5 and phases).

| ID | Rules | Classification | Situation | Types? |
|---|---|---|---|---|
| **F1** | 13.7.1/13.7.2 vs 13.7.3–13.7.5 | ambiguous wording, D1 (provisional DEC-011) | 13.7 lists five locations joined by "or". Only 13.7.3–13.7.5 say "in the case of". Reading K (case-restricted): 13.7.1 only for downs and outs (13.1.1, 13.1.3, 13.1.4), 13.7.2 only for interceptions. Reading L (literal): 13.7.1 applies to **any** turnover once the disc has stopped or is picked up. After an accepted 13.2.1 receiving foul (13.7.5: where the foul occurred) the disc is later picked up elsewhere. The two zones can differ, so 13.9 and 13.10 can both fire. | yes (`tlCandidates`, E-P4-7) |
| **F2** | Def "Turnover", 1.12, 13.3, 15.9.2, 16.2.4.2.1 vs 13.7 | missing case (provisional DEC-011: the `return` cause; **refuter to check** whether F2 is only an echo of B18's encoding, `transfer`'s entry on a return, rather than a separate finding) | A return to the other team's thrower is a turnover (Def: "Any event resulting in a change of the team in possession"). Possession then requires a pivot (8.1.2 via `transfer`'s entry, P3 B18), but no 13.7 case defines the turnover location. 13.8–13.11 cannot fire, and `pivotLoc = none` while `pivotReq = afterTurnover`. 13.12 after such a return has no location either (F19). | yes (`cause = return`) |
| **F3** | 13.8, 11.8, 11.2, 11.3.3, 13.7.2, 13.7.3 | missing case (provisional DEC-011)  | The turnover location is out-of-bounds, but the disc never went out-of-bounds: (i) an interceptor standing on out-of-bounds ground (in-bounds by 11.2); (ii) a thrower who has touched the out-of-bounds area (in-bounds by 11.3.3) is stalled out, and 13.7.3 puts the turnover location where they stand. 13.8 sends the pivot to "the location on the central zone nearest to where the disc went out-of-bounds (11.8)", a place that does not exist. `r_13_8` fires as the text says; the predicate `ref_11_8_undefined` (no `discOut` since the turnover) marks it. | yes |
| **F4** | 11.3.2.1 vs 13.7.2 + 13.8 | contradiction (candidate; provisional DEC-011)  | An interceptor keeps the catch and leaves the field across the perimeter (`spot = outside via`). 11.3.2.1 (any "player who has caught the disc"): pivot where they crossed. 13.7.2 + 13.8: the turnover location is where they stop (out-of-bounds), so the pivot is at the central-zone location nearest the 11.8 place (and see F3). Two labels. | yes |
| **F5** | 11.3.2.1 "unless 14.3 is in effect", 14.3 | ambiguous wording, D1 | A receiver keeps the catch and leaves the field across the attacking end zone's perimeter. R1: 14.3 is in effect only if the player ends up **in** the end zone; leaving the field rules that out, so 11.3.2.1's "unless" is vacuous. R2: crossing out of the attacking end zone puts 14.3 in effect, giving the goal line. `r_11_3_2_1` (crossing) vs `r_14_3_crossed` (goal line). The Textual pair 14.3 over 11.3.2.1 is limited to `r_14_3`, which never co-fires with 11.3.2.1. `r_14_3_crossed` is a D1 reading and is kept out of Textual, as P3 did for B5's `r_13_1_1_1_pull`. | yes |
| **F6** | 7.9, 7.10, 7.11.1 vs 14.3; 7.9 vs 11.3.2.1 | contradiction (candidate; the first case needs a realistic witness path in Step B, a long pull rolling about 82 m from the receivers' defending goal line into their attacking end zone; if the reviewer judges it physically remote, it is reported as such, not dropped) | A long pull rolls into the receiving team's **attacking** end zone and is picked up there. 7.10 says "where the disc stops" (its "even if … defending end zone" is silent about the attacking end zone); 14.3 says the goal line. A pull caught by a player who then leaves the field: 7.9 (nearest field location to where possession is established) vs 11.3.2.1 (crossing point). The 7.9 / 14.3 case of a catcher who *decelerates* into the attacking end zone is not expressible (E-P4-3) and is physically remote. | yes (except the deceleration case) |
| **F7** | 7.12, Def "Pivot" | ambiguous wording, D1 | The pull went straight out-of-bounds, and nobody signalled brick before the pick-up. Open: both options remain, and "binding" only marks the signalled choice as irreversible (Def "Pivot": not determined until they pivot). Closed: the brick option exists only if signalled ("must be signalled before the disc is picked up"), so the pivot is at the central-zone location nearest the 11.8 place. `r_7_12_open` vs `r_7_12_closed`. | yes |
| **F8** | 8.4.1 | ambiguous wording, D1 (missing response) | "The opposition may request that the pivot point be established at the location where the disc was contacted." Binding: the pivot moves. The other reading: the text states no effect of a request and no response to it (contrast Q4: acceptance is an explicit response). Then a disagreement falls under 8.5.4 (midpoint). `r_8_4_1` vs `r_8_4_1_unstated`. | yes |
| **F9** | 8.5.4, Q7 | ambiguous wording (weak) + limitation | "The relevant midpoint between the two proposed pivot locations". The proposals are not recorded (labels). Is the midpoint on the playing field, in which zone, and does a dispute reopen a choice that 13.11.3 / 7.12 made "binding" / "cannot be reversed"? Only the last question is expressible: `r_8_5_4` is not guarded by `determined`. | partly (no geometry, Q7) |
| **F10** | 7.10–7.12 vs 13.7.1 + 13.8–13.11 (B4, 13.1.4, 7.8) | contradiction (candidate; provisional P5; provisional DEC-011)  | The pull comes down. Untouched (P3's B4: Possession's 13.1.1 / 13.1.3 transfer to the pulling team), or touched and dropped (13.1.4 / 7.8, a turnover). Field fires the pull clauses (7.10 / 7.11 / 7.12, which do not exclude a turnover) **and** the turnover clauses (13.7.1 → 13.8–13.11) on the same event, so two labels appear for two different "throwers". | yes |
| **F11** | 14.3, 11.3.2.1, 8.1.2, 9.3.1, Def "Pivot Location" | observation | 14.3 and 11.3.2.1 require a pivot at a specific location, but 8.1.2 makes play dead only "after the pull or a turnover". Walking to the goal line after 14.3 is live play: the marker may count (9.3.1), and Possession's `pivotReq` stays `none` while Field's `pivotLoc = goalLine`. Def "Pivot Location" mentions "after leaving the central zone" without a matching dead-play clause. | yes |
| **F12** | 14.1, 14.2, 1.12, 16.3.1 | missing case | The 14.1 inputs give a goal (`goal = true`). The goal call is contested, and players cannot agree, so 1.12 returns the disc to the last non-disputed thrower and play restarts with a check (14.2). No rule says whether the goal stands. The goal fact is never undone, so play continues with `goal = true` (and Calls' 16.3.1 reads it). The same holds after a retracted goal call. **Artefact risk, sent to the refutation pass:** the model takes the 14.1.1 judgment (`goalContacts = true`) as fact, while the dispute is precisely about that judgment. If the dispute shows the inputs were wrong, there was no goal, and F12 is an encoding artefact. It stays a candidate until the refuter rules. **Witness under `AfterGoal`:** the layer admits exactly the events used, namely `call goal`, `respond contest`, `respond (cannotAgree _)` and the `check`. The witness is `w_F12`: a pass, `catchDisc offence`, `possessionEstablished false (field attackEZ) true` (goal), `call goal`, `respond contest`, `respond (cannotAgree previous)`, a check, then `pass` with `goal = true` still set. The final `pass` is outside the layer's list, so the witness ends at the check-in, with `goal = true` and Calls' status `clear`. The step after it is shown in the unfiltered search (§5.1). | yes |
| **F14** | 11.5, 10.6.2 | missing case (weak) | A call stops play while the disc lies out-of-bounds before the pivot, and play restarts with a check (10.6.2 "when the disc is on the ground"). 11.5 says the disc *is* in-bounds when play restarts, but gives no location. `discZone = out` at the check-in. | yes |
| **F15** | 13.11.3 vs Def "Pivot" | observation | 13.11.3: the act "determines where to establish a pivot point and cannot be reversed". Def "Pivot": with multiple options, "the pivot point is not determined until they pivot". Probably location vs point. SpecificText candidate (13.11.3 over the Definition, with the 13.11 situation quoted). | yes |
| **F16** | 11.9 | observation | Non-players may retrieve the disc only beyond 3 m, and "the thrower must carry the disc the last three (3) metres". No consequence is stated for a breach of either sentence. There is no event for non-player retrieval (roles, Q13). | partly |
| **F18** | 13.7.3 under 13.2.2 reading (a0) (E-P3-2) | observation (provisional on E-P3-2's reading a0; provisional DEC-011)  | The turnover happens at the "ten" `utter`, but its location is "where the thrower was located at the time of the call", which comes later. Field records the kind at the `utter` and the zone at the call. Between the two, `tlCandidates` is empty, so no pivot clause can fire. | yes |
| **F19** | 13.12 vs F1 / F2 | echo (provisional DEC-011)  | "The disc is returned to the turnover location". After a return (F2) there is none, and under F1 there may be two. `r_13_12_loc` then has no result, or one result per candidate. | yes |
| **F20** | 13.7.4 | ambiguous wording | "The offensive player": the one who assists (13.2.6) or who uses equipment (13.2.7), or the team-mate who catches? The zone is the input of `turnoverLocationIn`, so the event giver resolves it. The types **cannot** express the two readings as separate clauses. | no (J) |
| **F21** | 11.4, 12.1, DEC-004 rationale | missing case (provisional, DEC-009, DEC-010) | After an out-of-bounds catch (11.4.2: "no catch is deemed to have occurred"), how the disc reaches the new offence is not stated. `r_11_4` leaves it `awarded`, like B7. | yes |
| **F22** | 12.3 vs 11.4.1 / 11.6, 11.2 | contradiction (candidate; provisional DEC-009, DEC-010) | An offensive player and a defender catch simultaneously, and the offensive player is out-of-bounds. 12.3: "the offence retains possession". 11.4.1 / 11.6: an out-of-bounds turnover, with no catch for the offensive player. The defender, always in-bounds (11.2), has caught it. Input: `catchDisc both` then `discOut`. `r_11_4` (transfer) fires; no rule says whether the defender's catch is an interception (13.1.2). | yes |
| **F23** | 14.1 (Callahan), Def "Play", 13.10 | observation | An interception in the interceptor's attacking end zone is a goal (14.1 says "their attacking end zone"), and also a turnover whose location is in the new offence's attacking end zone, which gives 13.10's goal line. After a goal there is no "play" (Def "Play": "prior to the scoring of a goal"), yet 13.10 still asks for a pivot. Score and FieldLoc both fire, compatibly (E-P4-5). This is reported, not a conflict. | yes |
| **F25** | 11.4.1 / 11.4.2 vs 7.12, 7.11.1, 7.8, 7.9 | contradiction (candidate; provisional DEC-009, DEC-010, P5) | A receiver standing out-of-bounds (or landing out-of-bounds first after an airborne catch) catches the pull. 11.4 / 11.4.1: "out-of-bounds turnovers, and no catch is deemed to have occurred". That transfers to the pulling team (`r_11_4`, whose guard admits the pull). 7.12 (the disc "contacts the out-of-bounds area without first touching the playing field or an offensive player": the receiving team gets brick or the central-zone location) does not literally apply, because an offensive player touched the disc. 7.11.1 needs a first contact with the field. 7.8 ("in-bounds or out-of-bounds, touches the disc before it hits the ground, and … fails to subsequently establish possession") treats the out-of-bounds touch as a touch of the pull, not as a turnover in itself. The text gives the receiving team the pull in every neighbouring case but takes it away here. Witness `w_F25_pullCaughtOB`: `start₄air`, `catchDisc offence`, `discOut`. | yes |
| **F24** | 13.8 vs 13.11.3 / 7.12 "binding" | contradiction (weak candidate; provisional DEC-011)  | The thrower stays at a defending-end-zone turnover location (13.11.1, "cannot be reversed"), and before the pick-up the disc rolls out-of-bounds. That is "touched an out-of-bounds area after the turnover occurred", so 13.8 sends the pivot to the central-zone location nearest. `r_13_8` is not guarded by `determined`. | yes |

There is no F13 or F17. F13 was merged into F23, and F17 is B6, below.

**P3 candidates whose status P4 changes**
- **B6** (8.1.2 I1 / I2): I2 is now encoded (`r_8_1_2_noCarry_*`, §1.6). It stays ambiguous wording, a
  candidate (D7). The catch case is provisional on DEC-011 (it reads the turnover `cause`) and on E-P4-3 (the `Spot` parameter). The
  witnesses `w_B6_intercept` (interceptor stops in the central zone) and `w_B6_pickUp` (a down in
  the central zone, picked up where it stopped) show both readings firing.
- **B4**: gains the Field echo F10, and stays provisional on P5.
- **B1** (8.1 vs 13.1.3, a down disc that rolls out; the P4 re-witness is provisional on DEC-011): on the 8.1 branch Field sets `touchedOB`, so
  13.8 applies (13.8's "after the turnover occurred" presupposes this branch). On the 13.1.3 branch
  there is a new turnover with location `out`, which is also 13.8. The label is the same, the
  offence differs. Re-witnessed on the P4 harness.
- **B17** (13.12): the location half is now `r_13_12_loc`. Both readings carry the same location
  effect.
- **"`discOut` of a caught disc: P4"** (P3 §5.4, totality candidate): now `r_11_4`. Possession's
  AP-phys admits `discOut` from `caught`.
- **B9 / B18** (returns): F2 adds the missing turnover location.

---

## 3. Types

### 3.1 Slices

```
inductive FieldZone | central | attackEZ | defendEZ                    -- Def "Playing Field"; 2.4
def FieldZone.toZone : FieldZone → Zone                                 -- injective; swap commutes
inductive Spot | field (z : FieldZone) | outside (via : FieldZone)      -- E-P4-3; 6 values
inductive TLKind | stop | intercept | thrower | offPlayer | foul        -- 13.7.1 … 13.7.5
inductive PivotLoc                                                       -- Def "Pivot Location"; Q7 labels; 14
  | none | atTL | goalLine | centralNearestOB | brick | crossing | centralNearestCrossing
  | discStop | possessionPoint | contactPoint | midpoint | choice13_11 | choice7_12 | established
inductive PullHist | none | field | fieldThenOut | outFirst             -- 7.10 / 7.11 / 7.12
inductive CallSnap | none | thrower (z : Option Zone) | offPlayer | foul -- 13.7.3–13.7.5; 8 values

structure FieldLoc.Slice where
  discZone   : Option Zone     -- where the disc (or its holder) is; none in flight / unknown
  tlKind     : Option TLKind   -- 13.7: which case the last turnover falls under
  tlZone     : Option Zone     -- zone of the 13.7.2–13.7.5 location, once known
  touchedOB  : Bool            -- 13.8: the disc touched the out-of-bounds area after the turnover
  pivotLoc   : PivotLoc
  determined : Bool            -- 13.11.3 / 7.12 "binding" / 8.4.1 binding: cannot be reversed
  pull       : PullHist        -- 7.10–7.12: what the pull has done since it came down
  offContact : Bool            -- 7.11.1: the disc contacted an offensive player after landing
  altered    : Option Side     -- 8.4.1: a player of this side significantly altered its position
  callSnap   : CallSnap        -- 13.7.3–13.7.5 snapshot at the call

structure Score.Slice where
  goal : Bool                  -- 14.1 / 14.4; replaces Env3.goalScored
```

- Raw size of `FieldLoc.Slice`: 5 · 6 · 5 · 2 · 14 · 2 · 4 · 2 · 3 · 8 = **1,612,800**. `Score.Slice`:
  2. Step B reports the env-reachable count.
- A stored zone is relative to the current offence. The only zone that does not swap is
  `FieldZone.central`.
- Helpers (definitions, no rules):
  - `base e i v s`: the location update of the event, including the swap and the 13.7 kind on a
    turnover (`cause`), and resets on a new turnover (`touchedOB`, `pivotLoc`, `determined`,
    `altered`, `offContact`, `pull`). `callSnap` is reset to `none`:
    - when `base` consumes it, on the turnover event that sets `tlKind` from it (13.2 reading (a)
      at the call, reading (b) at `respond accept`, 13.4.3 path (b) at `respond contest`);
    - on a `respond` that closes the snapshotted call without a turnover (retraction, `noEffect`,
      an unresolved return, `playOn`'s resolution);
    - when a later 13.2-kind or receiving-foul call writes a new snapshot.

    It is **not** reset by the reading-(a0) transfer at the "ten" `utter`, because that turnover's
    location is fixed by the later call (F18);
  - `tlCandidates`, `tl_13_7_1` … `tl_13_7_5`;
  - `pivotZone : PivotLoc → Option Zone` (`goalLine`, `centralNearest*`, `brick` ↦ `central`;
    `atTL` ↦ the turnover-location zone; `contactPoint`, `midpoint`, choices ↦ `none`);
  - `goal_14_1 v e` (shared by `Score.r_14_1` and the "without scoring" guard of `r_14_3`);
  - `applies_14_3`;
  - `discInBounds` (11.5);
  - `ref_11_8_undefined`;
  - `catchAtPivot` (B6, a pure function of the event and the pre-state; Possession imports it);
  - `nonPlayerMayRetrieve`;
  - the constants of §1.1.

### 3.2 Views (read-only, pre-state)

| Module | Field | Owner | Used by |
|---|---|---|---|
| FieldLoc | `disc : Possession.DiscState` | Possession | pull flag (7.x), `caught` (7.9, 13.7.2), loose disc (13.11.2.1, 7.12 "before the disc is picked up") |
| FieldLoc | `pivotReq : PivotReq` | Possession | "after the pull" vs "after a turnover" |
| FieldLoc | `pcall : PCall` | Possession | 13.7.3 under reading (a0) (`atTen`), 13.7.5 (`receiving`) |
| FieldLoc | `acceptedTurnover`, `uncalledTurnover` | Possession | 13.12 location |
| Score | `disc : Possession.DiscState` | Possession | 14.1: caught, legal pass |
| Possession (T-P2) | `discAtPivot : Bool` | FieldLoc | B6 reading I2 at `pickUp` |
| Calls (harness) | `goalScored` | Score (was `Env3`) | 16.3.1 / 16.3.2, A-goal |

### 3.3 Signals

- **In (FieldLoc and Score):** Calls' `CallOutcome` (tier 1; Field needs only the shape check of
  AF-oc), the tier-2 `Remedy` (quiet until P5–P7), and `PosOut = { turnover, cause }` (DEC-011).
- **Out:** `FieldOut := Unit` (quiet), for both sub-stages. StallCount reads nothing from Field. Lemma
  `stall_ignores_field` and `seq_swap_of_ignores` for (Field, StallCount): neither reads the other's
  output. If StallCount later needs a Field signal (18.2.5.2, 17.2.2, both P7), it is added then.
- Downstream (next event): Score's `goal` → Calls' view (`goalScored`), P5 (4.1 / 4.5), P9.
  FieldLoc's `pivotLoc` → Possession's `discAtPivot`, and later P6 (20.3.2) and P7 (18.2.4.1, 17.2.2).

### 3.4 Events (additions and changes to `Play.Event`)

| Event | Values | Note |
|---|---|---|
| **changed:** `possessionEstablished (newMarker : Bool) (spot : Spot) (goalContacts : Bool)` | 2 → 24 | E-P4-3 |
| `discRolls (z : FieldZone)` | 3 | the disc on the ground rolls or slides into `z` (13.7.1 "has come to a stop"; 7.10). Into the out-of-bounds area is `discOut` |
| `discContact (side : Side) (alters : Bool)` | 4 | 8.4 (an attempt to stop the disc; it stops there); `alters` is 8.4.1's J |
| `requestContactPoint (giver : Side)` | 2 | 8.4.1 |
| `pivotDispute` | 1 | 8.5.4 "players cannot agree on the correct pivot location" (not a call; Calls ignores it) |
| `signalBrick` | 1 | 7.12 |
| `signalGoalLine` | 1 | 13.11.2.1 |
| `fake` | 1 | 13.11.1 "faking a pass" (P3 deferred it to P4); Definitions "Throw": a fake that releases the disc is a `pass` |
| `stayOrMove (moves : Bool)` | 2 | 13.11.1 "staying" / 13.11.2 "moving", 13.11.3 "immediate movement" |
| `turnoverLocationIn (z : Zone)` | 4 | the players' judgment of the zone of the 13.7 location, where the model has none (13.7.4, 13.7.5, a thrower whose zone is unknown) |

`Event` grows by 22 + 19 = 41 values, from 1,098 to 1,139. Not introduced:
- free player movement other than the existing movement events (8.1.5, `QP4_move`);
- non-player retrieval (11.9);
- a disc flying over the out-of-bounds area (11.7);
- a separate "comes to rest" event (`discDown z` is the landing at rest; `discRolls` moves it on).

`discDown z` keeps its meaning. `discDown out` is a landing in the out-of-bounds area, so Field
treats it as 11.6's "first contacts the out-of-bounds area" (`r_11_6`). Possession's 13.1.1 fires
on it as before, and 13.1.3 does not. They have the same transfer, so this is noted, not changed.

### 3.5 Alphabets

- **FieldLoc:** `discDown _`, `discRolls _`, `discContact _ _`, `discOut`, `pickUp _`,
  `possessionEstablished _ _ _`, `pass`, `intentionalDrop false`, `turnoverLocationIn _`,
  `signalBrick`, `signalGoalLine`, `fake`, `stayOrMove _`, `requestContactPoint _`,
  `pivotDispute`, `pivotEstablished _`, `unknowingContinuation`, `call ..` (13.7.3–13.7.5
  snapshots; reading-(a) turnovers), `respond _` and `claimAffected` (turnovers at a resolution,
  returns), `utter` (reading a0).
- **Score:** `possessionEstablished _ _ _`.
- **Outside both:** `catchDisc _`, `catchLost`, `handover`, `intentionalDrop true`, `discuss`,
  `playOn`, `check ..`, `verify _`, `delayWarning _ _`, `limitExceeded _`, the marker and count
  events except `utter`, `substitute _`, `positioning _`, `claimFastCount`, `timeOut _`,
  `timeOutEnds`.
- **New events in other alphabets:** none for Calls, StallCount or Possession. The P1–P3 alphabets
  are unchanged, and lemmas `new_events_outside_{calls,stall,pos}` state it. REPORT.md §10 gains
  Field.

### 3.6 Constructor guards and effects (summary; Step B quotes each rule above its constructor)

`B` = `base e i v s`. `⊕ L` = then `pivotLoc := L`. `det` = `determined := true`. `C` =
`tlCandidates` after `B`. "Fires on change" = the events of E-P4-6.

| Constructor | Event | Guard | Effect |
|---|---|---|---|
| `fact_location` | location events | no pivot clause fires | `B` |
| `fact_turnover` | turnover events (`i.turnover`) outside the location events | no other clause fires | `B` |
| `r_11_6` | `discOut`, `discDown out` | — | `B` (`discZone := out`; `touchedOB := true` if after a turnover; `pull` history) |
| `r_8_4` | `discContact side alters` | disc on the ground | `B`; `altered`, `offContact` |
| `r_7_9` | `possessionEstablished _ spot _` | disc `caught (offence\|both) (pull _)` | `B ⊕ possessionPoint` |
| `r_7_10` | landing in a field zone from `inAir (pull _)`; `discRolls`, `discContact` while `pull = field` | `¬determined` | `B ⊕ discStop` |
| `r_7_11`, `r_7_11_1` | `discOut` while `pull = field` | `offContact` false / true | `B ⊕ crossing` (or `centralNearestCrossing` for 7.11 when the pre-event `discZone = defendEZ`) |
| `r_7_12_options` | `discOut` / `discDown out` from `inAir (pull false)` | — | `B ⊕ choice7_12` |
| `r_7_12_signal` | `signalBrick` | `pull = outFirst`, disc loose | `⊕ brick`, `det` |
| `r_7_12_open` / `r_7_12_closed` | `pickUp _` | `pivotLoc = choice7_12` | unchanged / `⊕ centralNearestOB` |
| `r_13_7_3_call` / `_4_call` / `_5_call` | `call (turnover k)` / `call (foul receiving)` | the kind | `callSnap := …`; under (a0) (`pcall = atTen`): `tlZone := discZone` |
| `fact_tlZone` | `turnoverLocationIn z` | `tlKind ∈ {offPlayer, foul, thrower}`, `tlZone = none` | `tlZone := some z` |
| `r_13_8` | fires on change | `out ∈ C ∨ touchedOB`, after a turnover | `B ⊕ centralNearestOB` |
| `r_13_9` / `r_13_10` / `r_13_11` | fires on change | `central` / `attackEZ` / `defendEZ` `∈ C`, `¬determined` | `B ⊕ atTL` / `goalLine` / `choice13_11` |
| `r_13_11_1_stay`, `r_13_11_1_fake`, `r_13_11_2`, `r_13_11_2_1` | `stayOrMove false`, `fake`, `stayOrMove true`, `signalGoalLine` | `pivotLoc = choice13_11` (signal: disc loose) | `⊕ atTL` / `atTL` / `goalLine` / `goalLine`, `det` |
| `r_11_3_2_1` | `possessionEstablished _ (outside via) _` | — | `B ⊕ crossing` |
| `r_14_3` / `r_14_3_crossed` | `possessionEstablished` / `pickUp` | holder's post-event zone `attackEZ` / `outside` via the attacking end zone; `¬goal_14_1` | `B ⊕ goalLine` |
| `r_8_4_1` / `r_8_4_1_unstated` | `requestContactPoint g` | `altered = some g.other` | `⊕ contactPoint`, `det` / unchanged |
| `r_8_5_4` | `pivotDispute` | `pivotLoc ∉ {none, established}` | `⊕ midpoint` |
| `r_13_12_loc` | `unknowingContinuation` | view `acceptedTurnover ∨ uncalledTurnover`, `z ∈ tlCandidates` | `discZone := some z` (one result per candidate) |
| `def_pivotLoc_established` | `pivotEstablished c` | — | `⊕ established`; `discZone := pivotZone old` if `c`, else `none`; `det := false` |
| Score `r_14_1` | `possessionEstablished _ _ true` | disc `caught _ pass` | `goal := true` |
| Pos `r_11_4` | `discOut` | disc `caught (offence\|both) f` | `transfer` (cause `stop`), `disc := awarded f.isPull` |
| Pos `r_8_1_2_noCarry_pickUp` | `pickUp d` | as `def_pickUp`, view `discAtPivot` | as `def_pickUp` / `r_13_5`, `pivotReq := none` |
| Pos `r_8_1_2_noCarry_catch` | `possessionEstablished _ spot _` | as `r_12_2` (pull) / `r_13_1_2`, `catchAtPivot spot` | as those, `pivotReq := none` |

**Expected Core overlaps with different results:**
- `r_13_8` vs `r_13_9` / `r_13_10` / `r_13_11` (Textual, 13.8.1);
- `r_13_9` vs `r_13_10` vs `r_13_11` (F1);
- `r_11_3_2_1` vs `r_13_8` (F4) and vs `r_14_3_crossed` (F5);
- `r_7_10` vs `r_14_3`, `r_7_9` vs `r_11_3_2_1` (F6);
- `r_7_12_open` vs `r_7_12_closed` (F7);
- `r_8_4_1` vs `r_8_4_1_unstated` (F8);
- the 7.x clauses vs the 13.8–13.11 clauses (F10);
- `r_13_12_loc` with two candidates (F1 / F19);
- `r_13_8` vs a determined label (F24, through the order of events, not at one event);
- Possession: `r_8_1_2_noCarry_*` vs `def_pickUp` / `r_13_5` / `r_12_2` / `r_13_1_2` (B6).

**The same result:** `r_13_10` and `r_14_3` (both `goalLine`), and `r_11_4` and `r_13_1_3` on a
caught disc. The latter cannot both fire, since `r_13_1_3`'s guard excludes `caught`. Step B proves
the exact list (`core_overlap`), as P1 and P3 did.

---

## 4. Assume / Guarantee, invariants, frames

### 4.1 `Assume_Field` (decidable, on view, slice, event, input)

- **AF-oc:** `PosOut.turnover` only on `turnoverEvent₃` (Possession's G1); `cause` is consistent
  with the event (`causeOf`'s range, lemma `cause_shape`); Calls' outcome has a shape Calls can give
  (`Stall.ocShapeB`).
- **AF-phys:** `discRolls`, `discContact` → disc `onGround`; `fake` → `held`; `discOut` → `inAir`,
  `onGround` or `caught` (AF-held: never `held`, 11.3.3); `possessionEstablished` → `caught`
  (as Possession); `pickUp` → loose.
- **AF-view:** the Possession view is free (its own pre-state).

`Meaningless_Field` (its own class, never a gap):
- `requestContactPoint g` with `altered ≠ some g.other`: no altered contact by the opposition;
- `turnoverLocationIn _` with no turnover-location zone pending;
- `pivotDispute` with `pivotLoc ∈ {none, established}`;
- `possessionEstablished _ spot true` where `spot` is in the **catcher's** defending end zone. For
  an offensive or simultaneous catcher that is `field defendEZ` or `outside defendEZ`; for a
  defensive catcher it is `field attackEZ` or `outside attackEZ`, since the zones are relative to
  the offence. 14.1.1 requires "all their ground contacts … entirely within their attacking end
  zone". A player who comes to a stop in the opposite end zone cannot have had all of their catch
  contacts in their attacking end zone. That holds even for an airborne catcher, whose first
  contacts would have to lie in the attacking end zone, about 64 m away (2.1). The combination
  presupposes an impossible situation (the A34 type of reasoning). The opposite combination, a stop
  in the central zone, is admitted, because deceleration can carry a catcher out of the end zone.

### 4.2 `Guarantee_Field` and edges

- **GF-1:** `FieldOut` is quiet, so the edge Field → StallCount is trivial (`stall_ignores_field`).
- **GF-2 (Calls' A-goal, "a goal scored → the disc is not in the air"):** holds on the goal step, since
  the disc is `held` after `possessionEstablished`. It is **not** preserved by a later `pass`: no
  module ends the point (4.1, 4.5, P5).
- **Switchable layer `AfterGoal`** (P4 harness, `Play/P4Harness.lean`; on by default in the P4
  report, off in a second run). It is never in Core, and never a module's Assume or Meaningless.
  - **When on:** from a state with `goal = true`, only these events are steps:
    - `call goal _ _ _` (14.2);
    - `respond _`, every response (14.2's contest or retraction, 16.3 `noEffect`, 1.12
      `cannotAgree`);
    - `discuss` (15.7);
    - `check _ _`, `verify _` and `delayWarning check _` (14.2's "restart with a check", 10.4,
      10.5).

    Every other event has no successor in the harness. This is the stand-in for 4.1 "Each point
    ends with the scoring of a goal" and 4.5 (P5), which replaces it.
  - **When off:** every event is admitted after a goal.
  - Lemma `afterGoal_mono`: the transition relation with the layer on is contained in the one with
    it off, so every witness found with it on is also a witness with it off.
  - **Step B runs both settings.** `scripts/FieldSearch.lean` takes a flag. A failure found only
    with the layer off is reported as **"masked pending P5"**: it is reachable in the P4 harness,
    and only the missing point end (4.1, 4.5) hides it. It is never called an artefact or
    unreachable.
  - Calls verdicts lifted through A-goal (Calls' module verdicts on the P4 harness, any use of
    `total_of_modules` / `det_of_modules` with Calls' Assume) are stated **conditional on
    `AfterGoal`**. With the layer off, A-goal is violated (a `pass` after a goal), and the report
    lists the paths.
- **GF-3 (`discAtPivot`):** the projection is `Field.discAtPivot loc` (definition only).
- **Swap:** `Field.swap_consistent` (§0.1) and `base_swaps` (on every step with `i.turnover`, every
  stored zone is `Zone.swap`ped exactly once).
- **Inv-F (candidate invariants, checked by search, not assumed):**
  - `tlKind ≠ none → Possession.pivotReq = afterTurnover ∨ pivotLoc = established`;
  - `pivotLoc ∈ {choice13_11, choice7_12} → ¬determined`;
  - `goal → (Score step) disc = held`;
  - `touchedOB → tlKind ≠ none`;
  - `pull ≠ none → Possession.disc.pullFlag`.

  A violated one is reported with its path, as P3 did.

### 4.3 Edges re-proved

- `Guarantee_Pos ⇒ AF-oc` (G1 plus `cause_shape`).
- `Guarantee_Calls ⇒ AF-oc` (`calls_outcome_shape`, unchanged).
- `GF-1 ⇒ Assume_SC` (trivial).
- Possession's AP-phys widened (`discOut` from `caught`); `Guarantee_Calls ⇒ AP` re-proved.

### 4.4 Order independence

- (FieldLoc, Score): `seq_swap_of_ignores` both ways.
- (Field, StallCount): `seq_swap_of_ignores` both ways.
- (Possession, Field): Field reads `PosOut`, which is a declared dependency, so no swap is claimed.
  Any order effect found by search between Field and a stage it does not read is a finding.

### 4.5 Frames

- **Alphabet frames:** the events "outside" in §3.5.
- **Situational frames, named classes** (listed in REPORT.md, never gaps):
  - QP4-noTurnover: `call ..`, `respond _`, `claimAffected`, `utter` with no turnover signal and no
    13.7 snapshot;
  - QP4-lateSignal: `signalBrick` / `signalGoalLine` after the pick-up, or outside the 7.12 / 13.11
    situation (7.12: "must be signalled before the disc is picked up"; 13.11.2.1: "before picking up
    the disc");
  - QP4-act: `fake`, `stayOrMove _` outside a pending 13.11 choice;
  - QP4-noScore: `possessionEstablished` without `goalContacts` or without a legal pass (Score);
  - `Field.QP4_move` (8.1.5, META): a movement event in dead play with no clause, in any module
    (§1.3, #25). REPORT.md lists it under each module that has such events.
- **Candidates rather than classes:**
  - a turnover with cause `return` (F2);
  - `unknowingContinuation` with no turnover-location candidate (F19);
  - `pickUp` after a 13.2 turnover whose location zone is still pending (13.7.4 / 13.7.5 before
    `turnoverLocationIn`).

---

## 5. Theorems planned (Step B)

### 5.1 Module level

- For FieldLoc, Score, and Possession re-proved:
  - `core_iff`, `rules_iff` (every `FrameMode`), `alphabet_sound`, `mono`;
  - `total_full`;
  - `not_total` under `coreOnly` / `alphabet`, with one witness per class;
  - `not_det` with `core_overlap` (the exact list of §3.6).
- `causeOf_clause` (DEC-011): per Possession Core clause, `causeOf` gives that clause's cause.
  Otherwise the cause is carried per clause and the collision is logged as an overlap.
- `swap_consistent`, `base_swaps`, `dims_consistent`, `cause_shape`, `calls_ignores_spot`,
  `stall_ignores_spot`, `stall_ignores_field`, `new_events_outside_*`.
- `coverage_P4`: every new or changed event is handled by a Field (or Possession) Core clause in a
  state of `Reach4 full`. The only expected exceptions are the meaningless inputs of §4.1.
- Harness search with `AfterGoal` on and off (§4.2). The output lists "masked pending P5" failures
  separately.
- Exhaustive per-module search `scripts/FieldSearch.lean` (`lake exe fieldsearch`), output
  `scripts/field-search-output.txt`, in the `PossSearch` format: no-result classes triaged into
  QP4-* / candidates / residue, determinism sets checked against `overlapList`, Inv-F.

### 5.2 Harness and candidates (`Play/P4Harness.lean`, `Play/FieldWitness.lean`)

- Pipeline: `seq Calls (seq Env4 (seq Possession (seq FieldLoc (seq Score Stall))))`.
  - `Env4` = `Env3` without `goalScored`.
  - Views:
    - `CallsView.goalScored := g.score.goal`;
    - `Possession.View.discAtPivot := Field.discAtPivot g.loc`;
    - FieldLoc / Score views from `g.pos`.
- Starts (stand-ins for P5, DEFERRED-001):
  - `start₄`: `start₃` with the pull landed in the central zone (`discZone = some central`,
    `pull = field`, `pivotLoc = discStop`);
  - `start₄air`: `start₃air` with an empty Field;
  - `start₄_proj`: the projections to `start₃` / `start₃air`.
- `step4_iff`, `runPath4`, `reach_of_run4`, `total4_full`, `not_total4`, `not_det4`.
- One witness per candidate that the types can express: F1–F12, F14, F18, F19, F21–F25, and B6, B1,
  B4/F10 re-run. Each is a `runPath4` under `full`, with the failing step shown on the FieldLoc (or
  Possession) stage under `alphabet`. F9, F15, F16 and F20 are notes without witnesses.

### 5.3 Precedence (`Play/FieldPrecedence.lean`)

- **Textual:**
  - `r_13_8` over `r_13_9`, `r_13_10`, `r_13_11`, `r_13_11_*` (13.8.1: "If 13.8 does not apply, a
    pivot point must be established according to 13.9, 13.10, or 13.11");
  - `r_14_3` over `r_11_3_2_1` (11.3.2.1: "unless 14.3 is in effect"). It never co-fires (F5); the
    D1 clause `r_14_3_crossed` is excluded.
- **SpecificText:** `r_13_11_1_*` / `r_13_11_2*` over the Definition "Pivot" reading (F15), with the
  13.11 situation quoted. `r_8_4_1` over `r_13_9` / `r_7_10`: guard inclusion (the request only
  exists after a contact that moved the disc) plus 8.4.1's narrower situation "in attempting to stop
  such a disc". If the reviewer rejects the quotation, it becomes SpecificEncoding.
- **Not resolved by any layer (expected):** F1, F4, F5, F6, F7, F8, F10, F24, B6.
- `layers_acyclic` by `decide` for every union, extended with the Field clauses.

---

## 6. How P4 replaces the stubs

| P3 stub / deferral | P4 replacement |
|---|---|
| `Env3.goalScored` (always `false` in the P3 harness) | `Score.Slice.goal`, set by `r_14_1`. The P3 harness is kept unchanged as a regression baseline, and the P4 harness drops the field (`Env4`) |
| Calls' A-goal ("P4") | GF-2 + layer `AfterGoal` (§4.2) |
| `discDown z`: the zone is ignored by Possession | consumed by FieldLoc (`base`, `r_7_10`, `r_11_6`) |
| "`discOut` of a caught disc: P4" (Possession totality candidate) | Possession `r_11_4`; AP-phys widened |
| 13.12 "Location and positions: D(P4)" | `r_13_12_loc` (location); positions are not state |
| 8.5.1 "the zone … P4" | Field's `discZone` exists, but the limit stays a judgment (Q8); re-target note only |
| B6 "needs P4's location" | `r_8_1_2_noCarry_pickUp`, `r_8_1_2_noCarry_catch` + `discAtPivot` |
| `fake` "P4, 13.11.1" | event `fake`, `r_13_11_1_fake` |
| "stopping a rolling disc (P4, 8.4)" | event `discContact`, `r_8_4` |
| 8.1.5, 8.4, 8.4.1, 8.5.4 UNMAPPED → P4 | §8 |
| PLAN "P4 will add the turnover cause" | `PosOut.cause` (DEC-011) |

---

## 7. Regression plan (P1–P3 re-run and explained, never patched)

### 7.1 Always

- `scripts/regress.sh`: legacy hashes, no sorry / axiom / native_decide, and the legacy search
  output `scripts/search-output.txt` byte-identical (after the agreed name normalisation). It must
  not change: H1.
- `lake build`.
- `scripts/coverage.sh`: the rows of §8 resolve to existing names.

### 7.2 Touches to approved modules (each listed in the Step B report)

| ID | File(s) | Change | Check |
|---|---|---|---|
| T-E1 | `Event.lean` | §3.4 events; `possessionEstablished` gains `spot`, `goalContacts` | builds |
| T-C1 | `Calls*.lean`, `scripts/CallsSearch.lean` | patterns `.possessionEstablished _` → `_ _ _`; new events outside `alphabet` / `isP1Event`; `calls_ignores_spot`, `new_events_outside_calls`. The search enumerates one representative `spot` / `goalContacts` (justified by `calls_ignores_spot`) | P1 theorems rebuild; the search re-run |
| T-S1 | `Stall*.lean`, `scripts/StallSearch.lean` | patterns; `stall_ignores_spot`, `new_events_outside_stall`; representative enumeration as T-C1 | P2 theorems rebuild; the search re-run |
| T-P1 | `PossTypes.lean`, `Possession.lean`, `PossStage.lean` | `PosOut.cause` and `causeOf` (DEC-011); `out` extended; `transfer_turnover` unchanged in statement | P3 theorems rebuild; `causeOf_clause` proved (or the cause carried per clause, with collisions logged as overlaps) |
| T-P2 | `Possession.lean`, `PossStage.lean`, `PossEnv.lean`, `PossTypes.lean`, `PossOverlap*.lean` | **Not mechanical.** New constructors `r_11_4`, `r_8_1_2_noCarry_pickUp`, `r_8_1_2_noCarry_catch` (47 → 50); `View.discAtPivot`; AP-phys widened (`discOut` from `caught`); `core_overlap` re-proved with new rows; `overlapList` gains the B6 pairs | P3 verdicts **re-run, not patched**: `rules_iff`, `total_full`, `not_total`, `not_det`, `possession_G1` (`discOut` already a turnover event), `coverage_P3` |
| T-H | `P2Harness.lean`, `P3Harness.lean`, `CallsWitness.lean`, `PossWitness.lean`, `PlayGaps*.lean`, `Refine*.lean` | patterns and the new view bit (`discAtPivot := false` in P2 / P3, whose harnesses have no Field); stand-in contracts **not** changed | rebuild; every witness re-proved unchanged |

### 7.3 Expected changes in verdicts and search outputs

| Output / theorem | Expected | Reason |
|---|---|---|
| `scripts/search-output.txt` (legacy) | **no change** | frozen (H1) |
| `scripts/calls-search-output.txt` | no class change; at most the printed form of `possessionEstablished` (two more arguments) | Calls ignores `spot` / `goalContacts`; the new events are outside Calls (representative enumeration). Any other diff is a regression finding |
| `scripts/stall-search-output.txt` | as above | as above |
| `scripts/poss-search-output.txt` | **changes**: new determinism sets (B6), the `discOut`-from-`caught` classes move from no-result to `r_11_4`, the B6 alternatives from `pickUp` / interception, more events | T-P2. Every changed class is listed: old line, new line, reason |
| `scripts/field-search-output.txt` | new | — |
| P1 `total_full`, `not_total`, `not_det`, `coverage`, residues | unchanged | rebuild only |
| P2 `Stall.*` verdicts, `coverage_P2`, P2 composite and gap theorems | unchanged | P2 harness untouched except patterns |
| P3 `not_det` (module), `not_det3` | still false; witness unchanged; the overlap list grows by the B6 pairs | T-P2 |
| P3 `not_total` (module), `not_total3` | still false; the `discOut`-of-caught no-result disappears | `r_11_4` |
| P3 `total_full`, `total3_full` | still true | the frames are unchanged |
| P3 harness witnesses (`PossWitness`, `PlayGaps3`) | re-proved on the P3 harness unchanged (`discAtPivot := false`, so the B6 clauses never fire there) | the P3 harness has no Field |

### 7.4 Carried items re-run on the P4 harness

- `Play/PlayGaps4.lean`: every P3 carried-gap witness (`gap001_P3` … `gap012_P3`) translated to
  `runPath4` from `start₄`, with a verdict of **persists / changes (reason) / gone (reason)**.
  Expected: all persist, because no StallCount clause reads Field. Any change is explained by the
  new `possessionEstablished` parameters or by the `AfterGoal` layer. Each item is reported with the layer on and off; a difference is "masked pending P5".
- The P3 candidate witnesses (B1, B4, B6, B9, B17, B18, B22, B24) re-run on the P4 harness, each
  reported the same way.
- `Refinement3` on the P4 harness: `alpha₄ := alpha₃ ∘ proj₄`, `alpha₄_start₄`. The six theorem-1
  families are re-checked (persists / changes).

### 7.5 DEFERRED-003 (revisit at the start of P4 Step B)

These come before the P4 harness work, per DECISIONS.md. Item 2 is the anchors of theorems
3 (ii) / 3b / 4 on P3, which need `tau₃` and a P3 `Canon`. Item 5 is the kernel proofs of G2 and
of the restated G3 / Inv-P, plus StallCount's AS-view widening for `inAir` with a pivot
requirement. Each is either done, or re-deferred with per-item time or size evidence (the
arbiter's D8 note). DEFERRED-002 follows item 2.

---

## 8. COVERAGE.md entries moved off UNMAPPED in P4

Only rows that are UNMAPPED today. Prefixes: `F.` = `UltimateLEAN.Play.Field.`, `FL.` =
`UltimateLEAN.Play.Field.Loc.`, `FS.` = `UltimateLEAN.Play.Field.Score.`, `Pos.` =
`UltimateLEAN.Play.Possession.`, `Ev.` = `UltimateLEAN.Play.Event.`, `P.` = `UltimateLEAN.Play.`.

| Rule | Category | Intended Lean name | Note |
|---|---|---|---|
| 2.1 | TYPE/CONST | `P.AbsZone`, `F.fieldLength`, `F.fieldWidth`, `F.endZoneDepth`, `F.centralLength` | figure dimensions read from the rendered page (image); `dims_consistent` |
| 2.2 | TYPE/CONST | `F.PerimeterLine`, `F.perimeterLineCount` | |
| 2.3 | TYPE/CONST | `P.AbsZone.out` | |
| 2.4 | TYPE/CONST | `P.Zone.central` | goal line in the central zone |
| 2.5 | TYPE/CONST | `F.PivotLoc.brick`, `F.brickDistance`, `F.brickLineLength` | |
| 2.6 | TYPE/CONST | `F.coneCount` | |
| 7.9 | TRANSITION | `FL.Core.r_7_9` | F6 |
| 7.10 | TRANSITION | `FL.Core.r_7_10` | F6, F10 |
| 7.11 | TRANSITION | `FL.Core.r_7_11` | F10 |
| 7.11.1 | TRANSITION | `FL.Core.r_7_11_1` | |
| 7.12 | TRANSITION | `FL.Core.r_7_12_options`, `FL.Core.r_7_12_signal`, `FL.Core.r_7_12_open`, `FL.Core.r_7_12_closed` | F7 |
| 8.1.5 | META | `F.QP4_move` | named frame class: movement events during dead play with no consequence; exceptions (13.11.2/13.11.3, 7.3/7.4, 10.2.3, 8.5.3, 9.4) excluded from the class |
| 8.4 | TRANSITION | `FL.Core.r_8_4` | Def "Where the disc stops" |
| 8.4.1 | TRANSITION | `FL.Core.r_8_4_1`, `FL.Core.r_8_4_1_unstated` | F8 |
| 8.5.4 | TRANSITION | `FL.Core.r_8_5_4` | F9 |
| 11.1 | TYPE/CONST | `P.Zone.out` | classification is J of `discOut` |
| 11.2 | INPUT | `Ev.discOut`, `Ev.possessionEstablished` | defenders always in-bounds; F3, F22 |
| 11.3 | INPUT | `Ev.discOut` | |
| 11.3.1 | INPUT | `Ev.discOut`, `Ev.possessionEstablished` | |
| 11.3.2 | INPUT | `Ev.possessionEstablished` | `Spot.outside` |
| 11.3.2.1 | TRANSITION | `FL.Core.r_11_3_2_1` | F4, F5 |
| 11.3.3 | INPUT | `Ev.discOut` | AF-held: no `discOut` from `held` |
| 11.3.4 | INPUT | `Ev.discOut` | |
| 11.4 | TRANSITION | `Pos.Core.r_11_4`, `Pos.Core.r_13_1_3` | DEC-009 |
| 11.4.1 | TRANSITION | `Pos.Core.r_13_1_3`, `Pos.Core.r_11_4` | |
| 11.4.2 | TRANSITION | `Pos.Core.r_11_4` | DEC-010; F21, F22 (provisional DEC-009/010) |
| 11.5 | TYPE/CONST | `F.discInBounds` | F14 |
| 11.6 | TRANSITION | `FL.Core.r_11_6` | status is J of `discOut` |
| 11.7 | INPUT | `Ev.discOut` | flight over the out-of-bounds area is not contact |
| 11.8 | TYPE/CONST | `F.PivotLoc.centralNearestOB` | label (Q7) |
| 11.8.1 | TYPE/CONST | `F.PivotLoc.centralNearestOB` | as 11.8 |
| 11.8.2 | TYPE/CONST | `F.PivotLoc.centralNearestOB` | as 11.8; F3 |
| 11.9 | TYPE/CONST | `F.retrievalRadius`, `F.nonPlayerMayRetrieve` | F16 |
| 13.7 | TYPE/CONST | `F.tlCandidates` | E-P4-7; F1 |
| 13.7.1 | TYPE/CONST | `F.tl_13_7_1` | F1 |
| 13.7.2 | TYPE/CONST | `F.tl_13_7_2` | recorded by `base` |
| 13.7.3 | TRANSITION | `FL.Core.r_13_7_3_call` | F18 |
| 13.7.4 | TRANSITION | `FL.Core.r_13_7_4_call` | zone: `Ev.turnoverLocationIn`; F20 |
| 13.7.5 | INPUT | `Ev.turnoverLocationIn` | snapshot `FL.Core.r_13_7_5_call` |
| 13.8 | TRANSITION | `FL.Core.r_13_8` | F3, F4, F24 |
| 13.8.1 | META | `F.Prec.textual` | 13.8 over 13.9–13.11 |
| 13.9 | TRANSITION | `FL.Core.r_13_9` | |
| 13.10 | TRANSITION | `FL.Core.r_13_10` | |
| 13.11 | TRANSITION | `FL.Core.r_13_11` | |
| 13.11.1 | TRANSITION | `FL.Core.r_13_11_1_stay`, `FL.Core.r_13_11_1_fake` | |
| 13.11.2 | TRANSITION | `FL.Core.r_13_11_2` | |
| 13.11.2.1 | TRANSITION | `FL.Core.r_13_11_2_1` | |
| 13.11.3 | TRANSITION | `FL.Core.r_13_11_1_stay`, `FL.Core.r_13_11_1_fake`, `FL.Core.r_13_11_2`, `FL.Core.r_13_11_2_1` | irreversibility: the `¬determined` guards; F15 |
| 14.1 | TRANSITION | `FS.Core.r_14_1` | Callahan included (F23) |
| 14.1.1 | INPUT | `Ev.possessionEstablished` | `goalContacts` |
| 14.1.2 | TRANSITION | `FS.Core.r_14_1` | |
| 14.3 | TRANSITION | `FL.Core.r_14_3`, `FL.Core.r_14_3_crossed` | F5, F6; `F.applies_14_3` |
| 14.4 | TRANSITION | `FS.Core.r_14_1` | the event of the goal |

That is 53 rows: Section 2 (6), Section 7 (5), Section 8 (4), Section 11 (18), Section 13 (15),
Section 14 (5). After P4, Section 2 keeps 2.7 UNMAPPED (P7); Section 7 keeps 7.1–7.8 (P5); Section
8 keeps 8.5.3 (P7); Sections 11, 13 and 14 have no UNMAPPED row.

**Re-targets** (rows already mapped; the target list grows or its source changes):

| Rule | Now | After P4 |
|---|---|---|
| 8.1.2 | TRANSITION `Pos.Core.r_8_1_2_end`, `…_wrongLocation`, `P.dead_8_1_2` | + `Pos.Core.r_8_1_2_noCarry_pickUp`, `Pos.Core.r_8_1_2_noCarry_catch` (B6 reading I2) |
| 8.5.1 | INPUT `Ev.delayWarning` | same; note: the zone is now Field's `discZone`, the limit stays a judgment (Q8) |
| 13.1 | TYPE/CONST `Pos.transfer` | + note: `Pos.PosOut.cause` (DEC-011) |
| 13.1.3 | TRANSITION `Pos.Core.r_13_1_3` | note: a caught disc going out is `Pos.Core.r_11_4` |
| 13.12 | TRANSITION `Pos.Core.r_13_12`, `Pos.Core.r_13_12_uncalled` | + `FL.Core.r_13_12_loc` |
| 14.2 | TRANSITION (Calls) | note: "deemed made when the player established possession" = Score's event |
| 16.3.1, 16.3.2 | TRANSITION (Calls) | note: `goalScored` now projected from `FS.Slice.goal` |
| Def:Turnover | TYPE/CONST `Pos.PosOut.turnover` | + `Pos.PosOut.cause` |

**Optional `Def:` rows added:**
- `Def:Central zone`: TYPE/CONST `P.Zone.central`.
- `Def:End zone`: TYPE/CONST `P.AbsZone.endZone`.
- `Def:Attacking end zone`: TYPE/CONST `P.Zone.attackEZ`.
- `Def:Defending end zone`: TYPE/CONST `P.Zone.defendEZ`.
- `Def:Goal line`: TYPE/CONST `F.PivotLoc.goalLine`.
- `Def:Out-of-bounds (OB)`: TYPE/CONST `P.Zone.out`.
- `Def:Perimeter lines`: TYPE/CONST `F.PerimeterLine`.
- `Def:Playing Field`: TYPE/CONST `F.FieldZone`.
- `Def:Line`: INPUT `Ev.discOut`.
- `Def:Ground`: INPUT `Ev.discDown`.
- `Def:Pivot Location`: TRANSITION `FL.Core.def_pivotLoc_established`.
- `Def:Pivot`: TYPE/CONST `F.PivotLoc.choice13_11`.
- `Def:Where the disc stops`: TRANSITION `FL.Core.r_8_4`.

**Not moved (owners):**
- 2.7, 8.5.3: P7.
- 17.2.2, 17.3.2, 17.5.x: P7, which uses `F.applies_14_3` and Score.
- 20.3.2: P6.
- 7.1–7.8: P5.
- Sections 3 and 5 (S4): P9.
