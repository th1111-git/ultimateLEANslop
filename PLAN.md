# PLAN: from the stall-count fragment to the full play procedure

Status: **approved** with changes; the decisions are recorded in §8 (Q-numbers refer to §7).
**P0 done** (awaiting review). No rule module has been written yet. P0 delivered:
- `Play/Transition.lean`: generic `Reachable` / `Total` / `Deterministic`, invariants,
  paths, stutter refinement (`reachable_abs`).
- `Play/Framework.lean`: stages, `seq`, `par`, `Merge`, the composition, failure-lifting
  and order-independence theorems, the global step, `Coverage`.
- `Play/Types.lean`: `Team`, `Zone` with the swap lemma, `Role`.
- `Play/LegacyEmbed.lean`: the legacy model as a one-stage pipeline, proving that the
  framework's notions coincide with the legacy ones.
- `scripts/regress.sh` and `scripts/legacy.sha256`: the legacy freeze.

The concrete `α` needs the Play state, so it arrives with P2; P0 has only its generic
theorem.
Source: `refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`, 17 pages. All section numbers and titles
below were checked against a fresh `pdftotext -layout` extraction of that file, both the
Contents page and the section headings in the body.

Scope: the play procedure of a single point, from "start of a point" (4.4, 4.5.1) to the goal
(14.1, 14.4). The game-level counters (score, half time) are a thin optional layer (§6, P5).

The method stays the same:
- literal transcription with one constructor per clause;
- `-- GAP:` comments and `GAPS.md` entries;
- judgment calls as inputs;
- reachable-state `Total`/`Deterministic`;
- switchable frames;
- the Textual / SpecificText / SpecificEncoding precedence layers;
- independent review by a subagent that sees only `refs/` and `GAPS.md`;
- no `sorry`, no `axiom`, no `native_decide`;
- core Lean + Plausible only.

---

## 1. Section inventory

The PDF has an Introduction, Sections 1–20, Definitions and a Legal License page.

**It contains no appendices.** Two places refer to them:
- the Introduction: "Refer to the relevant Appendix for additional rules that apply at specific
  types of World Flying Disc Federation (WFDF) Events";
- the Legal License: "the full license can be found in Appendix G".

Things that would normally live in appendices are therefore not in `refs/`:
- time-out allotments;
- time caps ("around 100 minutes", Introduction);
- the WFDF Hand Signals (15.13).

Nothing in this plan relies on them (see Q1, Q2).

Classes: **DYNAMIC** means formalised as transitions. **STATIC** means types or constants only.
**JUDGMENT** means it becomes an event input. **OUT** means out of scope. Many sections are
mixed. The "Class" column gives the dominant class, and the last column says which clauses
fall into other classes.

| § | Title (as in the PDF) | Class | Justification / clause split |
|---|---|---|---|
| Intro | Introduction | OUT | Description of the sport. One sentence is used, as a meta-rule rather than a transition: "some rules cover specific situations and override the general case". It drives the precedence layers. |
| 1 | Spirit of the Game | OUT | Principles of conduct (1.1–1.11). **Except** 1.12, which is DYNAMIC: "the disc must be returned to the last non-disputed thrower" when players cannot agree. 1.10–1.11 (who resolves calls) and 1.3.10 (call only significant breaches) are JUDGMENT: whether a call is made at all is an input. 1.2.1 lets captains choose an outcome "not in accordance with a specific rule", a universal override (Q12). 1.7.4 "Spirit Stoppage" has no procedure (Q11). |
| 2 | Playing Field | STATIC | Gives the zone and line vocabulary only: central zone, end zones, goal line in the central zone (2.4), perimeter lines out-of-bounds (2.3), brick marks (2.5). Figure 1 is STATIC and dimensions are skipped. **Except** 2.7, which is DYNAMIC: a "Violation" call for obstruction by non-players or objects. |
| 3 | Equipment | OUT | The disc and clothing rules (3.1–3.4) have no in-play transitions. The only dynamic link is the "illegal or faulty equipment" substitution trigger in 19.3, which is an input there. The equipment stoppage is 10.3, not Section 3. |
| 4 | Point, Goal and Game | DYNAMIC | 4.1, 4.4 and 4.5 (next point, switch ends, scorer pulls) are point transitions. 4.2 and 4.3 (15 goals, half at 8) are game-level counters, kept in the optional Game layer. |
| 5 | Teams | STATIC | 5.1 (5–7 players) and 5.2 (captains) are constants that no dynamic rule needs once players are abstracted to roles (Q13). 5.4 (Mixed ratio) is OUT. **Except** 5.3, which is DYNAMIC: unlimited substitutions "after a goal is scored and before their team signals readiness". |
| 6 | Starting a Game | JUDGMENT | 6.1 and 6.2 ("fairly determine", then choose) are pre-game choices, so they are inputs: who pulls first and which end each team defends. 6.3 (switch at half) is DYNAMIC at game level. 6.4 is OUT (Mixed). |
| 7 | The Pull | DYNAMIC | Readiness, positioning, false start/offside, dropped pull and pivot location after the pull (7.1–7.12). The "without unreasonable delay" of 7.1.1 is a JUDGMENT input. |
| 8 | State of Play | DYNAMIC | Dead/live (8.1, 8.2), no transfer in dead play (8.3), retrieval and time limits (8.5–8.5.3), the midpoint rule (8.5.4). The seconds in 8.5.1 become "limit exceeded" inputs (Q8). |
| 9 | Stall Count | DYNAMIC | The existing fragment. |
| 10 | The Check | DYNAMIC | Restart protocol (10.1, 10.4–10.6), positioning reference points (10.2), check violations (10.7). "Ready", "within reach" and "unnecessary delay" are JUDGMENT inputs. |
| 11 | Out-of-Bounds | DYNAMIC | OB turnovers (11.4), disc status (11.5, 11.6), the pivot after leaving the field (11.3.2.1), retrieval (11.9). The player-status rules 11.1–11.3 are STATIC: they classify a contact as in or out, which becomes an input of the contact event. 11.8 ("place where a disc went out-of-bounds") is a location category. |
| 12 | Receivers and Positioning | JUDGMENT | 12.4–12.10 (positions, initiating contact, minor contact, obstruction) decide whether a foul occurred, which is an input to foul calls. **Except** 12.1–12.3 (catch, possession, simultaneous catch), which are DYNAMIC. |
| 13 | Turnovers | DYNAMIC | Turnover causes (13.1, 13.2), the call and contest (13.3), stall-out follow-ups (13.4), who may pick up (13.5, 13.6), turnover location and pivot (13.7–13.11), unknowing continuation (13.12). "Intentionally" (13.2.3–13.2.6) and "believe" (13.4) are JUDGMENT inputs. |
| 14 | Scoring | DYNAMIC | Goal conditions (14.1), the goal call (14.2), possession ending up in the attacking end zone (14.3), the time of the goal (14.4). |
| 15 | Calling Fouls, Infractions and Violations | DYNAMIC | The call protocol: classes (15.1–15.3), who may call (15.4–15.6), stopping (15.7), immediacy (15.8), incorrect stoppage (15.9), contest (15.10), retraction (15.11), ordering (15.12). 15.13 (hand signals) is OUT, and the signals are not in the PDF. |
| 16 | Continuation after a Call | DYNAMIC | Stop or continue (16.1, 16.2), play-on (16.2.4.1), return to the thrower (16.2.4.2.1), no effect (16.3, which "is not superseded by any other rule"). |
| 17 | Fouls | DYNAMIC | Remedies for each foul type: 17.2.2, 17.3.2, 17.5.2–3, 17.6.1.3, 17.8.2, 17.9.1. Whether contact is a receiving, strip, blocking, force-out, throwing, indirect or dangerous foul (17.1.1, 17.2.1, 17.3.1, 17.4.1, 17.5.1, 17.6.1, 17.7.1, 17.8.1, 17.9.2) is JUDGMENT: the foul kind is an input of the call. |
| 18 | Infractions and Violations | DYNAMIC | Marking infractions and their remedy (18.1), travel (18.2), pick (18.3). What counts as straddle, disc space, wrapping, double team or vision (18.1.1.2–6), and travel conditions such as "as quickly as possible" (18.2.1), are JUDGMENT inputs. |
| 19 | Safety Stoppages | DYNAMIC | Injury (19.1), technical (19.2), substitution after injury or equipment (19.3). "Caused by an opponent" and "affect play" are JUDGMENT inputs. |
| 20 | Time-Outs | DYNAMIC | Calling (20.1), before the pull (20.2), after the pull (20.3), with none remaining (20.4). The time-out allotment is **not stated** anywhere in the PDF (Q1). |
| Defs | Definitions | STATIC | Vocabulary for types. Several definitions carry dynamic content and will be transcribed as clauses where a rule needs them: "Possession of the disc", "Thrower", "Throw" (includes "a fake attempt and an intentionally dropped disc"), "Pull" ("not considered a legal pass"), "Call" (lists Technical and Injury as calls), "Stoppage of play", "Turnover" ("not considered a violation"), "Pivot" ("the pivot point is not determined until they pivot"), "Affect the play". |
| — | Legal License | OUT | Licensing (CC BY 4.0), no rules. |
| — | Appendices | not present | Referenced but absent (see above). |

Observations from the inventory that may become gaps; none is logged yet:
- **No time-out allotment.** 20.4 depends on "no remaining time-outs", but no number is ever
  given (Q1).
- **No procedure for a Spirit Stoppage.** 1.7.4 tells teams to call one. "Spirit Stoppage" is
  defined, but "Stoppage of play" (Definitions) does not list it, and there is no procedure
  for it.
- **Two meanings of "play".** Definitions: "Play" is "the time after the Pull has commenced and
  prior to the scoring of a goal". 15.12 and 17.9.1 use "the same play" in a shorter sense
  (Q9).

---

## 2. Module architecture

### 2.1 Shape of a module (notation, not Lean)

Each module M has:
- a **state slice** `Slice_M`, a bounded record;
- a **view** `View_M`: the read-only fields of other slices it needs, taken from the
  pre-state;
- an **input signal** `In_M` from modules earlier in the pipeline, and an **output signal**
  `Out_M`; both are bounded records;
- `Core_M : View_M × Slice_M × Event × In_M → Slice_M × Out_M → Prop`, one constructor per
  clause;
- `Frame_M`, the module's "no clause applies" defaults (see §4.5 on two kinds of frame);
- `candidates_M` and `rules_iff_M`, as for the fragment.

Because `View_M` holds only the declared fields, "M only reads what it declares" is enforced
by types, not by a proof. Because `Core_M` produces only `Slice_M`, so is "M only writes its
own fields".

### 2.2 Pipeline (per event)

The text structures outcomes as: a call is made and resolved, then a remedy applies, then
the remedy changes possession, location and count. 9.5 is phrased this way: "After an
accepted breach by the defence ...". So one event is processed in a fixed order:

```
            ┌────────────── tier 1: protocol ──────────────┐
 Event ──▶  │ Calls                                        │
            └──────────────────────┬───────────────────────┘
                                   │ CallOutcome
            ┌────────── tier 2: remedies (siblings) ───────┐
            │ StartOfPlay │ Infractions │ Stoppages        │
            └──────────────────────┬───────────────────────┘
                                   │ Remedy
            ┌────────── tier 3: effects ───────────────────┐
            │ Possession ─▶ Field ─▶ StallCount            │
            └──────────────────────────────────────────────┘
```

An edge exists only where a module reads another's output signal from the same event.
Reading another module's pre-state is always allowed through the view.

The order must be acyclic, and that will be checked. A rule that needs a cycle within one
event is a finding, like a precedence cycle.

The one apparent cycle in the text is 20.4. The count must be computed ("add two (2)
seconds") to decide whether there is a stall-out turnover, and the turnover changes the
marker and so the count. It breaks without cutting the text: the "would-be" count is a
function of the pre-state count, so Stoppages computes it from its view. Possession then
reads that signal, and StallCount reads Possession's turnover signal. Likewise 13.2.2
(stall-out) reads the pre-state count.

**Sibling merge never resolves a conflict.** The tier-2 siblings (StartOfPlay, Infractions,
Stoppages) each produce a `Remedy`, which may be the quiet value (`none`). The merge is:
- both quiet: the result is quiet;
- exactly one non-quiet: the result is that remedy;
- **both non-quiet: the merge yields both outcomes as alternatives.**

In the last case determinism fails visibly. The search classifies the case as
`SIBLING-CONFLICT` and it is logged in `GAPS.md`. The merge is never resolved by the order of
the siblings: it is symmetric (`Merge.comm`).

If the alternative outcomes of a sibling conflict all reach the same global state (the
composite post-state is identical whichever remedy is taken), the search reports the case as
`BENIGN-CONFLICT` instead of `SIBLING-CONFLICT`. It is still reported and logged; it is not
silently merged.

**Order independence is checked.** Any pair of modules that could be reordered (no signal
dependency between them) must give the same composite relation in either order. The generic
theorems are `par_comm` for siblings and `seq_swap_of_ignores` for sequential stages. For a
sequential pair, the side condition `Ignores` says the second stage does not read the
first's output; it is proved for each such pair in the concrete pipeline. Any pair for which
order matters but no declared dependency explains it is a finding.

### 2.3 Modules

Rules marked † are shared clauses; their owner module is given and the others read its
output.

**Calls (the backbone)**
- Rules: 15 (call classes and who may call), 15.7–15.12, 16, 10, 1.12, 13.3, 14.2 (call
  part), 15.9; the definitions of "Call" and "Stoppage of play".
- Owns: play-stop status (running / continuing per 16.2 / stopped); pending call slot(s)
  with category, caller, against-side, status, "made during throw / disc in air"; the 10.2
  restore point; check verification and 10.5 delay warnings; the return target ("last
  non-disputed thrower").
- Reads: disc status and thrower presence (Possession), point stage (StartOfPlay).
- Handles: `call`, `respond` (accept / contest / retract / agree-no-effect / cannot-agree),
  `playOn`, `verify`, `discIn`, `check`, `checkDelayWarning`, and physical events that end a
  continuation (possession established, disc down).
- Outputs `CallOutcome`: none / stops / continues / resolved-with(category, side, resolution,
  play-stands | return-to-thrower | return-to-last-non-disputed).
- Calls into: nothing; it is first.

**StartOfPlay**
- Rules: 4.4, 4.5, 5.3, 6 (as inputs), 7, 8.1.1.
- Owns: point stage (pre-readiness with two readiness flags / pull in air / pull touched by
  offence / point in play / goal scored); which team pulls.
- Reads: `CallOutcome` (false start / offside calls, 7.5), disc events.
- Handles: `signalReady`, `pullReleased`, pull contact events, `signalBrick` (shared with
  Field), the goal from Field (to close the point).
- Outputs: the pull result (caught / landed in / landed then out / out first / dropped).
- Calls into: Possession (dropped-pull turnover 7.8, 13.1.4), Field (pivot rules 7.9–7.12).

**Infractions**
- Rules: 17 (remedies), 18, 15.1–15.3 (classification), 2.7, 7.5's violations (remedy owned
  by StartOfPlay), 10.7.5's remedy, 8.5.2 / 8.5.3 violations.
- Owns: the detailed kind of each pending call slot (foul kind, marking kind, violation
  kind); "travel uncorrected" (18.2.5, 18.2.6); "illegal positioning uncorrected"
  (18.1.3.1); "contact infraction pending" (17.6.1.3).
- Reads: `CallOutcome`, thrower and pass status (Possession).
- Handles: the kind-specific consequences of calls; `pass` while an infraction is
  uncorrected (18.1.5, 18.2.6, 18.2.7).
- Outputs `Remedy`: possession to (fouled player / thrower / stays), goal awarded (17.3.2,
  17.5.2), count adjustment class (18.1.3 minus one / 17.6.1.3 restart at one / pause), play
  stops or not.

**Stoppages**
- Rules: 19, 20, 10.3, 5.3 (with StartOfPlay), and time-out accounting.
- Owns: time-outs remaining per team; time-out phase (pre-pull 20.2 / after-pull 20.3 with
  restart sub-steps 20.3.4 → 20.3.5); injury status (caused by opponent, choice pending /
  stay / substitute / charge a time-out); technical or wound status (19.2.1.2's 70 seconds as
  an input); "opponent may substitute" (19.3); marker switched during the time-out (20.3.6).
- Reads: `CallOutcome` (injury and technical are calls by Definitions), thrower in
  possession, live/dead.
- Handles: `timeOut`, `timeOutEnds`, `injuryChoice`, `substitute(role)`, `equipmentFix`,
  `limitExceeded(wound)`.
- Outputs: `Remedy` (stoppage outcome, 20.4 would-be count, "completion or turnover stands"
  of 19.1.6 / 19.2.3).

**Possession**
- Rules: 12.1–12.3, 13.1, 13.2, 13.5, 13.6, 13.12, 8.1.2, 8.1.4, 8.3, 8.4, 8.5 / 8.5.1; the
  definitions of "Possession of the disc", "Thrower" and "Throw".
- Owns: which team is on offence; disc status (held / pass in air / caught-not-yet-possessed
  (airborne, catcher side) / on ground / carried to pivot); pivot status (none / required /
  established); who must take possession (13.5: anyone / interceptor / fouled player); the
  8.5 retrieval warning; how the thrower got the disc (catch / pick-up).
- Reads: `CallOutcome`, `Remedy`, the zone of a contact (Field view).
- Handles: `pass`, `fake` / `intentionalDrop` (Definitions, "Throw"), catch and contact
  events, `possessionEstablished`, `catchLost`, `discDown`, `pickUp`, `pivotEstablished`,
  `handover` / `deflection` / `selfCatch` / `assist` (13.2.3–13.2.7), `limitExceeded(8.5.1)`.
- Outputs: turnover(kind), possession established, catch in zone z.

**Field**
- Rules: 2 (types), 11, 13.7–13.11, 14.1, 14.3, 14.4, 7.9–7.12, 8.5.4, 11.9, 17.2.2's "if
  14.3 applies".
- Owns: disc zone (central / attacking EZ / defending EZ / out, relative to the offence,
  Q6); pivot-location category (here / goal line nearest / central nearest the OB point /
  brick / crossing point / midpoint); pending pivot options (13.11 turnover-or-goal-line,
  7.12 brick-or-OB); 11.3.3 thrower contacted OB; 13.8 "disc touched OB after turnover".
- Reads: Possession's turnover and possession signals, the pull result.
- Handles: `discContactsOB`, zone parameters of catch and landing events, `signalBrick`,
  `signalGoalLine`, `pivotChoice`.
- Outputs: goal scored; pivot location fixed.

**StallCount**
- Rules: 9; also the count consequences in 13.4.1, 15.9.3, 15.11, 17.6.1.3, 18.1.3,
  18.2.5.2/3, 20.3.6, 20.4. All of these are already transcribed.
- Owns: count, paused, marker in range, defence legal (the fragment's slice without `phase`
  and `delayWarned`, see §5).
- Reads: everything upstream. "Live / dead" becomes the derived predicate `dead` (8.1),
  computed from the other slices.
- Handles: `utter`, `markerLeaves` / `markerReturns` / `markerSwitch`, `positioning`.
- Outputs: none (it is last). The would-be-ten test of 13.2.2 is read from its pre-state by
  Possession.

**Derived predicates**, defined once and proved equal to their 8.1 / 8.2 readings:
- `dead s` is the disjunction of 8.1.1–8.1.4, with each disjunct owned by a different
  module.
- `live s := ¬ dead s`.

Each disjunct is a separate definition, so a conflict between them stays visible.

---

## 3. Shared state and events

### 3.1 Shared vocabulary

- `Team := A | B`; `Side := offence | defence`. Side is relative: Definitions, "Offensive
  player: A player whose team is in possession of the disc".
- `Zone := central | attackEZ | defendEZ | out`, relative to the current offence. Goal lines
  belong to `central` (2.4; Definitions, "Goal line").
- `Role := thrower | marker | receiver | otherDefender`. There are no player identities, only
  roles (Q13).
- `PivotLoc`, `PivotOptions` (above).
- `Resolution := accepted | contested | retracted | noEffect | incorrect | unresolved`.
  This is the fragment's type plus `unresolved` for "cannot agree" (1.12, 13.3).
- `CallCategory := foul | infraction | violation | turnover | goal | injury | technical |
  discussion` (15.1–15.3, 15.7, Definitions "Call").
- `CallKind`: the fine-grained kind, owned by Infractions. Examples: `foul (receiving | strip
  | blocking | forceOut | defThrowing | offThrowing | indirect | dangerous)`, `marking
  MarkingKind`, `travel`, `pick`, `checkViolation`, `falseStart`, `offside`,
  `markingViolation`, `travelViolation`, `delay`, `obstruction (2.7)`, and the 13.1 / 13.2
  turnover kinds. That is about 35 values.

### 3.2 Combined State: product of the slices (sizes are raw, before reachability)

| Slice | Fields (bounded) | Raw size |
|---|---|---|
| StartOfPlay | stage (pre-ready × 2 flags, pull in air, pull touched, in play, goal) ≈ 8 | ~8 |
| Calls (1 pending slot) | stop status 3 × slot (none + category 8 × caller 2 × against 2 × status 6 × in-air 2 ≈ 385) × restore point 6 × return target 2 × verify/delay 4 | ~1.1·10⁵ |
| Calls (2 slots, needed for 9.5.5.1, 15.12, 17.9) | as above with slot² | ~4·10⁷ |
| Infractions | kind per slot ~35 × travel / marking / contact flags 8 | ~280 per slot |
| Stoppages | time-outs (n+1)² (n=2 → 9) × time-out phase 5 × injury 9 × technical 3 × opp-may-sub 2 × marker switched 2 | ~4.9·10³ |
| Possession | offence team 2 × disc status ~11 × pivot status 3 × must-possess 3 × retrieval warned 2 × acquired-by 2 | ~790 |
| Field | zone 4 × pivot location 7 × options 3 × thrower-touched-OB 2 × disc-touched-OB 2 | ~340 |
| StallCount | count 22 × paused 2 × in range 2 × defence legal 2 | 176 |

Total raw product with one slot is about 10²⁰; with two slots about 10²³.

Reachable states will be a small fraction. The fragment reached 43% of its states, but
cross-slice invariants (e.g. a pending pick needs a live point) cut the product far more.
Expect 10⁶–10⁹ reachable states, which is beyond exhaustive search either way.

### 3.3 Events

The main change from the fragment: **calls are split into a call and a response**.
`call c res` becomes `call c` followed by `respond res`, with a call-pending state in between.
This was the REPORT's first future-work item. It is needed for:
- 13.3 / 15.10 discussion;
- 16.2 continuation;
- removing the "counting after ten" artefact, because a check is impossible while a call is
  pending.

Event groups, with each parameter an input:
- **Point / pull:** `signalReady side`; `pullReleased`; `pullContact (by : Side)
  (beforeGround : Bool) (inOB : Bool)`; `pullLands (z : Zone)`.
- **Disc and pass:** `pass`; `fake`; `intentionalDrop`; `catch (by : offence | defence | both)
  (z : Zone) (airborne : Bool) (catcherOut : Bool)`; `possessionEstablished`; `catchLost
  (reason)`; `discDown (z)`; `discContactsOB`; `pickUp`; `pivotEstablished (correct :
  Bool)`; `pivotChoice`.
- **Intentional turnovers (13.2.3–13.2.7):** `handover`, `deflection`, `selfCatch`,
  `assist`, `objectAssist`.
- **Stall count** (unchanged): `utter`, `markerLeaves`, `markerReturns`, `markerSwitch`,
  `positioning legal`.
- **Calls:** `call (k : CallKind) (caller : Side) (duringThrow : Bool)`; `respond (res :
  Resolution) (affected : Bool)` (16.2.4.2.1, 19.2.3); `playOn`; `verify side`; `discIn`;
  `check`; `delayWarning (which : 8.5 | 10.5)`.
- **Stoppages:** `timeOut (by : Side)`; `timeOutEnds`; `injuryChoice (stay | sub | chargeTO)`;
  `substitute (r : Role)`; `limitExceeded (which : 8.5.1-central | 8.5.1-endzone | wound70 |
  timeOut75)`; `equipmentFix`.
- **Signals:** `signalBrick`, `signalGoalLine`.

Estimate: 350–500 events once parameters are expanded. The fragment had 167.

---

## 4. Scaling strategy

### 4.1 Per-module theorems (exhaustive where small)

For each module M:
- `rules_iff_M`;
- `Total_M` and `Deterministic_M`, or logged counterexamples;
- frames on and off.

These are quantified over `ReachableEnv_M`: slice states reachable when the module is driven
by **any input that satisfies its assumption** `Assume_M` (§4.2). This over-approximates the
true reachable states, so:
- a **positive** result (total or deterministic) lifts to the global model (§4.3);
- a **negative** result is only a *candidate gap*. It counts only once it has a global witness
  path (`runPath` from the global `start`), as CLAUDE.md already requires. Candidates without
  a global witness are listed as possible artefacts, never as gaps.

The search executable is generalised to run per module (slice × events × inputs). Slices up
to about 10⁵ are fine. Calls with two slots (~4·10⁷) is not, and needs the invariant
reduction in §4.4.

### 4.2 Interface theorems: assume / guarantee

- Each module states `Guarantee_M`, a decidable predicate on its output signal and new slice.
- Each consumer states `Assume_N` on its inputs.
- For every pipeline edge M → N: `Guarantee_M ⇒ Assume_N`. These are finite and decidable
  (signals are small records), so `decide` proves them.

This prevents spurious failures from impossible inputs, such as StallCount receiving
"turnover" and "accepted defensive breach" from the same event.

**Non-interference** has two parts:
1. Reads and writes are restricted by the module signature (§2.1), so this holds by
   construction.
2. *Composition*: `proj_M : Step s e s' → ∃ i o, Core_M∨Frame_M (view_M s) (s.M) e i (s'.M)
   o`, and conversely a step is assembled from module steps whose signals agree.

### 4.3 Composition theorems (generic, proved once in P0)

- `total_of_modules`: if every module is total on inputs satisfying its `Assume`, and every
  `Guarantee ⇒ Assume` edge holds, then the global step is total on every reachable state.
  The induction is over the pipeline order.
- `det_of_modules`: the same for determinism, with functional signals.
- `failure_lifts`: a module counterexample whose (view, slice, input) appears on a globally
  reachable path is a global counterexample. This is how candidate gaps become gaps.
- `par_det` requires `NoConflictOn` (no two non-quiet sibling remedies that differ), and
  `par_conflict` proves that a sibling conflict produces two distinct results.
- `par_comm` and `seq_swap_of_ignores` (order independence, §2.2).

These are proofs by case analysis over the pipeline structure, not enumeration. Global
totality and determinism will be **false**, because the existing gaps already break them, so
the global results are lists of witnessed failures plus the per-module positive results that
lift.

### 4.4 Where `decide` and search still work, and where they don't

| Question | Method |
|---|---|
| `rules_iff_M`, frames, candidate soundness | case analysis over constructors, as now (`cases e <;> simp`) |
| Total_M / Det_M over a slice ≤ ~10⁵ | compiled search + `decide` on witnesses |
| Guarantee ⇒ Assume | `decide` (finite signal types) |
| A gap witness | `runPath` + `decide`; evaluation along one path is cheap at any size |
| Global reachability facts | **inductive invariants**: a decidable `Inv` with `Inv start`, preservation per module over only the fields it mentions (`decide` on small sub-products), and then reachable ⇒ Inv |
| Global "no other failures" | not claimed by enumeration. Claimed only through §4.3 lifting, and stated as such |
| Precedence acyclicity | `decide` (rank function), as now |

Global search keeps a role as a **bounded explorer**:
- BFS up to depth k from `start`, with hash-consing and a partial-order reduction, since
  events of independent modules commute when their pipeline signals are trivial;
- Plausible random walks.

Both are used only to find counterexamples. The fragment's search manages about 5,000
state–event pairs per second including the precedence overlaps; the per-module search needs
to be made 10–100× faster (memoised `candidates`, no list-based overlap scan).

### 4.5 Frames: two kinds

With one module per section, almost every event is irrelevant to almost every module. If
"frames off" meant that, global totality would fail trivially and the report would be
meaningless. Proposal (Q14):
- **Alphabet frames:** an event that no clause of M mentions in any state leaves `Slice_M`
  unchanged. Every module declares its alphabet, and the declaration is listed in the report.
- **Situational frames:** an event in M's alphabet, in a state where no clause applies. These
  correspond to the fragment's existing frames.

The report then gives three settings:
- core + alphabet (the new "frames off");
- + situational (the new "frames on");
- core only, for one row of context.

**Coverage theorem (global).** Alphabet frames could hide an event that no module handles at
all. So, for every event `e`, some module's **Core** clause fires on `e` in some reachable
state (`Coverage`, proved per model from explicit witness paths). An event with no such
witness is a finding. Every module's alphabet declaration is listed in `REPORT.md`.

### 4.6 External tools: none proposed now

Options, in order of preference. **Nothing will be added without asking.**
1. **No new dependency.** A faster compiled Lean explorer over the same `candidates`
   functions, so search and proofs cannot diverge (`rules_iff`).
2. **Generated export, counterexample search only.** Emit TLA+ (for TLC or Apalache) or
   SMT-LIB / CNF from the Lean `candidates` functions by a script, so there is no
   hand-transcription. Any counterexample is replayed in Lean with `runPath` + `decide`;
   Lean stays the source of proofs.
3. Lean's built-in `bv_decide` adds no package dependency, but its proofs rely on
   `Lean.ofReduceBool` (trusting compiled code). That has the same status as `native_decide`,
   which the project excludes. Usable for exploration only, never in `UltimateLEAN/`.

I recommend 1, and revisiting 2 only if the bounded explorer cannot reach depth ~12 from
`start`. That is roughly: pull, landing, pickup, pivot, a pass, a call, a response, a check
and a few counts.

---

## 5. Regression plan

**Freeze, don't edit.** `Basic.lean`, `StallCount.lean`, `Precedence.lean` and
`Robustness.lean` stay as they are, with the same namespace. Every existing theorem (the
list in §5.3) therefore keeps holding trivially. The new model lives under
`UltimateLEAN/Play/`. The legacy search output (`scripts/search-output.txt`) gets a
regression script (`scripts/regress.sh`) that checks the frozen files' hashes and re-runs
the legacy search and diffs it. The committed baseline prints constructor names less
qualified than the current build does, so the diff strips name qualifiers on both sides and
normalises nothing else.

**Abstraction function** `α : Play.State → Legacy.State`:
- `phase` is derived: `stopped` if a stoppage is open (8.1.3); `awaitingPivot` if a pivot is
  required after a turnover or pull (8.1.2); `live` if `live s`;
- `count`, `paused`, `markerInRange` and `defenceLegal` are copied;
- `delayWarned` comes from Possession's 8.5 warning.

New dead states with no legacy counterpart (before the pull, disc on the ground) map to a
designated `outside` value. The theorems below are restricted to the states where α is
defined.

**Event translation** `τ`: each legacy event maps to a short new-event sequence. For example,
`call c res` becomes `[call k caller false, respond res …]` and `pass r` becomes
`[pass, catch …, possessionEstablished]`. New events that the legacy model ignores project
to a stutter.

### 5.1 Refinement theorems

1. **Soundness (simulation)**: every reachable new step either leaves `α` unchanged
   (stutter) or matches a legacy `Rules` step for the projected event.
   `refines : Reachable s → Step s e s' → α s' = α s ∨ ∃ e₀, Legacy.Rules f (α s) e₀ (α s')`.
2. **Start**: `α` applied to the new state after "pull, land, pick up" equals `Legacy.start`.
3. **Completeness on the fragment**: for every legacy step from a legacy-reachable state,
   there is a new path `τ e₀` whose projection performs it. This is proved for every legacy
   constructor, so the new model loses no stall-count behaviour.
4. **Frame correspondence**: legacy `Frame` steps map to new situational frames of
   StallCount and Calls.

### 5.2 Gaps carried over

Each gap gets a new witness theorem `PlayGap.gapNNN` on a new reachable path, plus a proof
that its projection is the legacy witness. The new model's extra realism may change some
verdicts; these changes are expected and must be reported, never hidden:

| Item | Expected in new model |
|---|---|
| GAP-002, 003, 005, 007, 008, 009, 010, 012 | carry over unchanged (same clauses, same projected situation) |
| GAP-011 | witness moves to the real scenario (both fouls while the pass is in the air, 16.2); conflict expected to stand |
| GAP-006 | **verdict may change.** Stoppages makes substitution its own event for any role, which is the `Robustness.lean` encoding. Under it, no specificity pair holds and GAP-006 stands under every layer (Q15) |
| GAP-013 | gets a Lean witness (time-out accounting) |
| GAP-009 (dead-play part) | gets a witness |
| ART "counting after ten" | expected to **disappear** (check blocked while a call is pending). A theorem states that it is gone |
| ART "retracting offsetting fouls" | expected to disappear (two calls, two responses) |
| GAP-001, 004 (observations) | re-checked; GAP-004's residual stays a reading note |
| "Noted while reading" (9.5.5.1, 16.2, 15.7, …) | become checkable; new entries go through review |

**Precedence:** the `Clause` enum is extended with module-qualified clauses. The legacy pairs
embed unchanged, and `acyclic_*` is re-proved for every union of layers. Each legacy verdict
theorem (`gap006_T` … `gap004_TSE`, `textual_noEffect_*`, `not_deterministicP`) gets a
Play counterpart. A legacy verdict that differs is a reported delta.

**Robustness:** `Robustness.lean` is kept. A new robustness file re-runs the GAP-006 verdict
under both substitution encodings in the Play model.

### 5.3 Legacy theorems frozen

- **StallCount:** `rules_iff`, `reachable_frames_iff`, `not_total`, `not_deterministic`, all
  `gapNNN_*`, `art_*` and `frame_covers_*`.
- **Precedence:** `acyclic_*`, `specEnc_sound`, `specText_sound`, `rulesP_iff`, `prec_mono`,
  all `gapNNN_T*`, `not_deterministicP`.
- **Robustness:** `overlapB`, `incomparableB`, `gap006_verdict_changes`.

---

## 6. Phase order

Changes to the default order:
- **P0 (framework) is added first.** The composition theorems and α must exist before any
  module.
- **StallCount moves to second.** It is the first consumer of `CallOutcome`, so it tests the
  interface immediately, and the regression theorems (§5) become checkable early instead of
  after six phases.
- **Game counters are optional and late.**

Each phase ends the same way:
1. clause list approved first (CLAUDE.md);
2. `lake build` and the forbidden-terms grep;
3. per-module total/det;
4. regression check;
5. one review subagent on the new gaps;
6. one commit per module or theorem group.

| Phase | Content | Depends on | Clauses (approx.) | Size (approx.) |
|---|---|---|---|---|
| P0 | Framework: module signature, pipeline, `Reachable` / `Total` / `Det` for the product, §4.3 composition theorems, shared types, α skeleton, legacy freeze + search regression script | — | 0 | 400–600 lines, 1 session |
| P1 | **Calls**: 15, 16, 10, 1.12, 13.3, 14.2 (call part), Definitions "Call" / "Stoppage of play". Remedies are abstract (category-level inputs) | P0 | ~45 | 900–1,300 lines, 2–3 sessions |
| P2 | **StallCount** port onto the shared state, plus refinement theorems 5.1 (1–4) and the carried gap witnesses | P1 | ~31 (existing) | 800 + 600 lines, 2 sessions |
| P3 | **Possession**: 12.1–12.3, 13.1, 13.2, 13.5, 13.6, 13.12, 8.1.2, 8.1.4, 8.3–8.5; Definitions "Possession", "Thrower", "Throw" | P1 | ~35 | 900 lines, 2 sessions |
| P4 | **Field**: 11, 13.7–13.11, 14.1, 14.3, 14.4, 8.5.4, 11.9, zone types from 2 | P3 | ~35 | 800 lines, 2 sessions |
| P5 | **StartOfPlay**: 4.4, 4.5, 5.3, 6 (inputs), 7, 8.1.1. No Game layer (Q16) | P3, P4 | ~30 | 700 lines, 1–2 sessions |
| P6 | **Stoppages**: 19, 20 (with time-out accounting), 10.3, 19.3 substitution as its own event | P1–P3 | ~30 | 800 lines, 2 sessions |
| P7 | **Infractions**: 15.1–15.3, 17, 18, 2.7, 7.5 / 10.7.5 / 8.5.2 remedies; second pending-call slot (9.5.5.1, 15.12, 17.9) | P1–P6 | ~75 | 1,500–2,000 lines, 3–4 sessions |
| P8 | **Integration**: global precedence (extended `Clause`, layers, acyclicity), invariants, bounded explorer, Robustness re-run, `GAPS.md` reorganised by module, final review, REPORT update | all | — | 800 lines + docs, 2–3 sessions |

**Provisional gaps.** Until P7, Calls uses the generic remedies (16.2.4.2, 1.12). The specific
rules of 17 and 18 arrive later, and by the Introduction's principle they may override the
generic ones. Gaps found in P1–P6 that touch call remedies are therefore logged as
**provisional**. Each is re-examined at P7/P8 and either confirmed or closed with the clause
that resolves it.

---

## 7. Risks: interpretive decisions needed just to choose types

These are questions for you. For each I give the options and a default if you have no
preference; nothing will be decided silently.

**Q1. Time-out allotment.** The PDF never says how many time-outs a team has; 20.4 assumes a
number exists. Options:
- (a) a model parameter `n` per team, with results stated for n = 0, 1, 2;
- (b) a per-event input "has remaining", as in the fragment (no consistency across
  time-outs);
- (c) log it as a missing case and use (a).

Default: (c).

**Q2. Missing appendices.** Should the appendix rules referred to in the Introduction and
Legal License (time caps, event-specific rules) be obtained and added to `refs/`, or should
they stay out of scope? Default: out of scope, and the absence noted in the report.

**Q3. "Last non-disputed thrower"** (1.12, 13.3, 15.9.2, 17.9.1). How far back can it be?
- Type choice: `current | previous` thrower (bounded).
- Alternative: an unbounded history, which is not allowed by our conventions.

Default: `current | previous`, with a GAP note if a path needs more.

**Q4. When is a call "accepted"?** The text uses "accepted" (9.5, 17.2.2, 17.9.1) and "not
contested" (17.6.1.3) but defines no acceptance act. Options:
- (a) acceptance is an explicit `respond accepted` input;
- (b) acceptance means "no contest before the check".

Default: (a), with the equivalence to (b) logged as an observation.

**Q5. Number of simultaneous pending calls.** Two slots cover 9.5.5.1, 17.9 and most of
15.12. Three or more (15.12 "multiple breaches") multiply the state further. Default: one
slot in P1–P6, two from P7; a third only if a reading-found case needs it.

**Q6. Zones relative to the offence, or absolute ends with a team-to-end map?** Relative is
smaller but must swap on every turnover. Absolute matches 4.5.2 and 6.3 directly. Default:
relative, with the swap as a proved lemma.

**Q7. Location abstraction.** "Nearest location on the goal line", "where the disc first
crossed the perimeter line", "midpoint" (8.5.4) become labels, not points. This makes
questions such as "is the midpoint of two proposed locations on the playing field?"
unaskable. Default: labels, with geometric gaps left to reading.

**Q8. Time.** Seconds appear in many places:
- the 1-second count interval (9.1);
- 2-second call delays (17.8.1.1, 18.3.1.1);
- 10 / 20-second retrieval limits (8.5.1) and the pre-stall warnings at 20, 10 and 5 seconds;
- 70 s for a wound (19.2.1.2) and 75 s for a time-out (20.2, 20.3);
- the "noticeable instant" of possession.

Default: each limit is an input event ("limit exceeded" or "instant elapsed"), with no clock.
The trade-off is that orderings such as "the 10 s elapsed before the warning" become event
orders.

**Q9. What is "the same play"?** It appears in 15.12 ("on the same play or before play
stops") and 17.9.1 ("on the same play"). Definitions' "Play" means the whole point.
Default: from a release (or the pull) until possession is established or the disc is down,
logged as an interpretive choice.

**Q10. Catch vs possession as two states.** Many rules need the gap between catching and
establishing possession: 11.4.2, 12.1.1, 14.1, 17.3 strip, 17.5 force-out. Default: yes, a
`caught` disc status. This costs state, but without it those rules cannot be transcribed.

**Q11. Spirit Stoppage** (1.7.4). It is defined but has no procedure, and it is not in
"Stoppage of play". Options:
- (a) exclude it;
- (b) treat it as a generic stoppage under 10.1's "stoppage, discussion";
- (c) log it as a missing case.

Default: (c) + (a).

**Q12. 1.2.1 captains' override.** Modelling "any outcome" would make every situation both
total and maximally non-deterministic. Default: exclude it from `Core`, and state the
exclusion in the report as a scope limit.

**Q13. Roles, not players.** Players are abstracted to thrower / marker / receiver / other
defender, and the 5–7 player count (5.1) is dropped. This loses, for example, a team falling
below five through injuries. Default: roles.

**Q14. Frame convention.** Do you accept the alphabet vs situational frame split (§4.5) and
the redefinition of "frames off" as "core + alphabet frames"? This amends CLAUDE.md, so it
needs your approval.

**Q15. Primary substitution encoding.** Stoppages naturally makes substitution a separate
event (the `Robustness.lean` encoding), under which GAP-006 stands under every layer. Should
the new model use that encoding as primary, and keep the legacy flag encoding only for the
regression? Default: yes, and report the verdict change.

**Q16. Game layer.** Should score and halves (4.2, 4.3, 6.3) be modelled at all? Default:
the optional P5 automaton, kept separate from the point-level product.

**Q17. Mid-call physical events.** Once a call stops play, 16.1 says "play stops
immediately and no turnover is possible". Yet 13.12 and 19.2.3 cover play that "has continued
unknowingly", so physical events (a pass, a pick-up) can still happen while a call is
pending. Options:
- (a) model unknowing continuation as explicit events;
- (b) forbid physical events while a call is pending, which makes those rules unreachable.

Default: (a), only for the rules that mention it.

---

## 8. Decisions (agreed at plan review)

**Design changes**
- **D1, sibling merge.** If two tier-2 siblings produce non-quiet remedies for the same event,
  the merge yields both outcomes, so determinism fails visibly. The case is logged. The
  pipeline order is checked not to change outcomes for any pair of modules that could be
  reordered; any order-dependence is a finding (§2.2, §4.3).
- **D2, coverage.** There is a global coverage theorem: every event is handled by at least
  one module's Core clauses in some reachable state. Unhandled events are findings. All
  alphabet declarations are listed in `REPORT.md` (§4.5).

**Answers**

| Q | Decision |
|---|---|
| Q1 | (c): log the missing allotment as a missing case. Model it as a parameter `n` per team; results are stated for n ∈ {0, 1, 2}. |
| Q2 | Appendices out of scope; their absence is noted in the report. |
| Q3 | "Last non-disputed thrower" ∈ {current, previous}. |
| Q4 | (a): acceptance is an explicit `respond accepted` input. Reading (b) ("no contest before the check") is logged as an observation. |
| Q5 | One pending-call slot in P1–P6, two from P7; a third only if needed. |
| Q6 | Zones relative to the offence, with a proved swap lemma. |
| Q7 | Locations are labels, not points. |
| Q8 | Time limits are input events; no clock. |
| Q9 | "Same play" = from a release (or the pull) until possession is established or the disc is down. Logged as an interpretive choice. |
| Q10 | Catch and possession are two states (`caught` disc status). |
| Q11 | ~~(c) + (a)~~ **superseded by S5**: 1.7.4 has an observable consequence, so it is mapped as TRANSITION or INPUT; its missing procedure is still logged as a missing case. |
| Q12 | **Amended by S3**: 1.2.1 is never in `Core`; it is its own switchable layer `CaptainsOverride`, off by default. Results are reported with it off, plus one row with it on. |
| Q13 | Roles, not individual players. |
| Q14 | Alphabet vs situational frames accepted, together with the coverage theorem (D2). |
| Q15 | Substitution is its own event (the `Robustness.lean` encoding) in the new model. The GAP-006 verdict change is reported prominently. |
| Q16 | ~~No Game layer~~ **reversed by S2**: the Game layer (4.2, 4.3, 6.3: score, half time, game end) is in scope as P9. |
| Q17 | (a): unknowing continuation as explicit events, only where the text mentions it (13.12, 19.2.3). |

**Standing answers for P1 (QP1, from DECISION_POLICY.md)**

| Q | Decision |
|---|---|
| QP1-1 | (c): a contest sets `wasContested` and opens discussion; resolution is agree-accept / agree-retract / cannot-agree; a remedy applies once, at resolution. Overlaps between "contested"-worded and agreement-worded rules produce both outcomes (logged; old G5). |
| QP1-2 | (c): the 16.2.4.1 clause closes the call on the `playOn` event. |
| QP1-3 | (a): no clause for an elapsed play-on window; logged as missing case A3. |
| QP1-4 | Literal: 16.1 stops play at the call, 16.2.1 fires on the later pass. Reviewer and refuter must check 16.1/16.2.1 for exceptions before the clash with 8.3 counts. |
| QP1-5 | (a): ordinary passes are a named frame class ("physical event, no Calls situation"), listed in REPORT.md, never gaps. |
| QP1-6 | Calls transcribes the stop/continue rules that depend on call type, with call type as a parameter of the call event; Infractions owns only remedies. |

**Whole-rulebook scope (DECISION_POLICY.md S1–S7; overrides earlier scope decisions)**

- **S1.** Every numbered clause of `refs/` is accounted for in `COVERAGE.md`, mapped to exactly
  one of TRANSITION (constructor), TYPE/CONST (type, field, constant), INPUT (event
  parameter), META (precedence/frames definition) or EXCLUDED (one-line justification; last
  resort). Checked by `scripts/coverage.sh`.
- **S2.** Q16 reversed: Game layer (4.2, 4.3, 6.3) is phase P9.
- **S3.** 1.2.1 is the switchable layer `CaptainsOverride`, off by default, never in Core.
- **S4.** Sections 2, 3, 5 are types and constants wherever any rule refers to them; unused
  dimensions are still TYPE/CONST.
- **S5.** Section 1: behavioural principles EXCLUDED with justification; clauses with an
  observable consequence (1.12, 1.7.4, 1.10–1.11, 1.3.10) are TRANSITION or INPUT.
- **S6.** Division-specific (e.g. mixed) rules that affect play are a switchable layer.
- **S7.** Appendices not in `refs/` stay out of scope; `COVERAGE.md` says so.

**Added phases.** P9: Game layer (4.2, 4.3, 6.3), CaptainsOverride layer (S3), division layers
(S6), types/constants for Sections 2, 3, 5 (S4). P10: coverage completion (every UNMAPPED
clause), Spirit of the Game mapping (S5), final precedence/frames/coverage re-run, DEFERRED
items revisited, docs. The final docs phase (H6) is P10.

Arbiter decisions are recorded in `DECISIONS.md` (DEC-NNN), each with a pointer line below.

**Arbiter decisions (pointers)**

- DEC-001 (P1, D1 then D3, AUTO-DECISION, revised by arbiter): 16.2.4 "the pass" after the pull has two readings, both encoded; slot field `throwInvolved : none | pull | pass`, view pull flag on `held` / `caught` / `onGround`; candidate A5 ambiguous wording, provisional.
- DEC-002 (P2, D1 then D4, AUTO-DECISION): S3 breach side "defence/offence" read both at the call and at the restart; StallCount snapshot field `offenceAtCall : Team`; S3 and at-call-only 9.5.1/9.5.2, 15.9.3, 15.11 overlaps provisional.
- DEC-003 (P2, D4 (c), AUTO-DECISION): Q-P2-1, refinement theorems 1 and 3 (ii) as approved are refuted (`not_theorem1`, `not_thm3`) and reported as refinement findings; extra Δ classes only as separate `Theorem1R` / `Theorem3iiR` after rules-reviewer approval; narrowing `Canon` / `dom` rejected; `reachable_abs₂` vacuous until restated.
- DEC-004 (P3, D2 then D4, AUTO-DECISION): after a turnover transfer a `held` disc becomes new `DiscState.awarded (pull)` (also in `Calls.DiscView`), left by `pickUp`; keeping `held` or `onGround` would invent a physical default; B7 stays a missing case, provisional.
- DEC-005 (P3, D4 (a), D1, D4 (b), AUTO-DECISION): 13.4.2 owned by Calls (`r_13_4_2`, contest entitlement), 13.4.3 owned by Possession (both orders of contest/pass); `PCall` gains `stallOutStands` so a later 13.3 return that reverses it is a visible candidate clash, provisional.
- DEC-006 (P3, D4 (a), (b) after CLAUDE.md convention 1, AUTO-DECISION): Q-P3-1, 13.4.2 "made a completed pass" must cover a release before "ten"; new Possession field `stalledPassCompleted`, `completedPass` drops `lastThrowLate` / `pcall` and reads StallCount's pending stall-out; options (a)/(b)/(c) as raised rejected as not the text's condition.
- DEC-007 (P3, D4 (a), (b), AUTO-DECISION): Possession learns of a pending 13.4.1 claim through new view field `Possession.View.fastClaimPending` (from StallCount's `fastClaim`); `r_13_2_accepted` / `fact_turnoverAccepted` gain `!v.fastClaimPending`; no Possession clause added, frame-covered case reported.
- DEC-008 (P3, D1 then D3, AUTO-DECISION): GAP-002 readings both encoded; new StallCount field `restartedSinceCatch` (set by `restart`, cleared by new `fact_catchDisc`); `noNewCountTen now restarted := now != .ten || !restarted`; same-marker stall-out gives a 13.4.1 / 13.4.2 overlap, provisional.
- DEC-009 (P4, D4 (a), AUTO-DECISION): E-P4-1, Possession (`Pos.Core.r_11_4`) owns 11.4's out-of-bounds transfer; Field owns its location consequences; F21, F22 provisional.
- DEC-010 (P4, D2 then D4, AUTO-DECISION): E-P4-2, after 11.4's transfer the disc is `awarded f.isPull` (DEC-004 reasoning); how the new team gets it stays missing case F21; F21, F22 provisional.
- DEC-011 (P4, D4 (a), (b), AUTO-DECISION): E-P4-4, `PosOut.cause` via `causeOf`; Step B must prove `causeOf_clause` or carry cause per clause; F1–F4, F10, F18, F19, F22, F24, B6 catch case, B1 re-witness provisional.
- DEC-012 (P5, D4 (c), AUTO-DECISION): E-P5-1, the start of the next point is the input event `pointStarts`, admitted only with `newPointDue`; K1, K2 and every witness through `pointStarts` provisional.
- DEC-013 (P5, D4 (a), AUTO-DECISION): E-P5-2, StartOfPlay's point stage is the derived `Start.stage`, not a stored field; nothing provisional.
- DEC-014 (P5, D4 (a), (b), AUTO-DECISION): E-P5-3, no same-event StartOfPlay remedy signal; `newPoint_sync` must be proved and the 7.5.1 restart (`SP.r_7_5_1_restart` / `SC.r_7_5_1_check`) gets a sync theorem or its mismatches are findings; K8, K9 provisional.
- DEC-015 (P5, D1, not an AUTO-DECISION): E-P5-4, untouched landed pull: retention `r_7_10_land` / `r_7_12_land` beside 13.1.1 / 13.1.3; K14 (= B4) Core contradiction; landing-prefix witnesses not provisional on it.
- DEC-016 (P5, D1): E-P5-5, 7.8 readings R-a and R-b both encoded; `r_7_8_oob` asserts only "no turnover"; K15 provisional on DEC-009. Revised by DEC-025.
- DEC-017 (P5, D1): E-P5-6, 7.5.1 "as if a time-out" readings R-full and R-proc both encoded; allotment stays P6 (Q1).
- DEC-018 (P5, S2 then D2): E-P5-7, stub `gameGoesOn := true` only in the `newPointDue` projection, never in a Core guard; limitation K18; P9 replaces it.
- DEC-019 (P5, D2 then D4 (c), AUTO-DECISION): E-P5-8, `AfterGoal` stays a switchable layer, admits `pointStarts` and `substitute`, on by default; every verdict states the setting; K1 and QP5-afterGoal / §4.6 group 2 provisional.
- DEC-020 (P5, CLAUDE.md conv. 1 then D4 (a), (b), AUTO-DECISION; proposal overruled): E-P5-9, Score records the scoring team (`goal : Option Team`); `Pos.Core.r_4_5` uses it, not pre-state `offence`; K2 re-stated and provisional.
- DEC-021 (P5, D4 (c), AUTO-DECISION; H4 checked): E-P5-10, StallCount's AS-view admits `inAir _` with `pivotRequired` as a new definition beside the approved one; no Core change; P2 verdicts under both; no global gap provisional.
- DEC-022 (P5, D4 (c), AUTO-DECISION): E-P5-11, DEFERRED-003 item 2 on the P5 harness, P3 statements by a proved projection; failure escalated, not re-deferred.
- DEFERRED-001 (P2, D8, revisit P5): refinement theorem 2 (§5.1, pull/land/pick up = `Legacy.start`) moved to P5, since StartOfPlay does not exist before P5.
- DEFERRED-002 (P2, D8, revisit P3, re-dated to P10 in P3 Step B): universal kernel proofs of refinement theorems 3b and 4 (and of `Theorem1R` / `Theorem3iiR` if approved); the refuted theorems 1 and 3 (ii) are results, not deferred.
- DEFERRED-003 (P3, D8, revisit P4 Step B): PlayGaps3, Refinement3, PossSearch, exact `core_overlap`, G2/G3/Inv-P; legitimate D8 only once per-item budget evidence is added (arbiter annotation).
- DEFERRED-004 (P5, D8, revisit P10; arbiter-checked in DEC-023/024 session): kernel proof that reading L never reaches `posStart`; search evidence depth 4 only; only `prefix_land` rests on reading R.
- DEC-023 (P5, DEC-003 precedent then D8, AUTO-DECISION): Q-P5-1, add G3 (`asViewP5`) / Inv-P checks to `GlobalSearch.lean`; violated statements become findings with `start₅` witnesses; kernel proofs of the rest are DEFERRED-005; DEFERRED-003 item 5 closed.
- DEC-024 (P5, DEC-003 precedent then D4 (c), AUTO-DECISION): Q-P5-2, DEFERRED-003 item 2 discharged on P5; `tau5_proj3_start` and `thm4_fails₅` are refinement findings; restricting `tauRuns5` rejected; P3 3 (ii) at the start anchor "not derived".
- DEFERRED-005 (P5, D8 via DEC-023, revisit P10): kernel proofs over `Reach5` of the G3 / Inv-P statements not violated in the global search.
- DEC-025 (P5, D1 "no if->only if" then D2; revises DEC-016): 7.8 R-b not in the text; `r_7_8_oob` removed from Core, no layer; R-a kept; GAP-021 kept, reclassification pending D6 reviewer APPROVE.
- DEC-026 (P6, D2 then D4 (c), AUTO-DECISION for the default): Q-P6-1, 20.2 / 20.3 time-outs do not decrement the allotment in Core; switchable layer `TOAccounting` (on by default, adds nothing at 0) decrements; missing case "nothing says a time-out is used up"; 19.1.2 / 19.2.1.2 charges stay Core; layer-dependent verdicts provisional.
- DEC-027 (P6, conv. 2 then D4, AUTO-DECISION): E-P6-1 accepted, `CallType.injury (c : InjuryCause)` with three values, ignored by Calls; L8 provisional.
- DEC-028 (P6, D4 (b), (c), AUTO-DECISION): E-P6-2 accepted, injury call's role = the injured player; caller identity a REPORT limitation.
- DEC-029 (P6, conv. 2 then D4 (b), AUTO-DECISION): E-P6-3 accepted, `substitute r eq` (19.3 equipment judgment); P5 statements re-stated.
- DEC-030 (P6, D4 (a), (b), DEC-014 precedent, AUTO-DECISION): E-P6-4 accepted, no `Remedy` / `par` in P6, output `granted` only; `tech_sync`, `granted_sync`, swap proofs required, mismatches are findings.
- DEC-031 (P6, D4 (b), AUTO-DECISION): E-P6-5 accepted, 20.3.4 / 20.3.5 TYPE/CONST; deviation from PLAN §2.3 stated in REPORT.
- DEC-032 (P6, conv. 2 then D4 (b), (c), AUTO-DECISION): E-P6-6 accepted, new event `affectsPlay b` for 19.2.3.
- DEC-033 (P6, D4 (b), AUTO-DECISION, conditional): E-P6-7 accepted, one n for both teams; Step B must show unequal counter pairs reachable or list unreached ones as a limitation.
- DEC-034 (P6, D4 (a), (c), AUTO-DECISION): E-P6-8 accepted, 19.2.3 "in the air" = `disc.isInAir` at the technical call, recorded by Stoppages.
- DEC-035 (P6, conv. 2 then D4 (b), AUTO-DECISION): E-P6-9 accepted, new event `injuryDrop`; 19.1.4 vs 13.1.1 non-overlap is SpecificEncoding only. Addendum 2026-12-13: `injuryDrop` is in Possession's alphabet only; `ST.Core.r_19_1_4_note` and `injuryDrop_sync` are withdrawn (no-op Core forbidden by CLAUDE.md; D4 (a)).
- DEC-036 (P6, standing answer QP1-6 then D1 / D4 (a)-(c), AUTO-DECISION for the type only): ESCALATE from the P6 Step B review, round 1. Option (a): a P6 touch to Calls. `timeOut _` and `equipmentFix` join the Calls alphabet. A 16.1 attempt clause (live play, free slot, no "permitted" guard) uses one new `SlotKind` value. 15.9 applies through the existing `respond (incorrect t)`. Overlaps with `r_20_3`, `r_20_4` and `r_10_3` are logged, never guarded. GAP-023 and GAP-028 (a) stay pending and uncounted until the touch is built. D8 fallback: DEFERRED, still uncounted. Addendum 2026-12-14 (B3, conv. 2 then D4 (c), AUTO-DECISION): `equipmentFix (r : Role)`, so 15.9.3 has a caller on an "equipment" attempt; other consumers ignore `r` (lemmas); D5 provisional for 15.9.3-after-equipment witnesses.
- DEC-037 (P7, QP1-6 then D4 (a), (b), AUTO-DECISION): E-P7-1, Infractions emits a same-event `Remedy` signal as a `seq` stage after Stoppages, with swap proofs both ways; **departure from §2.2's `par` / `Merge`** recorded (siblings emit no `Remedy`, so §8 D1 holds vacuously); sibling pre-state remedy clashes shown by two results or by the `stands_*` / `*_kept` theorems (proposal §5.5), never by `Merge` or a guard; N22, N25, `remedy_sync` and §5.5 findings provisional.
- DEC-038 (P7, D1 for the two response readings and for "before play stops" in non-stoppage dead play; CLAUDE.md for precedence; D4 (a)-(c) AUTO for the slot shape and breach-time encoding): E-P7-2 / E-P7-4, `slot` + `slot2`, `top` / `under` response instances both in Core (`resolvedUnder`); `row_15_12` Textual only for two breach calls on the same play or both `beforeStop`; breach order = call order (Q8); `beforeStop` true only for status `clear` / `continuing` / `awaitPlayOn` and not dead under 8.1.1 / 8.1.2 / 8.1.4; N30 split into (a) outside 15.12 by text and (b) excluded only by the encoding (provisional, no gap without a refutation pass on the encoding); N6, N21, N27, N29 provisional.
- DEC-039 (P7, D4 (b), (c), AUTO-DECISION): E-P7-3, turnover and goal calls never take slot 2; N18, N19, N21 and single-record (L33-type) items are reported only as limitations.
- DEC-040 (P7, conv. 2 then D4 (c), AUTO-DECISION): E-P7-6, remedy judgments as `FoulKind` parameters on the call (`CallType` 59 values); N1, N2, N20 provisional.
- DEC-041 (P7, Q9 then D4 (a), (b), AUTO-DECISION for the field): E-P7-9, Infractions' `accFoul : Option Team` for 17.9.1, same play by Q9; N5, `gap011_P7_two`, `w_17_9_1` provisional.
- DEC-042 (P7, D4 (a), (b), AUTO-DECISION): E-P7-11 field only, StallCount `thrResolved : Bool` with its resets; N27 provisional.
- DEC-043 (P7, D4 (a), (b), AUTO-DECISION): E-P7-13, Infractions records per-call facts (`passAtt`, `passRes`, `beforeStop`, `play`, travel window); N11, N12, N13 provisional.
- DEC-044 (P7, D4 (a), (b), AUTO-DECISION): E-P7-14, `PCall.receiving` re-targeted to Infractions' view, StallCount `cls` kept (+ `offsetting`, `pending2`), FieldLoc single snapshot a limitation; Δ⁻-pcall and 13.2.1 witnesses provisional.
- DEC-045 (P7, conv. 1 then D4 (a), AUTO-DECISION for the shape): E-P7-15, P6 note 1 is an artefact; `Stall.Core.fact_attemptMade`; residue S9 / N23 provisional on DEC-036.
- DEC-046 (P7, D4 (b), AUTO-DECISION): E-P7-16, 17.2.2's count sentence TYPE/CONST `Infr.countBlocked_17_2_2` with the P4 limitation; nothing provisional.
- DEC-047 (P7, conv. 2 then D4 (c), AUTO-DECISION): E-P7-19, 2.7's caller in `Calls.entitled` as `.judgment`; N15 (2.7 part) provisional.
