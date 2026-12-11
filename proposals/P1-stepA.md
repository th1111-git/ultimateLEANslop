# P1 Step A: Calls module (proposal, no Lean), revision 3

Revision 3 applies rules-reviewer round 1 (CHANGES 1–4 and the non-blocking notes): A1
reclassified; the call-time `r_7_5_2` dropped and A19 restated; encoding-induced overlaps
tagged; 7.5 added to the entitlement list.

Scope (PLAN.md §6, row P1, as amended by QP1-6 and S5): Calls, from sections 15, 16, 10, 1.12,
13.3, 14.2 (call part), the Definitions "Call" and "Stoppage of play", **plus** the
kind-specific stop/continue sentences of 7.5.2, 13.2 (head), 17.6.1.3, 18.1.2, 18.1.4,
18.2.5–18.2.8, 19.1.6 and 19.2.1 (QP1-6), **plus** the Section 1 clauses with an observable
consequence on calls (1.3.10, 1.7.4, 1.10–1.12; S5). Remedies stay abstract: Calls says *that*
a call was made / contested / resolved, and gives only the generic disc directive that
sections 1, 15 and 16 themselves state. Kind-specific remedies (17, 18, 10.7.5, 19.2.3) are
Infractions (P7) / Stoppages (P6).

All quotations are from `refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`, checked against a fresh
`pdftotext -layout` extraction. Every rule number cited below exists in that file.

**No open questions.** Every question raised by revision 1 is settled by a standing answer
(§0). No new question is written to `QUESTIONS.md`.

---

## 0. Settled questions (what changed since revision 1)

| Question | Standing answer | Effect on this proposal |
|---|---|---|
| QP1-1 (is "contested" an outcome or a discussion?) | (c), DECISION_POLICY.md / PLAN §8 | The slot field `status : open \| contested` becomes `wasContested : Bool`. A `contest` response sets it and opens discussion; it is **not** a resolution, so `contested` leaves the `Resolution'` type and a new output `contestOpened` is added. Resolutions after a contest are `accept` (agree-accept), `retract` (agree-retract), `cannotAgree t`; `noEffect` (16.3, "Regardless of when") and `incorrect t` (15.9) stay available. The generic directive is emitted once, at the resolution, and the resolution signal carries `wasContested` so "contested"-worded remedies downstream (9.5.3, 17.2.2, 17.5.3, 18.1.2.1) fire at the same event as agreement-worded ones (1.12, 13.3): both outcomes, logged as A24 (the standing answer's "old G5"). Stop sentences tied to a contest (13.3, 18.1.2, 18.2.8, 14.2) fire on the `contest` event, because a stop is not a remedy (QP1-6). |
| QP1-2 (does 16.2.4.1 close the call?) | (c) | `r_16_2_4_1` (on possession) moves status to `awaitPlayOn` and **keeps** the slot; `r_16_2_4_1_playOn` (on `playOn`) clears status and slot and emits `resolved … playedOn playStands`. Old A10 closed. |
| QP1-3 (no "Play on") | (a) | No constructor for `limitExceeded playOnWindow`. The event stays in the alphabet, so the missing case is visible in `alphabet` mode (A3) and the event has no Core coverage (D2 finding). |
| QP1-4 (16.2.1 timing) | literal | Unchanged encoding: 16.1 stops at the call, `r_16_2_1` fires on the later `pass`. The 16.1/16.2.1 exception check has been done (reviewer round 1): 16.1's parenthetical names 16.2 as an exception, so A1 is reclassified as ambiguous wording, not a contradiction; the 8.3 clash exists only under this stop-at-call encoding. |
| QP1-5 (per-event alphabet) | (a) | The class "physical event, no Calls situation" (`pass`, `possessionEstablished`, `pickUp`, `discDown` with no relevant call pending) is a named situational-frame class, listed in REPORT.md, never a gap. |
| QP1-6 (who transcribes kind-specific stop/continue) | Calls, call type as event parameter | `call` now carries the full `CallType` (§3.3). Calls transcribes the stop/continue sentences listed in §1.5 and stores only a stop-relevant projection `SlotKind` (PLAN §3.1 keeps the fine kind with Infractions; D4(b) least state). Stop/continue sentences whose guard needs a fact owned by a module not yet built are listed in §8 with their phase. |
| S5 | Section 1 mapping | 1.3.10, 1.7.4, 1.10, 1.10.1, 1.10.2, 1.11, 1.12.1, 1.12.2 become INPUT rows; 1.12 TRANSITION (§9). 1.7.4 gets call type `spirit`; its missing procedure is A25. |

---

## 1. Clause list

Legend: **C** = Core constructor in Calls (name given); **S** = type / constant; **J** = judgment
(event parameter or occurrence); **D(Pn)** = deferred to phase n; **T** = checked property or
pure function; **X** = excluded (S1 justification in §9).

### 1.1 Section 15 (Calling Fouls, Infractions and Violations)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 1 | 15.1 | Non-minor contact between opposing players in breach of the rules is a foul. | S (`CallType.foul`); whether contact was non-minor is J |
| 2 | 15.1.1 | Intentionally initiated minor contact is treated as a violation, not a foul. | D(P7) |
| 3 | 15.2 (s. 1) | A Marking or Travel breach is an infraction. | S (`CallType.infraction`) |
| 4 | 15.2 (s. 2) | "Infractions do not stop play." | **C `r_15_2`** |
| 5 | 15.3 | Every other breach is a violation. | S (`CallType.violation`) |
| 6 | 15.4 | Only the player fouled may claim a foul ("Foul"). | S (`entitled`); no consequence stated (A22) |
| 7 | 15.5 | In general only the thrower may claim an infraction. | S (`entitled`) |
| 8 | 15.5.1 | Any offensive player may call a double team; any defensive player a travel. | S (`entitled`) |
| 9 | 15.6 | Any opposing player may claim a violation, unless the rule says otherwise. | S (`entitled`) |
| 10 | 15.7 (s. 1) | A stopping foul/violation call: players must stop play and should echo calls. | covered by `r_16_1_call` (same effect); echo has no state |
| 11 | 15.7 (s. 2) | A stop for discussion without a call is deemed a call made when the discussion started. | **C `r_15_7`** (event `discuss`) |
| 12 | 15.8 | Calls must be made immediately after the breach is recognised. | J (response `incorrect`, "not making the call immediately") |
| 13 | 15.9 (head) | A stoppage initiated incorrectly (mishearing, not knowing the rules, not immediate). | J (response `incorrect t`) |
| 14 | 15.9.1 | If the opposition gains or retains possession, any subsequent play stands. | **C `r_15_9_1`** |
| 15 | 15.9.2 | Otherwise the disc returns to the last non-disputed thrower, unless 16.3 applies. | **C `r_15_9_2`** |
| 16 | 15.9.3 | Stall count resumes as if an accepted breach by the initiator. | D(P2) |
| 17 | 15.10 | The player against whom a foul/infraction/violation is called may call "Contest". | **C `r_15_10`** (sets `wasContested`, status copied; QP1-1) |
| 18 | 15.11 | A caller may retract ("Retracted"); play resumes as if an accepted breach by that player. | **C `r_15_11`**; the count part is D(P2) |
| 19 | 15.12 | Multiple breaches on the same play are resolved latest first. | D(P7) (two slots, Q5) |
| 20 | 15.13 | Players are encouraged to use the WFDF Hand Signals. | X |

### 1.2 Section 16 (Continuation after a Call)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 21 | 16.1 (foul/violation) | A foul or violation call stops play immediately; no turnover possible (unless 15.9, 16.2, 16.3). | **C `r_16_1_call`** |
| 22 | 16.1 (attempt) | "or a player attempts to stop play in any way": play stops immediately. | **C `r_16_1_attempt`** (types `injury`, `technical`, `spirit`) |
| 23 | 16.2 (head, "then") | Under 16.2.1–16.2.3, play continues until possession has been established. | the effect of the three rows below |
| 24 | 16.2.1 | Called against the thrower and the thrower attempts a pass: play continues. | **C `r_16_2_1`** (on `pass`; QP1-4 literal) |
| 25 | 16.2.2 | Called by the thrower during the act of throwing: play continues. | **C `r_16_2_2`** |
| 26 | 16.2.3 (called) | Called when the disc is in the air: play continues. | **C `r_16_2_3_called`** |
| 27 | 16.2.3 (occurs) | Occurs when the disc is in the air (called later): play continues. | **C `r_16_2_3_occurs`** |
| 28 | 16.2.4 (head) | "Once possession has been established:" | guard of the 16.2.4.x constructors |
| 29 | 16.2.4.1 (s. 1) | Calling team gains/retains possession as a result of the pass: the play stands. | **C `r_16_2_4_1`** (on possession; slot kept, QP1-2) and **C `r_16_2_4_1_late`** (late 16.2.3 call after possession) |
| 30 | 16.2.4.1 (s. 2) | Play can continue without a stoppage if the caller calls "Play on" as soon as possible. | **C `r_16_2_4_1_playOn`** (closes the call, QP1-2); no clause when the window elapses (QP1-3, A3) |
| 31 | 16.2.4.2 | Calling team does not gain/retain possession: play must be stopped. | **C `r_16_2_4_2`**, **C `r_16_2_4_2_late`** |
| 32 | 16.2.4.2.1 | If the calling team believes possession was affected, the disc returns to the thrower for a check (unless the specific rule says otherwise). | **C `r_16_2_4_2_1`** (event `claimAffected`) |
| 33 | 16.3 (head) | Regardless of when, if involved players of both teams agree the event/call did not affect the outcome, the play stands; not superseded by any other rule. | J (response `noEffect`) + Textual precedence (§6) |
| 34 | 16.3.1 | If the play resulted in a goal, the goal stands. | **C `r_16_3_1`** |
| 35 | 16.3.2 | Otherwise the affected players may make up positional disadvantage and restart play with a check. | **C `r_16_3_2`** |

### 1.3 Section 10 (The Check)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 36 | 10.1 (s. 1) | Whenever play stops for a foul, violation, contested turnover, specified turnover, contested goal, stoppage, discussion, or after a time-out, play restarts with a check. | realised by the check constructors; T `stopped_exit_only_check`; list compared with Definitions (A17) |
| 37 | 10.1 (s. 2) | The check may only be delayed for the discussion of a call. | T (used for A13) |
| 38 | 10.2, 10.2.1, 10.2.2, 10.2.2.1–10.2.2.3 | Player positions after a call (no pass / disc back to thrower / play stands / other player gains possession after accepted breach). | T: pure function `restore10_2` (positions are labels, Q7); overlap/coverage table (A16) |
| 39 | 10.2.3 | All players stay stationary until the check. | J (`check (warnedDiscIn stationaryPositioned)`; breach is 10.7.3, P7) |
| 40 | 10.3 | A player may briefly extend a stoppage to fix equipment. | D(P6) |
| 41 | 10.4 | Before the check, checker and nearest opponent verify their team-mates are ready and positioned. | **C `r_10_4`** (event `verify side`) |
| 42 | 10.5 (warning) | Unnecessary delay: the opposition may warn ("Delay of Game"). | **C `r_10_5_warning`** |
| 43 | 10.5 (disc in) | If the delay continues, the warning team may check in by "Disc In" without verification, only if stationary and positioned. | **C `r_10_5_discIn`** |
| 44 | 10.6 / 10.6.1 (heads) | "To restart play with a check:" / "when the thrower has the disc:" | guards of the rows below |
| 45 | 10.6.1.1 | Thrower has the disc, defender within reach: the defender touches the disc. | **C `r_10_6_1_1`** |
| 46 | 10.6.1.2 | No defender within reach: the thrower touches the disc to the ground, may call "Disc In". | **C `r_10_6_1_2`** |
| 47 | 10.6.2 | Disc on the ground: the nearest defender calls "Disc In". | **C `r_10_6_2`** |
| 48 | 10.7–10.7.4 | Violations regarding the check. | D(P7) (call type `violation check` exists now) |
| 49 | 10.7.5 | After this violation any pass does not count; possession reverts to the thrower (unless 16.3). | D(P7) |

### 1.4 Sections 1, 13, 14 and Definitions

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 50 | 1.3.10 | Only make a call where a breach is significant or safety is at risk. | J (occurrence of `call`) |
| 51 | 1.7.4 | Teams must call a Spirit Stoppage to address Spirit issues, as appropriate. | J (`call spirit …`); its stop is `r_16_1_attempt`; missing procedure A25 |
| 52 | 1.10 | Calls should be discussed by the players directly involved / with best perspective. | J (responses carry no responder) |
| 53 | 1.10.1 | A non-involved player who believes a team-mate's call is incorrect should inform them. | J (leads to `retract` / `accept`) |
| 54 | 1.10.2 | Non-players apart from captains should not get involved; perspectives may be sought. | J |
| 55 | 1.11 | Players and captains are solely responsible for making and resolving all calls. | J (`call`, `respond` are player inputs) |
| 56 | 1.12 (+ 1.12.1, 1.12.2) | If after discussion players cannot agree, or it is not clear what occurred / would most likely have occurred, the disc returns to the last non-disputed thrower. | **C `r_1_12`** (response `cannotAgree t`, t ∈ {current, previous}, Q3); 1.12.1/1.12.2 are J (folded into `cannotAgree`) |
| 57 | 1.2.1 | Captains' override. | D(P9) (`CaptainsOverride` layer, S3) |
| 58 | 13.2 (head) | The 13.2 turnovers result "in a stoppage of play". | **C `r_13_2_stop`** (stop part; turnover itself P3) |
| 59 | 13.3 (s. 1) | A player who determines a turnover occurred must make the appropriate call immediately. | **C `r_13_3_call`** (any turnover call; no stop stated) |
| 60 | 13.3 (s. 2) | If the opposition disagrees they may call "contest" and play must stop. | **C `r_13_3_contest`** |
| 61 | 13.3 (s. 3) | If after discussion players cannot agree or it is unclear, the disc returns to the last non-disputed thrower. | **C `r_13_3_unresolved`** |
| 62 | 14.2 (s. 1) | A player who believes a goal was scored may call "goal" and play stops. | **C `r_14_2_call`** ("believes" is J) |
| 63 | 14.2 (s. 2, contested) | After a contested goal call play must restart with a check; the call is deemed made when possession was established. | **C `r_14_2_contest`** (on `contest`); deemed time feeds `restore10_2` (10.2.1) |
| 64 | 14.2 (s. 2, retracted) | The same after a retracted goal call. | **C `r_14_2_retract`** |
| 65 | Def. "Call" | A call states that a foul, infraction, violation, turnover or injury occurred; listed terms. | S (`CallType`); A18 |
| 66 | Def. "Stoppage of play" | Halting due to foul, violation, discussion, contested call, injury or time-out, requiring a check. | T (`stoppageOfPlayDef`, vs 10.1, A17) |
| 67 | Def. "Affect the play" | Meaningfully different outcome had the breach/call not occurred. | J (`claimAffected`, `noEffect`) |
| 68 | Def. "Spirit Stoppage" | A stoppage to discuss Spirit issues. | J (`call spirit`) |
| 69 | (decision Q4) | Acceptance is an explicit response (9.5.1, 9.5.2, 13.2.1, 13.12, 17.2.2, 17.3.2, 17.8.2, 17.9.1, 18.2.5 use "accepted" without defining the act). | **C `q4_accept`** (named after the decision) |

### 1.5 Kind-specific stop/continue sentences (QP1-6)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 70 | 7.5.2 | If the offence calls offside, they must let the disc hit the ground untouched, then resume play as if a brick was called (no check required). | **C `r_7_5_2_ground`** (on `discDown`: status `clear`, "resume play … no check is required"). No call-time constructor: the text states no stop or continue at the call, and "then resume play" presupposes a stop, so 16.1 (`r_16_1_call`) decides at the call. The brick restart is D(P5) |
| 71 | 17.6.1.3 | Thrower may call a contact infraction ("Contact"); if not contested, play does not stop; stall count resumes at one. | **C `r_17_6_1_3`** (on uncontested `accept`: status copied); count D(P2) |
| 72 | 18.1.2 | A marking infraction may be contested by the defence, in which case play stops. | **C `r_18_1_2`** (the six 18.1.1 kinds) and **C `r_18_1_2_contactReading`** (contact infraction, second reading, A26; D1) |
| 73 | 18.1.4 (+ .1–.4) | Instead of a marking infraction, a marking violation may be called and play stopped if: count not corrected / no count / egregious / pattern. | **C `r_18_1_4`** (fires only when a ground is given; D1, no "only if"); grounds are J |
| 74 | 18.2.5 | After an accepted travel infraction, play does not stop. | **C `r_18_2_5`** (on `accept`, slot travel); 18.2.5.1–.3 D(P2/P7) |
| 75 | 18.2.6 | Travel then completed pass before correcting: defence may call travel violation; play stops; disc returned; check. | **C `r_18_2_6`** (stop part); remedy D(P7) |
| 76 | 18.2.7 | After a travel infraction, an incomplete pass: play continues. | **C `r_18_2_7`** (on `discDown`, or defence possession, with a travel pending) |
| 77 | 18.2.8 | After a contested travel infraction where the thrower has not released a pass, play stops. | **C `r_18_2_8`** (on `contest`, disc held) |
| 78 | 19.1.6 (stop part) | Injury called with the disc in the air: play continues until possession or the disc hits the ground; then play restarts "after the stoppage". | **C `r_19_1_6`** (on the call: continuing) and **C `r_19_1_6_end`** (stopped; reading of "until", A30); the "completion or turnover stands" part D(P6) |
| 79 | 19.2.1 (stop part) | Technical stoppage: "Play must stop immediately." | **C `r_19_2_1`** (same effect as `r_16_1_attempt`); 19.2.1.1/.2 D(P6) |

**Count.** 79 items. **47 Core constructors** (46 rule-clause constructors plus `q4_accept`).

Not found in the PDF: nothing in scope was missing. "Specified turnover" (10.1) is not
defined anywhere in the PDF (A17).

---

## 2. Flagged ambiguities and candidate gaps

None is logged in `GAPS.md` yet. Each becomes a gap only with a witness path from the global
`start` (D7). "module" = a module-level witness is planned in P1. Items whose module witness
depends on an AUTO-DECISION would be provisional (D5); none currently does.

| ID | Rules | Type (candidate) | Situation and text | Witness |
|---|---|---|---|---|
| A1 | 16.1, 16.2.1, 8.1.3, 8.3 | ambiguous wording (the 16.1 exception for 16.2.1 depends on a later event) | 16.1: play stops "(unless in situations specified in 15.9, 16.2, and 16.3)", so 16.2.1 is an explicit exception; but whether 16.2.1 applies ("the thrower attempts a pass") is known only after the call. Under the stop-at-call encoding required by QP1-4 (literal), the pass falls in dead play (8.1.3), where 8.3 says "The thrower may not transfer possession of the disc during dead play". The clash with 8.3 exists only under that encoding; it is not claimed as a contradiction. | module; global P3 |
| A2 | 16.2, 19.1.6 | ambiguous wording | 16.2 ends only at possession; 19.1.6 adds "or the disc hits the ground". After an incomplete pass under 16.2, nothing resolves the call until the pick-up. | module |
| A3 | 16.2.4.1 | missing case (QP1-3 (a)) | No "Play on" is called: the text never says play stops. `limitExceeded playOnWindow` has no clause. | module; also a D2 coverage finding |
| A4 | 16.2.4.2, 16.2.4.2.1 | missing case (provisional until P7) | Calling team does not gain possession and does not believe possession was affected: play stopped, no outcome stated. | module |
| A5 | 16.2.3, 16.2.4, Def. "Pull" | missing case | Foul/violation called while the pull is in the air: 16.2.3 applies, 16.2.4 speaks of "the pass", "The pull is not considered a legal pass". | module; global P5 |
| A6 | 16.3.2, 15.2 | contradiction | Infraction (no stop) agreed to have had no effect: 16.3.2 "restart play with a check" though play never stopped. | module |
| A7 | 15.11, 14.2, Def. "Call" | ambiguous wording | "as if an accepted breach" applied to goal, turnover, injury, technical, spirit calls. In Calls `r_15_11` and `r_14_2_retract` now give the same successor; the clash moves to the remedy (P2 count, P5 point end). | global P2/P5 |
| A8 | 15.7, 15.9, 15.11 | missing case (weak) | A discussion stoppage has no caller: who initiated it (15.9), who may retract it (15.11)? | module |
| A11 | 14.2, 15.10, 13.3, 19, 1.7.4 | missing case | Nobody is named as entitled to contest a goal call; nothing at all lets an injury, technical or Spirit call be contested (no contest clause fires). This shows up only because responses carry no responder (§3.4): with a responder, the question would become who may contest, not whether a contest clause exists. | module (`contest` on such a slot: no clause) |
| A12 | 10.4, 10.5, 10.6.1.1 | ambiguous wording | "the person checking the disc in" is unidentified when a defender must touch the disc; so "the opposition" under 10.5 is unclear. | reading only |
| A13 | 10.1, 10.6, Q4 | missing case | A check while a call is unanswered or under discussion: nothing says what happens to the call. | module |
| A14 | 10.7.1, 10.7.5, 8.1.3 | missing case | A pass after a stoppage without a check, no violation called: is play live? | module; global P3 |
| A15 | 10.6, 10.7.1 | missing case (frames cover) | Check by the wrong method (ground touch with a defender within reach). | module |
| A16 | 10.2.2.1, 1.12, 15.9.2, 14.2 | missing case / ambiguous | 10.2.2.1 "returned to the thrower" vs "last non-disputed thrower" (possibly previous); 10.2.1 vs 10.2.2 for a goal call deemed made at possession. | module (`restore10_2` table) |
| A17 | 10.1, Def. "Stoppage of play" | observation | Lists differ ("specified turnover" undefined; technical, Spirit, 13.2 turnovers only under 10.1's generic "stoppage"). | T (`decide`) |
| A18 | Def. "Call", 14.2, 19.2.1 | ambiguous wording (weak) | The defining sentence omits goal and technical; "goal" is not in the term list. | reading; via A7 |
| A19 | 16.1, 19.1.6, 10.1, 7.5.2 | contradiction (19.1.6 part); precedence (7.5.2 part) | (a) 16.1's exceptions are only 15.9, 16.2, 16.3; 19.1.6 (injury called with the disc in the air: "play continues") is not among them. (b) 7.5.2: the call-time overlap with 16.1 was an encoding artefact and is removed (no call-time constructor; "let the disc hit the ground untouched and then resume play" presupposes a stop). What remains is 10.1 ("play must restart as quickly as possible with a check") vs 7.5.2 ("no check is required"): `r_7_5_2_ground` leaves a stop without a check (`stopped_exit_only_check` fails there). Handled as a SpecificText row (§6), not a contradiction. | module now; global P5/P6 |
| A20 | 16.1, 19.2.1, 19.2.3 | ambiguous wording | 19.2.1 "Play must stop immediately"; 19.2.3 speaks of a technical stoppage "called while the disc is in the air" with a completion that stands. | global P6 |
| A21 | 15.12, Q5 | artefact (not a gap) | A second call while the slot is full has no clause (one slot, Q5). | — |
| A22 | 15.4–15.6, 15.9, 16.1 | missing case | Who-may-call rules state no consequence for a call by someone else; the call event now carries role and type, so `entitled` is checkable and the search reports the class. | module |
| A23 | 1.12, 15.2 | missing case (weak) | Cannot agree about an infraction while play runs: disc "must be returned", no stop or check stated. | module |
| A24 | 1.12, 13.3 vs 9.5.3, 17.2.2, 17.5.3, 18.1.2.1 | contradiction (old G5) | QP1-1: at the resolution of a contested call, "contested"-worded remedies and agreement-worded remedies both apply (e.g. contested receiving foul, players cannot agree: 17.2.2 "returned to the thrower" vs 1.12 "last non-disputed thrower", possibly the previous one). Calls only carries `wasContested` in the resolution signal; the overlap appears downstream. | global P2 (9.5.3), P7 |
| A25 | 1.7.4, Def. "Spirit Stoppage", 10.1 | missing case (S5) | A Spirit Stoppage stops play (16.1 "attempts to stop play in any way") but nothing says how it ends; only the generic `accept` (Q4) or `cannotAgree` close the slot before the check. | module |
| A26 | 18.1.1, 18.1.2, 17.6.1.3 | ambiguous wording | "Marking infractions include the following" lists six kinds; the contact infraction arises from "Defensive Throwing (Marking) Fouls". If contact is a marking infraction, a contested contact infraction stops play (18.1.2); if not, nothing stops it. Both readings are encoded (D1): `r_15_10` and `r_18_1_2_contactReading` give two outcomes. | module |
| A27 | 18.1.4, 18.2.6 vs 16.2.2, 16.2.3 | contradiction | The thrower calls a marking violation during the act of throwing (or either violation is called with the disc in the air): 18.1.4 / 18.2.6 "stop play" / "Play stops", 16.2.2 / 16.2.3 "play continues". Neither guard contains the other, so no SpecificText verdict. | module |
| A30 | 19.1.6 | ambiguous wording (weak) | "play continues until …" then "play restarts there after the stoppage": the stop at the end of the continuation is read from "until" (`r_19_1_6_end`). | module |

A9 and A10 of revision 1 are closed by QP1-1 and QP1-2 (their content is now A24 and the
`awaitPlayOn` design). A28/A29 of the working notes were merged into A19 and A11.

---

## 3. Types

### 3.1 Call type (event parameter, shared; QP1-6)

```
FoulKind       := dangerous | receiving | strip | blocking | forceOut
                | defThrowing | offThrowing | indirect                         -- 17.1–17.8 (8)
InfractionKind := fastCount | straddle | discSpace | wrapping | doubleTeam
                | vision                                                       -- 18.1.1.1–6
                | travel                                                       -- 18.2.4
                | contact                                                      -- 17.6.1.3 (8)
MVGround       := notCorrected | noCount | egregious | pattern                 -- 18.1.4.1–4
ViolationKind  := marking (g : Option MVGround) | travel | pick | check
                | falseStart | offside | delay | obstruction | generic         -- 18.1.4, 18.2.6, 18.3, 10.7, 7.5, 8.5.2, 2.7, 15.6 (13)
TurnoverKind   := down | interception | out | droppedPull                      -- 13.1.1–13.1.4
                | stallOut | handover | deflection | selfCatch | assist | objectAssist  -- 13.2.2–13.2.7 (10)
CallType       := foul FoulKind | infraction InfractionKind | violation ViolationKind
                | turnover TurnoverKind | goal | injury | technical | spirit   -- 43 values
```
`spirit` is 1.7.4 / Def. "Spirit Stoppage" (S5). Time-outs are not calls (Def. "Call") and stay
with Stoppages (P6). 13.2.1 (accepted offensive receiving foul) is a foul call, not a turnover
call.

### 3.2 State slice `CallsSlice` (all fields bounded)

```
PlayStatus := clear | continuing | awaitPlayOn | stopped
SlotKind   := foul
            | infraction (c : marking | travel | contact)
            | violation  (c : marking | travel | offside | other)
            | turnover (stoppage : Bool)              -- true for the 13.2 kinds
            | goal | injury | technical | spirit | discussion          -- 15 values
PendingCall := { kind : SlotKind
               , callerTeam : Option Team             -- none only for `discussion` (15.7)
               , againstThrower : Bool                -- 16.2.1
               , wasContested : Bool                  -- QP1-1 (replaces `status`)
               , passInvolved : Bool                  -- 10.2.1 vs 10.2.2
               , after16242 : Bool }                  -- gate for 16.2.4.2.1
CallsSlice := { status : PlayStatus
              , slot : Option PendingCall             -- one slot (Q5)
              , verifiedO verifiedD : Bool            -- 10.4
              , warnedBy : Option Team }              -- 10.5
```
- `SlotKind` is the projection `CallType.toSlotKind`; it keeps exactly the distinctions some
  Calls clause tests (18.1.2, 18.1.5→P7, 18.2.5–18.2.8, 7.5.2, 13.2, 19.1.6, 17.6.1.3). The
  fine kind stays with Infractions (PLAN §3.1; D4(a)(b)). `spirit` is kept apart from
  `technical` because 19.2.3 (P6) will test `technical`.
- `callerTeam` is absolute so a pending call survives an interception during 16.2.
- No restore point and no return target are stored (Q7, Q3).
- Raw size: 4 × (1 + 15·3·2·2·2·2 = 721) × 2 × 2 × 3 = **34,608**.

`Calls.init`: `clear`, no slot, both verified flags false, no warning.

### 3.3 View `CallsView` (read-only)

Unchanged from revision 1: `disc : notInPlay | held | inAir (pull : Bool) | caught (by : Side)
| onGround`, `offence : Team`, `checkPendingElsewhere : Bool`, `goalScored : Bool`
(56 values). A free environment in P1; P3–P6 take the fields over and prove their
Guarantees imply `Assume_Calls`.

### 3.4 Events (Calls' part of the global `Event`, PLAN §3.3)

| Event | Parameters | Count |
|---|---|---|
| `call t caller againstThrower timing` | `t : CallType`, `caller : Role`, `againstThrower : Bool`, `timing : plain \| duringThrow \| breachInAir` | 43·4·2·3 = 1,032 |
| `discuss` | 15.7 | 1 |
| `respond r` | `accept \| contest \| retract \| noEffect \| incorrect t \| cannotAgree t`, `t : current \| previous` | 8 |
| `claimAffected` | 16.2.4.2.1 | 1 |
| `playOn` | 16.2.4.1 | 1 |
| `limitExceeded playOnWindow` | Q8; no clause (QP1-3) | 1 |
| `verify side` | 10.4 | 2 |
| `delayWarning check by` | 10.5 | 2 |
| `check act withinReach` | `defenderTouch \| throwerGroundTouch \| groundDiscIn \| warnedDiscIn (stationaryPositioned : Bool)`, `withinReach : Bool` | 10 |
| `pass`, `possessionEstablished`, `pickUp` | shared with P3 | 3 |
| `discDown z` | shared with P3/P4 (`z : Zone`, ignored by Calls); new, for 7.5.2, 18.2.7, 19.1.6 | 4 |

About 1,065 events. Changes from PLAN §3.3: `call` takes `caller : Role` (16.2.1/16.2.2 need
"against / by the thrower", Q13) and `timing` (16.2.3 "or occurs"); `respond` has no
`affected` flag (separate `claimAffected`); `Resolution` loses `contested` (QP1-1). Responses
carry no responder (A11). For search, a lemma `calls_call_factors` shows the Calls step on
`call t …` depends on `t` only through `toSlotKind t` and `isSome` of the 18.1.4 ground
(16 classes), so the search uses ~420 representative events.

### 3.5 Output signal `CallOutcome`

```
Directive   := none | playStands | goalStands | returnToThrower
             | returnToLastNonDisputed (t)
Resolution' := accepted | retracted | noEffect | incorrect | unresolved | playedOn
CallOutcome := quiet
  | made (k : SlotKind) (callerSide : Option Side) (stops : Bool)
  | continues                                   -- 16.2 / 19.1.6 started
  | possessionResult (stands : Bool)            -- 16.2.4.1 / 16.2.4.2
  | contestOpened (k) (callerSide)              -- QP1-1
  | resolved (k) (callerSide) (wasContested : Bool) (res : Resolution') (d : Directive)
  | directive (d)                               -- 16.2.4.2.1
  | continuationEnded (k) (stops : Bool)        -- 19.1.6 end (true); 7.5.2 ground, 18.2.7 (false)
  | checkedIn (verifiedBoth : Bool)             -- for 10.7.2 at P7
```
`callerSide` is relative to the pre-state offence. Downstream modules read the fine call type
from the event itself.

### 3.6 Alphabet

`call`, `discuss`, `respond`, `claimAffected`, `playOn`, `limitExceeded playOnWindow`, `verify`,
`delayWarning check`, `check`, `pass`, `possessionEstablished`, `pickUp`, `discDown`
(`alphabet_sound`). `catch` is not in it (16.2 speaks of possession). Outside events (`utter`,
`markerLeaves`, `timeOut`, ...) leave the slice unchanged in `alphabet` and `full` modes.
QP1-5 (a): `pass`, `possessionEstablished`, `pickUp`, `discDown` with no relevant call pending
form the named frame class "physical event, no Calls situation" (REPORT.md).

---

## 4. Constructor guards and effects

Convention: copying `status` is a claim of "no stop" only where the text says so (15.2, 17.6.1.3,
18.2.5, 18.2.7). Elsewhere (e.g. `r_13_3_call`, `r_15_10`) a copied status only means the clause is
silent on stopping; overlaps it creates with a stopping clause are encoding-induced (§6).
Exception: `r_15_10` on a contact-infraction slot copies status under 15.2 ("Infractions do not
stop play"), so its overlap with `r_18_1_2_contactReading` (A26) is not encoding-induced.
Unmentioned fields are copied; a clause changes `status` only if its own text speaks of
stopping or continuing. "open p" means `slot := some p` with `wasContested := false`.
`p.kind` ranges over `SlotKind`; "foul/violation" = `foul ∨ violation _`.

| Constructor | Event | Guard (pre-state, view) | Effect | Output |
|---|---|---|---|---|
| `r_16_1_call` | `call` foul/violation | slot none | stopped; open, passInvolved := disc ∈ {inAir, caught} | `made · · true` |
| `r_16_1_attempt` | `call` injury/technical/spirit | slot none | stopped; open | `made · · true` |
| `r_19_2_1` | `call technical` | slot none | stopped; open | `made · · true` |
| `r_15_2` | `call` infraction | slot none | open | `made · · false` |
| `r_13_3_call` | `call` turnover | slot none | open | `made · · false` |
| `r_13_2_stop` | `call` turnover (13.2 kind) | slot none | stopped; open | `made · · true` |
| `r_14_2_call` | `call goal` | slot none | stopped; open | `made · · true` |
| `r_15_7` | `discuss` | slot none | stopped; open discussion, no caller | `made discussion none true` |
| `r_18_1_4` | `call (violation (marking (some g)))` | slot none | stopped; open | `made · · true` |
| `r_18_2_6` | `call (violation travel)` | slot none | stopped; open | `made · · true` |
| `r_19_1_6` | `call injury` | slot none, disc = inAir _ | continuing; open, passInvolved | `continues` |
| `r_16_2_2` | foul/violation, caller thrower, `duringThrow` | slot none, disc held | continuing; open, passInvolved | `continues` |
| `r_16_2_3_called` | foul/violation | slot none, disc = inAir _ | continuing; open, passInvolved | `continues` |
| `r_16_2_3_occurs` | foul/violation, `breachInAir` | slot none, disc ∈ {inAir, caught, onGround} | continuing; open, passInvolved | `continues` |
| `r_16_2_4_1_late` | foul/violation, `breachInAir` | slot none, disc held, caller team = offence | awaitPlayOn; open, passInvolved | `possessionResult true` |
| `r_16_2_4_2_late` | foul/violation, `breachInAir` | slot none, disc held, caller team ≠ offence | stopped; open, passInvolved, after16242 | `possessionResult false` |
| `r_16_2_1` | `pass` | stopped, slot foul/violation, againstThrower, disc held | continuing; passInvolved | `continues` |
| `r_16_2_4_1` | `possessionEstablished` / `pickUp` | continuing, slot foul/violation, establishing team = callerTeam, not the pull | awaitPlayOn; slot kept (QP1-2) | `possessionResult true` |
| `r_16_2_4_2` | `possessionEstablished` / `pickUp` | continuing, slot foul/violation, establishing team ≠ callerTeam, not the pull | stopped; after16242 | `possessionResult false` |
| `r_16_2_4_1_playOn` | `playOn` | awaitPlayOn, slot some | clear; slot none | `resolved · · wc playedOn playStands` |
| `r_16_2_4_2_1` | `claimAffected` | slot some, after16242 | copied | `directive returnToThrower` |
| `r_19_1_6_end` | `possessionEstablished` / `discDown _` | continuing, slot injury | stopped | `continuationEnded injury true` |
| `r_7_5_2_ground` | `discDown _` | slot violation offside | clear | `continuationEnded (violation offside) false` |
| `r_18_2_7` | `discDown _`, or `possessionEstablished` with disc caught by defence | slot infraction travel | copied | `continuationEnded (infraction travel) false` |
| `q4_accept` | `respond accept` | slot some | slot none | `resolved · · wc accepted none` |
| `r_18_2_5` | `respond accept` | slot infraction travel | slot none (status copied) | same as `q4_accept` |
| `r_17_6_1_3` | `respond accept` | slot infraction contact, ¬wasContested | slot none (status copied) | same as `q4_accept` |
| `r_15_10` | `respond contest` | slot foul/infraction/violation, ¬wasContested | wasContested (status copied) | `contestOpened · ·` |
| `r_18_1_2` | `respond contest` | slot infraction marking, ¬wasContested | stopped; wasContested | `contestOpened · ·` |
| `r_18_1_2_contactReading` | `respond contest` | slot infraction contact, ¬wasContested | stopped; wasContested | `contestOpened · ·` |
| `r_18_2_8` | `respond contest` | slot infraction travel, ¬wasContested, disc held | stopped; wasContested | `contestOpened · ·` |
| `r_13_3_contest` | `respond contest` | slot turnover _, ¬wasContested | stopped; wasContested | `contestOpened · ·` |
| `r_14_2_contest` | `respond contest` | slot goal, ¬wasContested | stopped; wasContested | `contestOpened · ·` |
| `r_15_11` | `respond retract` | slot some, callerTeam some | slot none | `resolved · · wc retracted none` |
| `r_14_2_retract` | `respond retract` | slot goal | stopped; slot none | same as `r_15_11` |
| `r_16_3_1` | `respond noEffect` | slot some, goalScored | slot none | `resolved · · wc noEffect goalStands` |
| `r_16_3_2` | `respond noEffect` | slot some, ¬goalScored | stopped; slot none | `resolved · · wc noEffect playStands` |
| `r_15_9_1` | `respond (incorrect t)` | slot some, callerTeam some, offence ≠ callerTeam | slot none | `resolved · · wc incorrect playStands` |
| `r_15_9_2` | `respond (incorrect t)` | slot some, callerTeam some, offence = callerTeam | slot none | `resolved · · wc incorrect (returnToLastNonDisputed t)` |
| `r_1_12` | `respond (cannotAgree t)` | slot some | slot none | `resolved · · wc unresolved (returnToLastNonDisputed t)` |
| `r_13_3_unresolved` | `respond (cannotAgree t)` | slot turnover _, wasContested | slot none | same as `r_1_12` |
| `r_10_4` | `verify side` | stopped ∨ checkPendingElsewhere | that side's flag | quiet |
| `r_10_5_warning` | `delayWarning check by` | stopped ∨ checkPendingElsewhere | warnedBy | quiet |
| `r_10_5_discIn` | `check (warnedDiscIn true) _` | (stopped ∨ elsewhere), slot none, warnedBy some | clear; flags reset | `checkedIn ·` |
| `r_10_6_1_1` | `check defenderTouch true` | (stopped ∨ elsewhere), slot none, disc held | clear; flags reset | `checkedIn ·` |
| `r_10_6_1_2` | `check throwerGroundTouch false` | (stopped ∨ elsewhere), slot none, disc held | clear; flags reset | `checkedIn ·` |
| `r_10_6_2` | `check groundDiscIn _` | (stopped ∨ elsewhere), slot none, disc onGround | clear; flags reset | `checkedIn ·` |

`wc` = the slot's `wasContested`. Notes:
- `slot none` on every `call` constructor is decision Q5 (artefact A21), not a rule.
- `¬wasContested` on the contest constructors: a second contest of the same call is
  `Meaningless_Calls` (§5), not a rule guard choice.
- `r_13_3_call` fires on every turnover call and `r_13_2_stop` on the 13.2 ones; the
  resulting overlap is left to precedence (§6), not split in the guards (CLAUDE.md).
- "After a contested …" stop sentences (13.3, 14.2, 18.1.2, 18.2.8) fire on `contest`; a
  stop is not a remedy (QP1-6), and the remedy waits for the resolution (QP1-1).
- `r_10_5_discIn`: `check` has no actor, so "the team that gave the warning" is read as "a
  warning was given" (A12; reviewer may ask for the actor, ×2 check events).
- Establishing team in 16.2.4: `caught (by)` for `possessionEstablished`; the view's
  `offence` for `pickUp` (Def. "Possession of the disc", last sentence).

---

## 5. Assume / Guarantee

Calls is first in the pipeline; its input signal is `Unit`.

**`Assume_Calls g e`** (physical preconditions, each owned by a later module):
- A-pass: `e = pass` → `view.disc = held` (P3);
- A-poss: `e = possessionEstablished` → `view.disc = caught _` (P3);
- A-pick: `e = pickUp` → `view.disc = onGround` (P3);
- A-down: `e = discDown _` → `view.disc ∈ {inAir _, caught _}` (P3);
- A-goal: `view.goalScored` → `view.disc ≠ inAir _` (P4);
- A-wf: the `againstThrower` flag agrees with the offender fixed by the call type's definition
  (marking kinds and contact: false, 18.1.1 / 17.6.1; travel: true, 18.2.4; offensive throwing
  foul: true, 17.7.1; defensive throwing foul: false, 17.6.1); free otherwise. (P7 confirms.)

**`Meaningless_Calls s v e`** (decidable, reported as its own class, never a gap): a
`respond` with no slot; a `contest` of a slot with `wasContested`; `playOn` outside
`awaitPlayOn`; `claimAffected` without `after16242`; `verify` / `delayWarning` / `check` when
neither `stopped` nor `checkPendingElsewhere`. Theorem: no Core clause fires on these and the
situational frame gives "unchanged".

**`Guarantee_Calls (s, v, e) (s', o)`**:
- G1: `o ≠ quiet` → `e ∈ alphabet`;
- G2: `o = checkedIn _` → `(s.status = stopped ∨ v.checkPendingElsewhere) ∧ s'.status = clear`;
- G3: `o = resolved k _ wc _ _` → `s.slot = some p ∧ p.kind = k ∧ p.wasContested = wc ∧
  s'.slot = none` (the A24 interface);
- G4: `o = contestOpened k _` → `s.slot = some p ∧ p.kind = k ∧ ¬p.wasContested ∧
  s'.slot = some {p with wasContested := true}`;
- G5: `o = continues` → slot kind ∈ {foul, violation _, injury};
- G6: `d = returnToLastNonDisputed _` only with `res ∈ {incorrect, unresolved}`;
- G7: `Inv_Calls s'`.

**`Inv_Calls s`** (candidate; checked by search before proof): `status = awaitPlayOn → slot ≠
none` (QP1-2; a `retract` during `awaitPlayOn` breaks it and is reported with its path);
discussion slots have no caller; `after16242 → status = stopped`; flags reset whenever
`clear ∧ ¬checkPendingElsewhere` is entered.

---

## 6. Precedence inside the module

A `Textual` / `SpecificText` layer local to Calls (merged into the global `Clause` enum at P8);
acyclicity by `decide`. Core determinism is expected to fail exactly on these rows; rows tagged
**[encoding-induced]** arise only because a silent clause copies the status (§4 convention), and
the Step B report carries the same tag. Each verdict
is reported with the weakest layer that removes it, and residues are listed.

| Pair (same event) | Layer | Quotation / note |
|---|---|---|
| `r_16_2_2`, `r_16_2_3_called`, `r_16_2_3_occurs`, `r_16_2_4_1_late`, `r_16_2_4_2_late` over `r_16_1_call` | Textual | 16.1 "(unless in situations specified in 15.9, 16.2, and 16.3)" |
| `r_13_2_stop` over `r_13_3_call` **[encoding-induced]** | SpecificText | 13.2 covers only the turnovers that "result in a stoppage of play" |
| `r_18_1_2`, `r_18_2_8` over `r_15_10` **[encoding-induced]** | SpecificText | 18.1.2 "A marking infraction may be contested by the defence, in which case play stops"; 18.2.8 "contested travel infraction" vs 15.10 "foul, infraction or violation" |
| `r_18_1_2_contactReading` vs `r_15_10` | none (A26; genuine D1 ambiguity) | the narrower scope holds only under one reading of 18.1.1 "include" |
| `r_19_1_6` vs `r_16_1_attempt` | conflicting layers (A19 a) | Textual: 16.1's exception list omits 19; SpecificText: 19.1.6 is narrower. Reported under each layer. |
| `r_7_5_2_ground` over the 10.1 check requirement (A19 b) | SpecificText | 7.5.2 "resume play as if a brick has been called (no check is required)" vs 10.1 "Whenever play stops … for a … violation … play must restart … with a check"; 7.5.2 covers only an offside call. Not an overlap of two constructors: it is the exception to the property `stopped_exit_only_check`, stated as that theorem's one permitted exit. |
| `r_18_1_4`, `r_18_2_6` vs `r_16_2_2`, `r_16_2_3_*` | none (A27) | guards are not nested; residue |
| `r_16_3_x` vs anything on `noEffect` | Textual, no overlap in P1 | 16.3 "This rule is not superseded by any other rule" |
| `r_15_9_2` "unless 16.3 applies" | SpecificEncoding (different events) | 15.9.2 |
| `r_13_3_unresolved` / `r_1_12`; `r_18_2_5` / `r_17_6_1_3` / `q4_accept`; `r_14_2_retract` / `r_15_11`; `r_19_2_1` / `r_16_1_attempt`; `r_18_1_4`, `r_18_2_6` / `r_16_1_call` (disc not in air) | none needed | same successor and output |

---

## 7. Theorems and checks planned (Step B)

For `m ∈ {coreOnly, alphabet, full}`:
1. `calls_rules_iff` (candidates), `calls_alphabet_sound`, `calls_mono`, `calls_call_factors`.
2. `ReachableEnv_Calls`: slices reachable from `Calls.init` with an arbitrary view satisfying
   `Assume_Calls`.
3. **Totality** on `¬Meaningless_Calls`, or the list of failure classes with one module-level
   witness each (`runEnv` + `decide`), for all three modes; the failures `full` covers are
   listed (A3, A11, A13, A14, A15, A21, A25, the QP1-5 class).
4. **Determinism**: Core failures exactly on §6; proved under the layers, residues (A19 a, A26,
   A27) listed; encoding-induced failures tagged as in §6 with witnesses.
5. `calls_guarantee` (G1–G7).
6. `restore10_2` table (A16), `stoppage_lists` (A17), `stopped_exit_only_check` (10.1; expected
   to fail only through `r_7_5_2_ground`, A19 b; stated with that exit as the SpecificText
   exception).
7. `entitled` table and the A22 class (calls by non-entitled roles behave like entitled ones).
8. **Coverage, module level**: every alphabet event fires some Core clause on an env-reachable
   path; `limitExceeded playOnWindow` is the expected exception (QP1-3 (a), D2 finding).
9. Exhaustive per-module search (`scripts/CallsSearch.lean`): slice ≈ 3.5·10⁴ × view 56 × ~420
   representative events, over env-reachable slices only. Classes: no-result, two-results,
   Meaningless, QP1-5 class, artefact A21.
10. `r_15_9_1` / `r_15_9_2` read 15.9's "the opposition gains or retains possession" as "the
    view's current offence ≠ caller's team": the current offence is a stand-in for "the
    opposition" gaining or retaining possession, noted in the Step B report.

All P1 failures are **candidates** (no global `start` yet, D7); nothing is written to
`GAPS.md` as a gap. A4 and A7 are provisional per PLAN §6 (remedies arrive at P7). Regression:
`scripts/regress.sh`, `lake build`, `scripts/coverage.sh` (which also verifies the §9 totals
after the rows are written).

---

## 8. Items for later phases

- Stop/continue sentences that Calls will own but whose guard needs another module's fact:
  13.12 ("play stops" after an accepted turnover and unknowing continuation; P3, Q17 event),
  13.4.3 (P7), 18.1.5 (whether "the call has no consequences" undoes a marking-violation stop;
  the "after the call" pass happens during dead play, same family as A1; P7), 19.2.3 (P6),
  20.3 / 20.4 (time-outs, via `checkPendingElsewhere` or a new Calls constructor; P6). Each
  is added as a Calls constructor (†) in that phase.
- Partial rows in §9 (marked "partial") get further targets appended by the named phase.
- P5 must reset Calls' slice at the start of a point (4.5.1): an accepted goal call leaves
  `stopped` with no check.
- 7.5 ("the opposing team may call the relevant violation. This must be called before the
  offence touches the disc"), owner P5: `entitled` grows a case for `violation falseStart` /
  `violation offside` (caller on the opposing team) and takes a P5 view field "offence has
  touched the pull", so the timing limit is checkable as part of the A22 class.
- 2.7 and 19.1.1 are entitlement rules on calls; `entitled` is extended when their modules
  arrive.

---

## 9. COVERAGE.md entries moved off UNMAPPED in P1

Prefixes: `C.` = `UltimateLEAN.Play.Calls.`, `K.` = `UltimateLEAN.Play.Calls.Core.`
(constructors), `E.` = `UltimateLEAN.Play.Event.`, `P.` = `UltimateLEAN.Play.`. Step B writes
the fully-qualified names. "partial" = the named later phase appends targets to the same row.

| Rule | Category | Target | Note |
|---|---|---|---|
| 1.3.10 | INPUT | `E.call` | whether a call is made is the caller's judgment |
| 1.7.4 | INPUT | `E.call` | call type `spirit`; stop via `K.r_16_1_attempt`; missing procedure A25 |
| 1.10 | INPUT | `E.respond` | who discusses; responses carry no responder |
| 1.10.1 | INPUT | `E.respond` | informing a team-mate precedes `retract` / `accept` |
| 1.10.2 | INPUT | `E.respond` | who may take part in the discussion |
| 1.11 | INPUT | `E.call`, `E.respond` | players make and resolve all calls |
| 1.12 | TRANSITION | `K.r_1_12` | |
| 1.12.1 | INPUT | `E.respond` | folded into `cannotAgree t` |
| 1.12.2 | INPUT | `E.respond` | folded into `cannotAgree t` |
| 7.5.2 | TRANSITION | `K.r_7_5_2_ground` | partial: brick restart P5; stop at the call is `K.r_16_1_call` |
| 10.1 | TRANSITION | `K.r_10_5_discIn`, `K.r_10_6_1_1`, `K.r_10_6_1_2`, `K.r_10_6_2` | plus theorem `stopped_exit_only_check` |
| 10.2 | TYPE/CONST | `C.restore10_2` | |
| 10.2.1 | TYPE/CONST | `C.restore10_2` | |
| 10.2.2 | TYPE/CONST | `C.restore10_2` | |
| 10.2.2.1 | TYPE/CONST | `C.restore10_2` | |
| 10.2.2.2 | TYPE/CONST | `C.restore10_2` | |
| 10.2.2.3 | TYPE/CONST | `C.restore10_2` | |
| 10.2.3 | INPUT | `E.check` | `stationaryPositioned` judgment |
| 10.4 | TRANSITION | `K.r_10_4` | |
| 10.5 | TRANSITION | `K.r_10_5_warning`, `K.r_10_5_discIn` | |
| 10.6 | TRANSITION | `K.r_10_6_1_1`, `K.r_10_6_1_2`, `K.r_10_6_2` | |
| 10.6.1 | TRANSITION | `K.r_10_6_1_1`, `K.r_10_6_1_2` | |
| 10.6.1.1 | TRANSITION | `K.r_10_6_1_1` | |
| 10.6.1.2 | TRANSITION | `K.r_10_6_1_2` | |
| 10.6.2 | TRANSITION | `K.r_10_6_2` | |
| 13.2 | TRANSITION | `K.r_13_2_stop` | partial: turnover itself P3 |
| 13.3 | TRANSITION | `K.r_13_3_call`, `K.r_13_3_contest`, `K.r_13_3_unresolved` | |
| 14.2 | TRANSITION | `K.r_14_2_call`, `K.r_14_2_contest`, `K.r_14_2_retract` | |
| 15.1 | TYPE/CONST | `P.CallType.foul` | non-minor contact is a judgment |
| 15.2 | TRANSITION | `K.r_15_2` | category is `P.CallType.infraction` |
| 15.3 | TYPE/CONST | `P.CallType.violation` | |
| 15.4 | TYPE/CONST | `C.entitled` | no consequence stated (A22) |
| 15.5 | TYPE/CONST | `C.entitled` | |
| 15.5.1 | TYPE/CONST | `C.entitled` | |
| 15.6 | TYPE/CONST | `C.entitled` | |
| 15.7 | TRANSITION | `K.r_15_7` | first sentence's stop is `K.r_16_1_call` |
| 15.8 | INPUT | `E.respond` | via `incorrect t` |
| 15.9 | INPUT | `E.respond` | `incorrect t` |
| 15.9.1 | TRANSITION | `K.r_15_9_1` | |
| 15.9.2 | TRANSITION | `K.r_15_9_2` | |
| 15.10 | TRANSITION | `K.r_15_10` | |
| 15.11 | TRANSITION | `K.r_15_11` | partial: count P2 |
| 15.13 | EXCLUDED | | refers to the WFDF Hand Signals, absent from `refs/` (S7); manner of communicating, no state |
| 16.1 | TRANSITION | `K.r_16_1_call`, `K.r_16_1_attempt` | |
| 16.2 | TRANSITION | `K.r_16_2_1`, `K.r_16_2_2`, `K.r_16_2_3_called`, `K.r_16_2_3_occurs` | |
| 16.2.1 | TRANSITION | `K.r_16_2_1` | |
| 16.2.2 | TRANSITION | `K.r_16_2_2` | |
| 16.2.3 | TRANSITION | `K.r_16_2_3_called`, `K.r_16_2_3_occurs` | |
| 16.2.4 | TRANSITION | `K.r_16_2_4_1`, `K.r_16_2_4_2` | |
| 16.2.4.1 | TRANSITION | `K.r_16_2_4_1`, `K.r_16_2_4_1_late`, `K.r_16_2_4_1_playOn` | |
| 16.2.4.2 | TRANSITION | `K.r_16_2_4_2`, `K.r_16_2_4_2_late` | |
| 16.2.4.2.1 | TRANSITION | `K.r_16_2_4_2_1` | |
| 16.3 | TRANSITION | `K.r_16_3_1`, `K.r_16_3_2` | "not superseded" lives in the Calls Textual layer |
| 16.3.1 | TRANSITION | `K.r_16_3_1` | |
| 16.3.2 | TRANSITION | `K.r_16_3_2` | |
| 17.6.1.3 | TRANSITION | `K.r_17_6_1_3` | partial: stall reset P2 |
| 18.1.2 | TRANSITION | `K.r_18_1_2`, `K.r_18_1_2_contactReading` | |
| 18.1.4 | TRANSITION | `K.r_18_1_4` | |
| 18.1.4.1 | INPUT | `E.call` | `MVGround.notCorrected` |
| 18.1.4.2 | INPUT | `E.call` | `MVGround.noCount` |
| 18.1.4.3 | INPUT | `E.call` | `MVGround.egregious` |
| 18.1.4.4 | INPUT | `E.call` | `MVGround.pattern` |
| 18.2.5 | TRANSITION | `K.r_18_2_5` | sub-clauses 18.2.5.1–.3 stay UNMAPPED (P2/P7) |
| 18.2.6 | TRANSITION | `K.r_18_2_6` | partial: remedy P7 |
| 18.2.7 | TRANSITION | `K.r_18_2_7` | |
| 18.2.8 | TRANSITION | `K.r_18_2_8` | |
| 19.1.6 | TRANSITION | `K.r_19_1_6`, `K.r_19_1_6_end` | partial: "completion or turnover stands" P6 |
| 19.2.1 | TRANSITION | `K.r_19_2_1` | 19.2.1.1/.2 stay UNMAPPED (P6) |

Optional extras: `Def:Call` TYPE/CONST `P.CallType`; `Def:Stoppage of play` TYPE/CONST
`C.stoppageOfPlayDef`; `Def:Affect the play` INPUT `E.claimAffected`, `E.respond`;
`Def:Spirit Stoppage` INPUT `E.call`.

**Counts (numbered clauses): 68 rows.** TRANSITION 40, TYPE/CONST 12, INPUT 15, META 0,
EXCLUDED 1. Plus 4 optional `Def:` rows.

Left UNMAPPED in the scope sections, with owner: 1.5.1 and other Section-1 principles (P10),
1.2.1 (P9), 10.3 (P6), 10.7–10.7.5 (P7), 13.2.x, 13.12 (P3), 15.1.1, 15.12 (P7), 15.9.3 (P2).
