# P1 Step A: Calls module (proposal, no Lean)

Scope (PLAN.md §6, row P1): Calls, from sections 15, 16, 10, 1.12, 13.3, 14.2 (call part),
and the Definitions "Call" and "Stoppage of play". Remedies are abstract: Calls says *that* a
call was accepted / contested / retracted / ... and gives only the generic disc directive
that sections 1, 15 and 16 themselves state. The kind-specific remedies (17, 18, 10.7.5) are
P7.

All quotations are from `refs/WFDF-Rules-of-Ultimate-2025-2028.pdf` (checked against a
fresh `pdftotext -layout` extraction). Every rule number cited below was found in that
file.

**Open questions.** Three points are interpretive and change types; they are written to
`QUESTIONS.md` (QP1-1 to QP1-3) and are **not chosen** here. Where they matter, this
proposal lists the options and marks the affected constructors "depends on QP1-n". QP1-4
to QP1-6 in `QUESTIONS.md` are confirmations or design questions that do not block P1.

---

## 1. Clause list

Legend for the last column:
- **C** = Core constructor in the Calls module (name given);
- **S** = static (a type or a vocabulary item, no transition);
- **J** = judgment, becomes an event parameter or the occurrence of an event;
- **D(Pn)** = deferred to phase n (another module's clause, or needs kind-level detail);
- **T** = transcribed as a checked property / pure function, not a transition;
- **O** = out of scope.

### 1.1 Section 15 (Calling Fouls, Infractions and Violations)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 1 | 15.1 | Non-minor contact between opposing players in breach of the rules is a foul. | S (category `foul`); the kind decision is J |
| 2 | 15.1.1 | Intentionally initiated minor contact is a breach, treated as a violation, not a foul. | D(P7) (kind → category mapping) |
| 3 | 15.2 (sentence 1) | A Marking or Travel breach is an infraction. | S (category `infraction`) |
| 4 | 15.2 (sentence 2) | "Infractions do not stop play." | **C `r_15_2`** |
| 5 | 15.3 | Every other breach is a violation. | S (category `violation`) |
| 6 | 15.4 | Only the player fouled may claim a foul, by calling "Foul". | D(P7) + S: the caller's role is recorded; see A22 |
| 7 | 15.5 | In general only the thrower may claim an infraction. | D(P7) (needs the infraction kind) |
| 8 | 15.5.1 | Any offensive player may call a double team; any defensive player may call a travel. | D(P7) (kind) |
| 9 | 15.6 | Any opposing player may claim a violation, unless the particular rule says otherwise. | D(P7) (kind); see A22 |
| 10 | 15.7 (sentence 1) | When a stopping foul/violation call is made, players must stop play and should echo calls. | covered by `r_16_1_call` (same effect: play stops); the echo is an obligation with no state |
| 11 | 15.7 (sentence 2) | A stop for discussion without any call is deemed a call made when the discussion started. | **C `r_15_7`** (event `discuss`) |
| 12 | 15.8 | Calls must be made immediately after the breach is recognised. | J: its only consequence is through 15.9 ("not making the call immediately"), i.e. the response `incorrect` |
| 13 | 15.9 (head) | A stoppage initiated incorrectly (mishearing, not knowing the rules, not immediate). | J: the response `incorrect` |
| 14 | 15.9.1 | If the opposition gains or retains possession, any subsequent play stands. | **C `r_15_9_1`** |
| 15 | 15.9.2 | Otherwise the disc returns to the last non-disputed thrower, unless 16.3 applies. | **C `r_15_9_2`** |
| 16 | 15.9.3 | Stall count resumes as if an accepted breach by the initiator. | D(P2) (StallCount owns it, PLAN §2.3); Calls outputs the initiator's side |
| 17 | 15.10 | The player against whom a foul/infraction/violation is called may call "Contest". | **C `r_15_10`** (depends on QP1-1) |
| 18 | 15.11 | A caller may retract ("Retracted"); play resumes as if an accepted breach by that player. | **C `r_15_11`**; the count part is D(P2) |
| 19 | 15.12 | Multiple breaches on the same play are resolved latest first. | D(P7) (needs two slots, decision Q5) |
| 20 | 15.13 | Hand signals. | O (appendix absent) |

### 1.2 Section 16 (Continuation after a Call)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 21 | 16.1 (foul / violation) | When a foul or violation call is made, play stops immediately and no turnover is possible (unless 15.9, 16.2, 16.3). | **C `r_16_1_call`** |
| 22 | 16.1 (attempt to stop) | "or a player attempts to stop play in any way": play stops immediately. | **C `r_16_1_attempt`** (categories `injury`, `technical`; see A18, A20) |
| 23 | 16.2.1 | Foul/violation called against the thrower and the thrower attempts a pass: play continues until possession. | **C `r_16_2_1`** (on the `pass` event; see A1 and QP1-4) |
| 24 | 16.2.2 | Foul/violation called by the thrower during the act of throwing: play continues. | **C `r_16_2_2`** |
| 25 | 16.2.3 (called) | Foul/violation called when the disc is in the air: play continues. | **C `r_16_2_3_called`** |
| 26 | 16.2.3 (occurs) | Foul/violation that occurs when the disc is in the air (called later): play continues until possession. | **C `r_16_2_3_occurs`** |
| 27 | 16.2.4.1 | Calling team gains or retains possession as a result of the pass: the play stands. | **C `r_16_2_4_1`** (on possession) and **C `r_16_2_4_1_late`** (late 16.2.3 call after possession); depends on QP1-2 |
| 28 | 16.2.4.1 (play on) | Play continues without a stoppage if the caller calls "Play on" as soon as possible. | **C `r_16_2_4_1_playOn`**; the no-play-on case depends on QP1-3 |
| 29 | 16.2.4.2 | Calling team does not gain or retain possession: play must be stopped. | **C `r_16_2_4_2`** and **C `r_16_2_4_2_late`** |
| 30 | 16.2.4.2.1 | If the calling team believes possession was affected, the disc returns to the thrower for a check (unless the specific rule says otherwise). | **C `r_16_2_4_2_1`** (event `claimAffected`) |
| 31 | 16.3 (head) | Regardless of when a call is made, if the involved players of both teams agree the event or call did not affect the outcome, the play stands; not superseded by any other rule. | J (the response `noEffect`) + the precedence note in §6 |
| 32 | 16.3.1 | If the play resulted in a goal, the goal stands. | **C `r_16_3_1`** |
| 33 | 16.3.2 | Otherwise the affected players may make up positional disadvantage and restart play with a check. | **C `r_16_3_2`** |

### 1.3 Section 10 (The Check)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 34 | 10.1 (sentence 1) | Whenever play stops for a foul, violation, contested turnover, specified turnover, contested goal, stoppage, discussion, or after a time-out, play restarts as quickly as possible with a check. | T: property "a Calls stoppage is left only by a check clause" (`stopped_exit_only_check`); the list is compared with the Definitions in A17 |
| 35 | 10.1 (sentence 2) | The check may only be delayed for the discussion of a call. | T (obligation, no state); used for A13 |
| 36 | 10.2 / 10.2.1 / 10.2.2 / 10.2.2.1 / 10.2.2.2 / 10.2.2.3 / 10.2.3 | Player positions after a call: at the call (no pass thrown); at release-or-call (disc back to thrower); at possession-or-ground (play stands); at the breach (other player gains possession after accepted breach); stay stationary until the check. | T: pure function `restore10_2` from (pass involved, directive) to the list of applicable sub-clauses, plus a coverage/overlap table (A16). Positions are not state (decision Q7). |
| 37 | 10.3 | A player may briefly extend a stoppage to fix equipment. | D(P6) (Stoppages) |
| 38 | 10.4 | Before the check, the checker and the nearest opponent verify their own team-mates are ready and positioned. | **C `r_10_4`** (event `verify side`) |
| 39 | 10.5 (warning) | Unnecessary delay in checking in: the opposition may warn ("Delay of Game"). | **C `r_10_5_warning`** |
| 40 | 10.5 (disc in) | If the delay continues, the warning team may check in by "Disc In" without verification, only if all stationary and positioned. | **C `r_10_5_discIn`** |
| 41 | 10.6.1.1 | Thrower has the disc, defender within reach: the defender touches the disc. | **C `r_10_6_1_1`** |
| 42 | 10.6.1.2 | Thrower has the disc, no defender within reach: the thrower touches the disc to the ground, may call "Disc In". | **C `r_10_6_1_2`** |
| 43 | 10.6.2 | Disc on the ground: the nearest defender calls "Disc In". | **C `r_10_6_2`** |
| 44 | 10.7–10.7.4 | A player may call a violation regarding the check (pass without proper check, no verification, moving, wrong position). | D(P7) (kind `checkViolation`); 10.7.1 is used for A14 |
| 45 | 10.7.5 | After this violation any pass does not count; possession reverts to the thrower (unless 16.3). | D(P7) (remedy) |

### 1.4 Sections 1, 13, 14 and Definitions

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 46 | 1.3.10, 1.10, 1.10.1, 1.10.2, 1.11 | Only call significant breaches; who discusses; players resolve all calls. | J (whether a call or response happens at all) |
| 47 | 1.12 / 1.12.1 / 1.12.2 | If after discussion players cannot agree, or it is not clear what occurred or would most likely have occurred, the disc returns to the last non-disputed thrower. | **C `r_1_12`** (response `cannotAgree t`, t ∈ {current, previous}, decision Q3) |
| 48 | 1.2.1 | Captains' override. | O (decision Q12) |
| 49 | 1.7.4 | Spirit Stoppage. | O (decision Q11) |
| 50 | 13.2 (head) | The 13.2 turnovers result "in a stoppage of play". | **C `r_13_3_call_13_2`** (stop effect of a 13.2 turnover call; shared clause †, Calls owns the stop status) |
| 51 | 13.3 (sentence 1) | A player who determines a turnover occurred must make the appropriate call immediately. | **C `r_13_3_call_13_1`** (a 13.1 turnover call: no stop stated) |
| 52 | 13.3 (sentence 2) | If the opposition disagrees they may call "contest" and play must stop. | **C `r_13_3_contest`** |
| 53 | 13.3 (sentence 3) | If after discussion players cannot agree or it is unclear, the disc returns to the last non-disputed thrower. | **C `r_13_3_unresolved`** |
| 54 | 14.2 (sentence 1) | A player who believes a goal was scored may call "goal" and play stops. | **C `r_14_2_call`** ("believes" is J) |
| 55 | 14.2 (sentence 2, contested) | After a contested goal call play restarts with a check; the call is deemed made when the player established possession. | **C `r_14_2_contest`** |
| 56 | 14.2 (sentence 2, retracted) | The same after a retracted goal call. | **C `r_14_2_retract`** |
| 57 | Definitions "Call" | A call states that a foul, infraction, violation, turnover or injury occurred; usable terms include Foul, Travel, marking names, Violation, turnover names, Technical, Injury. | S (`CallCategory`); A18 |
| 58 | Definitions "Stoppage of play" | Any halting due to a foul, violation, discussion, contested call, injury or time-out, that requires a check to restart. | T: predicate `stoppageOfPlayDef`, compared with 10.1 (A17) |
| 59 | Definitions "Affect the play" | Meaningfully different outcome had the breach or call not occurred. | J (`claimAffected`, `noEffect`) |
| 60 | (decision Q4) | Acceptance is an explicit response. Text uses "accepted" in 9.5.1, 9.5.2, 13.2.1, 13.12, 17.2.2, 17.3.2, 17.8.2, 17.9.1, 18.2.5 without defining an act of acceptance. | **C `q4_accept`** (not a rule clause; named after the decision, with the citing rules in its comment) |

**Count.** 60 items listed. **35 Core constructors** (34 rule-clause constructors plus
`q4_accept`; several clauses are split by trigger, e.g. 16.2.4.1 into three),
before the answers to QP1-1 to QP1-3. QP1-3 may add one constructor
(`r_16_2_4_1_noPlayOn`); QP1-1 may add contested-status variants of the response
constructors (no new clause numbers).

Not found in the PDF / not in this edition: nothing in the scope was missing. "Specified
turnover" (10.1) is not defined anywhere in the PDF (A17).

---

## 2. Flagged ambiguities and candidate gaps

None of these is logged in `GAPS.md` yet. Each becomes a gap only with a witness path from
the global `start`, which needs modules that do not exist yet; the "witness" column says
where it can first appear. "Module" means a module-level witness (§5) is planned in P1.

| ID | Rules | Type (candidate) | Situation and text | Witness |
|---|---|---|---|---|
| A1 | 16.1, 16.2.1, 8.1.3, 8.3 | contradiction | A foul is called against the thrower; 16.1: "play stops immediately"; the 16.2.1 exception applies only if "the thrower attempts a pass" later. In between play is dead (8.1.3) and 8.3 says "The thrower may not transfer possession of the disc during dead play". | module (P1: stop then `pass`); global P3 |
| A2 | 16.2, 19.1.6 | ambiguous wording | 16.2: "play continues until possession has been established"; 19.1.6 adds "or the disc hits the ground". After an incomplete pass under 16.2, the call is resolved only at the pick-up. | module |
| A3 | 16.2.4.1 | missing case | "Play can continue without a stoppage if ... “Play on” ... as soon as possible": the text never says that play stops if no play-on is called. | QP1-3 |
| A4 | 16.2.4.2, 16.2.4.2.1 | missing case (provisional, P7) | The calling team does not gain possession and does not believe possession was affected: play is stopped, no outcome stated. | module (directive `none`); confirmed or closed at P7 |
| A5 | 16.2.3, 16.2.4, Definitions "Pull" | missing case | A foul or violation is called while the pull is in the air: 16.2.3 applies ("when the disc is in the air"), but 16.2.4 is about possession "as a result of the pass" and "The pull is not considered a legal pass". Also 7.5.2 (offside call: let the disc hit the ground). | module (view `inAir pull`); global P5 |
| A6 | 16.3.2, 15.2 | contradiction | An infraction (no stop, 15.2) is called and both teams agree it had no effect: 16.3.2 says "restart play with a check" although play never stopped. | module |
| A7 | 15.11, 14.2, Definitions "Call" | ambiguous wording | "Play resumes as if an accepted breach has been caused by that player" applies to "any call", including goal, turnover, injury and technical calls, which are not breaches. A retracted goal call: 15.11 (as-if offensive breach) vs 14.2 (restart with a check). | module (both clauses fire on `retract` of a goal call) |
| A8 | 15.7, 15.9, 15.11 | missing case (weak) | A discussion stoppage is a "deemed" call with no caller: who "initiated the stoppage" (15.9) or can retract it (15.11)? | module |
| A9 | 15.10, 13.3, 1.12, 9.5.3, 17.2.2, 17.5.3 | ambiguous wording | Is "contested" an outcome (9.5.3 "After a contested stall-out", 17.2.2 "If the foul is contested, the disc is returned to the thrower") or the start of a discussion that must end in agreement or 1.12? | QP1-1 |
| A10 | 16.2.4.1, Q4 | ambiguous wording | After "the play stands", does the call still need accepting or contesting? | QP1-2 |
| A11 | 14.2, 15.10, 13.3 | missing case (reading note) | Nobody is named as entitled to contest a goal call (15.10 covers foul/infraction/violation, 13.3 turnovers). Responses carry no responder in P1 (§3.3), so this stays a reading note. | reading only |
| A12 | 10.4, 10.5, 10.6.1.1 | ambiguous wording | "the person checking the disc in" is not identified when the thrower holds the disc and a defender must touch it; so "the opposition" who may warn under 10.5 is unclear. | reading only (the warning side is a free parameter) |
| A13 | 10.1, 10.6, Q4 | missing case | A check while a call has had no response: nothing says what happens to the call. (Decision Q4's reading (b), "no contest before the check", is the observation logged under Q4.) | module |
| A14 | 10.7.1, 10.7.5, 8.1.3 | missing case | A pass is thrown after a stoppage without a check (10.7.1) and no violation is called: is play live? 10.7.5 covers only the case where the violation is called. | module; global P3 |
| A15 | 10.6, 10.7.1 | missing case (frames cover) | A check by the wrong method (thrower touches the disc to the ground although a defender is within reach): not a check per 10.6; no status stated. | module |
| A16 | 10.2.2.1, 1.12, 15.9.2, 14.2 | missing case / ambiguous | 10.2.2.1 says "if the disc is returned to the thrower"; 1.12 / 15.9.2 return it to the "last non-disputed thrower", who may be the previous thrower. 10.2.1 vs 10.2.2 for a goal call "deemed to have been made when the player established possession". | module (`restore10_2` table) |
| A17 | 10.1, Definitions "Stoppage of play" | observation | 10.1 lists "specified turnover" (undefined) and "contested goal"; the Definition lists "contested call", "injury", "time-out" and omits technical stoppages and 13.2 turnovers. 10.1's generic "stoppage" makes 10.1 a superset, so likely no gap. | T (`decide` on the two predicates) |
| A18 | Definitions "Call", 14.2, 19.2.1 | ambiguous wording (weak) | The defining sentence of "Call" ("foul, infraction, violation, turnover or injury") omits goal and technical; the term list includes "Technical" but not "goal", while 14.2 says "call “goal”". Matters for whether 15.9 / 15.11 apply to them. | reading; module via A7 |
| A19 | 16.1, 19.1.6, 7.5.2 | contradiction | 16.1's exceptions are "15.9, 16.2, and 16.3" only; 19.1.6 (injury called with the disc in the air: "play continues") and 7.5.2 (offside: "let the disc hit the ground") are not among them. | global P6 / P5 (specificity layers) |
| A20 | 16.1, 19.2.1, 19.2.3 | ambiguous wording | 19.2.1: technical stoppage "Play must stop immediately"; 19.2.3 then speaks of "a technical stoppage called while the disc is in the air" and a "completion or turnover" that stands. | global P6 |
| A21 | 15.12, Q5 | artefact (not a gap) | A second call while the slot is full has no clause in P1 (one slot, decision Q5). Reported as an artefact class, never as a gap. | — |
| A22 | 15.4, 15.6, 15.9, 16.1 | missing case | Who-may-call rules ("Only the player fouled", "Any opposing player") state no consequence for a call by someone else; 16.1 stops play for any foul or violation call; 15.9 ("not knowing the rules") may cover it. | D(P7) (needs kind and against-player) |
| A23 | 1.12, 15.2 | missing case (weak) | Players cannot agree about an infraction (play not stopped): the disc "must be returned" while play is running; 1.12 does not say play stops or needs a check. | module |

---

## 3. Types

### 3.1 State slice `CallsSlice` (all fields bounded)

```
PlayStatus  := clear          -- no stoppage caused by a call
             | continuing     -- 16.2: play continues until possession is established
             | awaitPlayOn    -- 16.2.4.1: the play stands; a "Play on" may follow
             | stopped        -- a call or discussion stopped play; left only by a check
SlotStatus  := open | contested            -- the contested value depends on QP1-1
CallCategory := foul | infraction | violation | turnover (stoppage : Bool)
              | goal | injury | technical | discussion            -- 9 values
PendingCall := { cat           : CallCategory
               , callerTeam    : Option Team      -- none only for `discussion` (15.7)
               , againstThrower : Bool            -- for 16.2.1
               , status        : SlotStatus
               , passInvolved  : Bool             -- a pass was in the air at/after the call (10.2.1 vs 10.2.2)
               , after16242    : Bool }           -- play was stopped by 16.2.4.2 (gate for 16.2.4.2.1)
CallsSlice  := { status     : PlayStatus
               , slot       : Option PendingCall   -- one slot (decision Q5)
               , verifiedO  : Bool                 -- 10.4, offence verified
               , verifiedD  : Bool                 -- 10.4, defence verified
               , warnedBy   : Option Team }        -- 10.5 delay-of-game warning
```

- `turnover (stoppage : Bool)`: `true` for the 13.2 kinds (their heading says "results in
  a stoppage of play"), `false` for 13.1. The kind is decided upstream of the call
  (Possession in P3 checks consistency through its Assume); P1 takes it as an input.
- `callerTeam` is absolute (`Team`) so that a pending call survives a change of offence
  during a 16.2 continuation (an interception). Events give the caller as a `Role`
  (relative); Calls converts with the view's offence team.
- No restore point is stored: 10.2's sub-clauses depend on positions, which are not state
  (Q7). The applicable 10.2 sub-clause is computed by the pure function `restore10_2`
  (§1.3 item 36) from `passInvolved` and the directive.
- No return target is stored: "last non-disputed thrower" ∈ {current, previous} (Q3) is a
  parameter of the response, because what is disputed is a judgment.
- Raw size: 4 × (1 + 9·3·2·2·2·2 = 433) × 2 × 2 × 3 = 20,784.

Initial value `Calls.init`: `clear`, no slot, both verified flags false, no warning.

### 3.2 View `CallsView` (read-only, from other modules' pre-state)

```
DiscView := notInPlay           -- before the pull is released / after a goal (StartOfPlay)
          | held                -- the thrower has possession
          | inAir (pull : Bool) -- a pass (false) or the pull (true) is in the air
          | caught (by : Side)  -- caught, possession not yet established; 12.3 already applied by Possession
          | onGround            -- the disc is on the ground, not in possession
CallsView := { disc : DiscView
             , offence : Team                 -- team in possession (Definitions "Possession of the disc", last sentence)
             , checkPendingElsewhere : Bool   -- another module requires a check (time-out 20.3, 13.6, 17.2.2, ...)
             , goalScored : Bool }            -- for 16.3.1
```
Size 7 × 2 × 2 × 2 = 56. In P1 no module owns these fields yet, so the view is a **free
environment**: every value is allowed at every step. P3 (Possession), P4 (Field), P5
(StartOfPlay) and P6 (Stoppages) take over the fields and must prove their Guarantees imply
`Assume_Calls` (§4).

### 3.3 Events (Calls' part of the global event type)

| Event | Parameters | Count |
|---|---|---|
| `call cat caller againstThrower timing` | `cat : CalledCategory` (the 8 categories other than `discussion`), `caller : Role`, `againstThrower : Bool`, `timing : plain \| duringThrow \| breachInAir` | 8·4·2·3 = 192 |
| `discuss` | stop for discussion without a call (15.7) | 1 |
| `respond r` | `r : accept \| contest \| retract \| noEffect \| incorrect t \| cannotAgree t`, `t : current \| previous` | 7 |
| `claimAffected` | the calling team believes possession was affected (16.2.4.2.1) | 1 |
| `playOn` | 16.2.4.1 | 1 |
| `limitExceeded playOnWindow` | "as soon as possible" elapsed (decision Q8); its effect depends on QP1-3 | 1 |
| `verify side` | 10.4 | 2 |
| `delayWarning check by` | 10.5, `by : Side` (the 8.5 variant belongs to P3) | 2 |
| `check act withinReach` | `act : defenderTouch \| throwerGroundTouch \| groundDiscIn \| warnedDiscIn (stationaryPositioned : Bool)`, `withinReach : Bool` (judgment, 10.6.1) | 5·2 = 10 |
| `pass` | the thrower releases a pass (shared with P3) | 1 |
| `possessionEstablished` | (shared with P3) | 1 |
| `pickUp` | (shared with P3; establishes possession by Definitions "Possession of the disc") | 1 |

About 220 events. Changes from PLAN §3.3, for review:
- PLAN's `respond (res) (affected : Bool)` is split: `respond r` and a separate
  `claimAffected`. With the flag on `respond`, 16.2.4.2.1 and the response clause would fire
  on the same event and give two different results for clauses that do not conflict.
- `call` takes `caller : Role` instead of `caller : Side`: 16.2.1 and 16.2.2 need "against
  the thrower" and "by the thrower" (decision Q13, roles). The side is derived from the role.
- `timing` replaces `duringThrow : Bool` to also carry 16.2.3's "or occurs when the disc is
  in the air".
- Responses carry no responder (as in PLAN). Consequence: 15.10's "the player against whom",
  13.3's "the opposition" and 15.11's "a player making any call" are not checked (A11).

### 3.4 Output signal `CallOutcome` (to every later module)

```
Directive := none                         -- generic text gives no disc outcome (remedy tier decides)
           | playStands                   -- 15.9.1, 16.2.4.1, 16.3
           | goalStands                   -- 16.3.1
           | returnToThrower              -- 16.2.4.2.1
           | returnToLastNonDisputed (t)  -- 1.12, 13.3, 15.9.2
Resolution' := accepted | contested | retracted | noEffect | incorrect | unresolved
CallOutcome := quiet
             | made (cat) (callerSide : Option Side) (stops : Bool)
             | continues                                    -- 16.2 started
             | possessionResult (stands : Bool)             -- 16.2.4.1 (true) / 16.2.4.2 (false)
             | playOn
             | resolved (cat) (callerSide : Option Side) (res : Resolution') (d : Directive)
             | directive (d : Directive)                    -- 16.2.4.2.1 on `claimAffected`
             | checkedIn (verifiedBoth : Bool)              -- for 10.7.2 in P7
```
`callerSide` is relative to the pre-state offence, so later modules need no team
conversion. `Resolution'` is the PLAN §3.1 `Resolution` type (accepted, contested,
retracted, noEffect, incorrect, unresolved). Finite with `DecidableEq`; `Quiet` is `quiet`.
The kind-specific remedy of a resolved call is not in this signal; at P7 Infractions reads
`resolved` together with its own kind slot.

### 3.5 Alphabet

Calls' alphabet is exactly the events of §3.3: `call`, `discuss`, `respond`,
`claimAffected`, `playOn`, `limitExceeded playOnWindow`, `verify`, `delayWarning check`,
`check`, `pass`, `possessionEstablished`, `pickUp`. Every constructor in §1 fires only on
these (`alphabet_sound`). Events outside it (`utter`, `markerLeaves`, `catch`, `discDown`,
`timeOut`, ...) leave the slice unchanged in `alphabet` and `full` modes.

`discDown` is deliberately **not** in the alphabet: no clause in scope mentions the disc
hitting the ground (A2). `catch` is not either: 16.2 speaks of possession, not of a catch.

Because the alphabet is per event, `pass`, `possessionEstablished` and `pickUp` are in it
although Calls has clauses for them only when a call is pending. In `alphabet` mode, every
ordinary pass with no call pending is therefore a module-level "no result". This is not a
rule gap: it is the class "physical event, no Calls situation", covered by the situational
frame. How to report it is QP1-5 (non-blocking).

---

## 4. Constructor guards and effects (summary)

Unmentioned fields are copied. A clause's status effect comes only from the clause's own
text; where the text says nothing about stopping, the status is copied.

| Constructor | Event | Guard (pre-state, view) | Effect | Output |
|---|---|---|---|---|
| `r_16_1_call` | `call foul/violation` | slot none | stopped; slot open, passInvolved := disc ∈ {inAir, caught} | `made · · true` |
| `r_16_1_attempt` | `call injury/technical` | slot none | stopped; slot open | `made · · true` |
| `r_15_2` | `call infraction` | slot none | status copied; slot open | `made · · false` |
| `r_13_3_call_13_1` | `call (turnover false)` | slot none | status copied; slot open | `made · · false` |
| `r_13_3_call_13_2` | `call (turnover true)` | slot none | stopped; slot open | `made · · true` |
| `r_14_2_call` | `call goal` | slot none | stopped; slot open | `made · · true` |
| `r_15_7` | `discuss` | slot none | stopped; slot open, cat discussion, no caller | `made discussion none true` |
| `r_16_2_2` | `call foul/violation thrower _ duringThrow` | slot none, disc held | continuing; slot open, passInvolved | `continues` |
| `r_16_2_3_called` | `call foul/violation` | slot none, disc = inAir _ | continuing; slot open, passInvolved | `continues` |
| `r_16_2_3_occurs` | `call foul/violation _ _ breachInAir` | slot none, disc ∈ {inAir, caught, onGround} | continuing; passInvolved | `continues` |
| `r_16_2_1` | `pass` | stopped, slot open foul/violation, againstThrower, disc held | continuing; passInvolved | `continues` |
| `r_16_2_4_1` | `possessionEstablished` / `pickUp` | continuing, slot some, establishing team = callerTeam, the airborne disc was a pass | awaitPlayOn; slot per QP1-2 | `possessionResult true` |
| `r_16_2_4_1_late` | `call foul/violation _ _ breachInAir` | slot none, disc held, caller's team = offence | awaitPlayOn | `possessionResult true` |
| `r_16_2_4_1_playOn` | `playOn` | awaitPlayOn | clear | `playOn` |
| `r_16_2_4_2` | `possessionEstablished` / `pickUp` | continuing, slot some, establishing team ≠ callerTeam, a pass | stopped; after16242 | `possessionResult false` |
| `r_16_2_4_2_late` | `call foul/violation _ _ breachInAir` | slot none, disc held, caller's team ≠ offence | stopped; slot open, after16242 | `possessionResult false` |
| `r_16_2_4_2_1` | `claimAffected` | slot some, after16242 | copied | `directive returnToThrower` |
| `q4_accept` | `respond accept` | slot status ∈ R (QP1-1) | slot none | `resolved · · accepted none` |
| `r_15_10` | `respond contest` | slot open, cat ∈ {foul, infraction, violation} | slot contested (QP1-1) | `resolved · · contested none` |
| `r_13_3_contest` | `respond contest` | slot open, cat turnover | stopped; slot contested (QP1-1) | `resolved · · contested none` |
| `r_14_2_contest` | `respond contest` | slot open, cat goal | stopped; slot contested (QP1-1) | `resolved goal · contested none` |
| `r_15_11` | `respond retract` | slot status ∈ R, callerTeam some | slot none | `resolved · · retracted none` |
| `r_14_2_retract` | `respond retract` | slot cat goal, status ∈ R | stopped; slot none | `resolved goal · retracted none` |
| `r_16_3_1` | `respond noEffect` | slot some, goalScored | slot none | `resolved · · noEffect goalStands` |
| `r_16_3_2` | `respond noEffect` | slot some, ¬goalScored | stopped; slot none | `resolved · · noEffect playStands` |
| `r_15_9_1` | `respond (incorrect t)` | slot some, callerTeam some, offence ≠ callerTeam | slot none | `resolved · · incorrect playStands` |
| `r_15_9_2` | `respond (incorrect t)` | slot some, callerTeam some, offence = callerTeam | slot none | `resolved · · incorrect (returnToLastNonDisputed t)` |
| `r_1_12` | `respond (cannotAgree t)` | slot some | slot none | `resolved · · unresolved (returnToLastNonDisputed t)` |
| `r_13_3_unresolved` | `respond (cannotAgree t)` | slot cat turnover, status contested | slot none | same as `r_1_12` |
| `r_10_4` | `verify side` | stopped ∨ checkPendingElsewhere | that side's flag := true | quiet |
| `r_10_5_warning` | `delayWarning check by` | stopped ∨ checkPendingElsewhere | warnedBy := team of `by` | quiet |
| `r_10_5_discIn` | `check (warnedDiscIn true) _` | (stopped ∨ elsewhere), slot none, warnedBy = some | clear; flags reset | `checkedIn (both verified)` |
| `r_10_6_1_1` | `check defenderTouch true` | (stopped ∨ elsewhere), slot none, disc held | clear; flags reset | `checkedIn ·` |
| `r_10_6_1_2` | `check throwerGroundTouch false` | (stopped ∨ elsewhere), slot none, disc held | clear; flags reset | `checkedIn ·` |
| `r_10_6_2` | `check groundDiscIn _` | (stopped ∨ elsewhere), slot none, disc onGround | clear; flags reset | `checkedIn ·` |

Notes on guards:
- `slot none` on every `call` constructor is decision Q5 (one slot), not a rule; a call with a
  full slot is artefact class A21.
- The check constructors require `slot none` because, under decision Q4(a), an unanswered call
  is still open; the text does not say what a check does to it (A13). Whether a `contested`
  slot also blocks the check depends on QP1-1.
- `r_10_5_discIn`'s "warning team" condition: the `check` event has no actor parameter, so
  "the team that gave the warning" is read as "a warning was given". Whether the actor must be
  added to the event is noted for review; it adds 2× to the check events.
- In `r_16_2_4_1` / `r_16_2_4_2` the establishing team is: for `possessionEstablished`, the
  team of `caught (by)`; for `pickUp`, the view's `offence` (Definitions: "The team whose
  player is in possession or whose players may pick up the disc is considered the team in
  possession"). "As a result of the pass" is read from `passInvolved` and the view's
  `inAir pull`; when the airborne disc was the pull, neither fires (A5).
- `r_16_2_4_1` / `r_16_2_4_2` guard on "continuing", not on the slot's call still being
  there: a call retracted during the continuation leaves `continuing` with no slot, and then
  neither fires (a candidate the search will report, not a design choice).

---

## 5. Assume / Guarantee

Calls is first in the pipeline, so its input signal is `Unit`. Its assumption concerns the
view and the event only (the framework's `P : G → E → I → Prop`).

**`Assume_Calls g e`** (physical preconditions, each owned by a later module that must prove
it from its Guarantee/invariant):
- A-pass: `e = pass` → `view.disc = held` (P3);
- A-poss: `e = possessionEstablished` → `view.disc = caught _` (P3);
- A-pick: `e = pickUp` → `view.disc = onGround` (P3);
- A-goal: `view.goalScored` → `view.disc ≠ inAir _` (P4).

Events that are meaningless rather than physically impossible (a `respond` with no call
pending, `playOn` outside `awaitPlayOn`, `verify` / `check` when nothing is stopped, a
`claimAffected` without a 16.2.4.2 stop) are **not** excluded by `Assume`. They are listed
by a decidable predicate `Meaningless_Calls s v e`, which is reported as a separate class
and never as a gap. A theorem shows that on `Meaningless_Calls` inputs no Core clause fires
and the situational frame gives "unchanged".

**`Guarantee_Calls (s, v, e) (s', o)`** (decidable; edges into tier 2 and tier 3 are proved in
the phases that add those modules):
- G1: `o ≠ quiet` → `e ∈ alphabet`;
- G2: `o = checkedIn _` → `(s.status = stopped ∨ v.checkPendingElsewhere) ∧ s'.status = clear`;
- G3: `o = resolved c _ _ _` → `s.slot = some p ∧ p.cat = c ∧ s'.slot = none`, except a
  contest (slot kept as `contested`, depending on QP1-1);
- G4: `o = continues` → the slot's category ∈ {foul, violation};
- G5: `d = returnToLastNonDisputed _` only with `res ∈ {incorrect, unresolved}`;
- G6: `Inv_Calls s'` (below).

**`Inv_Calls s`** (candidate inductive invariant, checked by search before it is proved):
`status = awaitPlayOn → slot` per QP1-2; `slot = some p ∧ p.cat = discussion → p.callerTeam =
none`; `p.after16242 → status = stopped`; verified flags and `warnedBy` are reset whenever
`status = clear ∧ ¬ checkPendingElsewhere` is entered. Any conjunct that fails is reported
with its path.

---

## 6. Precedence inside the module

The only same-event overlaps that the text itself ranks are listed here. P1 proposes a small
`Textual` layer local to Calls (merged into the global `Clause` enum at P8); acyclicity by
`decide`.

| Pair (same event) | Layer | Quotation |
|---|---|---|
| `r_16_2_2`, `r_16_2_3_called`, `r_16_2_3_occurs`, `r_16_2_4_1_late`, `r_16_2_4_2_late` over `r_16_1_call` | Textual | 16.1: "play stops immediately and no turnover is possible (unless in situations specified in 15.9, 16.2, and 16.3)" |
| `r_14_2_retract` vs `r_15_11` on a retracted goal call | SpecificText candidate (14.2 is about goal calls only; 15.11 about "any call") | report the Core conflict (A7) and the verdict under each layer |
| `r_13_3_unresolved` vs `r_1_12` | none needed (same successor) | — |
| `r_15_9_2` "unless 16.3 applies" | Textual, but no overlap: `incorrect` and `noEffect` are different events (encoding separates them: noted as SpecificEncoding) | 15.9.2 |
| 16.3 "not superseded by any other rule" | Textual, no overlap in P1 | 16.3 |

Core determinism is expected to fail exactly on the first two rows; each verdict is reported
with the weakest layer that removes it.

---

## 7. Theorems and checks planned (Step B)

For `m ∈ {coreOnly, alphabet, full}`:
1. `calls_rules_iff`: `Calls.Step m v s e () s' o c ↔ (s', o, c) ∈ candidates m v s e`.
2. `calls_alphabet_sound` and `calls_mono` (frame-mode monotonicity, from P0).
3. **Module reachability** `ReachableEnv_Calls`: slices reachable from `Calls.init` with an
   arbitrary view at each step satisfying `Assume_Calls` (PLAN §4.1).
4. **Totality** `calls_total_on m` restricted to `¬ Meaningless_Calls`, or, where it fails, the
   list of failure classes, each with one module-level witness `runEnv path` + `decide`. Stated
   for all three modes, with the failures that `full` covers listed (A13, A14, A15, A21, A3
   depending on QP1-3, the QP1-5 class).
5. **Determinism** `calls_det_on m`: expected to fail in Core only on the §6 pairs; proved
   under the Textual layer, with the residue (if any) listed with witnesses.
6. `calls_guarantee`: `Guarantees` for G1–G6 (finite, `decide` on the signal; case analysis on
   constructors for the slice).
7. `restore10_2` table: by `decide`, every (passInvolved, directive, resolution) with zero or
   two or more applicable 10.2 sub-clauses (A16).
8. `stoppage_lists`: the difference between 10.1's list and the Definitions' "Stoppage of play"
   list, by `decide` (A17).
9. `stopped_exit_only_check`: from `stopped`, the only constructors that reach `clear` are the
   10.5 / 10.6 ones (10.1, sentence 1). (Any other way out found by search is a finding.)
10. **Coverage, module level**: every Calls alphabet event fires some Calls Core clause on an
    env-reachable path. An event without one (e.g. `limitExceeded playOnWindow` if QP1-3 adds no
    clause) is listed as a finding for D2.
11. Exhaustive per-module search (`scripts/CallsSearch.lean`, compiled, same `candidates`):
    slice ≈ 2.1·10⁴ × view 56 × events ≈ 220, over env-reachable slices only. Output classes:
    no-result, two-results, Meaningless, QP1-5 class, artefact A21.

**Witnesses.** In P1 every failure is a **candidate**: there is no global `start` yet, because
the view's owners (P3, P4, P5, P6) do not exist. Each candidate gets a module-level witness now
and a "global witness due in Pn" entry (column "Witness" in §2). Nothing is written to
`GAPS.md` as a gap in P1. The provisional ones that touch remedies (A4, A7) are marked
provisional per PLAN §6.

**Regression.** `scripts/regress.sh` and `lake build` as usual; no legacy file is touched. The
refinement map α (P2) will read `CallsSlice.status` for the legacy `stopped` phase.

---

## 8. Items for later phases (recorded so they are not lost)

- Kind-specific sentences that change the **stop status**, which Calls owns: 18.1.2 ("in which
  case play stops"), 18.1.4 (marking violation stops play), 18.2.6, 18.2.8, 17.6.1.3 ("play
  does not stop"), 7.5.2, 19.1.6, 19.2.1, 20.3, 20.4. They must be Calls-owned shared
  constructors (†) because no other module can write the status, but they need kind-level
  information that PLAN §2.3 puts in Infractions. Design question QP1-6.
- P5 must reset Calls' slice at the start of a point (4.5.1), since an accepted goal call
  leaves `stopped` and no check follows (14.2 asks for a check only after a contested or
  retracted goal call).
- 2.7 (obstruction "Violation", owned by Infractions) and 19.1.1 (who may call injury, owned by
  Stoppages) are entitlement rules on calls; like 15.4–15.6 they come with their modules.
