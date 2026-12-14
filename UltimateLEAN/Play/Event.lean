import UltimateLEAN.Play.CallTypes

/-!
# Events of the full play model (PLAN.md §3.3; proposal P1 §3.4)

Only the events of the modules built so far are present. Each later phase adds its own
events (and so its own alphabet). An event that no module handles would be a coverage finding
(decision D2), so no event is added before its module.

Every parameter is an input (CLAUDE.md, "Judgment calls are inputs").

This file contains no rules.
-/

namespace UltimateLEAN.Play

/-- When the call is made, relative to the breach (16.2.2, 16.2.3):
* `plain`: no timing claim;
* `duringThrow`: "called by the thrower during the act of throwing" (16.2.2);
* `breachInAir`: the breach "occurs when the disc is in the air" (16.2.3, second reading),
  whenever it is called. -/
inductive CallTiming
  | plain
  | duringThrow
  | breachInAir
  deriving DecidableEq, Repr

/-- "The last non-disputed thrower" (1.12, 13.3, 15.9.2) is the current or the previous
thrower (decision Q3). -/
inductive ThrowerRef
  | current
  | previous
  deriving DecidableEq, Repr

/-- Responses to a pending call (decisions Q4, QP1-1). Responses carry no responder (A11).
* `accept`: agree-accept (Q4: acceptance is an explicit response);
* `contest`: "Contest" (15.10, 13.3); opens discussion, it is not a resolution (QP1-1);
* `retract`: "Retracted" (15.11), or agree-retract after discussion;
* `noEffect`: the players involved agree that the event or call did not affect the outcome
  (16.3);
* `incorrect t`: the stoppage was initiated incorrectly (15.9);
* `cannotAgree t`: after discussion players cannot agree, or it is not clear (1.12, 13.3). -/
inductive Response
  | accept
  | contest
  | retract
  | noEffect
  | incorrect (t : ThrowerRef)
  | cannotAgree (t : ThrowerRef)
  deriving DecidableEq, Repr

/-- Time limits are input events (decision Q8). `playOnWindow`: "as soon as possible"
(16.2.4.1) has passed. -/
inductive LimitKind
  | playOnWindow
  /-- P5 (proposal P5 §3.4): 7.1.1 "Teams must prepare for the pull without unreasonable
  delay" has been breached (Q8: a time limit is an input event). -/
  | pullPrep
  /-- P6 (proposal P6 §1.2 row 11): 19.2.1.2 "A player who has an issue regarding an open or
  bleeding wound has seventy (70) seconds to effectively address the issue" has passed for the
  player in role `r` (Q8). -/
  | wound (r : Role)
  deriving DecidableEq, Repr

/-- P6 (proposal P6 §3.3): the injured (or wounded) player's choice. 19.1.2 "choose either to be
substituted, or to charge their own team with a time-out"; 19.1.3 "may choose to stay or to be
substituted"; 19.2.1.2 as 19.1.2. -/
inductive PlayerChoice
  | stay
  | sub
  | chargeTO
  deriving DecidableEq, Repr

/-- Kinds of delay warning. `check`: 10.5 ("Delay of Game"). P3 (proposal P3 E-P3-6):
`retrieval`: 8.5.2 "the defence may give a warning (“Delay of Game” ...)" for a breach of 8.5
or 8.5.1; `preStall`: 8.5.2 "... or using a pre-stall for breaches of 8.5.1" (one event per
pre-stall warning, Definitions "Pre-stall"). The breach itself (8.5, 8.5.1, including the
10 s / 20 s limits, Q8) is the judgment of the warning giver, carried by the event. -/
inductive DelayKind
  | check
  | retrieval
  | preStall
  deriving DecidableEq, Repr

/-- Who catches the disc (12.1, 12.3): an offensive player, a defensive player, or offensive
and defensive players simultaneously ("If offensive and defensive players catch the disc
simultaneously", 12.3). Relative to the team in possession (Q6, Q13). -/
inductive Catcher
  | offence
  | defence
  | both
  deriving DecidableEq, Repr

/-- How the disc is checked in (10.5, 10.6):
* `defenderTouch`: "the defender must touch the disc" (10.6.1.1);
* `throwerGroundTouch`: "the thrower must touch the disc to the ground" (10.6.1.2);
* `groundDiscIn`: "the defender nearest to the disc must call “Disc In”" (10.6.2);
* `warnedDiscIn sp`: the warning team calls "Disc In" (10.5); `sp` is the judgment "the team
  checking the disc in are all stationary, and positioned as per 10.2" (10.5, 10.2.3). -/
inductive CheckAct
  | defenderTouch
  | throwerGroundTouch
  | groundDiscIn
  | warnedDiscIn (stationaryPositioned : Bool)
  deriving DecidableEq, Repr

/-- Events (1,207 values since P6; 1,144 in P5; 1,139 in P4; 1,098 before P4).
* `call t caller againstThrower timing`: a call of type `t` by a player in role `caller`;
  `againstThrower` says whether it is called against the thrower (16.2.1);
* `discuss`: play stops for a discussion without any call (15.7);
* `respond r`: a response to the pending call;
* `claimAffected`: the calling team believes possession has been affected (16.2.4.2.1);
* `playOn`: the caller calls "Play on" (16.2.4.1);
* `limitExceeded k`: a time limit has passed (Q8);
* `verify side`: that side's verifier confirms its team-mates are ready and positioned (10.4);
* `delayWarning k giver`: a delay warning given by `giver` (10.5);
* `check act withinReach`: a check, with the judgment "a defender within reach" (10.6.1);
* `pass`, `possessionEstablished newMarker`, `pickUp`, `discDown z`: physical events shared
  with Possession (P3) and Field (P4); `z` and `newMarker` are ignored by Calls. `newMarker`
  (P2, encoding choice E-1): when a receiver establishes possession, a different defender
  becomes the marker (9.4); it mirrors the legacy `completeNewMarker | completeSameMarker`;
* StallCount (P2, proposal P2 §3.7): `utter` (9.1); `markerLeaves` / `markerReturns` (9.4,
  9.3.2); `markerSwitch`: a different player becomes the marker (9.4); `substitute r`: the
  player in role `r` is substituted (19.3.1, decision Q15); `positioning legal` (9.3.3);
  `pivotEstablished correct`: a pivot is established, at the correct location or not
  (18.2.5.2); `claimFastCount`: the thrower's 13.4.1 claim; `timeOut caller` (20.3, 20.4);
  `timeOutEnds` (20.3.6).
* Possession (P3, proposal P3 §3.5): `catchDisc c` (the proposal's `catch c`; `catch` is a
  Lean keyword): the disc in the air is caught by `c` (12.1, 12.3); `catchLost`: the catcher fails to maintain the catch (12.1.1, Definitions "Catch");
  `discOut`: the disc becomes out-of-bounds (13.1.3; 11.6 is the judgment, P4);
  `intentionalDrop placed`: the holder intentionally drops (`false`) or places (`true`) the
  disc (13.6; an intentional drop is a throw, Definitions "Throw"); `handover`: possession is
  transferred to a team-mate without a throw (13.6); `unknowingContinuation`: play has
  continued unknowingly (13.12, decision Q17 (a)); `pickUp designated` (changed, E-P3-5): the
  disc is picked up (or given); `designated = true`: by the player whom 13.5.1 / 13.5.2 / 13.6
  names.
* Field (P4, proposal P4 §3.4, E-P4-3): `possessionEstablished newMarker spot goalContacts`
  gains `spot`, where the catching player comes to a stop (E-P4-3), and `goalContacts`, the
  14.1.1 judgment "all their ground contacts are entirely within their attacking end zone, or
  for an airborne player, all of their first simultaneous points of ground contact after
  catching the disc are entirely within their attacking end zone" (relative to the catcher's
  attacking end zone). New: `discRolls z` (the disc on the ground rolls or slides into `z`;
  13.7.1, 7.10); `discContact side alters` (8.4: a player of `side` stops a rolling or sliding
  disc; `alters` is 8.4.1's judgment "significantly alters the position of the disc");
  `requestContactPoint giver` (8.4.1); `pivotDispute` (8.5.4 "players cannot agree on the
  correct pivot location"); `signalBrick` (7.12); `signalGoalLine` (13.11.2.1); `fake`
  (13.11.1 "faking a pass"); `stayOrMove moves` (13.11.1 "staying", 13.11.2 "moving",
  13.11.3 "immediate movement"); `turnoverLocationIn z` (the players' judgment of the zone of
  the 13.7 location where the model has none: 13.7.4, 13.7.5, a thrower whose zone is
  unknown). Every zone parameter is relative to the offence **before** the event (Q6). -/
inductive Event
  | call (t : CallType) (caller : Role) (againstThrower : Bool) (timing : CallTiming)
  | discuss
  | respond (r : Response)
  | claimAffected
  | playOn
  | limitExceeded (k : LimitKind)
  | verify (side : Side)
  | delayWarning (k : DelayKind) (giver : Side)
  | check (act : CheckAct) (withinReach : Bool)
  | pass
  | possessionEstablished (newMarker : Bool) (spot : Spot) (goalContacts : Bool)
  | pickUp (designated : Bool)
  | discDown (z : Zone)
  | utter
  | markerLeaves
  | markerReturns
  | markerSwitch
  /-- P6 (E-P6-3, DEC-029): `eq` is the 19.3 judgment "due to illegal or faulty equipment". -/
  | substitute (r : Role) (eq : Bool)
  | positioning (legal : Bool)
  | pivotEstablished (correct : Bool)
  | claimFastCount
  | timeOut (caller : Role)
  | timeOutEnds
  | catchDisc (c : Catcher)
  | catchLost
  | discOut
  | intentionalDrop (placed : Bool)
  | handover
  | unknowingContinuation
  | discRolls (z : FieldZone)
  | discContact (side : Side) (alters : Bool)
  | requestContactPoint (giver : Side)
  | pivotDispute
  | signalBrick
  | signalGoalLine
  | fake
  | stayOrMove (moves : Bool)
  | turnoverLocationIn (z : Zone)
  /-- P5 (proposal P5 §3.4): 7.2 a readiness signal by `side` ("both teams have signalled their
  readiness by having the puller and a player on offence raise a hand above their head"; offence:
  a player on offence, defence: the puller). -/
  | signalReady (side : Side)
  /-- P5: the pull is released (7.1, 7.2, 7.6, 8.1.1). -/
  | pullReleased
  /-- P5 (DEC-012): the start of the next point (4.5.1 "the next point starts immediately"). -/
  | pointStarts
  /-- P6 (proposal P6 §3.3): the injured or wounded player's choice (19.1.2, 19.1.3, 19.2.1.2). -/
  | playerChoice (c : PlayerChoice)
  /-- P6 (E-P6-6, DEC-032): the 19.2.3 judgment "the call or issue did (`true`) / did not
  (`false`) affect play" (Definitions "Affect the play"). -/
  | affectsPlay (b : Bool)
  /-- P6 (E-P6-9, DEC-035): 19.1.4 "the player has dropped the disc due to the injury". -/
  | injuryDrop
  /-- P6: 10.3 "Any player may briefly extend a stoppage of play to fix faulty equipment
  (“equipment”)", called by the player in role `r` (DEC-036 addendum: the caller, for 15.9.3;
  every module other than Calls ignores `r`). -/
  | equipmentFix (r : Role)
  deriving DecidableEq, Repr

end UltimateLEAN.Play
