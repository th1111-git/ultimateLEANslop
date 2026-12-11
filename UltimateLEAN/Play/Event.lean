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
  deriving DecidableEq, Repr

/-- Kinds of delay warning. `check`: 10.5 ("Delay of Game"). -/
inductive DelayKind
  | check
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

/-- Events (1,084 values).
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
  `timeOutEnds` (20.3.6). -/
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
  | possessionEstablished (newMarker : Bool)
  | pickUp
  | discDown (z : Zone)
  | utter
  | markerLeaves
  | markerReturns
  | markerSwitch
  | substitute (r : Role)
  | positioning (legal : Bool)
  | pivotEstablished (correct : Bool)
  | claimFastCount
  | timeOut (caller : Role)
  | timeOutEnds
  deriving DecidableEq, Repr

end UltimateLEAN.Play
