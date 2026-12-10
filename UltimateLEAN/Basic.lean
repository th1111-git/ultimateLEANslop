/-!
# Shared types for the stall-count fragment

Source: WFDF Rules of Ultimate 2025-2028 (`refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`).

Every type is finite so that fragments can be enumerated exhaustively.
Judgment calls (was a breach accepted, was the pick caused by an offensive player,
...) are carried as event parameters, never decided by the model.
-/

namespace UltimateLEAN

/-- Live / dead play, at the granularity Section 9 needs.
* `live`          – 8.2.
* `stopped`       – dead after a call or other stoppage, until the check (8.1.3).
* `awaitingPivot` – dead after a turnover until a pivot point is established (8.1.2). -/
inductive Phase
  | live
  | stopped
  | awaitingPivot
  deriving DecidableEq, Repr

/-- The marker's stall count.
* `restartAt n` – the next number the marker must say is `n` (9.4, 9.5, 18.1.3, ...).
  The initial "no count yet" situation is `restartAt 1` ("Stalling one", 9.1).
  No number has been uttered since the (re)start, so 9.6's `x` does not exist.
* `uttered x`   – `x` is the last number fully uttered (9.6, 18.1.3).
  `uttered 10` means the marker has said "ten" (13.2.2).
`Fin 11` includes 0 on purpose: 18.1.3 ("minus one") can produce it. -/
inductive StallCount
  | restartAt (n : Fin 11)
  | uttered (x : Fin 11)
  deriving DecidableEq, Repr

structure State where
  phase : Phase
  count : StallCount
  /-- The count is paused (18.2.5.2: until the pivot is at the correct location after a travel). -/
  paused : Bool
  /-- 9.3.2: the marker is within 3 m of the pivot point / pivot location. -/
  markerInRange : Bool
  /-- 9.3.3: all defenders are legally positioned (Section 18.1). -/
  defenceLegal : Bool
  /-- 8.5.2 / 8.5.2.1: the defence has given a delay warning after a turnover. -/
  delayWarned : Bool
  deriving DecidableEq, Repr

inductive Side
  | offence
  | defence
  deriving DecidableEq, Repr

def Side.other : Side → Side
  | .offence => .defence
  | .defence => .offence

/-- Outcome of a pass, as far as the stall count cares.
* `completeNewMarker`  – completed; a different defender marks the new thrower.
* `completeSameMarker` – completed; the same defender marks the new thrower.
* `incomplete`         – a turnover; the marker is necessarily a different player, since
  "Defensive player: Any player whose team is not in possession of the disc." (Definitions) -/
inductive PassResult
  | completeNewMarker
  | completeSameMarker
  | incomplete
  deriving DecidableEq, Repr

/-- How a call ended. All of these are player judgments, hence inputs.
* `noEffect`  – both teams agree the call did not affect the outcome (16.3 / 16.3.2).
* `incorrect` – the stoppage was initiated incorrectly (15.9). -/
inductive Resolution
  | accepted
  | contested
  | retracted
  | noEffect
  | incorrect
  deriving DecidableEq, Repr

/-- The marking infractions of 18.1.1. -/
inductive MarkingKind
  | fastCount
  | straddle
  | discSpace
  | wrapping
  | doubleTeam
  | vision
  deriving DecidableEq, Repr

/-- Calls relevant to the stall count. Calls made while the thrower holds the disc
and no pass is attempted (the 9.5 situation); continuation after a pass
(16.2, 18.1.5, 18.2.6, 13.4.2-3, 9.5.5.1) is out of scope for this fragment. -/
inductive Call
  /-- 18.1.1 marking infraction. -/
  | marking (k : MarkingKind)
  /-- 18.1.4 marking violation. -/
  | markingViolation
  /-- 17.6.1.3 contact infraction. -/
  | contact
  /-- 18.2 travel infraction. -/
  | travel
  /-- 18.3 pick; `obstructor` is the team of the obstructing player (an input). -/
  | pick (obstructor : Side)
  /-- 13.2.2 stall-out; the flag is the thrower's 13.4.1 claim that a fast count
  left no reasonable opportunity to call fast count. -/
  | stallOut (noChanceToCallFast : Bool)
  /-- 10.7 violation regarding the check, committed by `committedBy`. -/
  | checkViolation (committedBy : Side)
  /-- Section 17 foul committed by `committedBy`. -/
  | foul (committedBy : Side)
  /-- Section 18 / 15.3 violation committed by `committedBy`. -/
  | violation (committedBy : Side)
  /-- 13.3 turnover call (e.g. "down", "out"). -/
  | turnover (caller : Side)
  /-- 14.2 goal call. -/
  | goal (caller : Side)
  /-- 17.9 offsetting fouls: accepted fouls by offensive and defensive players on the same
  play (17.9.1), or contact treated as offsetting fouls (17.9.2). -/
  | offsettingFouls
  /-- 19.1 injury stoppage; the flag is 19.1.2's choice "to charge their own team with a
  time-out" (an input). -/
  | injury (caller : Side) (chargedTimeOut : Bool)
  /-- 19.2 technical stoppage. -/
  | technical (caller : Side)
  deriving DecidableEq, Repr

inductive Event
  /-- The marker says the next number of the stall count (9.1). -/
  | utter
  /-- The marker moves beyond the 3 m radius (9.4). -/
  | markerLeaves
  /-- The marker comes back within 3 m (9.3.2). -/
  | markerReturns
  /-- A different player becomes the marker (9.4); possibly by substitution (19.3.1). -/
  | markerSwitch (bySubstitution : Bool)
  /-- Defenders become legally / illegally positioned (9.3.3). -/
  | positioning (legal : Bool)
  /-- The thrower establishes a pivot point. -/
  | pivotEstablished
  /-- Delay-of-game warning / pre-stall after a turnover (8.5.2). -/
  | delayWarning
  /-- The thrower releases a pass. -/
  | pass (r : PassResult)
  /-- A call and how it was resolved. -/
  | call (c : Call) (res : Resolution)
  /-- The disc is checked in (10.6). -/
  | check
  /-- The thrower calls a time-out (20.3, 20.4). -/
  | timeOut (hasRemaining : Bool) (markerSwitched : Bool)
  deriving DecidableEq, Repr

end UltimateLEAN
