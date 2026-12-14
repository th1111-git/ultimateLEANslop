import UltimateLEAN.Play.FieldTypes

/-!
# StartOfPlay: types (phase P5; proposal `proposals/P5-stepA.md` revision 2, §3.1, §3.2)

StartOfPlay (`UltimateLEAN.Play.Start`) is a tier-2 module (PLAN §2.2). It owns a small slice
(DEC-013): the two 7.2 readiness signals, 7.5's "the offence touches the disc", whether a goal has
been scored in the game before this point (5.3), and the 7.5.1 false-start restart. The point
stage is derived (`pointStage`), not stored: the pull not yet released is Possession's `notInPlay`, "pull in
the air" is Possession's `inAir (pull _)`, "goal" is Score's `goal` (DEC-013).

Its output is quiet (DEC-014, `Start.out_quiet`).

This file contains no rules.
-/

namespace UltimateLEAN.Play.Start

open Possession (DiscState PivotReq)

/-- 7.5.1: "If the defence chooses to call a false start, the thrower must establish a pivot point
as per 7.9, 7.10, 7.11, or 7.12 and then play restarts as soon as possible as if a time-out had been
called at that location." `awaitPivot`: the false start was accepted and the pivot is not yet
established; `restartAsTO`: the pivot is established, the restart is due. -/
inductive FSState
  | none
  | awaitPivot
  | restartAsTO
  deriving DecidableEq, Repr

/-- The StartOfPlay slice (raw size 2 · 2 · 2 · 2 · 3 = 48). -/
structure Slice where
  /-- 7.2: "a player on offence" has raised a hand. -/
  readyO : Bool
  /-- 7.2: "the puller" has raised a hand. -/
  readyD : Bool
  /-- 7.5: "the offence touches the disc" (since the start of the point). -/
  offTouched : Bool
  /-- 5.3: a goal has been scored in this game before this point (false at the global start). -/
  prevGoal : Bool
  /-- 7.5.1. -/
  fs : FSState
  deriving DecidableEq, Repr

/-- The start of the game: no signal, no touch, no goal yet, no false start. -/
def init : Slice :=
  { readyO := false, readyD := false, offTouched := false, prevGoal := false, fs := .none }

/-- StartOfPlay's read-only view of the pre-state (§3.2). Owners: `disc`, `offence`, `pivotReq`
Possession; `goal` Score (DEC-020); `newPointDue` the harness projection of 4.5's condition
(`score.goal.isSome && P5.gameGoesOn`, DEC-018). -/
structure View where
  disc : DiscState
  offence : Team
  pivotReq : PivotReq
  goal : Option Team
  newPointDue : Bool
  deriving DecidableEq, Repr

/-- The input: Calls' outcome on the same event (tier 1). -/
abbrev Input := Calls.CallOutcome

/-! ## Derived facts (definitions, no rules) -/

/-- The point stage (DEC-013), derived from the views. -/
inductive PointStage
  | prePull
  | inPlay
  | goalScored
  deriving DecidableEq, Repr

def pointStage (v : View) : PointStage :=
  if v.goal.isSome then .goalScored
  else if v.disc == .notInPlay then .prePull
  else .inPlay

/-- The readiness flag of a side. -/
def readyOf (s : Slice) : Side → Bool
  | .offence => s.readyO
  | .defence => s.readyD

/-- 7.2 sets one side's flag. -/
def setReady (s : Slice) : Side → Slice
  | .offence => { s with readyO := true }
  | .defence => { s with readyD := true }

/-- **`lineupBinds`** (7.6, TYPE/CONST): the 7.3 / 7.4 window. 7.3 "After signalling
readiness" ... 7.6 "As soon as the pull is released, all players may move in any direction."
-/
def lineupBinds (v : View) (s : Slice) : Bool :=
  s.readyO && s.readyD && v.disc == .notInPlay

/-- **`breach_7_7`** (7.7, TYPE/CONST): "No player on the defensive team may touch the disc after a
pull until a member of the offensive team contacts the disc or the disc hits the ground." A defender catches (touches) the
untouched pull in the air. No consequence is stated (GAP-019, K12). -/
def breach_7_7 (v : View) (e : Event) : Bool :=
  match e, v.disc with
  | .catchDisc .defence, .inAir (.pull false) => true
  | _, _ => false

/-- 7.5.1 "the thrower must establish a pivot point": the disc is held and no pivot is required.
The same test as StallCount's `Stall.pivotDone` on the projected view. -/
def pivotDone (v : View) : Bool := v.disc.isHeld && v.pivotReq == .none

/-- Calls resolved a false start called by the defence as accepted (QP1-1: the remedy applies at
the resolution). The same test as StallCount's `Stall.fsAccepted`. -/
def fsAccepted (i : Input) : Bool :=
  match i with
  | .resolved (.violation .falseStart) (some .defence) _ .accepted _ => true
  | _ => false

/-- Calls checked the disc in. -/
def checkedInB (i : Input) : Bool :=
  match i with
  | .checkedIn _ => true
  | _ => false

/-- 7.5: "the offence touches the disc": an offensive (or simultaneous) catch of the pull, an
offensive contact with the grounded pull, the pick-up of the grounded or awarded pull, or the
establishment of possession of the caught pull (K17: a tip without a catch is not an event). -/
def offTouch (v : View) (e : Event) : Bool :=
  match e, v.disc with
  | .catchDisc .offence, .inAir (.pull _) | .catchDisc .both, .inAir (.pull _) => true
  | .discContact .offence _, .onGround true => true
  | .pickUp _, d => d.pullFlag && d.isLoose
  | .possessionEstablished _ _ _, .caught .offence (.pull _) => true
  | .possessionEstablished _ _ _, .caught .both (.pull _) => true
  | _, _ => false

end UltimateLEAN.Play.Start
