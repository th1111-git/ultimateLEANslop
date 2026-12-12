import UltimateLEAN.Play.StallTypes

/-!
# Live and dead play (8.1, 8.2), as StallCount reads them (proposal P2 §3.5)

Each disjunct of 8.1 is its own definition (PLAN.md §2.3). The disjuncts that read the
stand-in environment (8.1.1, 8.1.2, 8.1.4) are re-targeted when their owners (P5, P3) arrive.

This file contains no rules (definitions only).
-/

namespace UltimateLEAN.Play

open Stall (View)

/-- The facts 8.1 reads (P3 touch T-L1). Every module that needs "dead play" builds this one
record from its own view (and, for Possession, its slice), so 8.1 has a single definition:
* `notInPlay`: 8.1.1 (owner P5; Possession's disc state in P3);
* `pivotRequired`: 8.1.2 (owner Possession, `pivotReq ≠ none`);
* `callStopped`, `otherStoppage`: 8.1.3 (Calls' status; another module's stoppage, including
  Possession's `checkRequired` for 13.6 / 13.12);
* `onGround`: 8.1.4 (owner Possession). -/
structure DeadFacts where
  notInPlay : Bool
  pivotRequired : Bool
  callStopped : Bool
  otherStoppage : Bool
  onGround : Bool
  deriving DecidableEq, Repr

/-- 8.1.1: play is dead "After the start of a point, until the pull is released". -/
def DeadFacts.d_8_1_1 (f : DeadFacts) : Bool := f.notInPlay

/-- 8.1.2: "When the disc must be carried to the pivot location after the pull or a turnover,
until a pivot point is established". -/
def DeadFacts.d_8_1_2 (f : DeadFacts) : Bool := f.pivotRequired

/-- 8.1.3: "After a call which stops the play or any other stoppage, until the disc is checked
in". -/
def DeadFacts.d_8_1_3 (f : DeadFacts) : Bool := f.callStopped || f.otherStoppage

/-- 8.1.4: "After a disc hits the ground, until possession is established by the appropriate
team". -/
def DeadFacts.d_8_1_4 (f : DeadFacts) : Bool := f.onGround

/-- 8.1: "Play is “dead”, and no turnover is possible:" 8.1.1–8.1.4. -/
def DeadFacts.dead (f : DeadFacts) : Bool := f.d_8_1_1 || f.d_8_1_2 || f.d_8_1_3 || f.d_8_1_4

/-- StallCount's view as 8.1 facts (sources re-targeted in P3: the disc and `pivotRequired` are
Possession's, `otherStoppage` includes Possession's `checkRequired`). -/
def _root_.UltimateLEAN.Play.Stall.View.deadFacts (v : View) : DeadFacts :=
  { notInPlay := v.disc == .notInPlay, pivotRequired := v.pivotRequired,
    callStopped := v.callsStatus == .stopped, otherStoppage := v.otherStoppage,
    onGround := v.disc.isOnGround }

/-- 8.1.1: play is dead "After the start of a point until the pull is released". The stand-in
reads this as "the disc is not in play" (owner P5). -/
def dead_8_1_1 (v : View) : Bool := v.deadFacts.d_8_1_1

/-- 8.1.2: "When the disc must be carried to the pivot location after the pull or a turnover,
until a pivot point is established" (owner P3). -/
def dead_8_1_2 (v : View) : Bool := v.deadFacts.d_8_1_2

/-- 8.1.3: "After a call that stops play, or any other stoppage, until the check": Calls'
status is `stopped`, or another module requires a check (time-out, ...). -/
def dead_8_1_3 (v : View) : Bool := v.deadFacts.d_8_1_3

/-- 8.1.4: "After the disc hits the ground until the appropriate team establishes possession"
(owner P3). -/
def dead_8_1_4 (v : View) : Bool := v.deadFacts.d_8_1_4

/-- 8.1: "Play is dead, and no turnover is possible, in the following situations:" 8.1.1–8.1.4. -/
def dead (v : View) : Bool := dead_8_1_1 v || dead_8_1_2 v || dead_8_1_3 v || dead_8_1_4 v

/-- 8.2: "Play that is not dead is live." -/
def live (v : View) : Bool := !dead v

/-- `dead_stallView_eq` (P3 touch T-L1): StallCount's `dead` is the shared 8.1 definition on its
view's facts. -/
theorem dead_stallView_eq (v : View) : dead v = v.deadFacts.dead := rfl

end UltimateLEAN.Play
