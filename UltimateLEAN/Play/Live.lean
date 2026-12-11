import UltimateLEAN.Play.StallTypes

/-!
# Live and dead play (8.1, 8.2), as StallCount reads them (proposal P2 §3.5)

Each disjunct of 8.1 is its own definition (PLAN.md §2.3). The disjuncts that read the
stand-in environment (8.1.1, 8.1.2, 8.1.4) are re-targeted when their owners (P5, P3) arrive.

This file contains no rules (definitions only).
-/

namespace UltimateLEAN.Play

open Stall (View)

/-- 8.1.1: play is dead "After the start of a point until the pull is released". The stand-in
reads this as "the disc is not in play" (owner P5). -/
def dead_8_1_1 (v : View) : Bool := v.disc == .notInPlay

/-- 8.1.2: "When the disc must be carried to the pivot location after the pull or a turnover,
until a pivot point is established" (owner P3). -/
def dead_8_1_2 (v : View) : Bool := v.pivotRequired

/-- 8.1.3: "After a call that stops play, or any other stoppage, until the check": Calls'
status is `stopped`, or another module requires a check (time-out, ...). -/
def dead_8_1_3 (v : View) : Bool := v.callsStatus == .stopped || v.otherStoppage

/-- 8.1.4: "After the disc hits the ground until the appropriate team establishes possession"
(owner P3). -/
def dead_8_1_4 (v : View) : Bool := v.disc.isOnGround

/-- 8.1: "Play is dead, and no turnover is possible, in the following situations:" 8.1.1–8.1.4. -/
def dead (v : View) : Bool := dead_8_1_1 v || dead_8_1_2 v || dead_8_1_3 v || dead_8_1_4 v

/-- 8.2: "Play that is not dead is live." -/
def live (v : View) : Bool := !dead v

end UltimateLEAN.Play
