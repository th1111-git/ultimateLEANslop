import UltimateLEAN.StallCount
import UltimateLEAN.Play.Calls

/-!
# StallCount: slice, view and input types (phase P2; proposal `proposals/P2-stepA.md` §3)

The StallCount module is the last pipeline stage (PLAN.md §2.3). It reuses the legacy count
type `UltimateLEAN.StallCount` (`restartAt n | uttered x`, `Fin 11`) and the legacy helpers
`nextUtter?`, `maxN?` (9.6, 9.6.1) and `minusOne?` (18.1.3) unchanged (imported, never
edited, H1).

This file contains no rules.
-/

namespace UltimateLEAN.Play

namespace P2

/-- The input signals that P3 (Possession) and P6 (Stoppages) will produce. In P2 they come
from the stand-in environment (`P2Harness.lean`, proposal §3.3, §3.6):
* `turnover`: possession changed on this event (P3);
* `timeOutAvailable`: the thrower's team has a time-out remaining (P6, decision Q1; the
  legacy `hasRemaining`). -/
structure EnvSig where
  turnover : Bool
  timeOutAvailable : Bool
  deriving DecidableEq, Repr

/-- No turnover, no time-out granted. -/
def EnvSig.none : EnvSig := ⟨false, false⟩

end P2

namespace Stall

open UltimateLEAN (StallCount)

/-- The stall class of a call, as StallCount needs it (proposal E-2): 9.5.5 ("including
pick"), 9.5.5.2 (the Check), 9.5.3 / 13.4.1 (stall-out), 20.3.6 (time-out). Copied from the
event's call type by `fact_callMade` (Calls' `SlotKind` merges these). -/
inductive StallClass
  | pick
  | check
  | stallOut
  | timeOut
  | other
  deriving DecidableEq, Repr

/-- The class of a call type (proposal §3.1). -/
def StallClass.ofCallType : CallType → StallClass
  | .violation .pick => .pick
  | .violation .check => .check
  | .turnover .stallOut => .stallOut
  | _ => .other

/-- The class of the call made by an event (`discuss`: `other`). -/
def StallClass.ofEvent : Event → StallClass
  | .call t _ _ _ => .ofCallType t
  | _ => .other

/-- The snapshot taken when a call is made (proposal E-2):
* `x`: the count at the call (9.6.1 "the last agreed number fully uttered prior to the call";
  18.1.3 "the number last fully uttered before the call");
* `cls`: the stall class of the call;
* `fastClaim`: the thrower's 13.4.1 claim has been made (only with `cls = stallOut`);
* `offenceAtCall`: the offence at the call (DEC-002, candidate S3). -/
structure PendingSC where
  x : StallCount
  cls : StallClass
  fastClaim : Bool
  offenceAtCall : Team
  deriving DecidableEq, Repr

/-- The StallCount slice (raw size 22 · 2 · 2 · 2 · (1 + 22 · 5 · 2 · 2) · 2 = 155,232; ×2 for `restartedSinceCatch`, DEC-008). These are
the legacy `State` fields without `phase` (derived from the views, `Live.lean`) and
`delayWarned` (Possession's 8.5 warning, a view). -/
structure Slice where
  count : StallCount
  /-- 18.2.5.2: the count is paused until a pivot is established at the correct location. -/
  paused : Bool
  /-- 9.3.2: the marker is within 3 m of the pivot point / pivot location. -/
  markerInRange : Bool
  /-- 9.3.3: all defenders are legally positioned. -/
  defenceLegal : Bool
  /-- E-2: the snapshot of the pending call (or time-out). -/
  pending : Option PendingSC
  /-- DEC-008: the count has been restarted since the last catch (`fact_catchDisc` clears it,
  every count restart sets it). Tells "the receiver's count stayed at ten" (the same-marker
  case, GAP-002) from "a new count reached ten". Read by `P3.cview` (DEC-006's
  `noNewCountTen`). Not in the legacy state; `alpha` drops it. -/
  restartedSinceCatch : Bool
  deriving DecidableEq, Repr

/-- No count yet ("Stalling one" next), not paused, marker in range, defence legal. -/
def init : Slice :=
  { count := .restartAt 1, paused := false, markerInRange := true, defenceLegal := true,
    pending := none, restartedSinceCatch := false }

/-- The read-only view of the pre-state (proposal §3.2; 5,632 values). Owners: `callsStatus`
Calls (real); `disc`, `offence`, `pivotRequired`, `retrievalWarned`, `pivotAfterTurnover` P3;
`otherStoppage`, `injuryChargedTO`, `markerSwitchedInTO` P6. In P2 everything except
`callsStatus` comes from the stand-in environment. -/
structure View where
  callsStatus : Calls.PlayStatus
  disc : Calls.DiscView
  offence : Team
  pivotRequired : Bool
  retrievalWarned : Bool
  pivotAfterTurnover : Bool
  otherStoppage : Bool
  injuryChargedTO : Bool
  markerSwitchedInTO : Bool
  /-- P5 (DEC-014, DEC-018): 4.5's condition, projected by the harness (`false` in P2–P4). -/
  newPointDue : Bool := false
  /-- P5: StartOfPlay's 7.5.1 state is `awaitPivot` (`false` in P2–P4). -/
  fsAwaitPivot : Bool := false
  /-- P5: StartOfPlay's 7.5.1 state is `restartAsTO` (`false` in P2–P4). -/
  fsRestart : Bool := false
  deriving DecidableEq, Repr

/-- The input: Calls' outcome (after the pipeline's `Unit`) and the P3 / P6 signals. -/
abbrev Input := (Unit × Calls.CallOutcome) × P2.EnvSig

end Stall

end UltimateLEAN.Play
