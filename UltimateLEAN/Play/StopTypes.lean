import UltimateLEAN.Play.Calls

/-!
# Stoppages: types (phase P6; proposal `proposals/P6-stepA.md` revision 4, §3.1, §3.2)

Stoppages (`UltimateLEAN.Play.Stop`) is a tier-2 module (PLAN §2.2), a sibling of StartOfPlay
(P5). It owns the time-out allotment (Q1: a parameter n ∈ {0, 1, 2}, E-P6-7), the time-out phase
(20.2, 20.3, 20.4), the 20.3.6 "marker has been switched" fact, the single injury / wound record
(19.1, 19.2.1.2), the 19.2.3 judgment-pending fact and the 19.3 substitution right.

It reads Calls' outcome on the same event (tier 1) and the pre-state of every module through
its `View`. Its only same-event output is `granted : Bool` (E-P6-4, DEC-030): a 20.3 time-out
begins.

This file contains no rules.
-/

namespace UltimateLEAN.Play.Stop

open Calls (CallOutcome PlayStatus SlotKind DiscView)

/-- The time-out phase. `pre`: a 20.2 time-out (before the pull) is running; `running`: the 75 s
of a 20.3 time-out (or of 19.1.2's R-full charge) are running; `after`: "After such a
time-out" (20.3.1–20.3.6), until the check; `stopped20_4`: 20.4 "play is stopped", until the
check. -/
inductive TOPhase
  | none
  | pre
  | running
  | after
  | stopped20_4
  deriving DecidableEq, Repr

/-- The record's kind: an injury (19.1) with its cause (DEC-027), or a wound (19.2.1.2). -/
inductive InjKind
  | injury (c : InjuryCause)
  | wound
  deriving DecidableEq, Repr

/-- The record's status. `continuing`: 19.1.6, play continues; `choice`: the 19.1.2 / 19.1.3 /
19.2.1.2 choice is due; `stayed`, `subChosen`, `charged`: the choice made. -/
inductive InjStatus
  | continuing
  | choice
  | stayed
  | subChosen
  | charged
  deriving DecidableEq, Repr

/-- The injury / wound record. `team` is absolute (it survives a turnover in 19.1.6); `thrower`:
the player held the disc at the call (19.1.4; L5). -/
structure InjRec where
  team : Team
  kind : InjKind
  thrower : Bool
  status : InjStatus
  deriving DecidableEq, Repr

/-- The Stoppages slice (raw size 3 · 3 · 5 · 2 · (1 + 2·4·2·5) · 2 · 3 = 43,740). -/
structure Slice where
  /-- 20.4 "remaining time-outs" of team `A` (Q1). -/
  toLeftA : Fin 3
  /-- The same for team `B`. -/
  toLeftB : Fin 3
  phase : TOPhase
  /-- 20.3.6 "if the marker has been switched". -/
  markerSwitched : Bool
  /-- 19.1, 19.2.1.2. -/
  inj : Option InjRec
  /-- 19.2.3: "called while the disc is in the air, or if play has continued unknowingly". -/
  techAfter : Bool
  /-- 19.3: the team that "may also choose to substitute one player". -/
  oppMay : Option Team
  deriving DecidableEq, Repr

/-- `Stop.init n`: both teams have `n` time-outs (E-P6-7, DEC-033), nothing else. -/
def init (n : Fin 3) : Slice :=
  { toLeftA := n, toLeftB := n, phase := .none, markerSwitched := false, inj := none,
    techAfter := false, oppMay := none }

/-- Team `t`'s remaining time-outs. -/
def Slice.toLeft (s : Slice) : Team → Fin 3
  | .A => s.toLeftA
  | .B => s.toLeftB

/-- Set team `t`'s remaining time-outs. -/
def Slice.setToLeft (s : Slice) : Team → Fin 3 → Slice
  | .A, k => { s with toLeftA := k }
  | .B, k => { s with toLeftB := k }

/-- One less, defined only above zero ("charge their own team with a time-out"; GAP-013: at 0 the
decrement is undefined). -/
def Fin3.pred? : Fin 3 → Option (Fin 3)
  | ⟨0, _⟩ => none
  | ⟨1, _⟩ => some 0
  | ⟨2, _⟩ => some 1

/-- Team `t` charged one time-out, if it has one left. -/
def Slice.charge? (s : Slice) (t : Team) : Option Slice :=
  (Fin3.pred? (s.toLeft t)).map (s.setToLeft t)

/-- Stoppages' read-only view of the pre-state (§3.2). Owners: `callsStatus`, `slotKind` Calls;
`disc`, `offence`, `checkRequired` Possession; `readyBoth`, `fsRestart` StartOfPlay; `goal`
Score; `live` the shared 8.2 `Play.live` on StallCount's projected view; `newPointDue` the
harness projection of 4.5's condition. -/
structure View where
  callsStatus : PlayStatus
  slotKind : Option SlotKind
  disc : DiscView
  offence : Team
  checkRequired : Bool
  readyBoth : Bool
  fsRestart : Bool
  goal : Bool
  live : Bool
  newPointDue : Bool
  deriving DecidableEq, Repr

/-- The input: Calls' outcome on the same event (tier 1). -/
abbrev Input := CallOutcome

/-- The output: `granted` (a 20.3 time-out begins; E-P6-4). -/
instance : Quiet Bool := ⟨false⟩

/-! ## Derived facts (definitions, no rules) -/

/-- The team of a role (roles are relative to the offence, Q13). -/
def View.teamOf (v : View) (r : Role) : Team :=
  match r.side with
  | .offence => v.offence
  | .defence => v.offence.other

/-- 20.3.1 / 20.3.6's window: a 20.3 time-out is running or has ended and play has not restarted;
also 7.5.1's "as if a time-out" restart (StartOfPlay's `fs = restartAsTO`). -/
def toWindow (v : View) (s : Slice) : Bool :=
  s.phase == .running || s.phase == .after || v.fsRestart

/-- 8.1.3's "any other stoppage" as owned here. -/
def phaseStops (s : Slice) : Bool :=
  s.phase == .running || s.phase == .after || s.phase == .stopped20_4

/-- 10.3's "a stoppage of play" is open: Calls has stopped play, a time-out phase that stops play,
or Possession requires a check (13.6, 13.12, 13.4.3). -/
def stoppage813 (v : View) (s : Slice) : Bool :=
  v.callsStatus == .stopped || phaseStops s || v.checkRequired

/-- A technical call is pending in Calls. -/
def techPending (v : View) : Bool := v.slotKind == some .technical

/-- The record's choice is open (19.1.6's continuation or the choice itself). -/
def choicePending (s : Slice) : Bool :=
  match s.inj with
  | some r => r.status == .continuing || r.status == .choice
  | none => false

/-- The record's choice is open, or the chosen substitution has not been made (L27 (a), V4). -/
def choiceOrSubPending (s : Slice) : Bool :=
  match s.inj with
  | some r => r.status == .continuing || r.status == .choice || r.status == .subChosen
  | none => false

/-- The substitution executes the injured player's choice "to be substituted": the record of
kind `k` belongs to the substituted player's team and the choice is open or made for a
substitution. -/
def subOfRecord (v : View) (s : Slice) (r : Role) (wound : Bool) : Bool :=
  match s.inj with
  | some q =>
    (q.status == .choice || q.status == .subChosen) && q.team == v.teamOf r &&
      match q.kind with
      | .injury _ => !wound
      | .wound => wound
  | none => false

/-- 20.3.1 (TYPE/CONST, `subForbidden_20_3_1`): "Substitutions are not allowed, except for injury."
in the window `scope` ("After such a time-out": `after` only, or also `running`; L14 reports
both). `forInjury`: the substitution is after an injury. -/
def subForbidden_20_3_1 (wide : Bool) (s : Slice) (forInjury : Bool) : Bool :=
  (s.phase == .after || (wide && s.phase == .running)) && !forInjury

/-- 20.3.3 (TYPE/CONST, `throwerSame_20_3_3`): "The thrower must remain the same." Holds unless
the thrower is substituted in the window (`after`, or also `running`; L13). -/
def throwerSame_20_3_3 (wide : Bool) (s : Slice) (e : Event) : Bool :=
  match e with
  | .substitute .thrower _ => !(s.phase == .after || (wide && s.phase == .running))
  | _ => true

/-- 20.3.4 / 20.3.5 (TYPE/CONST, `order_20_3_4_5`, E-P6-5, DEC-031): "All other offensive
players must establish a stationary position, at any location." / "Once the offensive players
have selected positions, defensive players must then establish a stationary position, at any
location." A decidable ordering predicate over a sequence of position selections (`true` =
offence, `false` = defence): no defensive selection comes before the last offensive one. No rule
attaches a consequence; positions are not modelled (Q7). -/
def order_20_3_4_5 : List Bool → Bool
  | [] => true
  | false :: rest => rest.all (· == false)
  | true :: rest => order_20_3_4_5 rest

end UltimateLEAN.Play.Stop
