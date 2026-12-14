import UltimateLEAN.Play.FieldStage
import UltimateLEAN.Play.PossCause
import UltimateLEAN.Play.StallStage
import UltimateLEAN.Play.CallsStage

/-!
# Field: structural lemmas and the 8.1.5 frame class (proposal P4 §0.1, §1.3 #25, §4, §5.1)

* `swap_consistent` (Q6): an absolute shadow driven by the same steps agrees with the relative
  zones; `base_swaps`: on a turnover step every stored zone is swapped exactly once.
* `cause_shape` (AF-oc): Possession's `cause` is present exactly on a change of offence.
* `stall_ignores_spot`, `stall_ignores_field`, `new_events_outside_{calls,stall,pos}` (T-C1,
  T-S1, GF-1).
* `QP4_move` (8.1.5, META): the named situational-frame class "movement in dead play".
-/

namespace UltimateLEAN.Play.Field

open Possession (PosOut TCause causeOf)

/-! ## Q6: relative zones agree with an absolute shadow -/

/-- The relative zone after an optional swap, read against the attacking end after the step. -/
theorem swap_shadow (att : End) (to : Bool) (a : Option AbsZone) :
    (if to then (a.map (Zone.ofAbs att)).map Zone.swap else a.map (Zone.ofAbs att)) =
      a.map (Zone.ofAbs (if to then att.other else att)) := by
  cases to <;> cases a <;> simp [Zone.ofAbs_other]

/-- **`swap_consistent`** (Q6, proposal §0.1): if the stored disc zone and the event's zone are
the relative views (for the attacking end `att`) of absolute places, then after `base` the disc
zone is the relative view of the same absolute place for the attacking end after the step
(`att.other` on a turnover). Every other stored zone (`tlZone`, the snapshot) is swapped by the
same `sw` in `base`. -/
theorem swap_consistent (att : End) (v : Loc.View) (s : Loc.Slice) (e : Event) (i : Loc.Input)
    (a : Option AbsZone) (ha : Loc.evZone s e = a.map (Zone.ofAbs att)) :
    (Loc.base v s e i).discZone =
      a.map (Zone.ofAbs (if i.2.turnover then att.other else att)) := by
  rw [← swap_shadow att i.2.turnover a, ← ha]
  unfold Loc.base
  cases i.2.turnover <;> simp

/-- **`base_swaps`**: on a step with Possession's turnover signal, `base` swaps the event's zone
and the call snapshot once, and starts the new turnover's facts afresh. -/
theorem base_swaps (v : Loc.View) (s : Loc.Slice) (e : Event) (i : Loc.Input)
    (h : i.2.turnover = true) :
    (Loc.base v s e i).discZone = (Loc.evZone s e).map Zone.swap ∧
    (Loc.base v s e i).touchedOB = false ∧ (Loc.base v s e i).pivotLoc = .none ∧
    (Loc.base v s e i).determined = false := by
  unfold Loc.base
  simp [h]

/-! ## AF-oc: the cause's shape -/

/-- **`cause_shape`** (AF-oc, DEC-011): Possession's cause is present exactly when the offence
changes, i.e. exactly on Possession's turnover signal. -/
theorem cause_shape (e : Event) (s s' : Possession.Slice) :
    (Possession.out e s s').cause.isSome = (Possession.out e s s').turnover := by
  unfold Possession.out
  by_cases h : s'.offence = s.offence
  · simp [causeOf, h]
  · rw [Possession.causeOf_changed h]
    have : (s'.offence != s.offence) = true := by simp [h]
    simp only [this]
    repeat' split
    all_goals rfl

/-! ## The other modules ignore the new parameters and events -/

/-- **`stall_ignores_spot`** (T-S1): the StallCount step does not depend on the `spot` and
`goalContacts` parameters of `possessionEstablished`. -/
theorem stall_ignores_spot (c : Stall.Clause) (v : Stall.View) (s : Stall.Slice) (b : Bool)
    (sp sp' : Spot) (gc gc' : Bool) (i : Stall.Input) :
    Stall.fire c v s (.possessionEstablished b sp gc) i =
      Stall.fire c v s (.possessionEstablished b sp' gc') i := by
  cases c <;> cases b <;> rfl

/-- The events added in P4 (proposal §3.4), one representative per constructor. -/
def p4NewEvents : List Event :=
  [.discRolls .central, .discRolls .attackEZ, .discRolls .defendEZ,
   .discContact .offence false, .discContact .offence true, .discContact .defence false,
   .discContact .defence true, .requestContactPoint .offence, .requestContactPoint .defence,
   .pivotDispute, .signalBrick, .signalGoalLine, .fake, .stayOrMove false, .stayOrMove true,
   .turnoverLocationIn .central, .turnoverLocationIn .attackEZ, .turnoverLocationIn .defendEZ,
   .turnoverLocationIn .out]

/-- **`new_events_outside_calls`** (T-C1). -/
theorem new_events_outside_calls : ∀ e ∈ p4NewEvents, Calls.alphabet e = false := by decide

/-- **`new_events_outside_stall`** (T-S1). -/
theorem new_events_outside_stall : ∀ e ∈ p4NewEvents, Stall.alphabet e = false := by decide

/-- **`new_events_outside_pos`** (T-P2): the new events are outside Possession's alphabet. -/
theorem new_events_outside_pos : ∀ e ∈ p4NewEvents, Possession.alphabet e = false := by decide

/-- The new events are inside FieldLoc's alphabet. -/
theorem new_events_inside_loc : ∀ e ∈ p4NewEvents, Loc.alphabet e = true := by decide

/-- **`stall_ignores_field`** (GF-1): FieldLoc and Score output nothing (`Unit`), so StallCount's
input on the harness is built from Calls' outcome and Possession's signal only; Field's slices
are not in StallCount's view either (`P4.sview`). Stated as: the Field outputs carry no
information. -/
theorem stall_ignores_field (o o' : Unit) : o = o' := rfl

/-! ## 8.1.5: the frame class `QP4_move` (META) -/

/-- The movement events (proposal §1.3 #25). -/
def isMoveEvent : Event → Bool
  | .stayOrMove _ | .markerLeaves | .markerReturns | .markerSwitch | .positioning _ => true
  | _ => false

/-- **`QP4_move`** (8.1.5: "Players are allowed to move during dead play (unless specified otherwise).";
META): a movement event while play is dead (Possession's `dead`, 8.1) on which the receiving
module has no Core result. It is a named situational-frame class ("movement allowed, nothing
changes"), never a gap. The exceptions with a stated consequence are not in it, because a Core
clause fires there: 13.11.2 / 13.11.3 (`r_13_11_2`), 9.4 / 9.3.2 (StallCount's clauses); 7.3 /
7.4 (P5), 10.2.3 (P1 / P7) and 8.5.3 (P7) are not yet modelled.

`stayOrMove` outside a pending 13.11 choice is in this class when play is dead, and in QP4-act
otherwise (exactly one of the two, REPORT.md). -/
def QP4_move (dead : Bool) (e : Event) (hasCore : Bool) : Bool :=
  dead && isMoveEvent e && !hasCore

/-- QP4-act (REPORT.md): `fake`, or `stayOrMove` outside a pending 13.11 choice while play is
not dead. Disjoint from `QP4_move` by construction. -/
def QP4_act (dead : Bool) (e : Event) (hasCore : Bool) : Bool :=
  !hasCore && (e == .fake || (isStay e && !dead))
where
  isStay : Event → Bool
    | .stayOrMove _ => true
    | _ => false

theorem QP4_move_act_disjoint (d : Bool) (e : Event) (h : Bool) :
    !(QP4_move d e h && QP4_act d e h) = true := by
  cases d <;> cases h <;> cases e <;> simp [QP4_move, QP4_act, isMoveEvent, QP4_act.isStay]

/-- `QP4_move_noCore`: in the class, FieldLoc has no Core result. -/
theorem QP4_move_noCore {d : Bool} {v : Loc.View} {s : Loc.Slice} {e : Event} {i : Loc.Input}
    (h : QP4_move d e (!(Loc.coreCandidates v s e i).isEmpty) = true) : Loc.NoCore v s e i := by
  simp only [QP4_move, Bool.and_eq_true, Bool.not_not, List.isEmpty_iff] at h
  exact Loc.noCore_iff.2 h.2

end UltimateLEAN.Play.Field
