import UltimateLEAN.Play.StartTypes

/-!
# StartOfPlay: the transcribed clauses (phase P5; proposal `proposals/P5-stepA.md` rev. 2, §1)

Conventions (as Possession, P3 §4): each clause has a guard `g_<name> : Bool` and an effect
`e_<name> : Slice`; the constructor is `Core .<name> v s e i (e_<name> …)` under
`g_<name> … = true`. Every guard names the event it fires on. Unmentioned fields are copied.

`Core` has one constructor per clause (8), indexed by `Clause`. `fire` is the executable version;
`core_iff` proves they agree. No two clauses share an event, so the module is deterministic
(`core_det`).

What is not here (other owners): 7.1 (`Possession.Core.r_7_1`); 7.8 (`Possession.Core.r_7_8`;
reading R-b removed, DEC-025); 7.10 / 7.12 possession halves (Possession); 7.5.2 (Calls' `r_7_5_2_ground`, FieldLoc's
`r_7_5_2_brick`); 7.5.1's count (StallCount's `r_7_5_1`, `r_7_5_1_check`); 4.5 in the other
modules (`r_4_5` in Calls, Possession, FieldLoc, Score, StallCount; `newPoint_sync`).
-/

namespace UltimateLEAN.Play.Start

open Possession (DiscState PivotReq)

/-- One tag per Core constructor (8). -/
inductive Clause
  | r_4_5 | r_5_3 | r_7_2_signal | r_7_2_pull | fact_offTouched
  | r_7_5_1_res | r_7_5_1_pivot | r_7_5_1_restart
  deriving DecidableEq, Repr

def Clause.all : List Clause :=
  [.r_4_5, .r_5_3, .r_7_2_signal, .r_7_2_pull, .fact_offTouched, .r_7_5_1_res, .r_7_5_1_pivot,
   .r_7_5_1_restart]

theorem Clause.mem_all (c : Clause) : c ∈ Clause.all := by cases c <;> decide

/-! ## Guards and effects -/

section GuardsEffects
variable (v : View) (s : Slice) (e : Event) (i : Input)

/-- 4.5 (`r_4_5`): the next point starts (DEC-012), after a goal (DEC-014: `newPointDue`). -/
def g_r_4_5 : Bool :=
  match e with
  | .pointStarts => v.newPointDue
  | _ => false
/-- The new point: no signal, no touch, no false start; a goal has now been scored in the game
(5.3). -/
def e_r_4_5 : Slice := { init with prevGoal := true }

/-- 5.3 (`r_5_3`): a substitution "after a goal is scored and before their team signals
readiness for the pull". In the goal state (Score's goal recorded, the next point not started)
the team has not signalled readiness for the next pull; in the next point before the release, the
team's flag is read. (The side of the role is relative to the current offence, Q13.) -/
def g_r_5_3 : Bool :=
  match e with
  | .substitute r _ => v.goal.isSome || (s.prevGoal && v.disc == .notInPlay && !readyOf s r.side)
  | _ => false

/-- 7.2 (`r_7_2_signal`): a readiness signal before the pull is released. -/
def g_r_7_2_signal : Bool :=
  match e with
  | .signalReady _ => v.disc == .notInPlay
  | _ => false
def e_r_7_2_signal : Slice :=
  match e with
  | .signalReady sd => setReady s sd
  | _ => s

/-- 7.2 (`r_7_2_pull`): the pull is released after both teams have signalled readiness. -/
def g_r_7_2_pull : Bool :=
  e == .pullReleased && v.disc == .notInPlay && s.readyO && s.readyD

/-- 7.5 (`fact_offTouched`): the offence touches the disc for the first time in the point. -/
def g_fact_offTouched : Bool := offTouch v e && !s.offTouched
def e_fact_offTouched : Slice := { s with offTouched := true }

/-- 7.5.1 (`r_7_5_1_res`): an accepted false start called by the defence. -/
def g_r_7_5_1_res : Bool := e == .respond .accept && fsAccepted i
def e_r_7_5_1_res : Slice :=
  { s with fs := if pivotDone v then .restartAsTO else .awaitPivot }

/-- 7.5.1 (`r_7_5_1_pivot`): the thrower establishes the pivot. -/
def g_r_7_5_1_pivot : Bool :=
  (match e with
   | .pivotEstablished _ => true
   | _ => false) && s.fs == .awaitPivot
def e_r_7_5_1_pivot : Slice := { s with fs := .restartAsTO }

/-- 7.5.1 (`r_7_5_1_restart`): "play restarts", at the check-in (Calls' `checkedIn`). -/
def g_r_7_5_1_restart : Bool :=
  (match e with
   | .check _ _ => true
   | _ => false) && checkedInB i && s.fs == .restartAsTO
def e_r_7_5_1_restart : Slice := { s with fs := .none }

end GuardsEffects

/-! ## Core: the transcribed clauses -/

inductive Core : Clause → View → Slice → Event → Input → Slice → Prop
  /-- 4.5: "After a goal is scored, and the game has not been won or half time has not been
  reached: 4.5.1. the next point starts immediately; ..." 4.4: "The first point of each half starts when
  the half starts." (The first point of the game is the global start; DEC-012: the start of a
  later point is the input event `pointStarts`; DEC-018: the condition is `newPointDue`.)
  GAP-014 (K1): a contested goal call restarts with a check (14.2) while `pointStarts` reads
  Score's goal fact. -/
  | r_4_5 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_4_5 v e = true) :
      Core .r_4_5 v s e i e_r_4_5
  /-- 5.3: "A team may make unlimited substitutions after a goal is scored and before their
  team signals readiness for the pull." (Nothing in the slice changes: roles, not players, Q13.)
  GAP-015 (K6): a substitution after the signal, or before the first point of the game. -/
  | r_5_3 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_5_3 v s e = true) :
      Core .r_5_3 v s e i s
  /-- 7.2: "The pull may be made only after both teams have signalled their readiness by having the
  puller and a player on offence raise a hand above their head." (The signal.) -/
  | r_7_2_signal {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_7_2_signal v e = true) :
      Core .r_7_2_signal v s e i (e_r_7_2_signal s e)
  /-- 7.2 (as above): the pull made after both signals (the permission; nothing changes here, the
  release is Possession's `r_7_1`). GAP-015 (K3): a pull without both signals. -/
  | r_7_2_pull {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_7_2_pull v s e = true) :
      Core .r_7_2_pull v s e i s
  /-- Not a rule clause: the fact 7.5 refers to, "This must be called before the offence touches
  the disc (7.8 still applies)." (A `fact_` constructor: it records the fact the event describes.
  GAP-018 (K16): after a dropped-pull turnover "the offence" is the pulling team.) -/
  | fact_offTouched {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_fact_offTouched v s e = true) :
      Core .fact_offTouched v s e i (e_fact_offTouched s)
  /-- 7.5.1: "If the defence chooses to call a false start, the thrower must establish a pivot
  point as per 7.9, 7.10, 7.11, or 7.12 and then play restarts as soon as possible as if a time-out had
  been called at that location." (QP1-1: at the resolution `accepted`.) GAP-018 (K8): after a
  dropped-pull turnover none of 7.9–7.12 applies. -/
  | r_7_5_1_res {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_7_5_1_res e i = true) :
      Core .r_7_5_1_res v s e i (e_r_7_5_1_res v s)
  /-- 7.5.1 (as above): "the thrower must establish a pivot point". -/
  | r_7_5_1_pivot {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_7_5_1_pivot s e = true) :
      Core .r_7_5_1_pivot v s e i (e_r_7_5_1_pivot s)
  /-- 7.5.1 (as above): "and then play restarts as soon as possible as if a time-out had been called at
  that location" (the restart; 20.3.6's count is StallCount's `r_7_5_1` / `r_7_5_1_check`, DEC-017;
  GAP-003 (K9): its 7.5.1 instance). -/
  | r_7_5_1_restart {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_7_5_1_restart s e i = true) :
      Core .r_7_5_1_restart v s e i (e_r_7_5_1_restart s)

/-! ## The executable version -/

def guard : Clause → View → Slice → Event → Input → Bool
  | .r_4_5, v, _, e, _ => g_r_4_5 v e
  | .r_5_3, v, s, e, _ => g_r_5_3 v s e
  | .r_7_2_signal, v, _, e, _ => g_r_7_2_signal v e
  | .r_7_2_pull, v, s, e, _ => g_r_7_2_pull v s e
  | .fact_offTouched, v, s, e, _ => g_fact_offTouched v s e
  | .r_7_5_1_res, _, _, e, i => g_r_7_5_1_res e i
  | .r_7_5_1_pivot, _, s, e, _ => g_r_7_5_1_pivot s e
  | .r_7_5_1_restart, _, s, e, i => g_r_7_5_1_restart s e i

def eff : Clause → View → Slice → Event → Input → Slice
  | .r_4_5, _, _, _, _ => e_r_4_5
  | .r_5_3, _, s, _, _ => s
  | .r_7_2_signal, _, s, e, _ => e_r_7_2_signal s e
  | .r_7_2_pull, _, s, _, _ => s
  | .fact_offTouched, _, s, _, _ => e_fact_offTouched s
  | .r_7_5_1_res, v, s, _, _ => e_r_7_5_1_res v s
  | .r_7_5_1_pivot, _, s, _, _ => e_r_7_5_1_pivot s
  | .r_7_5_1_restart, _, s, _, _ => e_r_7_5_1_restart s

def fire (c : Clause) (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  Calls.guardIf (guard c v s e i) (eff c v s e i)

theorem core_iff {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice} :
    Core c v s e i s' ↔ fire c v s e i = some s' := by
  constructor
  · intro h
    cases h <;> simp_all [fire, guard, eff, Calls.guardIf]
  · intro h
    simp only [fire, Calls.guardIf_eq_some] at h
    obtain ⟨hg, rfl⟩ := h
    cases c
    · exact .r_4_5 hg
    · exact .r_5_3 hg
    · exact .r_7_2_signal hg
    · exact .r_7_2_pull hg
    · exact .fact_offTouched hg
    · exact .r_7_5_1_res hg
    · exact .r_7_5_1_pivot hg
    · exact .r_7_5_1_restart hg

/-- The event each clause fires on (one event family per clause; no two clauses share one). -/
def evKind : Event → Nat
  | .pointStarts => 1
  | .substitute _ _ => 2
  | .signalReady _ => 3
  | .pullReleased => 4
  | .catchDisc _ | .discContact _ _ | .pickUp _ | .possessionEstablished _ _ _ => 5
  | .respond _ => 6
  | .pivotEstablished _ => 7
  | .check _ _ => 8
  | _ => 0

def Clause.kind : Clause → Nat
  | .r_4_5 => 1
  | .r_5_3 => 2
  | .r_7_2_signal => 3
  | .r_7_2_pull => 4
  | .fact_offTouched => 5
  | .r_7_5_1_res => 6
  | .r_7_5_1_pivot => 7
  | .r_7_5_1_restart => 8

theorem guard_kind {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (h : guard c v s e i = true) : evKind e = c.kind := by
  cases c <;> cases e <;>
    simp_all [guard, evKind, Clause.kind, g_r_4_5, g_r_5_3, g_r_7_2_signal, g_r_7_2_pull,
      g_fact_offTouched, offTouch, g_r_7_5_1_res, g_r_7_5_1_pivot, g_r_7_5_1_restart]

theorem kind_inj {c₁ c₂ : Clause} (h : c₁.kind = c₂.kind) : c₁ = c₂ := by
  cases c₁ <;> cases c₂ <;> simp_all [Clause.kind]

/-- **`core_det`**: StartOfPlay's Core clauses never compete (no two share an event). -/
theorem core_det {c₁ c₂ : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s₁ s₂ : Slice}
    (h₁ : Core c₁ v s e i s₁) (h₂ : Core c₂ v s e i s₂) : s₁ = s₂ := by
  rw [core_iff, fire, Calls.guardIf_eq_some] at h₁ h₂
  obtain ⟨g₁, rfl⟩ := h₁
  obtain ⟨g₂, rfl⟩ := h₂
  have := kind_inj ((guard_kind g₁).symm.trans (guard_kind g₂))
  subst this
  rfl

end UltimateLEAN.Play.Start
