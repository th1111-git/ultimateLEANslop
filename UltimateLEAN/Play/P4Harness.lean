import UltimateLEAN.Play.FieldEnv
import UltimateLEAN.Play.P3Harness
import UltimateLEAN.Play.CallsWitness

/-!
# The P4 harness: Calls + Possession + FieldLoc + Score + StallCount (proposal P4 §5.2)

Pipeline: `seq Calls (seq Env4 (seq Possession (seq FieldLoc (seq Score Stall))))` over the
composite state `G4` and the events `E4 := Event ⊕ Env4Evt`.

* `Env4` is P3's reduced stand-in without `goalScored` (P6's facts only; no rules).
* Views: `CallsView.goalScored := g.score.goal.isSome` (P5, DEC-020: Score's goal is an
  `Option Team`); `Possession.View.discAtPivot :=
  Field.discAtPivot g.loc`; FieldLoc / Score views from `g.pos`.
* Starts (stand-ins for P5, DEFERRED-001): `start₄` (the pull has landed in the central zone),
  `start₄air` (the pull is in the air, untouched); `start₄_proj` relates them to `start₃` /
  `start₃air`.
* **Switchable layer `AfterGoal`** (proposal §4.2; never Core, never a module's Assume or
  Meaningless): with the flag on, from a state with `goal = true` only these events are steps:
  `call goal ..` (14.2), every `respond _` (14.2's contest or retraction, 16.3, 1.12), `discuss`
  (15.7), `check ..`, `verify _`, `delayWarning check _` (14.2's "restart with a check", 10.4,
  10.5). Every other event has no successor. It stands in for 4.1 "Each point ends with the
  scoring of a goal" and 4.5 (P5). With the flag off every event is admitted after a goal.
  `afterGoal_mono`: the relation with the layer on is contained in the one with it off.
-/

namespace UltimateLEAN.Play.P4

open Calls (CallsSlice CallsView CallOutcome PlayStatus)
open Possession (PosOut)

/-! ## The reduced stand-in -/

structure Env4Slice where
  otherStoppage : Bool
  injuryChargedTO : Bool
  markerSwitchedInTO : Bool
  deriving DecidableEq, Repr

inductive Env4Evt
  | injuryChoiceTO
  deriving DecidableEq, Repr

abbrev E4 := Event ⊕ Env4Evt

structure G4 where
  env : Env4Slice
  calls : CallsSlice
  pos : Possession.Slice
  loc : Field.Loc.Slice
  score : Field.Score.Slice
  stall : Stall.Slice
  deriving DecidableEq, Repr

/-! ## Views -/

def stallOutPending (g : G4) : Bool := g.stall.pending.any (·.cls == .stallOut)

def cview (g : G4) : CallsView :=
  { disc := g.pos.disc.view, offence := g.pos.offence,
    checkPendingElsewhere := g.env.otherStoppage || g.pos.checkRequired,
    goalScored := g.score.goal.isSome,
    completedPass := Possession.completedPass g.pos (stallOutPending g) &&
      Possession.noNewCountTen (P3.countAt g.stall.count) g.stall.restartedSinceCatch }

def sview (g : G4) : Stall.View :=
  { callsStatus := g.calls.status, disc := g.pos.disc.view, offence := g.pos.offence,
    pivotRequired := g.pos.pivotReq != .none, retrievalWarned := g.pos.retrievalWarned,
    pivotAfterTurnover := g.pos.pivotAfterTurnover,
    otherStoppage := g.env.otherStoppage || g.pos.checkRequired,
    injuryChargedTO := g.env.injuryChargedTO, markerSwitchedInTO := g.env.markerSwitchedInTO }

def stallOutContested (g : G4) : Bool :=
  g.calls.slot.any fun p => p.kind == .turnover true && p.wasContested

def pview (g : G4) : Possession.View :=
  { callsStatus := g.calls.status, otherStoppage := g.env.otherStoppage,
    countAt := P3.countAt g.stall.count, offenceAtCall := g.stall.pending.map (·.offenceAtCall),
    stallOutContested := stallOutContested g,
    fastClaimPending := g.stall.pending.any (·.fastClaim),
    discAtPivot := Field.discAtPivot g.loc }

def lview (g : G4) : Field.Loc.View := Field.Loc.View.ofPos g.pos

def scview (g : G4) : Field.Score.View := { disc := g.pos.disc, offence := g.pos.offence }

/-! ## The stand-in contract (P2's P6 rows; no rules) -/

def timeOutOpen (g : G4) : Bool := g.stall.pending.any (·.cls == .timeOut)

def envCands (g : G4) (e : E4) (oc : CallOutcome) : List (Env4Slice × Bool) :=
  let x := g.env
  match e with
  | .inl (.timeOut .thrower) =>
    let st := { x with otherStoppage := true }
    [(st, true)] ++ (if live (sview g) then [(st, false)] else [(x, false), (st, false)])
  | .inl .markerSwitch =>
    if timeOutOpen g then [({ x with markerSwitchedInTO := true }, false)] else [(x, false)]
  | .inl (.substitute .marker false) =>
    if timeOutOpen g then [(x, false), ({ x with markerSwitchedInTO := true }, false)]
    else [(x, false)]
  | .inl .timeOutEnds => [({ x with markerSwitchedInTO := false }, false)]
  | .inl (.check _ _) =>
    match oc with
    | .checkedIn _ => [({ x with otherStoppage := false }, false)]
    | _ => [(x, false)]
  | .inl (.call (.injury _) _ _ _) => [({ x with injuryChargedTO := false }, false)]
  | .inl _ => [(x, false)]
  | .inr .injuryChoiceTO =>
    if g.calls.slot.any (·.kind == .injury) then [({ x with injuryChargedTO := true }, false)]
    else [(x, false)]

/-! ## The pipeline -/

abbrev IP := (Unit × CallOutcome) × Bool
abbrev IL := IP × PosOut
abbrev IS := IL × Unit
abbrev IK := IS × Unit

def callsRel : Rel G4 E4 Unit CallsSlice CallOutcome := fun m g e _ s o c =>
  match e with
  | .inl e => Calls.stage.Step m (cview g, g.calls) e () s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.calls ∧ o = .quiet ∧ c = false

def envRel : Rel G4 E4 (Unit × CallOutcome) Env4Slice Bool := fun _ g e i s o c =>
  (s, o) ∈ envCands g e i.2 ∧ c = false

def posRel : Rel G4 E4 IP Possession.Slice PosOut := fun m g e i s o c =>
  match e with
  | .inl e => Possession.stage.Step m (pview g, g.pos) e i.1.2 s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.pos ∧ o = quiet ∧ c = false

def locIn (i : IL) : Field.Loc.Input := (i.1.1.2, i.2)

def locRel : Rel G4 E4 IL Field.Loc.Slice Unit := fun m g e i s o c =>
  match e with
  | .inl e => Field.Loc.stage.Step m (lview g, g.loc) e (locIn i) s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.loc ∧ c = false

def scoreRel : Rel G4 E4 IS Field.Score.Slice Unit := fun m g e i s o c =>
  match e with
  | .inl e => Field.Score.stage.Step m (scview g, g.score) e (locIn i.1) s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.score ∧ c = false

def stallIn (i : IK) : Stall.Input := (((), i.1.1.1.1.2), ⟨i.1.1.2.turnover, i.1.1.1.2⟩)

def stallRel : Rel G4 E4 IK Stall.Slice Unit := fun m g e i s o c =>
  match e with
  | .inl e => Stall.stage.Step m (sview g, g.stall) e (stallIn i) s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.stall ∧ c = false

abbrev Slices :=
  CallsSlice × (Env4Slice × (Possession.Slice × (Field.Loc.Slice × (Field.Score.Slice ×
    Stall.Slice))))
abbrev Outs := CallOutcome × (Bool × (PosOut × (Unit × (Unit × Unit))))

def pipeline : Rel G4 E4 Unit Slices Outs :=
  seq callsRel (seq envRel (seq posRel (seq locRel (seq scoreRel stallRel))))

def pack (t : Slices) : G4 := ⟨t.2.1, t.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2⟩

/-! ## The `AfterGoal` layer -/

/-- The events `AfterGoal` admits after a goal (proposal §4.2). -/
def afterGoalAdmits : E4 → Bool
  | .inl (.call .goal _ _ _) | .inl (.respond _) | .inl .discuss | .inl (.check _ _)
  | .inl (.verify _) | .inl (.delayWarning .check _) => true
  | _ => false

/-- The P4 global step under the frame mode `m` and the `AfterGoal` switch `ag`. -/
def Step4 (ag : Bool) (m : FrameMode) (g : G4) (e : E4) (g' : G4) : Prop :=
  (ag = true → g.score.goal.isSome = true → afterGoalAdmits e = true) ∧ Step pipeline pack m g e g'

/-- **`afterGoal_mono`**: every step with the layer on is a step with it off. -/
theorem afterGoal_mono {m : FrameMode} {g g' : G4} {e : E4} (h : Step4 true m g e g') :
    Step4 false m g e g' := ⟨fun h1 _ => absurd h1 (by decide), h.2⟩

/-! ## Starts (stand-ins for P5, DEFERRED-001) -/

def env₀ : Env4Slice :=
  { otherStoppage := false, injuryChargedTO := false, markerSwitchedInTO := false }

/-- `start₄`: `start₃` with the pull landed in the central zone (the pivot is where the disc
stops, 7.10). -/
def start₄ : G4 :=
  { env := env₀, calls := Calls.init, pos := Possession.posStart, loc := Field.Loc.locStart,
    score := ⟨none⟩, stall := Stall.init }

/-- `start₄air`: `start₃air` with an empty Field. -/
def start₄air : G4 := { start₄ with pos := Possession.posStartAir, loc := Field.Loc.empty }

/-- **`start₄_proj`**: the projections of the P4 starts onto the P3 harness are `start₃` and
`start₃air` (Calls, Possession, StallCount slices; the stand-in's `goalScored` is Score's goal). -/
theorem start₄_proj :
    start₄.calls = P3.start₃.calls ∧ start₄.pos = P3.start₃.pos ∧
      start₄.stall = P3.start₃.stall ∧ start₄.score.goal.isSome = P3.start₃.env.goalScored ∧
    start₄air.calls = P3.start₃air.calls ∧ start₄air.pos = P3.start₃air.pos ∧
      start₄air.stall = P3.start₃air.stall := by decide

def Reach4 (ag : Bool) (m : FrameMode) (g : G4) : Prop :=
  Reachable (Step4 ag m) start₄ g ∨ Reachable (Step4 ag m) start₄air g

/-! ## Executable relation -/

def callsC (m : FrameMode) (g : G4) : E4 → List (CallsSlice × CallOutcome × Bool)
  | .inl e => Calls.candidates m (cview g, g.calls) e
  | .inr _ => if m.alphabetOn then [(g.calls, .quiet, false)] else []

def posC (m : FrameMode) (g : G4) (e : E4) (oc : CallOutcome) :
    List (Possession.Slice × PosOut × Bool) :=
  match e with
  | .inl e => Possession.candidates m (pview g, g.pos) e oc
  | .inr _ => if m.alphabetOn then [(g.pos, quiet, false)] else []

def locC (m : FrameMode) (g : G4) (e : E4) (i : Field.Loc.Input) :
    List (Field.Loc.Slice × Unit × Bool) :=
  match e with
  | .inl e => Field.Loc.candidates m (lview g, g.loc) e i
  | .inr _ => if m.alphabetOn then [(g.loc, (), false)] else []

def scoreC (m : FrameMode) (g : G4) (e : E4) : List (Field.Score.Slice × Unit × Bool) :=
  match e with
  | .inl e => Field.Score.candidates m (scview g, g.score) e
  | .inr _ => if m.alphabetOn then [(g.score, (), false)] else []

def stallC (m : FrameMode) (g : G4) (e : E4) (i : Stall.Input) : List (Stall.Slice × Bool) :=
  match e with
  | .inl e => Stall.candidates m (sview g, g.stall) e i
  | .inr _ => if m.alphabetOn then [(g.stall, false)] else []

/-- All composite results (without the layer), with the flag "some Core clause fired". -/
def cands4C (m : FrameMode) (g : G4) (e : E4) : List (G4 × Bool) :=
  (callsC m g e).flatMap fun (cs, oc, c1) =>
    (envCands g e oc).flatMap fun (en, to) =>
      (posC m g e oc).flatMap fun (ps, po, c2) =>
        (locC m g e (oc, po)).flatMap fun (ls, _, c3) =>
          (scoreC m g e).flatMap fun (ss, _, c4) =>
            (stallC m g e (((), oc), ⟨po.turnover, to⟩)).map fun (st, c5) =>
              (⟨en, cs, ps, ls, ss, st⟩, c1 || (c2 || (c3 || (c4 || c5))))

/-- The layer: no successor after a goal unless the event is admitted. -/
def gate (ag : Bool) (g : G4) (e : E4) : Bool := !(ag && g.score.goal.isSome) || afterGoalAdmits e

def cands4 (ag : Bool) (m : FrameMode) (g : G4) (e : E4) : List G4 :=
  if gate ag g e then (cands4C m g e).map Prod.fst else []

theorem callsC_iff {m : FrameMode} {g : G4} {e : E4} {s : CallsSlice} {o : CallOutcome}
    {c : Bool} : callsRel m g e () s o c ↔ (s, o, c) ∈ callsC m g e := by
  cases e with
  | inl e => exact Calls.rules_iff
  | inr _ =>
    simp only [callsRel, callsC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem posC_iff {m : FrameMode} {g : G4} {e : E4} {i : IP} {s : Possession.Slice}
    {o : PosOut} {c : Bool} : posRel m g e i s o c ↔ (s, o, c) ∈ posC m g e i.1.2 := by
  cases e with
  | inl e => exact Possession.rules_iff
  | inr _ =>
    simp only [posRel, posC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem locC_iff {m : FrameMode} {g : G4} {e : E4} {i : IL} {s : Field.Loc.Slice} {o : Unit}
    {c : Bool} : locRel m g e i s o c ↔ (s, o, c) ∈ locC m g e (locIn i) := by
  cases e with
  | inl e => exact Field.Loc.rules_iff
  | inr _ =>
    simp only [locRel, locC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem scoreC_iff {m : FrameMode} {g : G4} {e : E4} {i : IS} {s : Field.Score.Slice}
    {o : Unit} {c : Bool} : scoreRel m g e i s o c ↔ (s, o, c) ∈ scoreC m g e := by
  cases e with
  | inl e => exact Field.Score.rules_iff
  | inr _ =>
    simp only [scoreRel, scoreC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem stallC_iff {m : FrameMode} {g : G4} {e : E4} {i : IK} {s : Stall.Slice} {o : Unit}
    {c : Bool} : stallRel m g e i s o c ↔ (s, c) ∈ stallC m g e (stallIn i) := by
  cases e with
  | inl e => exact Stall.rules_iff
  | inr _ =>
    simp only [stallRel, stallC]
    cases m <;> simp [FrameMode.alphabetOn]

set_option maxHeartbeats 2000000 in
/-- **`rules_iff` for the harness** (without the layer). -/
theorem step4C_iff {m : FrameMode} {g : G4} {e : E4} {g' : G4} {c : Bool} :
    StepC pipeline pack m g e g' c ↔ (g', c) ∈ cands4C m g e := by
  constructor
  · rintro ⟨⟨cs, en, ps, ls, ss, st⟩, ⟨oc, to, po, u1, u2, u3⟩, hp, hpk⟩
    obtain ⟨c1, c', h1, hrest, hc⟩ := hp
    obtain ⟨c2, c'', h2, hrest2, hc'⟩ := hrest
    obtain ⟨c3, c''', h3, hrest3, hc''⟩ := hrest2
    obtain ⟨c4, c'''', h4, hrest4, hc'''⟩ := hrest3
    obtain ⟨c5, c6, h5, h6, hc''''⟩ := hrest4
    obtain ⟨h2, hc2⟩ := h2
    have h1' := callsC_iff.1 h1
    have h3' := posC_iff.1 h3
    have h4' := locC_iff.1 h4
    have h5' := scoreC_iff.1 h5
    have h6' := stallC_iff.1 h6
    simp only [cands4C, List.mem_flatMap, List.mem_map]
    refine ⟨(cs, oc, c1), h1', (en, to), h2, (ps, po, c3), h3', (ls, u1, c4), h4', (ss, u2, c5),
      h5', (st, c6), h6', ?_⟩
    subst hpk hc hc' hc'' hc''' hc'''' hc2
    simp only [pack, Bool.false_or]
  · intro h
    simp only [cands4C, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨cs, oc, c1⟩, h1, ⟨en, to⟩, h2, ⟨ps, po, c3⟩, h3, ⟨ls, u1, c4⟩, h4,
      ⟨ss, u2, c5⟩, h5, ⟨st, c6⟩, h6, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨(cs, en, ps, ls, ss, st), (oc, to, po, u1, u2, ()),
      ⟨c1, false || (c3 || (c4 || (c5 || c6))), ?_,
        ⟨false, c3 || (c4 || (c5 || c6)), ⟨h2, rfl⟩,
          ⟨c3, c4 || (c5 || c6), ?_, ⟨c4, c5 || c6, ?_, ⟨c5, c6, ?_, ?_, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
        by simp⟩, rfl⟩
    · exact callsC_iff.2 h1
    · exact posC_iff.2 h3
    · exact locC_iff.2 h4
    · exact scoreC_iff.2 h5
    · exact stallC_iff.2 h6

theorem step4_iff {ag : Bool} {m : FrameMode} {g : G4} {e : E4} {g' : G4} :
    Step4 ag m g e g' ↔ g' ∈ cands4 ag m g e := by
  unfold Step4 cands4 gate
  constructor
  · rintro ⟨hg, c, h⟩
    have : (!(ag && g.score.goal.isSome) || afterGoalAdmits e) = true := by
      cases ag <;> cases hgl : g.score.goal.isSome <;> simp_all
    rw [if_pos this]
    exact List.mem_map.2 ⟨(g', c), step4C_iff.1 h, rfl⟩
  · intro h
    split at h
    · rename_i hgt
      obtain ⟨⟨g'', c⟩, hm, rfl⟩ := List.mem_map.1 h
      refine ⟨fun h1 h2 => ?_, c, step4C_iff.2 hm⟩
      simp_all
    · simp at h

/-! ## Explicit paths -/

def runPath4 (ag : Bool) (m : FrameMode) : G4 → List (E4 × Nat) → Option G4
  | g, [] => some g
  | g, (e, k) :: rest =>
    match (cands4 ag m g e)[k]? with
    | some g' => runPath4 ag m g' rest
    | none => none

theorem steps_of_run4 {ag : Bool} {m : FrameMode} {g t : G4} {path : List (E4 × Nat)}
    (h : runPath4 ag m g path = some t) : Steps (Step4 ag m) g (path.map Prod.fst) t := by
  induction path generalizing g with
  | nil => simp only [runPath4, Option.some.injEq] at h; subst h; exact .nil
  | cons x rest ih =>
    obtain ⟨e, k⟩ := x
    simp only [runPath4] at h
    split at h
    · rename_i g' hg'
      exact .cons (step4_iff.2 (List.mem_of_getElem? hg')) (ih h)
    · cases h

theorem reach_of_run4 {ag : Bool} {m : FrameMode} {t : G4} (path : List (E4 × Nat))
    (h : runPath4 ag m start₄ path = some t) : Reach4 ag m t :=
  Or.inl (reachable_of_steps .start (steps_of_run4 h))

theorem reach_of_run4air {ag : Bool} {m : FrameMode} {t : G4} (path : List (E4 × Nat))
    (h : runPath4 ag m start₄air path = some t) : Reach4 ag m t :=
  Or.inr (reachable_of_steps .start (steps_of_run4 h))

/-- Reachability with the layer on implies reachability with it off. -/
theorem reach4_mono {m : FrameMode} {g : G4} (h : Reach4 true m g) : Reach4 false m g := by
  have key : ∀ {g₀ g : G4}, Reachable (Step4 true m) g₀ g → Reachable (Step4 false m) g₀ g := by
    intro g₀ g h
    induction h with
    | start => exact .start
    | step _ hs ih => exact .step ih (afterGoal_mono hs)
  rcases h with h | h
  · exact Or.inl (key h)
  · exact Or.inr (key h)

abbrev ev (e : Event) (k : Nat := 0) : E4 × Nat := (.inl e, k)

/-! ## Totality under `full` (both settings of the layer, both starts) -/

/-- Every stage is total under `full`, so without the layer the composite is total under `full`
from every state. With the layer on, a goal state has no successor for the events outside
`afterGoalAdmits` (the stand-in for the end of the point, P5); `total4_full` is stated for the
layer off. -/
theorem total4_full (g : G4) (e : E4) : ∃ g', Step4 false .full g e g' := by
  have hc : ∃ x, x ∈ callsC .full g e := by
    cases e with
    | inl e =>
      obtain ⟨s, o, c, h⟩ := Calls.total_full (cview g, g.calls) e () trivial
      exact ⟨_, Calls.rules_iff.1 h⟩
    | inr _ => exact ⟨_, List.mem_singleton_self _⟩
  obtain ⟨⟨cs, oc, c1⟩, h1⟩ := hc
  have he : ∃ x, x ∈ envCands g e oc := by
    unfold envCands
    split <;> (try split) <;> (try split) <;> exact ⟨_, List.mem_cons_self⟩
  obtain ⟨⟨en, to⟩, h2⟩ := he
  have hp : ∃ x, x ∈ posC .full g e oc := by
    cases e with
    | inl e =>
      obtain ⟨s, o, c, h⟩ := Possession.total_full (pview g, g.pos) e oc trivial
      exact ⟨_, Possession.rules_iff.1 h⟩
    | inr _ => exact ⟨_, List.mem_singleton_self _⟩
  obtain ⟨⟨ps, po, c3⟩, h3⟩ := hp
  have hl : ∃ x, x ∈ locC .full g e (oc, po) := by
    cases e with
    | inl e =>
      obtain ⟨s, o, c, h⟩ := Field.Loc.total_full (lview g, g.loc) e (oc, po) trivial
      exact ⟨_, Field.Loc.rules_iff.1 h⟩
    | inr _ => exact ⟨_, List.mem_singleton_self _⟩
  obtain ⟨⟨ls, u1, c4⟩, h4⟩ := hl
  have hs : ∃ x, x ∈ scoreC .full g e := by
    cases e with
    | inl e =>
      obtain ⟨s, o, c, h⟩ := Field.Score.total_full (scview g, g.score) e (oc, po) trivial
      exact ⟨_, Field.Score.rules_iff.1 h⟩
    | inr _ => exact ⟨_, List.mem_singleton_self _⟩
  obtain ⟨⟨ss, u2, c5⟩, h5⟩ := hs
  have hk : ∃ x, x ∈ stallC .full g e (((), oc), ⟨po.turnover, to⟩) := by
    cases e with
    | inl e =>
      obtain ⟨s, o, c, h⟩ := Stall.total_full (sview g, g.stall) e (((), oc), ⟨po.turnover, to⟩)
        trivial
      exact ⟨_, Stall.rules_iff.1 h⟩
    | inr _ => exact ⟨_, List.mem_singleton_self _⟩
  obtain ⟨⟨st, c6⟩, h6⟩ := hk
  refine ⟨⟨en, cs, ps, ls, ss, st⟩, step4_iff.2 ?_⟩
  simp only [cands4, gate, Bool.false_and, Bool.not_false, Bool.true_or, if_true]
  refine List.mem_map.2 ⟨(_, c1 || (c3 || (c4 || (c5 || c6)))), ?_, rfl⟩
  simp only [cands4C, List.mem_flatMap, List.mem_map]
  exact ⟨_, h1, _, h2, _, h3, _, h4, _, h5, _, h6, rfl⟩

end UltimateLEAN.Play.P4
