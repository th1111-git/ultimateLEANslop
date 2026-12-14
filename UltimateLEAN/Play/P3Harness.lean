import UltimateLEAN.Play.PossEnv

/-!
# The P3 harness: Calls + Possession + StallCount with the reduced stand-in (proposal P3 §3.7)

Pipeline: `seq Calls (seq Env3 (seq Possession Stall))` over the composite state `G3` and the
events `E3 := Event ⊕ Env3Evt`.

`Env3` is the reduced stand-in (no rules). It keeps only the facts owned by P4–P6:
`goalScored` (P4); `otherStoppage`, `injuryChargedTO`, `markerSwitchedInTO` and the
time-out signal (P6), with P2's contract rows for `timeOut thrower`, `markerSwitch`,
`substitute marker`, `timeOutEnds`, `check`, `call injury`; and the stand-in event
`injuryChoiceTO`. Gone from P2's stand-in: `catch` (now `Event.catchDisc`), `warn85` (now
`delayWarning retrieval`), and every P3-owned row (disc, offence, pivot, warning, turnover).

The stand-in's own flag is always `false`: it is not a module, and never counts as a Core
clause for coverage.
-/

namespace UltimateLEAN.Play.P3

open Calls (CallsSlice CallsView CallOutcome DiscView PlayStatus)

/-! ## The reduced stand-in -/

structure Env3Slice where
  goalScored : Bool
  otherStoppage : Bool
  injuryChargedTO : Bool
  markerSwitchedInTO : Bool
  deriving DecidableEq, Repr

/-- The 19.1.2 choice to charge a time-out (P6). -/
inductive Env3Evt
  | injuryChoiceTO
  deriving DecidableEq, Repr

abbrev E3 := Event ⊕ Env3Evt

/-- The composite state: stand-in, Calls, Possession and StallCount slices. -/
structure G3 where
  env : Env3Slice
  calls : CallsSlice
  pos : Possession.Slice
  stall : Stall.Slice
  deriving DecidableEq, Repr

/-! ## Views (proposal §3.7) -/

/-- StallCount's count as 13.2.2 reads it. -/
def countAt : UltimateLEAN.StallCount → Possession.CountAt
  | .uttered x => if x.val = 9 then .nine else if x.val = 10 then .ten else .other
  | .restartAt _ => .other

/-- StallCount holds a pending stall-out call (DEC-006). -/
def stallOutPending (g : G3) : Bool := g.stall.pending.any (·.cls == .stallOut)

/-- DEC-006 / DEC-008: `completedPass` from Possession's slice, StallCount's pending stall-out
call, and the read-time test `noNewCountTen` (StallCount's count and `restartedSinceCatch`). -/
def cview (g : G3) : CallsView :=
  { disc := g.pos.disc.view, offence := g.pos.offence,
    checkPendingElsewhere := g.env.otherStoppage || g.pos.checkRequired,
    goalScored := g.env.goalScored,
    completedPass := Possession.completedPass g.pos (stallOutPending g) &&
      Possession.noNewCountTen (countAt g.stall.count) g.stall.restartedSinceCatch }

/-- **`completedPass_not_13_4_1`** (DEC-006, restated by DEC-008): a holder whose count was
restarted after the catch and then reached "ten" (13.4.1: "the thrower still has possession")
never gets `completedPass`, whatever the earlier completed pass. -/
theorem completedPass_not_13_4_1 (g : G3) (h : countAt g.stall.count = .ten)
    (hr : g.stall.restartedSinceCatch = true) :
    (cview g).completedPass = false := by
  simp [cview, h, hr, Possession.noNewCountTen]

def sview (g : G3) : Stall.View :=
  { callsStatus := g.calls.status, disc := g.pos.disc.view, offence := g.pos.offence,
    pivotRequired := g.pos.pivotReq != .none, retrievalWarned := g.pos.retrievalWarned,
    pivotAfterTurnover := g.pos.pivotAfterTurnover,
    otherStoppage := g.env.otherStoppage || g.pos.checkRequired,
    injuryChargedTO := g.env.injuryChargedTO, markerSwitchedInTO := g.env.markerSwitchedInTO }

/-- The pending Calls slot is a contested 13.2 turnover call (DEC-005). -/
def stallOutContested (g : G3) : Bool :=
  g.calls.slot.any fun p => p.kind == .turnover true && p.wasContested

def pview (g : G3) : Possession.View :=
  { callsStatus := g.calls.status, otherStoppage := g.env.otherStoppage,
    countAt := countAt g.stall.count, offenceAtCall := g.stall.pending.map (·.offenceAtCall),
    stallOutContested := stallOutContested g,
    fastClaimPending := g.stall.pending.any (·.fastClaim) }

/-! ## The stand-in contract (P2's P6 rows; no rules) -/

def timeOutOpen (g : G3) : Bool := g.stall.pending.any (·.cls == .timeOut)

/-- The alternatives (new stand-in slice, time-out signal) for an event. -/
def envCands (g : G3) (e : E3) (oc : CallOutcome) : List (Env3Slice × Bool) :=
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

def callsRel : Rel G3 E3 Unit CallsSlice CallOutcome := fun m g e _ s o c =>
  match e with
  | .inl e => Calls.stage.Step m (cview g, g.calls) e () s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.calls ∧ o = .quiet ∧ c = false

def envRel : Rel G3 E3 (Unit × CallOutcome) Env3Slice Bool := fun _ g e i s o c =>
  (s, o) ∈ envCands g e i.2 ∧ c = false

def posRel : Rel G3 E3 ((Unit × CallOutcome) × Bool) Possession.Slice Possession.PosOut :=
  fun m g e i s o c =>
    match e with
    | .inl e => Possession.stage.Step m (pview g, g.pos) e i.1.2 s o c
    | .inr _ => m.alphabetOn = true ∧ s = g.pos ∧ o = quiet ∧ c = false

/-- StallCount's input: Calls' outcome, Possession's turnover signal and the stand-in's
time-out signal. -/
def stallIn (i : ((Unit × CallOutcome) × Bool) × Possession.PosOut) : Stall.Input :=
  (((), i.1.1.2), ⟨i.2.turnover, i.1.2⟩)

def stallRel : Rel G3 E3 (((Unit × CallOutcome) × Bool) × Possession.PosOut) Stall.Slice Unit :=
  fun m g e i s o c =>
    match e with
    | .inl e => Stall.stage.Step m (sview g, g.stall) e (stallIn i) s o c
    | .inr _ => m.alphabetOn = true ∧ s = g.stall ∧ c = false

abbrev Slices := CallsSlice × (Env3Slice × (Possession.Slice × Stall.Slice))
abbrev Outs := CallOutcome × (Bool × (Possession.PosOut × Unit))

/-- `seq Calls (seq Env3 (seq Possession Stall))`. -/
def pipeline : Rel G3 E3 Unit Slices Outs :=
  seq callsRel (seq envRel (seq posRel stallRel))

def pack (t : Slices) : G3 := ⟨t.2.1, t.1, t.2.2.1, t.2.2.2⟩

def Step3 (m : FrameMode) : G3 → E3 → G3 → Prop := Step pipeline pack m

/-! ## Starts (stand-ins for P5, DEFERRED-001) -/

def env₀ : Env3Slice :=
  { goalScored := false, otherStoppage := false, injuryChargedTO := false,
    markerSwitchedInTO := false }

/-- `start₃`: the pull has landed, team A receives (P2's `start₂`; `start₃_proj`). -/
def start₃ : G3 :=
  { env := env₀, calls := Calls.init, pos := Possession.posStart, stall := Stall.init }

/-- `start₃air`: the pull is in the air, untouched (B4, B5, 13.1.4). -/
def start₃air : G3 := { start₃ with pos := Possession.posStartAir }

/-- States reachable from either start. -/
def Reach3 (m : FrameMode) (g : G3) : Prop :=
  Reachable (Step3 m) start₃ g ∨ Reachable (Step3 m) start₃air g

/-- **`start₃_proj`**: the projection of `start₃` onto P2's harness is `start₂`. -/
theorem start₃_proj :
    P2.cview P2.start₂ = cview start₃ ∧ P2.sview P2.start₂ = sview start₃ ∧
      P2.start₂.calls = start₃.calls ∧ P2.start₂.stall = start₃.stall := by decide

/-! ## Executable relation -/

def callsC (m : FrameMode) (g : G3) : E3 → List (CallsSlice × CallOutcome × Bool)
  | .inl e => Calls.candidates m (cview g, g.calls) e
  | .inr _ => if m.alphabetOn then [(g.calls, .quiet, false)] else []

def posC (m : FrameMode) (g : G3) (e : E3) (oc : CallOutcome) :
    List (Possession.Slice × Possession.PosOut × Bool) :=
  match e with
  | .inl e => Possession.candidates m (pview g, g.pos) e oc
  | .inr _ => if m.alphabetOn then [(g.pos, quiet, false)] else []

def stallC (m : FrameMode) (g : G3) (e : E3) (i : Stall.Input) : List (Stall.Slice × Bool) :=
  match e with
  | .inl e => Stall.candidates m (sview g, g.stall) e i
  | .inr _ => if m.alphabetOn then [(g.stall, false)] else []

/-- All composite results, with the flag "some Core clause fired". -/
def cands3C (m : FrameMode) (g : G3) (e : E3) : List (G3 × Bool) :=
  (callsC m g e).flatMap fun (cs, oc, c1) =>
    (envCands g e oc).flatMap fun (en, to) =>
      (posC m g e oc).flatMap fun (ps, po, c2) =>
        (stallC m g e (((), oc), ⟨po.turnover, to⟩)).map fun (st, c3) =>
          (⟨en, cs, ps, st⟩, c1 || (c2 || c3))

def cands3 (m : FrameMode) (g : G3) (e : E3) : List G3 := (cands3C m g e).map Prod.fst

theorem callsC_iff {m : FrameMode} {g : G3} {e : E3} {s : CallsSlice} {o : CallOutcome}
    {c : Bool} : callsRel m g e () s o c ↔ (s, o, c) ∈ callsC m g e := by
  cases e with
  | inl e => exact Calls.rules_iff
  | inr _ =>
    simp only [callsRel, callsC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem posC_iff {m : FrameMode} {g : G3} {e : E3} {i : (Unit × CallOutcome) × Bool}
    {s : Possession.Slice} {o : Possession.PosOut} {c : Bool} :
    posRel m g e i s o c ↔ (s, o, c) ∈ posC m g e i.1.2 := by
  cases e with
  | inl e => exact Possession.rules_iff
  | inr _ =>
    simp only [posRel, posC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem stallC_iff {m : FrameMode} {g : G3} {e : E3}
    {i : ((Unit × CallOutcome) × Bool) × Possession.PosOut} {s : Stall.Slice}
    {o : Unit} {c : Bool} : stallRel m g e i s o c ↔ (s, c) ∈ stallC m g e (stallIn i) := by
  cases e with
  | inl e => exact Stall.rules_iff
  | inr _ =>
    simp only [stallRel, stallC]
    cases m <;> simp [FrameMode.alphabetOn]

/-- **`rules_iff` for the harness**: the composite step and the executable candidates agree
exactly, under every frame mode. -/
theorem step3C_iff {m : FrameMode} {g : G3} {e : E3} {g' : G3} {c : Bool} :
    StepC pipeline pack m g e g' c ↔ (g', c) ∈ cands3C m g e := by
  constructor
  · rintro ⟨⟨cs, en, ps, st⟩, ⟨oc, to, po, u⟩, hp, hpk⟩
    obtain ⟨c1, c', h1, hrest, hc⟩ := hp
    obtain ⟨c2, c'', h2, hrest2, hc'⟩ := hrest
    obtain ⟨c3, c4, h3, h4, hc''⟩ := hrest2
    obtain ⟨h2, hc2⟩ := h2
    have h3' := posC_iff.1 h3
    have h4' := stallC_iff.1 h4
    simp only [cands3C, List.mem_flatMap, List.mem_map]
    refine ⟨(cs, oc, c1), callsC_iff.1 h1, (en, to), h2, (ps, po, c3), h3',
      (st, c4), h4', ?_⟩
    subst hpk hc hc' hc'' hc2
    simp only [pack, Bool.false_or]
  · intro h
    simp only [cands3C, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨cs, oc, c1⟩, h1, ⟨en, to⟩, h2, ⟨ps, po, c3⟩, h3, ⟨st, c4⟩, h4, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨(cs, en, ps, st), (oc, to, po, ()), ⟨c1, false || (c3 || c4), callsC_iff.2 h1,
      ⟨false, c3 || c4, ⟨h2, rfl⟩, ⟨c3, c4, ?_, ?_, rfl⟩, rfl⟩, by simp⟩, rfl⟩
    · exact posC_iff.2 h3
    · exact stallC_iff.2 h4

theorem step3_iff {m : FrameMode} {g : G3} {e : E3} {g' : G3} :
    Step3 m g e g' ↔ g' ∈ cands3 m g e := by
  constructor
  · rintro ⟨c, h⟩
    exact List.mem_map.2 ⟨(g', c), step3C_iff.1 h, rfl⟩
  · intro h
    obtain ⟨⟨g'', c⟩, hm, rfl⟩ := List.mem_map.1 h
    exact ⟨c, step3C_iff.2 hm⟩

/-! ## Explicit paths -/

def runPath3 (m : FrameMode) : G3 → List (E3 × Nat) → Option G3
  | g, [] => some g
  | g, (e, k) :: rest =>
    match (cands3 m g e)[k]? with
    | some g' => runPath3 m g' rest
    | none => none

theorem steps_of_run3 {m : FrameMode} {g t : G3} {path : List (E3 × Nat)}
    (h : runPath3 m g path = some t) : Steps (Step3 m) g (path.map Prod.fst) t := by
  induction path generalizing g with
  | nil => simp only [runPath3, Option.some.injEq] at h; subst h; exact .nil
  | cons x rest ih =>
    obtain ⟨e, k⟩ := x
    simp only [runPath3] at h
    split at h
    · rename_i g' hg'
      exact .cons (step3_iff.2 (List.mem_of_getElem? hg')) (ih h)
    · cases h

theorem reach_of_run3 {m : FrameMode} {t : G3} (path : List (E3 × Nat))
    (h : runPath3 m start₃ path = some t) : Reach3 m t :=
  Or.inl (reachable_of_steps .start (steps_of_run3 h))

theorem reach_of_run3air {m : FrameMode} {t : G3} (path : List (E3 × Nat))
    (h : runPath3 m start₃air path = some t) : Reach3 m t :=
  Or.inr (reachable_of_steps .start (steps_of_run3 h))

/-- An ordinary event, candidate `k`. -/
abbrev ev (e : Event) (k : Nat := 0) : E3 × Nat := (.inl e, k)

end UltimateLEAN.Play.P3
