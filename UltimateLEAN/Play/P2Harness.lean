import UltimateLEAN.Play.StallStage
import UltimateLEAN.Play.CallsStage

/-!
# The P2 harness: stand-in environment and the Calls + StallCount pipeline (proposal P2 §3.6, §6.2)

P3–P7 do not exist yet. The facts they own (disc status, offence, pivot required, the 8.5
warning, time-out status, the injury choice, the turnover signal) are produced by a
**stand-in** stage that contains **no rules** (encoding choice E-3). It sits between Calls and
StallCount. Its contract (proposal §3.6) is a list of proof obligations that P3–P7 must
discharge as their Guarantees:

* the stand-in is deterministic only where the text itself fixes the outcome; where an owning
  module must decide, it offers **every** candidate outcome as alternatives, so no outcome
  owned by P3–P7 is fixed in P2;
* a few physical events do not exist yet (catch, 8.5 warning, injury choice). They are the
  stand-in events `EnvEvt`, outside `Event`, and change only the stand-in slice.

Pipeline: `seq Calls (seq Env Stall)` (Framework `seq`), over the composite state `G2` and the
events `E2 := Event ⊕ EnvEvt`. Stand-in events are outside the Calls and StallCount alphabets.

The stand-in's own flag is always `false`: it is not a module, and never counts as a Core
clause for coverage.
-/

namespace UltimateLEAN.Play.P2

open Calls (CallsSlice CallsView CallOutcome DiscView PlayStatus)

/-! ## The stand-in slice and events -/

/-- The stand-in slice (proposal §3.6). The first four give Calls' `CallsView`; the rest are
StallCount's view fields owned by P3 / P6, plus `pivotFromTurnover` (the next pivot is the one
after a turnover; false at `start₂`, where the pull set the pivot). -/
structure EnvSlice where
  disc : DiscView
  offence : Team
  goalScored : Bool
  otherStoppage : Bool
  pivotRequired : Bool
  retrievalWarned : Bool
  pivotAfterTurnover : Bool
  injuryChargedTO : Bool
  markerSwitchedInTO : Bool
  pivotFromTurnover : Bool
  deriving DecidableEq, Repr

/-- Stand-in events (proposal §3.6), outside `Event`:
* `catch by_`: the disc in the air is caught by `by_` (P3's catch);
* `warn85`: the 8.5.2 delay warning after a turnover (P3);
* `injuryChoiceTO`: the 19.1.2 choice to charge a time-out (P6). -/
inductive EnvEvt
  | catch (by_ : Side)
  | warn85
  | injuryChoiceTO
  deriving DecidableEq, Repr

/-- The events of the P2 harness. -/
abbrev E2 := Event ⊕ EnvEvt

/-- The composite state: stand-in, Calls and StallCount slices. -/
structure G2 where
  env : EnvSlice
  calls : CallsSlice
  stall : Stall.Slice
  deriving DecidableEq, Repr

/-! ## Views -/

def cview (g : G2) : CallsView :=
  { disc := g.env.disc, offence := g.env.offence, checkPendingElsewhere := g.env.otherStoppage,
    goalScored := g.env.goalScored, completedPass := false }

def sview (g : G2) : Stall.View :=
  { callsStatus := g.calls.status, disc := g.env.disc, offence := g.env.offence,
    pivotRequired := g.env.pivotRequired, retrievalWarned := g.env.retrievalWarned,
    pivotAfterTurnover := g.env.pivotAfterTurnover, otherStoppage := g.env.otherStoppage,
    injuryChargedTO := g.env.injuryChargedTO, markerSwitchedInTO := g.env.markerSwitchedInTO }

/-! ## The stand-in contract (proposal §3.6; no rules) -/

/-- A 16.2 / 19.1.6 call is pending (Calls status `continuing` or `awaitPlayOn`). -/
def pending16 (g : G2) : Bool :=
  g.calls.status == .continuing || g.calls.status == .awaitPlayOn

/-- A time-out is open (StallCount holds a time-out snapshot). -/
def timeOutOpen (g : G2) : Bool := g.stall.pending.any (·.cls == .timeOut)

/-- The turnover effects after the disc came down (contract row `discDown`). -/
def turnEffects (x : EnvSlice) : EnvSlice :=
  { x with offence := x.offence.other, pivotRequired := true, pivotFromTurnover := true,
           retrievalWarned := false }

/-- The turnover alternative at the resolution of a turnover-kind call (contract row `respond`:
"may swap `offence` and set `pivotRequired`"; nothing else). -/
def respTurn (x : EnvSlice) : EnvSlice :=
  { x with offence := x.offence.other, pivotRequired := true }

def sigT : EnvSig := ⟨true, false⟩

/-- **The stand-in contract**: the alternatives (new stand-in slice, signal) for an event,
given the pre-state and Calls' outcome on the same event. Each row of proposal §3.6. -/
def envCands (g : G2) (e : E2) (oc : CallOutcome) : List (EnvSlice × EnvSig) :=
  let x := g.env
  match e with
  | .inl .pass =>
    match x.disc with
    | .held _ => [({ x with disc := .inAir false, pivotAfterTurnover := false }, .none)]
    | _ => [(x, .none)]
  | .inl (.possessionEstablished _ _ _) =>
    match x.disc with
    | .caught s p =>
      let base := { x with disc := .held p }
      let turn : EnvSlice × EnvSig :=
        if s = .defence then ({ base with offence := x.offence.other, retrievalWarned := false }, sigT)
        else (base, .none)
      if pending16 g then [turn, (base, .none)] else [turn]
    | _ => [(x, .none)]
  | .inl (.discDown _) =>
    match x.disc with
    | .inAir p =>
      let base := { x with disc := .onGround p }
      if pending16 g then [(turnEffects base, sigT), (base, .none)] else [(turnEffects base, sigT)]
    | .caught _ p => [({ x with disc := .onGround p }, .none)]
    | _ => [(x, .none)]
  | .inl (.pickUp _) =>
    match x.disc with
    | .onGround p => [({ x with disc := .held p }, .none)]
    | _ => [(x, .none)]
  | .inl (.pivotEstablished c) =>
    let eff : EnvSlice :=
      { x with pivotRequired := false, retrievalWarned := false,
               pivotAfterTurnover := x.pivotFromTurnover, pivotFromTurnover := false }
    if c then [(eff, .none)] else [(x, .none), (eff, .none)]
  | .inl (.timeOut .thrower) =>
    let st := { x with otherStoppage := true }
    [(st, ⟨false, true⟩)] ++ (if live (sview g) then [(st, .none)] else [(x, .none), (st, .none)])
  | .inl .markerSwitch =>
    if timeOutOpen g then [({ x with markerSwitchedInTO := true }, .none)] else [(x, .none)]
  | .inl (.substitute .marker false) =>
    if timeOutOpen g then [(x, .none), ({ x with markerSwitchedInTO := true }, .none)]
    else [(x, .none)]
  | .inl .timeOutEnds => [({ x with markerSwitchedInTO := false }, .none)]
  | .inl (.check _ _) =>
    match oc with
    | .checkedIn _ => [({ x with otherStoppage := false }, .none)]
    | _ => [(x, .none)]
  | .inl (.call (.injury _) _ _ _) => [({ x with injuryChargedTO := false }, .none)]
  | .inl (.respond _) =>
    match oc with
    | .resolved (.turnover _) .. => [(x, .none), (respTurn x, sigT)]
    | _ => [(x, .none)]
  | .inl _ => [(x, .none)]
  | .inr (.catch by_) =>
    match x.disc with
    | .inAir p => [({ x with disc := .caught by_ p }, .none)]
    | _ => [(x, .none)]
  | .inr .warn85 =>
    if x.pivotRequired then [({ x with retrievalWarned := true }, .none)] else [(x, .none)]
  | .inr .injuryChoiceTO =>
    if g.calls.slot.any (·.kind == .injury) then [({ x with injuryChargedTO := true }, .none)]
    else [(x, .none)]

theorem envCands_ne_nil (g : G2) (e : E2) (oc : CallOutcome) : envCands g e oc ≠ [] := by
  unfold envCands
  split <;> (repeat' (first | split | simp))

/-! ## The pipeline -/

/-- Calls on the harness: the real Calls stage on `Event`; stand-in events are outside its
alphabet. -/
def callsRel : Rel G2 E2 Unit CallsSlice CallOutcome := fun m g e _ s o c =>
  match e with
  | .inl e => Calls.stage.Step m (cview g, g.calls) e () s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.calls ∧ o = .quiet ∧ c = false

/-- The stand-in stage (flag always `false`). -/
def envRel : Rel G2 E2 (Unit × CallOutcome) EnvSlice EnvSig := fun _ g e i s o c =>
  (s, o) ∈ envCands g e i.2 ∧ c = false

/-- StallCount on the harness; stand-in events are outside its alphabet. -/
def stallRel : Rel G2 E2 ((Unit × CallOutcome) × EnvSig) Stall.Slice Unit := fun m g e i s o c =>
  match e with
  | .inl e => Stall.stage.Step m (sview g, g.stall) e i s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.stall ∧ c = false

/-- `seq Calls (seq Env Stall)`. -/
def pipeline : Rel G2 E2 Unit (CallsSlice × (EnvSlice × Stall.Slice)) (CallOutcome × (EnvSig × Unit)) :=
  seq callsRel (seq envRel stallRel)

def pack (t : CallsSlice × (EnvSlice × Stall.Slice)) : G2 := ⟨t.2.1, t.1, t.2.2⟩

theorem pack_inj (t₁ t₂ : CallsSlice × (EnvSlice × Stall.Slice)) (h : pack t₁ = pack t₂) :
    t₁ = t₂ := by
  obtain ⟨a, b, c⟩ := t₁; obtain ⟨a', b', c'⟩ := t₂
  simp only [pack, G2.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

/-- The global step of the P2 harness. -/
def Step2 (m : FrameMode) : G2 → E2 → G2 → Prop := Step pipeline pack m

/-- `start₂`: the pull has landed (`onGround true`), team `A` receives and must establish a
pivot (8.1.2); Calls and StallCount at their initial slices. -/
def start₂ : G2 :=
  { env := { disc := .onGround true, offence := .A, goalScored := false, otherStoppage := false,
             pivotRequired := true, retrievalWarned := false, pivotAfterTurnover := false,
             injuryChargedTO := false, markerSwitchedInTO := false, pivotFromTurnover := false },
    calls := Calls.init, stall := Stall.init }

/-- States reachable from `start₂`. -/
abbrev Reach2 (m : FrameMode) (g : G2) : Prop := Reachable (Step2 m) start₂ g

/-! ## Executable relation -/

def callsC (m : FrameMode) (g : G2) : E2 → List (CallsSlice × CallOutcome × Bool)
  | .inl e => Calls.candidates m (cview g, g.calls) e
  | .inr _ => if m.alphabetOn then [(g.calls, .quiet, false)] else []

def stallC (m : FrameMode) (g : G2) (e : E2) (i : Stall.Input) : List (Stall.Slice × Bool) :=
  match e with
  | .inl e => Stall.candidates m (sview g, g.stall) e i
  | .inr _ => if m.alphabetOn then [(g.stall, false)] else []

/-- All composite results, with the flag "some Core clause fired". -/
def cands2C (m : FrameMode) (g : G2) (e : E2) : List (G2 × Bool) :=
  (callsC m g e).flatMap fun (cs, oc, c1) =>
    (envCands g e oc).flatMap fun (en, sig) =>
      (stallC m g e (((), oc), sig)).map fun (st, c2) => (⟨en, cs, st⟩, c1 || c2)

def cands2 (m : FrameMode) (g : G2) (e : E2) : List G2 := (cands2C m g e).map Prod.fst

theorem callsC_iff {m : FrameMode} {g : G2} {e : E2} {s : CallsSlice} {o : CallOutcome}
    {c : Bool} : callsRel m g e () s o c ↔ (s, o, c) ∈ callsC m g e := by
  cases e with
  | inl e => exact Calls.rules_iff
  | inr _ =>
    simp only [callsRel, callsC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem stallC_iff {m : FrameMode} {g : G2} {e : E2} {i : Stall.Input} {s : Stall.Slice}
    {o : Unit} {c : Bool} : stallRel m g e i s o c ↔ (s, c) ∈ stallC m g e i := by
  cases e with
  | inl e => exact Stall.rules_iff
  | inr _ =>
    simp only [stallRel, stallC]
    cases m <;> simp [FrameMode.alphabetOn]

/-- **`rules_iff` for the harness**: the composite step and the executable candidates agree
exactly, under every frame mode. -/
theorem step2C_iff {m : FrameMode} {g : G2} {e : E2} {g' : G2} {c : Bool} :
    StepC pipeline pack m g e g' c ↔ (g', c) ∈ cands2C m g e := by
  constructor
  · rintro ⟨⟨cs, en, st⟩, ⟨oc, sig, u⟩, ⟨c1, c', h1, ⟨c2, c3, h2, h3, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨h2, rfl⟩ := h2
    simp only [cands2C, List.mem_flatMap, List.mem_map]
    refine ⟨(cs, oc, c1), callsC_iff.1 h1, (en, sig), h2, (st, c3), stallC_iff.1 h3, ?_⟩
    simp [pack]
  · intro h
    simp only [cands2C, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨cs, oc, c1⟩, h1, ⟨en, sig⟩, h2, ⟨st, c3⟩, h3, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨(cs, en, st), (oc, sig, ()), ⟨c1, false || c3, callsC_iff.2 h1,
      ⟨false, c3, ⟨h2, rfl⟩, stallC_iff.2 h3, rfl⟩, by simp⟩, rfl⟩

theorem step2_iff {m : FrameMode} {g : G2} {e : E2} {g' : G2} :
    Step2 m g e g' ↔ g' ∈ cands2 m g e := by
  constructor
  · rintro ⟨c, h⟩
    exact List.mem_map.2 ⟨(g', c), step2C_iff.1 h, rfl⟩
  · intro h
    obtain ⟨⟨g'', c⟩, hm, rfl⟩ := List.mem_map.1 h
    exact ⟨c, step2C_iff.2 hm⟩

/-! ## Explicit paths -/

/-- Follow a path, taking at each step the candidate with the given index (the stand-in's and
the rules' alternatives are chosen explicitly). -/
def runPath2 (m : FrameMode) : G2 → List (E2 × Nat) → Option G2
  | g, [] => some g
  | g, (e, k) :: rest =>
    match (cands2 m g e)[k]? with
    | some g' => runPath2 m g' rest
    | none => none

theorem steps_of_run {m : FrameMode} {g t : G2} {path : List (E2 × Nat)}
    (h : runPath2 m g path = some t) : Steps (Step2 m) g (path.map Prod.fst) t := by
  induction path generalizing g with
  | nil => simp only [runPath2, Option.some.injEq] at h; subst h; exact .nil
  | cons x rest ih =>
    obtain ⟨e, k⟩ := x
    simp only [runPath2] at h
    split at h
    · rename_i g' hg'
      exact .cons (step2_iff.2 (List.mem_of_getElem? hg')) (ih h)
    · cases h

theorem reach_of_run {m : FrameMode} {t : G2} (path : List (E2 × Nat))
    (h : runPath2 m start₂ path = some t) : Reach2 m t :=
  reachable_of_steps .start (steps_of_run h)

/-- A path where every step takes the first candidate. -/
def first (es : List E2) : List (E2 × Nat) := es.map (·, 0)

/-- An ordinary event, first candidate. -/
abbrev ev (e : Event) : E2 × Nat := (.inl e, 0)

end UltimateLEAN.Play.P2
