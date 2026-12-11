import UltimateLEAN.Play.P2Harness

/-!
# The abstraction α to the legacy model, and the StallCount stage at a harness state
(proposal P2 §6.2, §6.3)

* `alpha : G2 → UltimateLEAN.State`: `phase` is `stopped` if `dead_8_1_3`, else
  `awaitingPivot` if `dead_8_1_2 ∨ dead_8_1_4`, else `live`; `count`, `paused`,
  `markerInRange`, `defenceLegal` are copied; `delayWarned := retrievalWarned`.
* `dom`: the disc is neither out of play nor the pull in the air (P5); closed under `Step2`.
* `alpha_start₂ : alpha start₂ = UltimateLEAN.start` (the base lemma; theorem 2 itself is
  DEFERRED-001).
* `StageInput g e i`: `i` is an input that Calls and the stand-in actually produce from `g`
  on `e` under `full` (witness form (a), proposal §6.3).
-/

namespace UltimateLEAN.Play.P2

open Calls (CallsSlice CallsView CallOutcome DiscView)

/-- The legacy phase of a view. -/
def phaseOf (v : Stall.View) : UltimateLEAN.Phase :=
  if dead_8_1_3 v then .stopped
  else if dead_8_1_2 v || dead_8_1_4 v then .awaitingPivot
  else .live

/-- **α**: the legacy state of a harness state. -/
def alpha (g : G2) : UltimateLEAN.State :=
  { phase := phaseOf (sview g), count := g.stall.count, paused := g.stall.paused,
    markerInRange := g.stall.markerInRange, defenceLegal := g.stall.defenceLegal,
    delayWarned := g.env.retrievalWarned }

/-- The states where α is meaningful: not before the pull, not the pull in the air (P5). -/
def domB (g : G2) : Bool := g.env.disc != .notInPlay && g.env.disc != .inAir true

/-- The base lemma of theorem 3 (not theorem 2, which is DEFERRED-001). -/
theorem alpha_start₂ : alpha start₂ = UltimateLEAN.start := by decide

theorem domB_start₂ : domB start₂ = true := by decide

/-- A disc value inside `dom`. -/
def okDisc : DiscView → Bool
  | .notInPlay => false
  | .inAir true => false
  | _ => true

/-- Every stand-in alternative keeps the disc, or produces a disc inside `dom`. -/
theorem envCands_disc {g : G2} {e : E2} {oc : CallOutcome} {en : EnvSlice} {sig : EnvSig}
    (h : (en, sig) ∈ envCands g e oc) : en.disc = g.env.disc ∨ okDisc en.disc = true := by
  obtain ⟨⟨d, o, gs, os, pr, rw, pat, ic, ms, pft⟩, cs, st⟩ := g
  rcases e with e | e <;> cases e <;> cases d <;>
    simp [envCands, turnEffects, respTurn] at h <;>
    (try (repeat' split at h)) <;> (try simp at h) <;>
    (try (rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩)) <;> (try (obtain ⟨rfl, -⟩ := h)) <;>
    simp [okDisc]

theorem domB_iff_okDisc (g : G2) : domB g = okDisc g.env.disc := by
  unfold domB
  cases g.env.disc with
  | inAir p => cases p <;> rfl
  | _ => rfl

theorem envCands_dom {g : G2} {e : E2} {oc : CallOutcome} {en : EnvSlice} {sig : EnvSig}
    (hd : domB g = true) (h : (en, sig) ∈ envCands g e oc) :
    okDisc en.disc = true := by
  rcases envCands_disc h with h | h
  · rw [h, ← domB_iff_okDisc]; exact hd
  · exact h

/-- `dom` is closed under the harness step (the stand-in never produces `notInPlay` or the
pull in the air). -/
theorem dom_closed {m : FrameMode} {g g' : G2} {e : E2} (hd : domB g = true)
    (h : Step2 m g e g') : domB g' = true := by
  rw [step2_iff] at h
  simp only [cands2, cands2C, List.mem_map, List.mem_flatMap] at h
  obtain ⟨_, ⟨⟨cs, oc, c1⟩, -, ⟨en, sig⟩, hen, ⟨st, c2⟩, -, rfl⟩, rfl⟩ := h
  rw [domB_iff_okDisc]
  exact envCands_dom hd hen

theorem reach_dom {m : FrameMode} {g : G2} (h : Reach2 m g) : domB g = true :=
  reachable_inv (R := Step2 m) domB_start₂ (fun _ _ _ hd hs => dom_closed hd hs) h

/-! ## The StallCount stage at a harness state (witness form (a)) -/

/-- `i` is an input that Calls and the stand-in actually produce from `g` on `e`, under
`full`. -/
def StageInput (g : G2) (e : Event) (i : Stall.Input) : Prop :=
  ∃ cs oc c1 en sig, Calls.stage.Step .full (cview g, g.calls) e () cs oc c1 ∧
    (en, sig) ∈ envCands g (.inl e) oc ∧ i = (((), oc), sig)

/-- The same, executable. -/
def stageInputs (g : G2) (e : Event) : List Stall.Input :=
  (Calls.candidates .full (cview g, g.calls) e).flatMap fun x =>
    (envCands g (.inl e) x.2.1).map fun y => (((), x.2.1), y.2)

theorem stageInput_iff {g : G2} {e : Event} {i : Stall.Input} :
    StageInput g e i ↔ i ∈ stageInputs g e := by
  simp only [StageInput, stageInputs, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨cs, oc, c1, en, sig, h1, h2, rfl⟩
    exact ⟨(cs, oc, c1), Calls.rules_iff.1 h1, (en, sig), h2, rfl⟩
  · rintro ⟨⟨cs, oc, c1⟩, h1, ⟨en, sig⟩, h2, rfl⟩
    exact ⟨cs, oc, c1, en, sig, Calls.rules_iff.2 h1, h2, rfl⟩

/-- The StallCount stage at `g` on `e`. -/
abbrev stallAt (g : G2) : Stall.View × Stall.Slice := (sview g, g.stall)

/-- Executable check: on every produced input, the stage has no result under `m`. -/
def noResB (m : FrameMode) (g : G2) (e : Event) : Bool :=
  !(stageInputs g e).isEmpty &&
  (stageInputs g e).all fun i => (Stall.candidates m (stallAt g) e i).isEmpty

theorem noRes_of {m : FrameMode} {g : G2} {e : Event} (h : noResB m g e = true) :
    (∃ i, StageInput g e i) ∧
      ∀ i, StageInput g e i → NoResult Stall.stage.rel m (stallAt g) e i := by
  simp only [noResB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨hne, hall⟩ := h
  refine ⟨?_, fun i hi s o c hs => ?_⟩
  · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨i, stageInput_iff.2 hi⟩
  · have := hall i (stageInput_iff.1 hi)
    have hm := Stall.rules_iff.1 hs
    rw [this] at hm
    exact List.not_mem_nil hm

/-- Executable check: on every produced input, the stage's situational frame gives
"unchanged" under `full` (frame cover). -/
def frameCoversB (g : G2) (e : Event) : Bool :=
  (stageInputs g e).all fun i => (Stall.candidates .full (stallAt g) e i).contains (g.stall, false)

theorem frameCovers_of {g : G2} {e : Event} (h : frameCoversB g e = true) :
    ∀ i, StageInput g e i → Stall.stage.Step .full (stallAt g) e i g.stall () false := by
  simp only [frameCoversB, List.all_eq_true, List.contains_iff_mem] at h
  intro i hi
  exact Stall.rules_iff.2 (h i (stageInput_iff.1 hi))

/-- Executable check: some produced input gives the two results `s₁ ≠ s₂` under `m`, both
from Core clauses. -/
def twoResB (m : FrameMode) (g : G2) (e : Event) (s₁ s₂ : Stall.Slice) : Bool :=
  s₁ != s₂ && (stageInputs g e).any fun i =>
    (Stall.candidates m (stallAt g) e i).contains (s₁, true) &&
    (Stall.candidates m (stallAt g) e i).contains (s₂, true)

theorem twoRes_of {m : FrameMode} {g : G2} {e : Event} {s₁ s₂ : Stall.Slice}
    (h : twoResB m g e s₁ s₂ = true) :
    ∃ i, StageInput g e i ∧ Stall.stage.Step m (stallAt g) e i s₁ () true ∧
      Stall.stage.Step m (stallAt g) e i s₂ () true ∧ s₁ ≠ s₂ := by
  simp only [twoResB, Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨hne, i, hi, h1, h2⟩ := h
  exact ⟨i, stageInput_iff.2 hi, Stall.rules_iff.2 h1, Stall.rules_iff.2 h2, hne⟩

theorem TwoResults.of_steps {m : FrameMode} {g : Stall.View × Stall.Slice} {e : Event}
    {i : Stall.Input} {s₁ s₂ : Stall.Slice}
    (h₁ : Stall.stage.Step m g e i s₁ () true) (h₂ : Stall.stage.Step m g e i s₂ () true)
    (hne : s₁ ≠ s₂) : TwoResults Stall.stage.rel m g e i :=
  ⟨s₁, (), true, s₂, (), true, h₁, h₂, fun h => hne (Prod.mk.inj h).1⟩

/-- Executable check: the composite has the two successors `g₁ ≠ g₂` under `m`. -/
def twoSuccB (m : FrameMode) (g : G2) (e : E2) (g₁ g₂ : G2) : Bool :=
  g₁ != g₂ && (cands2 m g e).contains g₁ && (cands2 m g e).contains g₂

theorem twoSucc_of {m : FrameMode} {g : G2} {e : E2} {g₁ g₂ : G2}
    (h : twoSuccB m g e g₁ g₂ = true) : TwoSuccessors (Step2 m) g e := by
  simp only [twoSuccB, Bool.and_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
  exact ⟨g₁, g₂, step2_iff.2 h.1.2, step2_iff.2 h.2, h.1.1⟩

end UltimateLEAN.Play.P2
