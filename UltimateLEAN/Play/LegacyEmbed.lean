import UltimateLEAN.StallCount
import UltimateLEAN.Play.Framework

/-!
# Sanity check of the framework: the legacy model as a one-stage pipeline

The frozen stall-count model (`StallCount.lean`) is wrapped, unchanged, as a single stage:
- its `Core` and `Frame` become the stage's core and situational frame;
- its alphabet is every event, since the legacy model has no notion of alphabet;
- there are no signals (`Unit`).

The theorems below show that the generic framework reproduces the legacy definitions
exactly:
- the legacy `Rules frames` is the framework's `Step` under `alphabet` mode when
  `frames = false`, and under `full` mode when `frames = true`;
- the reachable states are the same;
- the legacy headline results (`not_total`, `not_deterministic`) hold for the framework's
  generic notions.

This is not the refinement of PLAN.md §5.1, which links the *new* model to the legacy one
and needs the new model. It checks that the framework's definitions mean what the legacy
ones meant, so that results stated in either vocabulary agree.
-/

namespace UltimateLEAN.Play.LegacyEmbed

open UltimateLEAN (State Event)

/-- The legacy model as one stage. -/
def stage : Stage State Event Unit State Unit where
  core g e _ s _ := UltimateLEAN.Core g e s
  frame g e _ s _ := UltimateLEAN.Frame g e s
  own g := g
  alphabet _ := true

theorem stage_alphabetSound : stage.AlphabetSound := fun _ _ _ _ _ _ => rfl

/-- The pipeline is the single stage; packing is the identity. -/
def pipeline : Rel State Event Unit State Unit := stage.rel

/-- The legacy frame switch corresponding to a frame mode. With every event in the
alphabet, `coreOnly` and `alphabet` coincide. -/
def legacyFrames (m : FrameMode) : Bool := m.situationalOn

theorem step_iff (m : FrameMode) (g g' : State) (e : Event) :
    Step pipeline id m g e g' ↔ UltimateLEAN.Rules (legacyFrames m) g e g' := by
  constructor
  · rintro ⟨c, t, o, h, rfl⟩
    cases h with
    | core hc => exact Or.inl hc
    | alphabet _ he => cases he
    | frame hs _ hf => exact Or.inr ⟨hs, hf⟩
  · rintro (hc | ⟨hs, hf⟩)
    · exact ⟨true, g', (), .core hc, rfl⟩
    · exact ⟨false, g', (), .frame hs rfl hf, rfl⟩

theorem reachable_iff (m : FrameMode) (g : State) :
    Reachable (Step pipeline id m) UltimateLEAN.start g ↔
      UltimateLEAN.Reachable (legacyFrames m) g := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | step _ hr ih => exact .step ih ((step_iff m _ _ _).1 hr)
  · intro h
    induction h with
    | start => exact .start
    | step _ hr ih => exact .step ih ((step_iff m _ _ _).2 hr)

theorem total_iff (m : FrameMode) :
    Total (Step pipeline id m) UltimateLEAN.start ↔ UltimateLEAN.Total (legacyFrames m) := by
  constructor
  · intro h g hr e
    obtain ⟨g', hg'⟩ := h g ((reachable_iff m g).2 hr) e
    exact ⟨g', (step_iff m _ _ _).1 hg'⟩
  · intro h g hr e
    obtain ⟨g', hg'⟩ := h g ((reachable_iff m g).1 hr) e
    exact ⟨g', (step_iff m _ _ _).2 hg'⟩

theorem deterministic_iff (m : FrameMode) :
    Deterministic (Step pipeline id m) UltimateLEAN.start ↔
      UltimateLEAN.Deterministic (legacyFrames m) := by
  constructor
  · intro h g hr e g₁ g₂ h₁ h₂
    exact h g ((reachable_iff m g).2 hr) e g₁ g₂ ((step_iff m _ _ _).2 h₁)
      ((step_iff m _ _ _).2 h₂)
  · intro h g hr e g₁ g₂ h₁ h₂
    exact h g ((reachable_iff m g).1 hr) e g₁ g₂ ((step_iff m _ _ _).1 h₁)
      ((step_iff m _ _ _).1 h₂)

/-- The legacy headline results, restated in the framework's vocabulary, for every frame
mode. -/
theorem not_total (m : FrameMode) : ¬ Total (Step pipeline id m) UltimateLEAN.start :=
  fun h => UltimateLEAN.not_total _ ((total_iff m).1 h)

theorem not_deterministic (m : FrameMode) :
    ¬ Deterministic (Step pipeline id m) UltimateLEAN.start :=
  fun h => UltimateLEAN.not_deterministic _ ((deterministic_iff m).1 h)

end UltimateLEAN.Play.LegacyEmbed
