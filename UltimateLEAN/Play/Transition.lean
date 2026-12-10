/-!
# Generic transition systems

These are the reachability, totality and determinism notions of `StallCount.lean`, made
generic over the state type, event type, step relation and start state, so that every
module and the composite play model share one definition (PLAN.md §4). This file also has
the invariant principle (§4.4) and the stutter-refinement principle that the legacy
regression theorems use (§5.1).

This file contains no rules.
-/

namespace UltimateLEAN.Play

section
variable {G E : Type} (R : G → E → G → Prop) (start : G)

/-- States reachable from `start` through `R`. -/
inductive Reachable : G → Prop
  | start : Reachable start
  | step {g g' : G} {e : E} : Reachable g → R g e g' → Reachable g'

/-- Every reachable state has a successor for every event. -/
def Total : Prop := ∀ g, Reachable R start g → ∀ e, ∃ g', R g e g'

/-- Every reachable state has at most one successor for every event. -/
def Deterministic : Prop :=
  ∀ g, Reachable R start g → ∀ e g₁ g₂, R g e g₁ → R g e g₂ → g₁ = g₂

/-- No successor state. -/
def NoSuccessor (g : G) (e : E) : Prop := ∀ g', ¬ R g e g'

/-- Two different successor states. -/
def TwoSuccessors (g : G) (e : E) : Prop := ∃ g₁ g₂, R g e g₁ ∧ R g e g₂ ∧ g₁ ≠ g₂

end

section
variable {G E : Type} {R : G → E → G → Prop} {start : G}

/-- A reachable state with no successor refutes totality. -/
theorem not_total_of {g : G} {e : E} (hr : Reachable R start g) (h : NoSuccessor R g e) :
    ¬ Total R start := fun ht => by
  obtain ⟨g', hg'⟩ := ht g hr e
  exact h g' hg'

/-- A reachable state with two successors refutes determinism. -/
theorem not_deterministic_of {g : G} {e : E} (hr : Reachable R start g)
    (h : TwoSuccessors R g e) : ¬ Deterministic R start := fun hd => by
  obtain ⟨g₁, g₂, h₁, h₂, hne⟩ := h
  exact hne (hd g hr e g₁ g₂ h₁ h₂)

/-- **Invariant principle** (PLAN.md §4.4). An inductive invariant over-approximates the
reachable states, so a property proved on the invariant holds on every reachable state. -/
theorem reachable_inv {Inv : G → Prop} (h0 : Inv start)
    (hstep : ∀ g e g', Inv g → R g e g' → Inv g') {g : G} (h : Reachable R start g) :
    Inv g := by
  induction h with
  | start => exact h0
  | step _ hr ih => exact hstep _ _ _ ih hr

/-- Totality on an invariant implies totality on the reachable states. -/
theorem total_of_inv {Inv : G → Prop} (h0 : Inv start)
    (hstep : ∀ g e g', Inv g → R g e g' → Inv g')
    (htot : ∀ g, Inv g → ∀ e, ∃ g', R g e g') : Total R start :=
  fun _ hr e => htot _ (reachable_inv h0 hstep hr) e

/-- Determinism on an invariant implies determinism on the reachable states. -/
theorem deterministic_of_inv {Inv : G → Prop} (h0 : Inv start)
    (hstep : ∀ g e g', Inv g → R g e g' → Inv g')
    (hdet : ∀ g, Inv g → ∀ e g₁ g₂, R g e g₁ → R g e g₂ → g₁ = g₂) :
    Deterministic R start :=
  fun _ hr e => hdet _ (reachable_inv h0 hstep hr) e

end

/-- A path of steps: `Steps R g es g'` says that the events `es` lead from `g` to `g'`.
A concrete model's `runPath` only has to produce such a path. -/
inductive Steps {G E : Type} (R : G → E → G → Prop) : G → List E → G → Prop
  | nil {g : G} : Steps R g [] g
  | cons {g g' g'' : G} {e : E} {es : List E} :
      R g e g' → Steps R g' es g'' → Steps R g (e :: es) g''

/-- Following a path of steps from a reachable state stays reachable. -/
theorem reachable_of_steps {G E : Type} {R : G → E → G → Prop} {start g g' : G}
    {es : List E} (hr : Reachable R start g) (h : Steps R g es g') :
    Reachable R start g' := by
  induction h with
  | nil => exact hr
  | cons hstep _ ih => exact ih (.step hr hstep)

/-! ## Stutter refinement (PLAN.md §5.1)

The new play model refines the legacy stall-count model if an abstraction function `α`
maps every step either to a stutter (the abstract state does not change) or to an abstract
step. Then every reachable concrete state abstracts to a reachable abstract state. -/

section Refinement
variable {G E A F : Type} {R : G → E → G → Prop} {start : G}
  {Ra : A → F → A → Prop} {startA : A}

/-- `α` simulates `R` by `Ra` with stutters, on the states satisfying `dom` (the states
where `α` is meaningful). `dom` must be closed under steps. -/
structure StutterSim (α : G → A) (dom : G → Prop) (R : G → E → G → Prop)
    (Ra : A → F → A → Prop) : Prop where
  closed : ∀ g e g', dom g → R g e g' → dom g'
  sim : ∀ g e g', dom g → R g e g' → α g' = α g ∨ ∃ f, Ra (α g) f (α g')

/-- Every reachable concrete state abstracts to a reachable abstract state. -/
theorem reachable_abs {α : G → A} {dom : G → Prop} (hs : StutterSim α dom R Ra)
    (hdom0 : dom start) (hα0 : α start = startA) {g : G} (h : Reachable R start g) :
    dom g ∧ Reachable Ra startA (α g) := by
  induction h with
  | start => exact ⟨hdom0, hα0 ▸ .start⟩
  | step _ hr ih =>
    obtain ⟨hd, ha⟩ := ih
    refine ⟨hs.closed _ _ _ hd hr, ?_⟩
    rcases hs.sim _ _ _ hd hr with heq | ⟨f, hf⟩
    · rw [heq]; exact ha
    · exact .step ha hf

end Refinement

end UltimateLEAN.Play
