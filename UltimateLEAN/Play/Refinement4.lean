import UltimateLEAN.Play.PlayGaps4
import UltimateLEAN.Play.Refinement3

/-!
# Refinement on the P4 harness (proposal P4 §7.4)

* `proj₄`: the P3 harness state a P4 state projects to (the stand-in's `goalScored` is Score's
  `goal`; Field's slices are dropped). `alpha₄ := alpha₃ ∘ proj₄`.
* `alpha₄_start₄`: `alpha₄ start₄ = UltimateLEAN.start`.
* `Theorem1₄`: theorem 1 as approved over the P4 harness (layer on). The six P2 / P3 refutation
  families are re-run on the P4 harness: all **persist** (same paths; the pick-up takes
  Possession's `def_pickUp`, index 0).

Theorem 3 (ii), 3b and 4 at the anchors stay deferred (DEFERRED-003 item 2; see DECISIONS.md).
-/

namespace UltimateLEAN.Play.P4

open P2 (deltaB legacyMatchB legacyMatch_iff)
open P3 (alpha₃ toG2 toE2 domB₃)

/-- The P3 harness state a P4 state projects to. -/
def proj₄ (g : G4) : P3.G3 :=
  { env := { goalScored := g.score.goal.isSome, otherStoppage := g.env.otherStoppage,
             injuryChargedTO := g.env.injuryChargedTO,
             markerSwitchedInTO := g.env.markerSwitchedInTO },
    calls := g.calls, pos := g.pos, stall := g.stall }

def toE3 : E4 → P3.E3
  | .inl e => .inl e
  | .inr .injuryChoiceTO => .inr .injuryChoiceTO

def alpha₄ (g : G4) : UltimateLEAN.State := alpha₃ (proj₄ g)

def domB₄ (g : G4) : Bool := domB₃ (proj₄ g)

theorem proj₄_start₄ : proj₄ start₄ = P3.start₃ ∧ proj₄ start₄air = P3.start₃air := by decide

theorem alpha₄_start₄ : alpha₄ start₄ = UltimateLEAN.start := by decide

/-- **Theorem 1 as approved, on the P4 harness** (layer `AfterGoal` on). -/
def Theorem1₄ : Prop :=
  ∀ g e g', Reach4 true .full g → Step4 true .full g e g' → domB₄ g = true →
    alpha₄ g' = alpha₄ g ∨ (∃ e₀, UltimateLEAN.Rules true (alpha₄ g) e₀ (alpha₄ g')) ∨
      deltaB (toG2 (proj₄ g)) (toE2 (toE3 e)) = true

structure T1Counter4 (g : G4) (e : E4) (g' : G4) : Prop where
  reach : Reach4 true .full g
  step : Step4 true .full g e g'
  dom : domB₄ g = true
  moved : alpha₄ g' ≠ alpha₄ g
  noLegacy : ¬ ∃ e₀, UltimateLEAN.Rules true (alpha₄ g) e₀ (alpha₄ g')
  noDelta : deltaB (toG2 (proj₄ g)) (toE2 (toE3 e)) = false

def t1ViolB₄ (g : G4) (e : E4) : Bool :=
  domB₄ g && !deltaB (toG2 (proj₄ g)) (toE2 (toE3 e)) &&
    (cands4 true .full g e).any fun g' =>
      alpha₄ g' != alpha₄ g && !legacyMatchB (alpha₄ g) (alpha₄ g')

theorem t1Counter4_of {p : List (E4 × Nat)} {e : E4}
    (h₀ : (runPath4 true .full start₄ p).isSome = true) (h : t1ViolB₄ (wit p) e = true) :
    ∃ g', T1Counter4 (wit p) e g' := by
  simp only [t1ViolB₄, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨hd, hδ⟩, g', hm, hne, hl⟩ := h
  refine ⟨g', reach_wit h₀, step4_iff.2 hm, hd, hne, fun hx => ?_, hδ⟩
  rw [← legacyMatch_iff, hl] at hx
  cases hx

theorem not_theorem1₄_of {g : G4} {e : E4} {g' : G4} (h : T1Counter4 g e g') : ¬ Theorem1₄ := by
  intro h1
  rcases h1 g e g' h.reach h.step h.dom with hx | hx | hx
  · exact h.moved hx
  · exact h.noLegacy hx
  · rw [h.noDelta] at hx; cases hx

def warn : Event := .delayWarning .retrieval .defence

def p_TO : List (E4 × Nat) := [ev (.pickUp false), ev (.timeOut .thrower), ev warn]
def p_SO : List (E4 × Nat) :=
  [ev (.call (.turnover .stallOut) .thrower false .plain), ev (.pickUp false), ev .claimFastCount]
def p_TR : List (E4 × Nat) :=
  [ev (.call (.infraction .travel) .thrower false .plain), ev (.respond .accept)]
def p_TO2 : List (E4 × Nat) := [ev (.pickUp false), ev (.timeOut .thrower)]
def p_PS : List (E4 × Nat) :=
  [ev (.call (.foul .receiving) .thrower true .plain), ev (.pickUp false), ev warn]

set_option maxRecDepth 100000 in
/-- All six refutation families of theorem 1 **persist** on the P4 harness. -/
theorem t1_families_P4 :
    (∃ g', T1Counter4 (wit p_TO) (.inl (.check .defenderTouch true)) g') ∧
    (∃ g', T1Counter4 (wit p_SO) (.inl (.respond .accept)) g') ∧
    (∃ g', T1Counter4 (wit p_TO) (.inl (.pivotEstablished true)) g') ∧
    (∃ g', T1Counter4 (wit p_TR) (.inl (.pivotEstablished true)) g') ∧
    (∃ g', T1Counter4 (wit p_TO2) (.inl warn) g') ∧
    (∃ g', T1Counter4 (wit p_PS) (.inl .pass) g') :=
  ⟨t1Counter4_of (by decide) (by decide), t1Counter4_of (by decide) (by decide),
   t1Counter4_of (by decide) (by decide), t1Counter4_of (by decide) (by decide),
   t1Counter4_of (by decide) (by decide), t1Counter4_of (by decide) (by decide)⟩

/-- **Theorem 1 as approved fails on the P4 harness** (a finding, as in P2 and P3). -/
theorem not_theorem1₄ : ¬ Theorem1₄ := by
  obtain ⟨g', h⟩ := t1_families_P4.1
  exact not_theorem1₄_of h

end UltimateLEAN.Play.P4
