import UltimateLEAN.Play.PlayGaps3
import UltimateLEAN.Play.RefineFindings

/-!
# Refinement on the P3 harness (proposal P3 §7.3; DEFERRED-003 item 2, partial)

* `toG2`: the P2 harness state that a P3 state projects to (the P3-owned stand-in fields now
  come from Possession). `alpha₃ := P2.alpha ∘ toG2`, `deltaB₃ := P2.deltaB ∘ toG2`.
* `alpha₃_start₃`: `alpha₃ start₃ = alpha start₂ = UltimateLEAN.start`.
* `Theorem1₃`: theorem 1 as approved (six fixed Δ classes) over the P3 harness. The six P2
  refutation families are re-run on the P3 harness (`warn85` → `delayWarning retrieval
  defence`); each is reported as still refuting or changed.

Theorem 3 (ii), 3b and 4 at the anchors are **not** re-run here (DEFERRED-003: `tau` produces
P2 stand-in events and canonical states of `G2`; porting it needs a `tau₃` and a P3 `Canon`).
-/

namespace UltimateLEAN.Play.P3

open P2 (alpha deltaB legacyMatchB legacyMatch_iff)

/-- The P2 harness state a P3 state projects to. -/
def toG2 (g : G3) : P2.G2 :=
  { env := { disc := g.pos.disc.view, offence := g.pos.offence, goalScored := g.env.goalScored,
             otherStoppage := g.env.otherStoppage || g.pos.checkRequired,
             pivotRequired := g.pos.pivotReq != .none, retrievalWarned := g.pos.retrievalWarned,
             pivotAfterTurnover := g.pos.pivotAfterTurnover,
             injuryChargedTO := g.env.injuryChargedTO,
             markerSwitchedInTO := g.env.markerSwitchedInTO,
             pivotFromTurnover := g.pos.pivotReq == .afterTurnover },
    calls := g.calls, stall := g.stall }

/-- P3 events as P2 harness events (the stand-in event `injuryChoiceTO` maps to itself). -/
def toE2 : E3 → P2.E2
  | .inl e => .inl e
  | .inr .injuryChoiceTO => .inr .injuryChoiceTO

def alpha₃ (g : G3) : UltimateLEAN.State := alpha (toG2 g)

def domB₃ (g : G3) : Bool := P2.domB (toG2 g)

theorem sview_toG2 (g : G3) : P2.sview (toG2 g) = sview g := rfl

theorem alpha₃_start₃ : alpha₃ start₃ = UltimateLEAN.start := by decide

/-- **Theorem 1 as approved, on the P3 harness.** -/
def Theorem1₃ : Prop :=
  ∀ g e g', Reach3 .full g → Step3 .full g e g' → domB₃ g = true →
    alpha₃ g' = alpha₃ g ∨ (∃ e₀, UltimateLEAN.Rules true (alpha₃ g) e₀ (alpha₃ g')) ∨
      deltaB (toG2 g) (toE2 e) = true

structure T1Counter3 (g : G3) (e : E3) (g' : G3) : Prop where
  reach : Reach3 .full g
  step : Step3 .full g e g'
  dom : domB₃ g = true
  moved : alpha₃ g' ≠ alpha₃ g
  noLegacy : ¬ ∃ e₀, UltimateLEAN.Rules true (alpha₃ g) e₀ (alpha₃ g')
  noDelta : deltaB (toG2 g) (toE2 e) = false

/-- Some successor of `wit p` on `e` refutes theorem 1. -/
def t1ViolB₃ (g : G3) (e : E3) : Bool :=
  domB₃ g && !deltaB (toG2 g) (toE2 e) &&
    (cands3 .full g e).any fun g' =>
      alpha₃ g' != alpha₃ g && !legacyMatchB (alpha₃ g) (alpha₃ g')

theorem t1Counter3_of {p : List (E3 × Nat)} {e : E3}
    (h₀ : (runPath3 .full start₃ p).isSome = true) (h : t1ViolB₃ (wit p) e = true) :
    ∃ g', T1Counter3 (wit p) e g' := by
  simp only [t1ViolB₃, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨hd, hδ⟩, g', hm, hne, hl⟩ := h
  refine ⟨g', reach_wit h₀, step3_iff.2 hm, hd, hne, fun hx => ?_, hδ⟩
  rw [← legacyMatch_iff, hl] at hx
  cases hx

theorem not_theorem1₃_of {g : G3} {e : E3} {g' : G3} (h : T1Counter3 g e g') : ¬ Theorem1₃ := by
  intro h1
  rcases h1 g e g' h.reach h.step h.dom with hx | hx | hx
  · exact h.moved hx
  · exact h.noLegacy hx
  · rw [h.noDelta] at hx; cases hx

def warn : Event := .delayWarning .retrieval .defence

/-! ## The six P2 families on the P3 harness -/

def p_TO : List (E3 × Nat) := [ev (.pickUp false), ev (.timeOut .thrower), ev warn]
def p_SO : List (E3 × Nat) :=
  [ev (.call (.turnover .stallOut) .thrower false .plain), ev (.pickUp false), ev .claimFastCount]
def p_TR : List (E3 × Nat) :=
  [ev (.call (.infraction .travel) .thrower false .plain), ev (.respond .accept)]
def p_TO2 : List (E3 × Nat) := [ev (.pickUp false), ev (.timeOut .thrower)]
def p_PS : List (E3 × Nat) :=
  [ev (.call (.foul .receiving) .thrower true .plain), ev (.pickUp false), ev warn]


/-- All six P2 refutation families of theorem 1 **persist** on the P3 harness (same causes:
several 8.1.x dead-play conditions at once, a stall-out call that does not stop play). -/
theorem t1_families_P3 :
    (∃ g', T1Counter3 (wit p_TO) (.inl (.check .defenderTouch true)) g') ∧
    (∃ g', T1Counter3 (wit p_SO) (.inl (.respond .accept)) g') ∧
    (∃ g', T1Counter3 (wit p_TO) (.inl (.pivotEstablished true)) g') ∧
    (∃ g', T1Counter3 (wit p_TR) (.inl (.pivotEstablished true)) g') ∧
    (∃ g', T1Counter3 (wit p_TO2) (.inl warn) g') ∧
    (∃ g', T1Counter3 (wit p_PS) (.inl .pass) g') :=
  ⟨t1Counter3_of (by decide) (by decide), t1Counter3_of (by decide) (by decide),
   t1Counter3_of (by decide) (by decide), t1Counter3_of (by decide) (by decide),
   t1Counter3_of (by decide) (by decide), t1Counter3_of (by decide) (by decide)⟩

/-- **Theorem 1 as approved fails on the P3 harness** (a finding, as in P2). -/
theorem not_theorem1₃ : ¬ Theorem1₃ := by
  obtain ⟨g', h⟩ := t1_families_P3.1
  exact not_theorem1₃_of h

end UltimateLEAN.Play.P3
