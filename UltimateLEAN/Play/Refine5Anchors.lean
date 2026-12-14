import UltimateLEAN.Play.Refine5Defs

/-!
# Theorems 3 (ii) and 3b at the seven anchors of the global model (DEFERRED-003 item 2)

Every anchor is reached from `start₅ ⟨A, _⟩` (layer on, `full`) through `landPrefix` (**via K14
reading R**), is canonical (`canonB₅`), and satisfies the executable checks of theorem 3 (ii)
(`thm3B₅`: every non-excluded legacy step, Core or Frame, is matched by a τ₅ run on the global
model ending in a canonical state with the same abstraction) and 3b (`thm3bB₅`: every legacy
Core step other than `moved3b` is matched by a τ₅ run on which a StallCount Core clause fires).
Kernel-checked by `decide` (about 25 s per check).
-/

namespace UltimateLEAN.Play.P5

set_option maxRecDepth 100000

def anchorOk3B (p : List (E5 × Nat)) : Bool :=
  (runPath5 true .full startA p).isSome && canonB₅ (wit5 .A p) && thm3B₅ (wit5 .A p) &&
    thm3bB₅ (wit5 .A p)

theorem anchor₅0 : anchorOk3B landPrefix = true := by decide
theorem anchor₅1 : anchorOk3B (landPrefix ++ P4.base) = true := by decide
theorem anchor₅2 : anchorOk3B (landPrefix ++ P4.counted 5) = true := by decide
theorem anchor₅3 : anchorOk3B (landPrefix ++ P4.counted 9) = true := by decide
theorem anchor₅4 :
    anchorOk3B (landPrefix ++ P4.counted 5 ++ [ev P3.injuryByMarker, ev (.respond .accept)]) =
      true := by decide
theorem anchor₅5 : anchorOk3B (landPrefix ++ P4.p007) = true := by decide
theorem anchor₅6 :
    anchorOk3B (landPrefix ++ P4.counted 5 ++ [ev P3.foulByMarker, ev (.respond .accept)]) =
      true := by decide

theorem anchors₅_ok : ∀ p ∈ anchors₅, anchorOk3B p = true := by
  intro p hp
  simp only [anchors₅, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact anchor₅0
  · exact anchor₅1
  · exact anchor₅2
  · exact anchor₅3
  · exact anchor₅4
  · exact anchor₅5
  · exact anchor₅6

/-- **Theorem 3 (ii) at the anchors of the global model** (via K14 reading R). -/
theorem thm3_anchors₅ {p : List (E5 × Nat)} (hp : p ∈ anchors₅)
    {e₀ : UltimateLEAN.Event} {s₁ : UltimateLEAN.State} (hx : excluded₅ (wit5 .A p) e₀ = false)
    (hs : UltimateLEAN.Rules true (alpha₅ (wit5 .A p)) e₀ s₁) :
    ∃ l g', tau₅ (wit5 .A p) e₀ = some l ∧ Steps (Step5 true .full) (wit5 .A p) l g' ∧
      Corr₅ g' s₁ := by
  have h := anchors₅_ok p hp
  simp only [anchorOk3B, Bool.and_eq_true] at h
  exact thm3_of₅ (reach_wit5 .A h.1.1.1) h.1.2 hx hs

/-- **Theorem 3b at the anchors of the global model** (via K14 reading R). -/
theorem thm3b_anchors₅ {p : List (E5 × Nat)} (hp : p ∈ anchors₅)
    {e₀ : UltimateLEAN.Event} {s₁ : UltimateLEAN.State} (hx : excluded₅ (wit5 .A p) e₀ = false)
    (hm : P2.moved3b (alpha₅ (wit5 .A p)) e₀ = false)
    (hs : UltimateLEAN.Core (alpha₅ (wit5 .A p)) e₀ s₁) :
    ∃ l g' a, tau₅ (wit5 .A p) e₀ = some l ∧ (g', a, true) ∈ tauRuns5 (wit5 .A p) l ∧
      Corr₅ g' s₁ := by
  have h := anchors₅_ok p hp
  simp only [anchorOk3B, Bool.and_eq_true] at h
  exact thm3b_of₅ (reach_wit5 .A h.1.1.1) h.2 hx hm hs

end UltimateLEAN.Play.P5
