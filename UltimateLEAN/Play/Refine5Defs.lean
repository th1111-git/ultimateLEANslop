import UltimateLEAN.Play.Refinement5

/-!
# DEFERRED-003 item 2 on the global model: anchors and the projection check (DEC-022)

* `anchors₅`: the seven anchors of P2 (`RefineFindings.anchors`), built on the global model from
  `landPrefix` (**via K14 reading R**, as the proposal's `Canon₅`): the start, after the pivot,
  at "five" and "nine", `sInjured` (GAP-006), `sTen` (GAP-007), and the stoppage after an
  accepted foul at "five".
* `tauProj3B g`: **the projection check of `tau5_proj3`** at `g`: for every legacy event, every
  τ₅ run from `g` on the global model projects (`proj₃`) onto a τ run of the same events on the
  P3 harness from `proj₃ g`. `tau5_proj3_of` is its soundness lemma.

The verdicts are in `Refine5Anchors.lean` (theorems 3 (ii), 3b) and `Refine5Proj.lean`
(theorem 4 and `tau5_proj3`). This file contains no rules.
-/

namespace UltimateLEAN.Play.P5

set_option maxRecDepth 100000

def anchors₅ : List (List (E5 × Nat)) :=
  [landPrefix, landPrefix ++ P4.base, landPrefix ++ P4.counted 5, landPrefix ++ P4.counted 9,
   landPrefix ++ P4.counted 5 ++ [ev P3.injuryByMarker, ev (.respond .accept)],
   landPrefix ++ P4.p007,
   landPrefix ++ P4.counted 5 ++ [ev P3.foulByMarker, ev (.respond .accept)]]

/-- Global events as P3 harness events (the stand-in event maps to itself). -/
def proj3E : E5 → P3.E3
  | .inl e => .inl e
  | .inr .injuryChoiceTO => .inr .injuryChoiceTO

/-- All results of running `l` on the P3 harness under `full`. -/
def tauRuns3 (g : P3.G3) : List E5 → List P3.G3
  | [] => [g]
  | e :: l => (P3.cands3 .full g (proj3E e)).flatMap fun g' => tauRuns3 g' l

theorem steps_of_tauRuns3 {g h : P3.G3} {l : List E5} (hm : h ∈ tauRuns3 g l) :
    Steps (P3.Step3 .full) g (l.map proj3E) h := by
  induction l generalizing g with
  | nil =>
    simp only [tauRuns3, List.mem_singleton] at hm
    subst hm; exact .nil
  | cons e l ih =>
    simp only [tauRuns3, List.mem_flatMap] at hm
    obtain ⟨g', h1, h2⟩ := hm
    exact .cons (P3.step3_iff.2 h1) (ih h2)

/-- The projection check at `g` (DEC-022). -/
def tauProj3B (g : G5) : Bool :=
  P2.legacyEvents.all fun e₀ =>
    match tau₅ g e₀ with
    | some l => (tauRuns5 g l).all fun (t, _, _) => (tauRuns3 (proj₃ g) l).contains (proj₃ t)
    | none => true

/-- **`tau5_proj3` at a state** (from the check): every τ₅ run on the global model projects onto
a run of the same events on the P3 harness, ending in the projected state. -/
theorem tau5_proj3_of {g : G5} (h : tauProj3B g = true) {e₀ : UltimateLEAN.Event}
    {l : List E5} (hl : tau₅ g e₀ = some l) {t : G5} {a b : Bool}
    (ht : (t, a, b) ∈ tauRuns5 g l) :
    ∃ t₃, Steps (P3.Step3 .full) (proj₃ g) (l.map proj3E) t₃ ∧ t₃ = proj₃ t := by
  simp only [tauProj3B, List.all_eq_true] at h
  have h1 := h e₀ (P2.mem_legacyEvents e₀)
  rw [hl] at h1
  simp only [List.all_eq_true, List.contains_iff_mem] at h1
  exact ⟨proj₃ t, steps_of_tauRuns3 (h1 _ ht), rfl⟩

/-- `alpha₅` is `alpha₃` of the P3 projection. -/
theorem alpha₅_proj₃ (g : G5) : alpha₅ g = P3.alpha₃ (proj₃ g) := rfl

end UltimateLEAN.Play.P5
