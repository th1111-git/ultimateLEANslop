import UltimateLEAN.Play.Refine5Anchors

/-!
# Theorem 4 and the projection lemma `tau5_proj3` at the anchors (DEFERRED-003 item 2, DEC-022)

**Theorem 4** (a legacy Frame step is matched by a τ run on which no Core clause fires, in any
module) holds at `sTen` only. At the other six anchors it **fails** (refinement finding, DEC-003
style, not a gap): at the start the legacy frame step `check` and elsewhere `pivotEstablished`
are matched only by τ₅ runs on which a Core clause of a module P2 did not have fires (Possession's
`r_8_1_3_checkIn` / FieldLoc's `def_pivotLoc_established` record facts the legacy model does not
have). `thm4_fails₅`.

**`tau5_proj3`** (DEC-022): at six anchors every τ₅ run projects onto a P3 run (`tau5_proj3_six`),
and P3's theorem 3 (ii) at the projected anchors is **derived** from the global one
(`thm3_P3_anchors`). At the start anchor (the landed pull) the check **fails** (`tau5_proj3_start`):
τ's pick-up has a second result on the global model, Possession's `r_8_1_2_noCarry_pickUp` (P4's
B6 reading I2, through FieldLoc's `discAtPivot`), which the P3 harness (no Field,
`discAtPivot = false`) cannot produce. A refinement finding; the question whether DEFERRED-003
item 2 is discharged on P5 only is QUESTIONS.md Q-P5-2.
-/

namespace UltimateLEAN.Play.P5

set_option maxRecDepth 100000

def sTenPath : List (E5 × Nat) := landPrefix ++ P4.p007

/-- **Theorem 4 at `sTen`.** -/
theorem thm4_sTen : thm4B₅ (wit5 .A sTenPath) = true := by decide

theorem thm4_anchor_sTen {e₀ : UltimateLEAN.Event} {s₁ : UltimateLEAN.State}
    (hx : excluded₅ (wit5 .A sTenPath) e₀ = false)
    (hs : UltimateLEAN.Frame (alpha₅ (wit5 .A sTenPath)) e₀ s₁) :
    ∃ l g' b, tau₅ (wit5 .A sTenPath) e₀ = some l ∧ (g', false, b) ∈ tauRuns5 (wit5 .A sTenPath) l ∧
      Corr₅ g' s₁ :=
  thm4_of₅ (reach_wit5 .A (by decide)) thm4_sTen hx hs

/-- A legacy Frame step from `g` on `e₀` with no τ₅ run free of Core steps. -/
def t4FailB (g : G5) (e₀ : UltimateLEAN.Event) : Bool :=
  !excluded₅ g e₀ &&
    (UltimateLEAN.frameCandidates (alpha₅ g) e₀).any fun s₁ => !matchB₅ (fun a _ => !a) g e₀ s₁

/-- **Theorem 4 fails at six anchors** (refinement finding). -/
theorem thm4_fails₅ :
    t4FailB (wit5 .A landPrefix) .check = true ∧
    t4FailB (wit5 .A (landPrefix ++ P4.base)) .pivotEstablished = true ∧
    t4FailB (wit5 .A (landPrefix ++ P4.counted 5)) .pivotEstablished = true ∧
    t4FailB (wit5 .A (landPrefix ++ P4.counted 9)) .pivotEstablished = true ∧
    t4FailB (wit5 .A (landPrefix ++ P4.counted 5 ++ [ev P3.injuryByMarker, ev (.respond .accept)]))
      .pivotEstablished = true ∧
    t4FailB (wit5 .A (landPrefix ++ P4.counted 5 ++ [ev P3.foulByMarker, ev (.respond .accept)]))
      .pivotEstablished = true := by
  decide

/-- The six anchors at which the projection check holds. -/
def anchorsProj : List (List (E5 × Nat)) := anchors₅.drop 1

set_option maxHeartbeats 0 in
theorem tau5_proj3_1 : tauProj3B (wit5 .A (landPrefix ++ P4.base)) = true := by decide
set_option maxHeartbeats 0 in
theorem tau5_proj3_2 : tauProj3B (wit5 .A (landPrefix ++ P4.counted 5)) = true := by decide
set_option maxHeartbeats 0 in
theorem tau5_proj3_3 : tauProj3B (wit5 .A (landPrefix ++ P4.counted 9)) = true := by decide
set_option maxHeartbeats 0 in
theorem tau5_proj3_4 :
    tauProj3B (wit5 .A (landPrefix ++ P4.counted 5 ++ [ev P3.injuryByMarker, ev (.respond .accept)]))
      = true := by decide
set_option maxHeartbeats 0 in
theorem tau5_proj3_5 : tauProj3B (wit5 .A (landPrefix ++ P4.p007)) = true := by decide
set_option maxHeartbeats 0 in
theorem tau5_proj3_6 :
    tauProj3B (wit5 .A (landPrefix ++ P4.counted 5 ++ [ev P3.foulByMarker, ev (.respond .accept)]))
      = true := by decide

theorem tau5_proj3_six : ∀ p ∈ anchorsProj, tauProj3B (wit5 .A p) = true := by
  intro p hp
  simp only [anchorsProj, anchors₅, List.drop, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact tau5_proj3_1
  · exact tau5_proj3_2
  · exact tau5_proj3_3
  · exact tau5_proj3_4
  · exact tau5_proj3_5
  · exact tau5_proj3_6

set_option maxHeartbeats 0 in
/-- **`tau5_proj3` fails at the start anchor** (refinement finding, Q-P5-2). -/
theorem tau5_proj3_start : tauProj3B (wit5 .A landPrefix) = false := by decide

/-- **P3's theorem 3 (ii) at the six projected anchors, derived** from the global one through
`tau5_proj3`: every non-excluded legacy step from the abstraction of the anchor is matched by a
run of τ's events on the P3 harness from the projected anchor, ending in a state with the legacy
successor as abstraction and canonical. -/
theorem thm3_P3_anchors {p : List (E5 × Nat)} (hp : p ∈ anchorsProj)
    {e₀ : UltimateLEAN.Event} {s₁ : UltimateLEAN.State} (hx : excluded₅ (wit5 .A p) e₀ = false)
    (hs : UltimateLEAN.Rules true (P3.alpha₃ (proj₃ (wit5 .A p))) e₀ s₁) :
    ∃ l t₃, tau₅ (wit5 .A p) e₀ = some l ∧
      Steps (P3.Step3 .full) (proj₃ (wit5 .A p)) (l.map proj3E) t₃ ∧
      P3.alpha₃ t₃ = s₁ ∧ P2.canonB (P3.toG2 t₃) = true := by
  have hp' : p ∈ anchors₅ := List.mem_of_mem_drop hp
  have h := anchors₅_ok p hp'
  simp only [anchorOk3B, Bool.and_eq_true] at h
  have hR := reach_wit5 .A h.1.1.1
  have h3 := h.1.2
  simp only [thm3B₅, List.all_eq_true, Bool.or_eq_true] at h3
  rcases h3 e₀ (P2.mem_legacyEvents e₀) with h3 | h3
  · rw [hx] at h3; cases h3
  · obtain ⟨l, g', a, b, hl, hm, -, hc, -⟩ :=
      matchB₅_sound hR (h3 s₁ ((UltimateLEAN.rules_iff _ _ _ _).1 hs))
    obtain ⟨t₃, hst, rfl⟩ := tau5_proj3_of (tau5_proj3_six p hp) hl hm
    exact ⟨l, proj₃ g', hl, hst, hc.2.2.1, hc.2.2.2⟩

end UltimateLEAN.Play.P5
