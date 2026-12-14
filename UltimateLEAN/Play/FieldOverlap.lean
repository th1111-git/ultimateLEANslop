import UltimateLEAN.Play.FieldStage

/-!
# FieldLoc: `core_overlap` (proposal P4 §3.6, §5.1)

Which pairs of FieldLoc Core clauses can give **different** results on the same (view, slice,
event, input)? The symbolic list proved here is **sufficient** (an over-approximation): every
pair outside `overlapPair` gives the same result whenever both fire. The pairs that actually
co-fire with different results on env-reachable states are listed by the search
(`scripts/field-search-output.txt`), and the ones the proposal names are witnessed in
`FieldWitness.lean`.

Why the list is sufficient:
* the base clauses (`fact_location`, `fact_turnover`, `r_11_6`, `r_8_4`, `r_13_7_*_call`,
  `fact_tlZone`, `fact_snapCleared`) are guarded by `!anyLabel`, so they never co-fire with a
  label clause, and among themselves all give `base`;
* a label clause gives `withLoc p d` for a fixed label `p` and flag `d`; two label clauses with the
  same `(p, d)` give the same result;
* `r_7_11` (label depends on the slice), `r_13_12_loc` (one result per candidate) and
  `def_pivotLoc_established` (zone from the old label) are always listed.
-/

namespace UltimateLEAN.Play.Field.Loc

/-- The result shape of a clause. -/
inductive Shape
  | base
  | loc (p : PivotLoc) (d : Bool)
  | var
  deriving DecidableEq, Repr

def shape : Clause → Shape
  | .fact_location | .fact_turnover | .r_11_6 | .r_8_4 | .r_13_7_3_call | .r_13_7_4_call
  | .r_13_7_5_call | .fact_tlZone | .fact_snapCleared | .r_8_4_1_unstated => .base
  | .r_7_9 => .loc .possessionPoint false
  | .r_7_10 => .loc .discStop false
  | .r_7_11_1 => .loc .crossing false
  | .r_7_12_options => .loc .choice7_12 false
  | .r_7_12_signal => .loc .brick true
  | .r_7_12_open => .loc .choice7_12 false
  | .r_7_12_closed => .loc .centralNearestOB false
  | .r_13_8 => .loc .centralNearestOB false
  | .r_13_9 => .loc .atTL false
  | .r_13_10 => .loc .goalLine false
  | .r_13_11 => .loc .choice13_11 false
  | .r_13_11_1_stay | .r_13_11_1_fake => .loc .atTL true
  | .r_13_11_2 | .r_13_11_2_1 => .loc .goalLine true
  | .r_11_3_2_1 => .loc .crossing false
  | .r_14_3 | .r_14_3_crossed => .loc .goalLine false
  | .r_8_4_1 => .loc .contactPoint true
  | .r_8_5_4 => .loc .midpoint false
  | .r_7_5_2_brick => .loc .brick true
  | .r_7_11 | .r_13_12_loc | .def_pivotLoc_established | .r_4_5 => .var

/-- The clauses whose guard contains `!anyLabel`. -/
def guardedBase : Clause → Bool
  | .fact_location | .fact_turnover | .r_11_6 | .r_8_4 | .r_13_7_3_call | .r_13_7_4_call
  | .r_13_7_5_call | .fact_tlZone | .fact_snapCleared => true
  | _ => false

/-- The (sufficient) overlap list. P5: `r_4_5` (on `pointStarts`, where no other clause's event
occurs) is listed with every clause, so the list stays sufficient without a proof that nothing
co-fires with it; the searches show it never co-fires. -/
def overlapPair (c1 c2 : Clause) : Bool :=
  c1 == .r_4_5 || c2 == .r_4_5 ||
  (!(guardedBase c1 || guardedBase c2) && (shape c1 != shape c2 || shape c1 == .var))

theorem guardedBase_spec {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    (h : Core c v s e i s') (hb : guardedBase c = true) :
    s' = base v s e i ∧ anyLabel v s e i = false := by
  cases h <;> simp_all [guardedBase, g_fact_location, g_fact_turnover, g_r_11_6, g_r_8_4,
    g_r_13_7_3_call, g_r_13_7_4_call, g_r_13_7_5_call, g_fact_tlZone, g_fact_snapCleared]

theorem nonBase_anyLabel {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    {s' : Slice} (h : Core c v s e i s') (hb : guardedBase c = false) (h45 : c ≠ .r_4_5) :
    anyLabel v s e i = true := by
  cases h <;> simp_all [guardedBase, anyLabel]

theorem shape_spec {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    (h : Core c v s e i s') :
    (shape c = .base → s' = base v s e i) ∧
      (∀ p d, shape c = .loc p d → s' = withLoc v s e i p d) := by
  cases h <;> refine ⟨fun hs => ?_, fun p d hs => ?_⟩ <;> simp_all [shape]

/-- **`core_overlap`**: two Core results on the same input are equal unless the pair is in
`overlapPair`. -/
theorem core_overlap {c1 c2 : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    {s1 s2 : Slice} (h1 : Core c1 v s e i s1) (h2 : Core c2 v s e i s2) :
    s1 = s2 ∨ overlapPair c1 c2 = true := by
  by_cases h45 : c1 = .r_4_5 ∨ c2 = .r_4_5
  · right; rcases h45 with rfl | rfl <;> simp [overlapPair]
  simp only [not_or] at h45
  obtain ⟨h45a, h45b⟩ := h45
  have hov : overlapPair c1 c2 = (!(guardedBase c1 || guardedBase c2) &&
      (shape c1 != shape c2 || shape c1 == .var)) := by
    simp [overlapPair, h45a, h45b]
  rw [hov]
  cases hb1 : guardedBase c1 <;> cases hb2 : guardedBase c2
  · -- neither is a guarded base clause
    by_cases ho : (!(false || false) && (shape c1 != shape c2 || shape c1 == .var)) = true
    · exact Or.inr ho
    · left
      simp only [Bool.or_false, Bool.not_false, Bool.true_and,
        Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, not_or, Decidable.not_not] at ho
      obtain ⟨hs, hv⟩ := ho
      have e1 := shape_spec h1
      have e2 := shape_spec h2
      rw [hs] at e1
      cases hsh : shape c2 with
      | base => rw [e1.1 hsh, e2.1 hsh]
      | loc p d => rw [e1.2 p d hsh, e2.2 p d hsh]
      | var => exact absurd (hs.trans hsh) hv
  · exact absurd (guardedBase_spec h2 hb2).2 (by simp [nonBase_anyLabel h1 hb1 h45a])
  · exact absurd (guardedBase_spec h1 hb1).2 (by simp [nonBase_anyLabel h2 hb2 h45b])
  · exact Or.inl ((guardedBase_spec h1 hb1).1.trans (guardedBase_spec h2 hb2).1.symm)

end UltimateLEAN.Play.Field.Loc
