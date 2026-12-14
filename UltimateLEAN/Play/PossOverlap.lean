import UltimateLEAN.Play.PossOverlapRows1
import UltimateLEAN.Play.PossOverlapRows2
import UltimateLEAN.Play.PossOverlapRows3
import UltimateLEAN.Play.PossOverlapRows4
import UltimateLEAN.Play.PossOverlapRows5
import UltimateLEAN.Play.PossOverlapRows6
import UltimateLEAN.Play.PossOverlapRows7
import UltimateLEAN.Play.PossOverlapRows8
import UltimateLEAN.Play.PossOverlapRows9
import UltimateLEAN.Play.PossOverlapRows10
import UltimateLEAN.Play.PossOverlapRows11

/-!
# Possession: `core_overlap` (proposal P3 §4, §6.1)

Two Core clauses that fire on the same step give the same result unless the pair is in
`overlapList`. Proved symbolically (all views, slices, events and inputs), row by row.
-/

namespace UltimateLEAN.Play.Possession
open UltimateLEAN.Play

theorem guard_overlap {c1 c2 : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (g1 : Possession.guard c1 v s e i = true) (g2 : Possession.guard c2 v s e i = true) :
    eff c1 v s e i = eff c2 v s e i ∨ overlapPair c1 c2 = true := by
  cases c1 with
  | def_throw => exact row_def_throw g1 g2
  | r_12_1 => exact row_r_12_1 g1 g2
  | r_12_1_1 => exact row_r_12_1_1 g1 g2
  | def_catch_end => exact row_def_catch_end g1 g2
  | r_12_2 => exact row_r_12_2 g1 g2
  | r_12_3 => exact row_r_12_3 g1 g2
  | r_13_1_1 => exact row_r_13_1_1 g1 g2
  | r_13_1_1_1 => exact row_r_13_1_1_1 g1 g2
  | r_13_1_1_1_pull => exact row_r_13_1_1_1_pull g1 g2
  | r_13_1_2 => exact row_r_13_1_2 g1 g2
  | r_13_1_3 => exact row_r_13_1_3 g1 g2
  | r_13_1_4 => exact row_r_13_1_4 g1 g2
  | r_8_1 => exact row_r_8_1 g1 g2
  | r_13_2_1 => exact row_r_13_2_1 g1 g2
  | r_13_2_2_atTen => exact row_r_13_2_2_atTen g1 g2
  | r_13_2_2_notAtUtter => exact row_r_13_2_2_notAtUtter g1 g2
  | r_13_2_2 => exact row_r_13_2_2 g1 g2
  | r_13_2_3 => exact row_r_13_2_3 g1 g2
  | r_13_2_4 => exact row_r_13_2_4 g1 g2
  | r_13_2_5 => exact row_r_13_2_5 g1 g2
  | r_13_2_6 => exact row_r_13_2_6 g1 g2
  | r_13_2_7 => exact row_r_13_2_7 g1 g2
  | r_13_2_deferred => exact row_r_13_2_deferred g1 g2
  | r_13_2_accepted => exact row_r_13_2_accepted g1 g2
  | r_13_4_3_afterContest => exact row_r_13_4_3_afterContest g1 g2
  | r_13_4_3_afterPass => exact row_r_13_4_3_afterPass g1 g2
  | def_pickUp => exact row_def_pickUp g1 g2
  | r_13_5 => exact row_r_13_5 g1 g2
  | r_13_6_drop => exact row_r_13_6_drop g1 g2
  | r_13_6_transfer => exact row_r_13_6_transfer g1 g2
  | r_13_6_pass => exact row_r_13_6_pass g1 g2
  | r_13_12 => exact row_r_13_12 g1 g2
  | r_13_12_uncalled => exact row_r_13_12_uncalled g1 g2
  | r_8_1_2_end => exact row_r_8_1_2_end g1 g2
  | r_8_1_2_wrongLocation => exact row_r_8_1_2_wrongLocation g1 g2
  | r_8_1_3_checkIn => exact row_r_8_1_3_checkIn g1 g2
  | r_8_5_2_warning => exact row_r_8_5_2_warning g1 g2
  | r_8_5_2_preStall => exact row_r_8_5_2_preStall g1 g2
  | fact_callMade => exact row_fact_callMade g1 g2
  | fact_turnoverAccepted => exact row_fact_turnoverAccepted g1 g2
  | fact_retracted => exact row_fact_retracted g1 g2
  | r_1_12_disc => exact row_r_1_12_disc g1 g2
  | r_16_2_4_2_1_current => exact row_r_16_2_4_2_1_current g1 g2
  | r_16_2_4_2_1_passer => exact row_r_16_2_4_2_1_passer g1 g2
  | r_16_2_4_1_stands => exact row_r_16_2_4_1_stands g1 g2
  | r_15_9_1_stands => exact row_r_15_9_1_stands g1 g2
  | r_16_3_stands => exact row_r_16_3_stands g1 g2
  | r_11_4 => exact row_r_11_4 g1 g2
  | r_8_1_2_noCarry_pickUp => exact row_r_8_1_2_noCarry_pickUp g1 g2
  | r_8_1_2_noCarry_catch => exact row_r_8_1_2_noCarry_catch g1 g2
  | r_7_1 => exact row_r_7_1 g1 g2
  | r_7_8 => exact row_r_7_8 g1 g2
  | r_7_10_land => exact row_r_7_10_land g1 g2
  | r_7_12_land => exact row_r_7_12_land g1 g2
  | r_4_5 => exact row_r_4_5 g1 g2
  | r_19_1_4 => exact row_r_19_1_4 g1 g2
  | r_19_2_3_1 => exact row_r_19_2_3_1 g1 g2
  | r_19_2_3_2 => exact row_r_19_2_3_2 g1 g2
  | r_19_2_3_2_passer => exact row_r_19_2_3_2_passer g1 g2

/-- **`core_overlap`**: two firing Core clauses outside `overlapList` give equal results. -/
theorem core_overlap {c1 c2 : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    {s1 s2 : Slice} (h1 : Core c1 v s e i s1) (h2 : Core c2 v s e i s2) :
    s1 = s2 ∨ overlapPair c1 c2 = true := by
  rw [core_iff, fire, Calls.guardIf_eq_some] at h1 h2
  obtain ⟨g1, rfl⟩ := h1
  obtain ⟨g2, rfl⟩ := h2
  exact guard_overlap g1 g2

end UltimateLEAN.Play.Possession
