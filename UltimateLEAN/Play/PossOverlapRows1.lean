import UltimateLEAN.Play.PossOverlapList

/-! Rows of `Possession.core_overlap` (see `PossOverlapList.lean`). -/

namespace UltimateLEAN.Play.Possession
open UltimateLEAN.Play

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 0 in
/-- Row `def_throw` of `core_overlap`. -/
theorem row_def_throw {c2 : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (g1 : Possession.guard .def_throw v s e i = true) (g2 : Possession.guard c2 v s e i = true) :
    eff .def_throw v s e i = eff c2 v s e i ∨ overlapPair .def_throw c2 = true := by
  cases c2 <;> (try (right; decide)) <;> left <;> cases e <;>
    simp_all [Possession.guard, eff, g_def_pickUp,g_def_throw,g_fact_callMade,g_fact_turnoverAccepted, g_fact_retracted,g_r_1_12_disc,g_r_12_1,g_r_12_1_1,g_r_12_2,g_r_12_3,g_r_13_1_1,g_r_13_1_1_1,g_r_13_1_1_1_pull,g_r_13_1_2,g_r_13_12,g_r_13_12_uncalled,g_r_13_1_3,g_r_13_1_4,g_r_13_2_1,g_r_13_2_2_atTen,g_r_13_2_accepted,g_r_13_2_deferred,g_r_13_2_k,g_r_13_4_3_afterContest,g_r_13_4_3_afterPass,g_r_13_5,g_r_13_6_drop,g_r_13_6_pass,g_r_13_6_transfer,g_r_15_9_1_stands,g_r_16_2_4_1_stands,g_r_16_2_4_2_1_current,g_r_16_2_4_2_1_passer,g_r_16_3_stands,g_r_8_1,g_r_8_1_2_end,g_r_8_1_2_wrongLocation,g_r_8_1_3_checkIn,g_r_8_5_2_preStall,g_r_8_5_2_warning, g_r_11_4, g_r_8_1_2_noCarry_pickUp, g_r_8_1_2_noCarry_catch, g_r_7_1, g_r_7_8, g_r_7_10_land, g_r_7_12_land, g_r_4_5, g_r_19_1_4, g_r_19_2_3, g_r_19_2_3_2, e_r_7_1, e_r_7_land, e_r_4_5, freshPoint, Field.catchAtPivot, isThrowEvent, isPossEst, isDown, isPickUp, isPivot, isCheck, isDrop, noTransfer, call13_2Kind, any13_2Guard, Stall.isCallEvent, isReturnResponse, returnsToThrower, contestPhys, returnTarget, acceptedTurnoverCall] <;>
    (try (split at g1 <;> simp_all)) <;> (try (split at g2 <;> simp_all))

set_option maxHeartbeats 0 in
/-- Row `r_13_1_1_1_pull` of `core_overlap`. -/
theorem row_r_13_1_1_1_pull {c2 : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (g1 : Possession.guard .r_13_1_1_1_pull v s e i = true) (g2 : Possession.guard c2 v s e i = true) :
    eff .r_13_1_1_1_pull v s e i = eff c2 v s e i ∨ overlapPair .r_13_1_1_1_pull c2 = true := by
  cases c2 <;> (try (right; decide)) <;> left <;> cases e <;>
    simp_all [Possession.guard, eff, g_def_pickUp,g_def_throw,g_fact_callMade,g_fact_turnoverAccepted, g_fact_retracted,g_r_1_12_disc,g_r_12_1,g_r_12_1_1,g_r_12_2,g_r_12_3,g_r_13_1_1,g_r_13_1_1_1,g_r_13_1_1_1_pull,g_r_13_1_2,g_r_13_12,g_r_13_12_uncalled,g_r_13_1_3,g_r_13_1_4,g_r_13_2_1,g_r_13_2_2_atTen,g_r_13_2_accepted,g_r_13_2_deferred,g_r_13_2_k,g_r_13_4_3_afterContest,g_r_13_4_3_afterPass,g_r_13_5,g_r_13_6_drop,g_r_13_6_pass,g_r_13_6_transfer,g_r_15_9_1_stands,g_r_16_2_4_1_stands,g_r_16_2_4_2_1_current,g_r_16_2_4_2_1_passer,g_r_16_3_stands,g_r_8_1,g_r_8_1_2_end,g_r_8_1_2_wrongLocation,g_r_8_1_3_checkIn,g_r_8_5_2_preStall,g_r_8_5_2_warning, g_r_11_4, g_r_8_1_2_noCarry_pickUp, g_r_8_1_2_noCarry_catch, g_r_7_1, g_r_7_8, g_r_7_10_land, g_r_7_12_land, g_r_4_5, g_r_19_1_4, g_r_19_2_3, g_r_19_2_3_2, e_r_7_1, e_r_7_land, e_r_4_5, freshPoint, Field.catchAtPivot, isThrowEvent, isPossEst, isDown, isPickUp, isPivot, isCheck, isDrop, noTransfer, call13_2Kind, any13_2Guard, Stall.isCallEvent, isReturnResponse, returnsToThrower, contestPhys, returnTarget, acceptedTurnoverCall] <;>
    (try (split at g1 <;> simp_all)) <;> (try (split at g2 <;> simp_all))

set_option maxHeartbeats 0 in
/-- Row `r_13_2_2` of `core_overlap`. -/
theorem row_r_13_2_2 {c2 : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (g1 : Possession.guard .r_13_2_2 v s e i = true) (g2 : Possession.guard c2 v s e i = true) :
    eff .r_13_2_2 v s e i = eff c2 v s e i ∨ overlapPair .r_13_2_2 c2 = true := by
  cases c2 <;> (try (right; decide)) <;> left <;> cases e <;>
    simp_all [Possession.guard, eff, g_def_pickUp,g_def_throw,g_fact_callMade,g_fact_turnoverAccepted, g_fact_retracted,g_r_1_12_disc,g_r_12_1,g_r_12_1_1,g_r_12_2,g_r_12_3,g_r_13_1_1,g_r_13_1_1_1,g_r_13_1_1_1_pull,g_r_13_1_2,g_r_13_12,g_r_13_12_uncalled,g_r_13_1_3,g_r_13_1_4,g_r_13_2_1,g_r_13_2_2_atTen,g_r_13_2_accepted,g_r_13_2_deferred,g_r_13_2_k,g_r_13_4_3_afterContest,g_r_13_4_3_afterPass,g_r_13_5,g_r_13_6_drop,g_r_13_6_pass,g_r_13_6_transfer,g_r_15_9_1_stands,g_r_16_2_4_1_stands,g_r_16_2_4_2_1_current,g_r_16_2_4_2_1_passer,g_r_16_3_stands,g_r_8_1,g_r_8_1_2_end,g_r_8_1_2_wrongLocation,g_r_8_1_3_checkIn,g_r_8_5_2_preStall,g_r_8_5_2_warning, g_r_11_4, g_r_8_1_2_noCarry_pickUp, g_r_8_1_2_noCarry_catch, g_r_7_1, g_r_7_8, g_r_7_10_land, g_r_7_12_land, g_r_4_5, g_r_19_1_4, g_r_19_2_3, g_r_19_2_3_2, e_r_7_1, e_r_7_land, e_r_4_5, freshPoint, Field.catchAtPivot, isThrowEvent, isPossEst, isDown, isPickUp, isPivot, isCheck, isDrop, noTransfer, call13_2Kind, any13_2Guard, Stall.isCallEvent, isReturnResponse, returnsToThrower, contestPhys, returnTarget, acceptedTurnoverCall] <;>
    (try (split at g1 <;> simp_all)) <;> (try (split at g2 <;> simp_all))

set_option maxHeartbeats 0 in
/-- Row `r_13_4_3_afterContest` of `core_overlap`. -/
theorem row_r_13_4_3_afterContest {c2 : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (g1 : Possession.guard .r_13_4_3_afterContest v s e i = true) (g2 : Possession.guard c2 v s e i = true) :
    eff .r_13_4_3_afterContest v s e i = eff c2 v s e i ∨ overlapPair .r_13_4_3_afterContest c2 = true := by
  cases c2 <;> (try (right; decide)) <;> left <;> cases e <;>
    simp_all [Possession.guard, eff, DiscState.outable, g_def_pickUp,g_def_throw,g_fact_callMade,g_fact_turnoverAccepted, g_fact_retracted,g_r_1_12_disc,g_r_12_1,g_r_12_1_1,g_r_12_2,g_r_12_3,g_r_13_1_1,g_r_13_1_1_1,g_r_13_1_1_1_pull,g_r_13_1_2,g_r_13_12,g_r_13_12_uncalled,g_r_13_1_3,g_r_13_1_4,g_r_13_2_1,g_r_13_2_2_atTen,g_r_13_2_accepted,g_r_13_2_deferred,g_r_13_2_k,g_r_13_4_3_afterContest,g_r_13_4_3_afterPass,g_r_13_5,g_r_13_6_drop,g_r_13_6_pass,g_r_13_6_transfer,g_r_15_9_1_stands,g_r_16_2_4_1_stands,g_r_16_2_4_2_1_current,g_r_16_2_4_2_1_passer,g_r_16_3_stands,g_r_8_1,g_r_8_1_2_end,g_r_8_1_2_wrongLocation,g_r_8_1_3_checkIn,g_r_8_5_2_preStall,g_r_8_5_2_warning, g_r_11_4, g_r_8_1_2_noCarry_pickUp, g_r_8_1_2_noCarry_catch, g_r_7_1, g_r_7_8, g_r_7_10_land, g_r_7_12_land, g_r_4_5, g_r_19_1_4, g_r_19_2_3, g_r_19_2_3_2, e_r_7_1, e_r_7_land, e_r_4_5, freshPoint, Field.catchAtPivot, isThrowEvent, isPossEst, isDown, isPickUp, isPivot, isCheck, isDrop, noTransfer, call13_2Kind, any13_2Guard, Stall.isCallEvent, isReturnResponse, returnsToThrower, contestPhys, returnTarget, acceptedTurnoverCall] <;>
    (try (split at g1 <;> simp_all)) <;> (try (split at g2 <;> simp_all)) <;>
    (try (split at g1 <;> simp_all))

set_option maxHeartbeats 0 in
/-- Row `r_13_12_uncalled` of `core_overlap`. -/
theorem row_r_13_12_uncalled {c2 : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (g1 : Possession.guard .r_13_12_uncalled v s e i = true) (g2 : Possession.guard c2 v s e i = true) :
    eff .r_13_12_uncalled v s e i = eff c2 v s e i ∨ overlapPair .r_13_12_uncalled c2 = true := by
  cases c2 <;> (try (right; decide)) <;> left <;> cases e <;>
    simp_all [Possession.guard, eff, g_def_pickUp,g_def_throw,g_fact_callMade,g_fact_turnoverAccepted, g_fact_retracted,g_r_1_12_disc,g_r_12_1,g_r_12_1_1,g_r_12_2,g_r_12_3,g_r_13_1_1,g_r_13_1_1_1,g_r_13_1_1_1_pull,g_r_13_1_2,g_r_13_12,g_r_13_12_uncalled,g_r_13_1_3,g_r_13_1_4,g_r_13_2_1,g_r_13_2_2_atTen,g_r_13_2_accepted,g_r_13_2_deferred,g_r_13_2_k,g_r_13_4_3_afterContest,g_r_13_4_3_afterPass,g_r_13_5,g_r_13_6_drop,g_r_13_6_pass,g_r_13_6_transfer,g_r_15_9_1_stands,g_r_16_2_4_1_stands,g_r_16_2_4_2_1_current,g_r_16_2_4_2_1_passer,g_r_16_3_stands,g_r_8_1,g_r_8_1_2_end,g_r_8_1_2_wrongLocation,g_r_8_1_3_checkIn,g_r_8_5_2_preStall,g_r_8_5_2_warning, g_r_11_4, g_r_8_1_2_noCarry_pickUp, g_r_8_1_2_noCarry_catch, g_r_7_1, g_r_7_8, g_r_7_10_land, g_r_7_12_land, g_r_4_5, g_r_19_1_4, g_r_19_2_3, g_r_19_2_3_2, e_r_7_1, e_r_7_land, e_r_4_5, freshPoint, Field.catchAtPivot, isThrowEvent, isPossEst, isDown, isPickUp, isPivot, isCheck, isDrop, noTransfer, call13_2Kind, any13_2Guard, Stall.isCallEvent, isReturnResponse, returnsToThrower, contestPhys, returnTarget, acceptedTurnoverCall] <;>
    (try (split at g1 <;> simp_all)) <;> (try (split at g2 <;> simp_all))

set_option maxHeartbeats 0 in
/-- Row `r_1_12_disc` of `core_overlap`. -/
theorem row_r_1_12_disc {c2 : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (g1 : Possession.guard .r_1_12_disc v s e i = true) (g2 : Possession.guard c2 v s e i = true) :
    eff .r_1_12_disc v s e i = eff c2 v s e i ∨ overlapPair .r_1_12_disc c2 = true := by
  cases c2 <;> (try (right; decide)) <;> left <;> cases e <;>
    simp_all [Possession.guard, eff, g_def_pickUp,g_def_throw,g_fact_callMade,g_fact_turnoverAccepted, g_fact_retracted,g_r_1_12_disc,g_r_12_1,g_r_12_1_1,g_r_12_2,g_r_12_3,g_r_13_1_1,g_r_13_1_1_1,g_r_13_1_1_1_pull,g_r_13_1_2,g_r_13_12,g_r_13_12_uncalled,g_r_13_1_3,g_r_13_1_4,g_r_13_2_1,g_r_13_2_2_atTen,g_r_13_2_accepted,g_r_13_2_deferred,g_r_13_2_k,g_r_13_4_3_afterContest,g_r_13_4_3_afterPass,g_r_13_5,g_r_13_6_drop,g_r_13_6_pass,g_r_13_6_transfer,g_r_15_9_1_stands,g_r_16_2_4_1_stands,g_r_16_2_4_2_1_current,g_r_16_2_4_2_1_passer,g_r_16_3_stands,g_r_8_1,g_r_8_1_2_end,g_r_8_1_2_wrongLocation,g_r_8_1_3_checkIn,g_r_8_5_2_preStall,g_r_8_5_2_warning, g_r_11_4, g_r_8_1_2_noCarry_pickUp, g_r_8_1_2_noCarry_catch, g_r_7_1, g_r_7_8, g_r_7_10_land, g_r_7_12_land, g_r_4_5, g_r_19_1_4, g_r_19_2_3, g_r_19_2_3_2, e_r_7_1, e_r_7_land, e_r_4_5, freshPoint, Field.catchAtPivot, isThrowEvent, isPossEst, isDown, isPickUp, isPivot, isCheck, isDrop, noTransfer, call13_2Kind, any13_2Guard, Stall.isCallEvent, isReturnResponse, returnsToThrower, contestPhys, returnTarget, acceptedTurnoverCall] <;>
    (try (split at g1 <;> simp_all)) <;> (try (split at g2 <;> simp_all))

end UltimateLEAN.Play.Possession
