import UltimateLEAN.Play.PossEnv

/-!
# Possession: observation predicates and structural lemmas (proposal P3 §2, §6.1)

* `breach_8_3`, `breach_13_5`: situations the text forbids but for which it states no
  consequence (B12, B14). Predicates only; no clause.
* `clash_13_4_3_13_3`: a 13.3 / 1.12 return that reverses a turnover 13.4.3 says "stands" (B23).
* `interception_dead_typeOnly`: `r_8_1` has no interception case (B1 caveat).
* `possession_G1`: the turnover signal is set only on the events of `Stall.turnoverEvent₃`
  (Guarantee G1, the edge to StallCount's AS-turn).
-/

namespace UltimateLEAN.Play.Possession

/-- 8.3: "The thrower may not transfer possession of the disc during dead play to another
player." Observed when, in dead play, a pass is completed (possession established by the
offence, 12.2 / 12.3) or the disc is handed over. No consequence is stated outside 13.6 and
10.7.1 (B12, A1). -/
def breach_8_3 (v : View) (s : Slice) (e : Event) : Bool :=
  dead v s && ((isPossEst e && (g_r_12_2 s e || g_r_12_3 s e)) || e == .handover)

/-- 13.5.1 / 13.5.2 / 13.6: a specific player "must establish possession" / "must re-establish
possession", and another player picks the disc up (`pickUp false`). No consequence is stated
(B14). -/
def breach_13_5 (s : Slice) (e : Event) : Bool :=
  e == .pickUp false && s.designated && s.disc.isLoose

/-- B23: after 13.4.3 ("the turnover stands", `pcall = stallOutStands`), a return to the last
non-disputed thrower (13.3 / 1.12) changes the team in possession. -/
def clash_13_4_3_13_3 (s : Slice) (e : Event) (s' : Slice) : Bool :=
  s.pcall == .stallOutStands && isReturnResponse e && s'.offence != s.offence

/-- **`interception_dead_typeOnly`** (B1 caveat): `r_8_1` has no case for an interception
(there is no state "a defender holds the disc, the team in possession is unchanged"), so in dead
play `r_13_1_2` cannot overlap with it. Determinism there is an artefact of the types. -/
theorem interception_dead_typeOnly (v : View) (s : Slice) (b : Bool) (sp : Spot) (gc : Bool)
    (i : Input) :
    noTransfer v s (.possessionEstablished b sp gc) i = none ∧
      ¬ Core .r_8_1 v s (.possessionEstablished b sp gc) i
        (e_r_8_1 v s (.possessionEstablished b sp gc) i) := by
  refine ⟨rfl, fun h => ?_⟩
  have := (core_guard h).1
  simp [guard, g_r_8_1, noTransfer] at this

set_option maxHeartbeats 8000000 in
/-- **Guarantee G1** (proposal §5.2): a Possession step that changes the team in possession
happens only on an event of `Stall.turnoverEvent₃`, the events StallCount's AS-turn allows.
**P5 restriction (finding, reported):** `pointStarts` is excluded. `Possession.Core.r_4_5` (4.5.3,
"the team that scored becomes defence") changes the team in possession on `pointStarts`, which is
not in `turnoverEvent₃`, so G1 as stated in P3 fails there (`possession_G1_pointStarts`, file
`P5Witness.lean`). **P6 restriction (finding, reported):** `affectsPlay _` is excluded too:
`Possession.Core.r_19_2_3_1` (19.2.3.1 "the completion or turnover stands") transfers on
`affectsPlay false`, and `r_19_2_3_2` (19.2.3.2) may return the disc to the other team on
`affectsPlay true`; neither event is in `turnoverEvent₃` (StallCount's and FieldLoc's alphabets
do not contain it, `P6Witness.possession_G1_affectsPlay`). -/
theorem possession_G1 {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    (h : Core c v s e i s') (ht : s'.offence ≠ s.offence) (hp : e ≠ .pointStarts)
    (hb : ∀ b, e ≠ .affectsPlay b) :
    Stall.turnoverEvent₃ e = true := by
  obtain ⟨hg, rfl⟩ := core_guard h
  clear h
  cases c <;> cases e <;> (try exact absurd rfl hp) <;> (try exact absurd rfl (hb _)) <;>
    first
    | rfl
    | (simp_all [Stall.turnoverEvent₃, guard, g_r_13_2_k, call13_2Kind, g_r_13_2_deferred,
        any13_2Guard]; done)
    | (simp_all [guard, g_def_throw, g_r_12_1, g_r_12_1_1, g_r_12_2, g_r_12_3, g_r_13_1_1,
        g_r_13_1_1_1, g_r_13_1_1_1_pull, g_r_13_1_2, g_r_13_1_3, g_r_11_4, g_r_8_1_2_noCarry_pickUp, g_r_8_1_2_noCarry_catch,
        g_r_13_1_4, g_r_8_1,
        noTransfer, g_r_13_2_1, g_r_13_2_2_atTen, g_r_13_2_k, call13_2Kind, g_r_13_2_deferred,
        any13_2Guard, g_r_13_2_accepted, g_fact_turnoverAccepted, g_fact_retracted, g_r_13_4_3_afterContest,
        contestPhys, g_r_13_4_3_afterPass, g_def_pickUp, g_r_13_5, g_r_13_6_drop,
        g_r_13_6_transfer, g_r_13_6_pass, g_r_13_12, g_r_13_12_uncalled, g_r_8_1_2_end,
        g_r_8_1_2_wrongLocation, g_r_8_1_3_checkIn, g_r_8_5_2_warning, g_r_8_5_2_preStall,
        g_fact_callMade, Stall.isCallEvent, g_r_1_12_disc, isReturnResponse,
        g_r_16_2_4_2_1_current, g_r_16_2_4_2_1_passer, returnsToThrower, g_r_16_2_4_1_stands,
        g_r_15_9_1_stands, g_r_16_3_stands, isThrowEvent, isPossEst, isDown, isPickUp, isPivot,
        isCheck, isDrop, g_r_7_1, g_r_7_8, g_r_7_10_land, g_r_7_12_land, g_r_4_5, g_r_19_1_4, g_r_19_2_3, g_r_19_2_3_2]; done)
    | (rename_i t _ _ _
       cases t <;> (try rename_i k; try cases k) <;>
         simp_all [Stall.turnoverEvent₃, guard, g_r_13_2_k, call13_2Kind, g_r_13_2_deferred,
           any13_2Guard, TurnoverKind.is13_2]
       done)
    | (simp only [guard, g_r_13_4_3_afterContest] at hg
       split at hg <;> simp_all [contestPhys]
       done)
    | (exfalso; apply ht
       simp only [eff, e_def_throw, throwEff, e_r_12_1, e_r_12_1_1, e_r_12_2, e_r_13_6_drop,
        e_r_13_6_transfer, e_r_13_6_pass, e_r_13_12, e_r_8_1_2_end, e_r_8_1_3_checkIn,
        e_r_8_5_2_warning, e_fact_callMade, e_fact_turnoverAccepted, e_fact_retracted, e_stands,
        e_r_13_2_deferred, pickUpEff, e_r_8_1, noTransfer, e_r_8_1_2_noCarry_pickUp, e_r_7_1,
        e_r_7_land]
       repeat' split
       all_goals simp_all
       done)

/-- **`utter_atTen_noTurnover`** (backs `Stall.meaningless_utter_noCore`'s hypothesis
`i.2.turnover = false`): on `utter` with the count already at "ten" no Possession clause changes
the team in possession. The only clause that transfers on `utter` is `r_13_2_2_atTen` (13.2.2,
reading (a0)), whose guard needs the count at "nine" (the `utter` starts "ten"). -/
theorem utter_atTen_noTurnover {c : Clause} {v : View} {s : Slice} {i : Input} {s' : Slice}
    (h : Core c v s .utter i s') (ht : v.countAt = .ten) : s'.offence = s.offence := by
  obtain ⟨hg, rfl⟩ := core_guard h
  clear h
  cases c <;> simp_all [guard, eff, g_r_13_2_2_atTen, g_r_8_1, noTransfer, isThrowEvent,
    isPossEst, isDown, isPickUp, isPivot, isCheck, isDrop, g_def_throw, g_r_12_1, g_r_12_1_1,
    g_r_12_2, g_r_12_3, g_r_13_1_1, g_r_13_1_1_1, g_r_13_1_1_1_pull, g_r_13_1_2, g_r_13_1_3,
    g_r_13_1_4, g_r_11_4, g_r_8_1_2_noCarry_pickUp, g_r_8_1_2_noCarry_catch, g_r_13_2_1,
    g_r_13_2_k, call13_2Kind, g_r_13_2_deferred, any13_2Guard,
    g_r_13_2_accepted, g_fact_turnoverAccepted, g_fact_retracted, g_r_13_4_3_afterContest, g_r_13_4_3_afterPass,
    g_def_pickUp, g_r_13_5, g_r_13_6_drop, g_r_13_6_transfer, g_r_13_6_pass, g_r_13_12,
    g_r_13_12_uncalled, g_r_8_1_2_end, g_r_8_1_2_wrongLocation, g_r_8_1_3_checkIn,
    g_r_8_5_2_warning, g_r_8_5_2_preStall, g_fact_callMade, Stall.isCallEvent, g_r_1_12_disc,
    isReturnResponse, g_r_16_2_4_2_1_current, g_r_16_2_4_2_1_passer, returnsToThrower,
    g_r_16_2_4_1_stands, g_r_15_9_1_stands, g_r_16_3_stands, e_r_13_2_2_atTen, contestPhys,
    g_r_7_1, g_r_7_8, g_r_7_10_land, g_r_7_12_land, g_r_4_5, g_r_19_1_4, g_r_19_2_3, g_r_19_2_3_2]
  all_goals (split at hg <;> simp_all [contestPhys])

/-- Stage form: on `utter` at "ten" Possession's turnover signal is `false` in every mode. -/
theorem utter_atTen_signal {m : FrameMode} {g : View × Slice} {i : Input} {s : Slice}
    {o : PosOut} {c : Bool} (h : stage.Step m g .utter i s o c) (ht : g.1.countAt = .ten) :
    o.turnover = false := by
  rcases step_cases h with ⟨-, rfl, cl, hc⟩ | ⟨-, -, rfl, -⟩
  · simp [out, utter_atTen_noTurnover hc ht]
  · rfl

end UltimateLEAN.Play.Possession
