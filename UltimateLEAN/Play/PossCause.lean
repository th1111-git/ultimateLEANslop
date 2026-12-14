import UltimateLEAN.Play.PossStage

/-!
# Possession: the turnover cause of each clause (P4 touch T-P1, DEC-011)

DEC-011's condition: `causeOf` is a function of `(e, s, s')`, so two clauses with different
causes and the same post-slice would be merged silently. `causeOf_clause` proves that for every
Core clause, `causeOf` returns that clause's own cause (`clauseCause`, a table written per
clause from the rule it transcribes), whenever the clause changes the team in possession, and
no cause otherwise. So no collision exists, and the cause need not be carried per clause.
-/

namespace UltimateLEAN.Play.Possession

/-- The cause of each clause, written per clause from the rule text (DEC-011):
13.1.1 / 13.1.3 / 13.1.4 / 11.4 a stop; 13.1.2 (and its B6 reading) an interception; 13.2.2 at
the act or at the call a stall-out; 13.2.3–13.2.7 at the call a non-stall-out 13.2 turnover;
13.2 at the acceptance the kind of the recorded call; 13.2.1 a receiving foul; 13.4.3 "the
turnover stands"; the 1.12 / 16.2.4.2.1 returns a return. P5: 7.8 (R-a) a stop (DEC-011); 4.5.3
(`r_4_5`) changes the team in possession whenever the scoring team was the offence: no 13.7 case
or `TCause` names it, and `causeOf`'s fallthrough gives `returned` (P5 Step B observation K19:
the signal reports a turnover on `pointStarts`; no downstream clause reads it there). Every
other clause never transfers. -/
def clauseCause : Clause → Slice → Option TCause
  | .r_13_1_1, _ | .r_13_1_3, _ | .r_13_1_4, _ | .r_11_4, _ => some .stop
  | .r_13_1_2, _ | .r_8_1_2_noCarry_catch, _ => some .intercept
  | .r_13_2_2_atTen, _ | .r_13_2_2, _ => some (.call13_2 true)
  | .r_13_2_3, _ | .r_13_2_4, _ | .r_13_2_5, _ | .r_13_2_6, _ | .r_13_2_7, _ =>
    some (.call13_2 false)
  | .r_13_2_accepted, s =>
    match s.pcall with
    | .called13_2 so _ => some (.call13_2 so)
    | .stallOutIncomplete _ => some (.call13_2 true)
    | _ => none
  | .r_13_2_1, _ => some .receivingFoul
  | .r_13_4_3_afterContest, _ | .r_13_4_3_afterPass, _ => some .stands13_4_3
  | .r_1_12_disc, _ | .r_16_2_4_2_1_current, _ | .r_16_2_4_2_1_passer, _ => some .returned
  | .r_7_8, _ => some .stop
  | .r_4_5, _ => some .returned
  | .r_19_2_3_1, s =>
    match s.disc with
    | .caught .defence _ => some .intercept
    | _ => some .stop
  | .r_19_2_3_2, _ | .r_19_2_3_2_passer, _ => some .returned
  | _, _ => none

theorem notePass_stands (p : PCall) : p.notePass = .stallOutStands ↔ p = .stallOutStands := by
  cases p with
  | called13_2 a b => cases a <;> simp [PCall.notePass]
  | _ => simp [PCall.notePass]

/-- With the team in possession unchanged there is no cause. -/
theorem causeOf_same {e : Event} {s s' : Slice} (h : s'.offence = s.offence) :
    causeOf e s s' = none := by
  simp [causeOf, h]

theorem causeOf_changed {e : Event} {s s' : Slice} (h : s'.offence ≠ s.offence) :
    causeOf e s s' =
      if s'.pcall == .stallOutStands && s.pcall != .stallOutStands then some .stands13_4_3
      else
        match e with
        | .discDown _ | .discOut => some .stop
        | .possessionEstablished _ _ _ => some .intercept
        | .utter => some (.call13_2 true)
        | .affectsPlay false =>
          match s.disc with
          | .caught .defence _ => some .intercept
          | _ => some .stop
        | .call (.turnover k) _ _ _ => some (.call13_2 (k == .stallOut))
        | .respond .accept =>
          match s.pcall with
          | .receiving => some .receivingFoul
          | .called13_2 so _ => some (.call13_2 so)
          | .stallOutIncomplete _ => some (.call13_2 true)
          | _ => some .returned
        | _ => some .returned := by
  have : (s'.offence == s.offence) = false := by simpa using h
  unfold causeOf
  rw [this]
  rfl

theorem ite_false_of {α : Type} {c : Bool} {a b : α} (h : c = false) :
    (if c = true then a else b) = b := by simp [h]

theorem ite_true_of {α : Type} {c : Bool} {a b : α} (h : c = true) :
    (if c = true then a else b) = a := by simp [h]

theorem noteN_cond (s s' : Slice) (h : s'.pcall = s.pcall.notePass) :
    (s'.pcall == .stallOutStands && s.pcall != .stallOutStands) = false := by
  rw [h]
  by_cases hp : s.pcall = .stallOutStands
  · simp [hp]
  · have : s.pcall.notePass ≠ .stallOutStands := fun h' => hp ((notePass_stands _).1 h')
    simp [this]

theorem transfer_offence (s : Slice) (b : Bool) : (transfer s b).offence = s.offence.other := rfl

theorem other_ne (t : Team) : t.other ≠ t := by cases t <;> decide

/-- The three outcomes of 19.2.3.1's effect (`e_r_19_2_3_1`). -/
theorem e_r_19_2_3_1_cases (s : Slice) :
    (e_r_19_2_3_1 s = transfer s true ∧ ∃ p, s.disc = .onGround p) ∨
    (e_r_19_2_3_1 s = e_r_13_1_2 s ∧ s.disc = .caught .defence .pass) ∨
    e_r_19_2_3_1 s = s := by
  unfold e_r_19_2_3_1
  split
  · split <;> simp_all
  · simp_all
  · simp

set_option maxHeartbeats 4000000 in
/-- **`causeOf_clause`** (DEC-011's obligation): whenever a Core clause fires and changes the team
in possession, `causeOf` of its result is the clause's own cause (`clauseCause`). (With the team
unchanged, `causeOf` is none: `causeOf_same`.) So two clauses never collide on the cause. -/
theorem causeOf_clause {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (h : guard c v s e i = true) (hne : (eff c v s e i).offence ≠ s.offence) :
    causeOf e s (eff c v s e i) = clauseCause c s := by
  rw [causeOf_changed hne]
  generalize hs' : eff c v s e i = s' at hne ⊢
  cases c <;> simp only [guard] at h <;> simp only [eff] at hs' <;> subst hs'
  -- the clauses that never change the team in possession
  all_goals first
    | (exfalso; apply hne
       simp only [e_def_throw, throwEff, e_r_12_1, e_r_12_1_1, e_r_12_2, e_r_13_2_deferred,
         pickUpEff, e_r_13_6_drop, e_r_13_6_transfer, e_r_13_6_pass, e_r_13_12, e_r_8_1_2_end,
         e_r_8_1_3_checkIn, e_r_8_5_2_warning, e_fact_callMade, e_fact_turnoverAccepted,
         e_fact_retracted, e_stands, e_r_8_1_2_noCarry_pickUp, e_r_7_1, e_r_7_land]
       done)
    | (exfalso; apply hne
       simp only [e_r_12_1, e_r_12_1_1, e_r_12_2]
       (repeat' split) <;> rfl)
    | skip
  -- r_8_1 never transfers (the effect of the transferring clause without `T`)
  case r_8_1 =>
    exfalso; apply hne
    simp only [e_r_8_1, noTransfer]
    (repeat' split) <;> simp_all [standsEff, e_r_13_2_deferred, Slice.noteN]
  -- the stops: 13.1.1, 13.1.4, 13.1.3, 11.4
  case r_13_1_1 | r_13_1_4 =>
    cases e <;> simp [g_r_13_1_1, g_r_13_1_4, isDown] at h
    rw [noteN_cond s _ rfl]; simp [clauseCause]
  case r_13_1_3 =>
    cases e <;> simp [g_r_13_1_3] at h
    rw [noteN_cond s _ rfl]; simp [clauseCause]
  case r_11_4 =>
    cases e <;> simp [g_r_11_4] at h
    cases hd : s.disc <;> simp [hd] at h
    rw [noteN_cond s _ (by simp [e_r_11_4, hd, transfer, entry, Slice.noteN])]
    simp [clauseCause]
  -- the interception (and its B6 reading)
  case r_13_1_2 =>
    cases e <;> simp [g_r_13_1_2, isPossEst] at h
    rw [noteN_cond s _ (by simp [e_r_13_1_2, transfer, entry, Slice.noteN])]
    simp [clauseCause]
  case r_8_1_2_noCarry_catch =>
    cases e <;> simp [g_r_8_1_2_noCarry_catch] at h
    cases hd : s.disc with
    | caught c f =>
      cases c <;> cases f <;> simp [hd] at h
      · exfalso; apply hne; simp [e_r_8_1_2_noCarry_catch, hd, e_r_12_2]
      · rw [noteN_cond s _ (by simp [e_r_8_1_2_noCarry_catch, hd, e_r_13_1_2, transfer, entry,
          Slice.noteN])]
        simp [clauseCause]
      · exfalso; apply hne; simp [e_r_8_1_2_noCarry_catch, hd, e_r_12_2]
    | _ => simp [hd] at h
  -- 13.2
  case r_13_2_1 =>
    cases e <;> simp [g_r_13_2_1] at h
    rename_i r; cases r <;> simp at h
    split at h <;> simp at h
    simp [e_r_13_2_1, transfer, entry, clauseCause, h.1]
  case r_13_2_2_atTen =>
    cases e <;> simp [g_r_13_2_2_atTen] at h
    simp [e_r_13_2_2_atTen, transfer, entry, clauseCause]
  case r_13_2_2 | r_13_2_3 | r_13_2_4 | r_13_2_5 | r_13_2_6 | r_13_2_7 =>
    simp only [g_r_13_2_k, call13_2Kind, Bool.and_eq_true] at h
    cases e <;> simp at h
    rename_i t _ _ _
    cases t <;> simp at h
    rename_i k
    cases k <;> simp_all [eff13_2, transfer, entry, clauseCause, TurnoverKind.is13_2]
  case r_13_2_accepted =>
    cases e <;> simp [g_r_13_2_accepted] at h
    rename_i r; cases r <;> simp at h
    simp only [e_r_13_2_accepted, transfer, entry, clauseCause]
    cases hp : s.pcall <;> simp_all
  -- 13.4.3
  case r_13_4_3_afterContest =>
    obtain ⟨eff, hp⟩ : ∃ eff, s.pcall = .called13_2 true eff := by
      simp only [g_r_13_4_3_afterContest, Bool.and_eq_true] at h
      cases hq : s.pcall with
      | called13_2 a b => cases a <;> simp_all [stallOutCallEffected]
      | _ => simp_all [stallOutCallEffected]
    refine (ite_true_of ?_).trans rfl
    simp [hp, e_r_13_4_3_afterContest, stallOutCallEffected, standsEff]
  case r_13_4_3_afterPass =>
    obtain ⟨eff, hp⟩ : ∃ eff, s.pcall = .stallOutIncomplete eff := by
      simp only [g_r_13_4_3_afterPass, Bool.and_eq_true] at h
      cases hq : s.pcall <;> simp_all [stallOutIncompleteEffected]
    refine (ite_true_of ?_).trans rfl
    simp [hp, e_r_13_4_3_afterPass, stallOutIncompleteEffected, standsEff]
  -- the returns
  case r_1_12_disc =>
    simp only [g_r_1_12_disc, Bool.and_eq_true, isReturnResponse] at h
    cases e <;> (try simp at h)
    rename_i r
    cases r <;> simp at h <;>
    · refine (ite_false_of ?_).trans rfl
      simp only [e_r_1_12_disc]
      split <;> simp [returnEff, entry] <;> split <;> simp
  case r_16_2_4_2_1_current | r_16_2_4_2_1_passer =>
    simp only [g_r_16_2_4_2_1_current, g_r_16_2_4_2_1_passer, returnsToThrower,
      Bool.and_eq_true] at h
    cases e <;> simp at h
    refine (ite_false_of ?_).trans rfl
    simp only [e_r_16_2_4_2_1_current, e_r_16_2_4_2_1_passer]
    split <;> simp [returnEff, entry] <;> split <;> simp
  -- P5: 7.8 (reading R-a), and 4.5.3
  case r_7_8 =>
    cases e <;> simp [g_r_7_8, isDown] at h
    all_goals (rw [noteN_cond s _ rfl]; simp [clauseCause])
  case r_4_5 =>
    cases e <;> simp [g_r_4_5] at h
    refine (ite_false_of ?_).trans rfl
    simp only [e_r_4_5]
    split <;> simp [freshPoint]
  -- P6: 19.2.3.1 (the withheld turnover: its own cause), 19.2.3.2 (a return)
  case r_19_2_3_1 =>
    have he : e = .affectsPlay false := by
      cases e <;> simp_all [g_r_19_2_3]
    subst he
    rcases e_r_19_2_3_1_cases s with ⟨h1, p, hd⟩ | ⟨h1, hd⟩ | h1 <;> rw [h1] at hne ⊢
    · simp [transfer, entry, clauseCause, hd]
    · rw [noteN_cond s _ (by simp [e_r_13_1_2, transfer, entry, Slice.noteN])]
      simp [clauseCause, hd]
    · exact absurd rfl hne
  case r_19_2_3_2 =>
    have he : e = .affectsPlay true := by
      cases e <;> simp_all [g_r_19_2_3_2, g_r_19_2_3]
    subst he
    refine (ite_false_of ?_).trans rfl
    simp only [e_r_19_2_3_2]
    split <;> simp [returnEff, entry] <;> split <;> simp
  case r_19_2_3_2_passer =>
    have he : e = .affectsPlay true := by
      cases e <;> simp_all [g_r_19_2_3]
    subst he
    refine (ite_false_of ?_).trans rfl
    simp only [e_r_19_2_3_2_passer]
    split <;> simp [returnEff, entry] <;> split <;> simp

end UltimateLEAN.Play.Possession
