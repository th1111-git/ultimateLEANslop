import UltimateLEAN.Play.P3Harness
import UltimateLEAN.Play.PossProps

/-!
# Possession candidates on the P3 harness (proposal P3 §6.2)

Witness form (as P2, option (a) of P2 round 1):
1. the witness state `g` is reached under `full` from `start₃` or `start₃air`
   (`Reach3 .full g`, by `decide` on `runPath3`);
2. the failing step is shown **on the Possession stage under `alphabet`**, for the inputs that
   Calls actually produces from `g` under `full` (`PosInput`): `NoResult`, or two different
   Core results (`TwoResults`).

These are **candidates** (D7): there is no global `start` until P5 (DEFERRED-001); `start₃` and
`start₃air` are stand-ins. None is a GAP entry.

**B1 caveat** (proposal §2, §6.2): for an interception in dead play, `r_13_1_2` is the only
clause, and determinism holds there only because 8.1 has no expressible "no transfer" result
(`interception_dead_typeOnly`). Every determinism statement that includes such a state carries
that caveat; it is not a result.
-/

namespace UltimateLEAN.Play.P3

open Calls (CallOutcome)
open Possession (Slice PosOut)

set_option maxRecDepth 100000

/-! ## Witness infrastructure -/

/-- The state a path reaches under `full` from `g₀` (or `g₀` if the path fails; every path
below is checked not to fail). -/
def witFrom (g₀ : G3) (p : List (E3 × Nat)) : G3 := (runPath3 .full g₀ p).getD g₀

abbrev wit (p : List (E3 × Nat)) : G3 := witFrom start₃ p
abbrev witAir (p : List (E3 × Nat)) : G3 := witFrom start₃air p

theorem reach_wit {p : List (E3 × Nat)} (h : (runPath3 .full start₃ p).isSome = true) :
    Reach3 .full (wit p) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  have : wit p = t := by simp [wit, witFrom, ht]
  rw [this]
  exact reach_of_run3 p ht

theorem reach_witAir {p : List (E3 × Nat)} (h : (runPath3 .full start₃air p).isSome = true) :
    Reach3 .full (witAir p) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  have : witAir p = t := by simp [witAir, witFrom, ht]
  rw [this]
  exact reach_of_run3air p ht

/-- The Possession stage at `g`. -/
abbrev posAt (g : G3) : Possession.View × Slice := (pview g, g.pos)

/-- An input Calls produces from `g` on `e` under `full`. -/
def PosInput (g : G3) (e : Event) (i : CallOutcome) : Prop :=
  ∃ cs c, Calls.stage.Step .full (cview g, g.calls) e () cs i c

def posInputs (g : G3) (e : Event) : List CallOutcome :=
  (Calls.candidates .full (cview g, g.calls) e).map (·.2.1)

theorem posInput_of {g : G3} {e : Event} {i : CallOutcome} (h : i ∈ posInputs g e) :
    PosInput g e i := by
  simp only [posInputs, List.mem_map] at h
  obtain ⟨⟨cs, o, c⟩, hm, rfl⟩ := h
  exact ⟨cs, c, Calls.rules_iff.2 hm⟩

theorem posInput_mem {g : G3} {e : Event} {i : CallOutcome} (h : PosInput g e i) :
    i ∈ posInputs g e := by
  obtain ⟨cs, c, h⟩ := h
  exact List.mem_map.2 ⟨(cs, i, c), Calls.rules_iff.1 h, rfl⟩

/-- Executable: on every produced input the Possession stage has no result under `m`. -/
def posNoResB (m : FrameMode) (g : G3) (e : Event) : Bool :=
  !(posInputs g e).isEmpty &&
  (posInputs g e).all fun i => (Possession.candidates m (posAt g) e i).isEmpty

theorem posNoRes_of {m : FrameMode} {g : G3} {e : Event} (h : posNoResB m g e = true) :
    (∃ i, PosInput g e i) ∧
      ∀ i, PosInput g e i → NoResult Possession.stage.rel m (posAt g) e i := by
  simp only [posNoResB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    List.all_eq_true, List.isEmpty_iff] at h
  obtain ⟨hne, hall⟩ := h
  refine ⟨?_, fun i hi s o c hs => ?_⟩
  · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨i, posInput_of hi⟩
  · have := hall i (posInput_mem hi)
    have hm := Possession.rules_iff.1 hs
    rw [this] at hm
    exact List.not_mem_nil hm

/-- Executable: some produced input gives two different Core results under `m`. -/
def posTwoB (m : FrameMode) (g : G3) (e : Event) : Bool :=
  (posInputs g e).any fun i =>
    let rs := (Possession.candidates m (posAt g) e i).filter (·.2.2)
    rs.any fun a => rs.any fun b => a.1 != b.1

theorem posTwo_of {m : FrameMode} {g : G3} {e : Event} (h : posTwoB m g e = true) :
    ∃ i, PosInput g e i ∧ ∃ s₁ o₁ s₂ o₂, Possession.stage.Step m (posAt g) e i s₁ o₁ true ∧
      Possession.stage.Step m (posAt g) e i s₂ o₂ true ∧ s₁ ≠ s₂ := by
  simp only [posTwoB, List.any_eq_true, List.mem_filter, bne_iff_ne, ne_eq] at h
  obtain ⟨i, hi, ⟨⟨s₁, o₁, c₁⟩, ⟨h₁, hc₁⟩, ⟨s₂, o₂, c₂⟩, ⟨h₂, hc₂⟩, hne⟩⟩ := h
  simp only at hc₁ hc₂ hne
  subst hc₁ hc₂
  exact ⟨i, posInput_of hi, s₁, o₁, s₂, o₂, Possession.rules_iff.2 h₁,
    Possession.rules_iff.2 h₂, hne⟩

/-- A Possession NoResult candidate: reachable, and no result under `alphabet` on every
produced input (the situational frame covers it under `full`). -/
structure PosNoResultWitness (g : G3) (e : Event) : Prop where
  reach : Reach3 .full g
  inputs : ∃ i, PosInput g e i
  noAlphabet : ∀ i, PosInput g e i → NoResult Possession.stage.rel .alphabet (posAt g) e i

/-- A Possession two-result candidate: reachable, two different Core results on a produced
input under `alphabet` (and so under every mode, `mono`). -/
structure PosTwoResultWitness (g : G3) (e : Event) : Prop where
  reach : Reach3 .full g
  two : ∃ i, PosInput g e i ∧ ∃ s₁ o₁ s₂ o₂,
    Possession.stage.Step .alphabet (posAt g) e i s₁ o₁ true ∧
    Possession.stage.Step .alphabet (posAt g) e i s₂ o₂ true ∧ s₁ ≠ s₂

theorem PosNoResultWitness.mk' {g : G3} {e : Event} (hr : Reach3 .full g)
    (h : posNoResB .alphabet g e = true) : PosNoResultWitness g e :=
  ⟨hr, (posNoRes_of h).1, (posNoRes_of h).2⟩

theorem PosTwoResultWitness.mk' {g : G3} {e : Event} (hr : Reach3 .full g)
    (h : posTwoB .alphabet g e = true) : PosTwoResultWitness g e :=
  ⟨hr, posTwo_of h⟩

/-- The Possession Core clauses that fire from `g` on `e`, over the produced inputs. -/
def posClauses (g : G3) (e : Event) : List Possession.Clause :=
  (posInputs g e).flatMap fun i =>
    (Possession.coreCandidates (pview g) g.pos e i).map (·.1)

/-- The StallCount Core clauses that fire from `g` on `e`, over all produced inputs. -/
def stallClauses (g : G3) (e : Event) : List Stall.Clause :=
  (cands3Inputs g e).flatMap fun i =>
    (Stall.coreCandidates (sview g) g.stall e i).map (·.1)
where
  cands3Inputs (g : G3) (e : Event) : List Stall.Input :=
    (callsC .full g (.inl e)).flatMap fun (_, oc, _) =>
      (envCands g (.inl e) oc).flatMap fun (_, to) =>
        (posC .full g (.inl e) oc).map fun (_, po, _) => (((), oc), ⟨po.turnover, to⟩)

/-! ## Paths -/

/-- Team A picks up the landed pull and establishes a pivot. -/
def base : List (E3 × Nat) := [ev (.pickUp false), ev (.pivotEstablished true)]

/-- ... then the marker says `n` numbers. -/
def counted (n : Nat) : List (E3 × Nat) := base ++ List.replicate n (ev .utter)

/-- ... up to "nine", then "ten" under readings (a) / (b) (`r_13_2_2_notAtUtter`, candidate 2). -/
def toTen : List (E3 × Nat) := counted 9 ++ [ev .utter 2]

def stallOutCall : Event := .call (.turnover .stallOut) .marker true .plain

/-! ## The candidates -/

/-- **B1** (8.1 vs 13.1.3): the landed pull (dead play, 8.1.2 / 8.1.4) rolls out of bounds:
`r_13_1_3` transfers, `r_8_1` does not. -/
theorem w_B1 : PosTwoResultWitness (wit []) .discOut :=
  .mk' (reach_wit (by decide)) (by decide)

theorem w_B1_clauses : posClauses (wit []) .discOut = [.r_13_1_3, .r_8_1] := by decide

/-- **B2** (8.1 vs 13.2.1): an accepted offensive receiving foul (always in stopped play):
`r_13_2_1` transfers, `r_8_1` does not. -/
def pB2 : List (E3 × Nat) :=
  base ++ [ev .pass, ev (.catchDisc .offence), ev (.call (.foul .receiving) .otherDefender false .plain)]

theorem w_B2 : PosTwoResultWitness (wit pB2) (.respond .accept) :=
  .mk' (reach_wit (by decide)) (by decide)

theorem w_B2_clauses : posClauses (wit pB2) (.respond .accept) = [.r_8_1, .r_13_2_1] := by
  decide

/-- **B3** (E-P3-2): a 13.2.3 handover call: transfer at the call (reading a) or a deferred
snapshot (reading b). -/
def pB3 : List (E3 × Nat) := base

theorem w_B3 : PosTwoResultWitness (wit pB3) (.call (.turnover .handover) .marker false .plain) :=
  .mk' (reach_wit (by decide)) (by decide)

/-- **B3 / B21** (reading a0): the `utter` that starts "ten" while the thrower holds the disc:
`r_13_2_2_atTen` transfers, `r_13_2_2_notAtUtter` does not. -/
theorem w_B3_atTen : PosTwoResultWitness (wit (counted 9)) .utter :=
  .mk' (reach_wit (by decide)) (by decide)

/-- **B21**: on that `utter`, StallCount gives "ten" (`r_9_1`) and "one" for the new marker
(`r_9_4_turnover`, on Possession's turnover signal). -/
theorem w_B21_stall : stallClauses (wit (counted 9)) .utter = [.r_9_1, .r_9_4_turnover, .r_9_1] := by
  decide

/-- **B4** (13.1.1 vs 7.8 / 13.1.4): an untouched pull lands in bounds; in P3 the only clause
was `r_13_1_1`, a turnover to the pulling team. **Changed in P5 (re-run, not patched; B4 is
re-filed as K14):** Possession's reading-R landing `r_7_10_land` (DEC-015) now also fires, so the
landing has two results, the turnover (team B) and the retention (team A). The P3 values were
`[.r_13_1_1]` and `[.B]`. -/
theorem w_B4 : posClauses (witAir []) (.discDown .central) = [.r_13_1_1, .r_7_10_land] ∧
    ((witAir []).pos.offence = .A ∧
      ((cands3 .full (witAir []) (.inl (.discDown .central))).map (·.pos.offence)) = [.B, .A]) := by
  decide

/-- **B5** (DEC-001): the receiving team catches the pull and the disc touches the ground while
still trapped: down (R1, `r_13_1_1`) or not (R2, `r_13_1_1_1_pull`). -/
theorem w_B5 : PosTwoResultWitness (witAir [ev (.catchDisc .offence)]) (.discDown .central) :=
  .mk' (reach_witAir (by decide)) (by decide)

/-- **B8** (16.2.4.2.1): after a receiving foul called by the offence during the pass and an
interception, "returned to the thrower": the interceptor (current) or the passer. -/
def pB8 : List (E3 × Nat) :=
  base ++ [ev .pass, ev (.call (.foul .receiving) .receiver false .duringThrow) 1,
    ev (.catchDisc .defence), ev (.possessionEstablished true .rep false)]

theorem w_B8 : PosTwoResultWitness (wit pB8) .claimAffected :=
  .mk' (reach_wit (by decide)) (by decide)

/-- **B9** (1.12 / 13.3, Def. "Thrower"): a dangerous-play foul on the landed pull, players
cannot agree, "returned to the last non-disputed thrower" (current): there is none, so
Possession has no result. -/
def pB9 : List (E3 × Nat) := [ev (.call (.foul .dangerous) .marker false .plain)]

theorem w_B9 : PosNoResultWitness (wit pB9) (.respond (.cannotAgree .current)) :=
  .mk' (reach_wit (by decide)) (by decide)

/-- **B10** (13.6 reading T1): the first pass after the pull has hit the ground: `def_throw`
and `r_13_6_pass` (restart with a check). -/
theorem w_B10 : PosTwoResultWitness (wit base) .pass :=
  .mk' (reach_wit (by decide)) (by decide)

/-- **B12 / A1** (8.3): a completion while play is stopped by a foul call: `r_12_2` fires, a
`breach_8_3` with no stated consequence. -/
def pB12 : List (E3 × Nat) :=
  base ++ [ev (.call (.foul .dangerous) .marker false .plain), ev .pass, ev (.catchDisc .offence)]

theorem w_A1_breach83 :
    Reach3 .full (wit pB12) ∧ Possession.breach_8_3 (pview (wit pB12)) (wit pB12).pos
      (.possessionEstablished false .rep false) = true ∧
    posClauses (wit pB12) (.possessionEstablished false .rep false) = [.r_12_2] :=
  ⟨reach_wit (by decide), by decide, by decide⟩

/-- **B14** (13.5 / 13.6): the player who dropped the disc after the pull must re-establish
possession; another player picks it up: `def_pickUp` fires, `breach_13_5`, no consequence
stated. -/
def pB14 : List (E3 × Nat) := [ev (.pickUp false), ev (.intentionalDrop true)]

theorem w_B14 :
    Reach3 .full (wit pB14) ∧
      Possession.breach_13_5 (wit pB14).pos (.pickUp false) = true ∧
      posClauses (wit pB14) (.pickUp false) = [.def_pickUp] :=
  ⟨reach_wit (by decide), by decide, by decide⟩

/-- **B16** (8.5.1 "after a turnover"): a pre-stall after the pull has no clause. -/
theorem w_B16 : PosNoResultWitness (wit []) (.delayWarning .preStall .defence) :=
  .mk' (reach_wit (by decide)) (by decide)

/-- **B17** (13.12, R-acc vs R-unc): an unnoticed out-of-bounds (13.1.3), the new offence
picks up, then play continues unknowingly: only `r_13_12_uncalled` fires (under R-acc alone
there is no result). -/
def pB17 : List (E3 × Nat) := [ev .discOut, ev (.pickUp false)]

theorem w_B17_discOut : posClauses (wit pB17) .unknowingContinuation = [.r_13_12_uncalled] ∧
    Reach3 .full (wit pB17) :=
  ⟨by decide, reach_wit (by decide)⟩

/-- **B18** (Def. "Turnover", 9.4 vs 9.5.x; P2's S6 / R1): an accepted offensive receiving
foul at "four": Possession transfers (`r_13_2_1`), so StallCount gives "one" for the new
marker (`r_9_4_turnover`) and the 9.5 resumption at five. -/
def pB18 : List (E3 × Nat) :=
  counted 4 ++ [ev .pass, ev (.catchDisc .offence),
    ev (.call (.foul .receiving) .otherDefender false .plain)]

theorem w_S6_B18 :
    Reach3 .full (wit pB18) ∧
      ((cands3 .full (wit pB18) (.inl (.respond .accept))).filter
        (·.pos.offence == .B)).map (·.stall.count) = [.restartAt 1, .restartAt 5] :=
  ⟨reach_wit (by decide), by decide⟩

/-- **B20** (8.1.2 reading i vs ii): a pivot not at the pivot location. -/
theorem w_B20 : PosTwoResultWitness (wit [ev (.pickUp false)]) (.pivotEstablished false) :=
  .mk' (reach_wit (by decide)) (by decide)

/-- **B22** (13.4.3, reading b): a late pass, stall-out call (deferred), contest, the pass
comes down: `r_13_1_1` (transfer), `r_8_1` (no transfer) and `r_13_4_3_afterContest` ("the
turnover stands" takes effect, check). -/
def pB22 : List (E3 × Nat) :=
  toTen ++ [ev .pass, ev stallOutCall 3, ev (.respond .contest)]

theorem w_B22 :
    PosTwoResultWitness (wit pB22) (.discDown .central) ∧
      posClauses (wit pB22) (.discDown .central) =
        [.r_13_1_1, .r_8_1, .r_13_4_3_afterContest] :=
  ⟨.mk' (reach_wit (by decide)) (by decide), by decide⟩

/-- **B23** (13.4.3 vs 13.3): after "the turnover stands", players cannot agree. The reversal
the proposal looked for does not occur on this path: the transfer leaves no recorded thrower
while the disc is loose, so `r_1_12_disc` cannot fire and Possession has no result (the B9
class). -/
theorem w_B23_noReturn :
    PosNoResultWitness (wit (pB22 ++ [ev (.discDown .central) 2]))
      (.respond (.cannotAgree .previous)) ∧
    (wit (pB22 ++ [ev (.discDown .central) 2])).pos.pcall = .stallOutStands :=
  ⟨.mk' (reach_wit (by decide)) (by decide), by decide⟩

/-- **B24** (reading a): the late pass is in the air when the stall-out call transfers
possession; a receiver of the stalled team catches it and establishes possession. That team
is now the defence, so `r_13_1_2` (interception) gives the disc back to it.

P4 re-run (T-P2, explained, not patched): the representative spot `Spot.rep` is a stop in the
central zone, where 8.1.2's reading I2 applies (`r_8_1_2_noCarry_catch`, B6): the interceptor
already stands at the 13.9 pivot location. So two clauses now fire; both give the disc back to
team A (they differ only in `pivotReq`). Before P4: `[.r_13_1_2]` and `[.A]`. -/
def pB24 : List (E3 × Nat) :=
  toTen ++ [ev .pass, ev stallOutCall 2, ev (.catchDisc .defence)]

theorem w_B24_lateCatch :
    Reach3 .full (wit pB24) ∧ (wit pB24).pos.offence = .B ∧
      posClauses (wit pB24) (.possessionEstablished true .rep false) =
        [.r_13_1_2, .r_8_1_2_noCarry_catch] ∧
      (cands3 .full (wit pB24) (.inl (.possessionEstablished true .rep false))).map (·.pos.offence) =
        [.A, .A] :=
  ⟨reach_wit (by decide), by decide, by decide, by decide⟩

/-! ## Calls' `r_13_4_2` (DEC-005, DEC-006) on the harness -/

/-- Late release: a pass released after "ten" started is completed (new marker, so the count
restarts, 9.4), the stall-out call (reading b, stopped), and the thrower contests: Calls'
`r_13_4_2` fires (with `r_13_3_contest`, same result). -/
def p13_4_2 : List (E3 × Nat) :=
  toTen ++ [ev .pass, ev (.catchDisc .offence), ev (.possessionEstablished true .rep false), ev stallOutCall 3]

theorem w_r_13_4_2 :
    Reach3 .full (wit p13_4_2) ∧ (cview (wit p13_4_2)).completedPass = true ∧
      (Calls.coreCandidates (cview (wit p13_4_2)) (wit p13_4_2).calls (.respond .contest)).map
        (·.1) = [.r_13_3_contest, .r_13_4_2] :=
  ⟨reach_wit (by decide), by decide, by decide⟩

/-- DEC-006, early release, call while the pass is in the air: released at "nine", the marker
starts "ten" while the disc is in the air, the stall-out call, the catch, possession (new
marker), the contest: `r_13_4_2` fires. -/
def pEarlyAir : List (E3 × Nat) :=
  counted 9 ++ [ev .pass, ev .utter, ev stallOutCall, ev (.catchDisc .offence),
    ev (.possessionEstablished true .rep false)]

theorem w_r_13_4_2_early_callInAir :
    Reach3 .full (wit pEarlyAir) ∧ (cview (wit pEarlyAir)).completedPass = true ∧
      (Calls.coreCandidates (cview (wit pEarlyAir)) (wit pEarlyAir).calls (.respond .contest)).map
        (·.1) = [.r_13_3_contest, .r_13_4_2] :=
  ⟨reach_wit (by decide), by decide, by decide⟩

/-- DEC-006, early release, call after the catch. -/
def pEarlyCaught : List (E3 × Nat) :=
  counted 9 ++ [ev .pass, ev .utter, ev (.catchDisc .offence), ev (.possessionEstablished true .rep false),
    ev stallOutCall]

theorem w_r_13_4_2_early_callAfterCatch :
    Reach3 .full (wit pEarlyCaught) ∧ (cview (wit pEarlyCaught)).completedPass = true ∧
      (Calls.coreCandidates (cview (wit pEarlyCaught)) (wit pEarlyCaught).calls
        (.respond .contest)).map (·.1) = [.r_13_3_contest, .r_13_4_2] :=
  ⟨reach_wit (by decide), by decide, by decide⟩

/-- DEC-008: the same late completed pass with the **same** marker (`possessionEstablished false`,
GAP-002: no restart) leaves the count at "ten" without a restart since the catch, so
`completedPass` is true (13.4.2 enabled; with a 13.4.1 claim, 13.4.1 too:
`P3.gap002_13_4_overlap`). Provisional (D5, DEC-006, DEC-008). -/
def pSameMarker : List (E3 × Nat) :=
  toTen ++ [ev .pass, ev (.catchDisc .offence), ev (.possessionEstablished false .rep false), ev stallOutCall 3]

theorem w_r_13_4_2_sameMarker :
    Reach3 .full (wit pSameMarker) ∧ (wit pSameMarker).pos.stalledPassCompleted = true ∧
      (wit pSameMarker).stall.restartedSinceCatch = false ∧
      (cview (wit pSameMarker)).completedPass = true :=
  ⟨reach_wit (by decide), by decide, by decide, by decide⟩

/-- `completedPass_not_13_4_1`'s situation is reachable: the late pass is caught, a new marker
restarts the count (9.4, `restartedSinceCatch`), the new count reaches "ten" and a stall-out is
called: `completedPass` is false. -/
def pNewCountTen : List (E3 × Nat) :=
  pEarlyCaught.dropLast ++ (List.replicate 10 (ev .utter)) ++ [ev stallOutCall]

theorem w_completedPass_not_13_4_1 :
    Reach3 .full (wit pNewCountTen) ∧ (wit pNewCountTen).pos.stalledPassCompleted = true ∧
      (wit pNewCountTen).stall.restartedSinceCatch = true ∧
      countAt (wit pNewCountTen).stall.count = .ten ∧
      (cview (wit pNewCountTen)).completedPass = false :=
  ⟨reach_wit (by decide), by decide, by decide, by decide, by decide⟩

/-- **Candidate (P3 Step B round 2): retraction after a reading-(a) transfer.** The disc is picked
up, a handover (13.2.3) is called and Possession takes the reading-(a) result (transfer at the
call, snapshot `called13_2 false true`); the call is then retracted. 15.11: "Play resumes as if
an accepted breach has been caused by that player." Whether that undoes the transfer is not
stated, so Possession has no clause (`fact_retracted` covers only snapshots with no transfer):
no result under `alphabet` (frame under `full`). -/
def pRetractEffected : List (E3 × Nat) :=
  [ev (.pickUp false), ev (.call (.turnover .handover) .thrower false .plain) 1]

theorem w_retract_effected_noResult :
    (wit pRetractEffected).pos.pcall = .called13_2 false true ∧
    PosNoResultWitness (wit pRetractEffected) (.respond .retract) :=
  ⟨by decide, .mk' (reach_wit (by decide)) (by decide)⟩

/-! ## Coverage of the new and changed events (D2), on the harness from `start₃` -/

/-- A Possession Core clause handles `e` in a state reachable under `full`. -/
def CoveredPos (e : Event) : Prop :=
  ∃ g, Reach3 .full g ∧ ∃ i, PosInput g e i ∧ ∃ c s', Possession.Core c (pview g) g.pos e i s'

theorem coveredPos_of {p : List (E3 × Nat)} {e : Event}
    (hr : (runPath3 .full start₃ p).isSome = true) (h : posClauses (wit p) e ≠ []) :
    CoveredPos e := by
  refine ⟨wit p, reach_wit hr, ?_⟩
  simp only [posClauses] at h
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ h
  simp only [List.mem_flatMap, List.mem_map] at hc
  obtain ⟨i, hi, ⟨c', s'⟩, hm, rfl⟩ := hc
  exact ⟨i, posInput_of hi, c', s', Possession.mem_coreCandidates.1 hm⟩

/-- The new or changed events (T-E1) that no Possession Core clause handles in any state: the
offence giving a delay warning (8.5.2: "the defence may give a warning"; Meaningless_Pos). -/
def uncoveredP3 : List Event :=
  [.delayWarning .retrieval .offence, .delayWarning .preStall .offence]

theorem uncoveredP3_noCore (e : Event) (he : e ∈ uncoveredP3) (c : Possession.Clause)
    (v : Possession.View) (s : Slice) (i : CallOutcome) (s' : Slice) :
    ¬ Possession.Core c v s e i s' := by
  intro h
  have := (Possession.core_guard h).1
  simp only [uncoveredP3, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> cases c <;>
    simp_all [Possession.guard, Possession.g_r_8_5_2_warning, Possession.g_r_8_5_2_preStall,
      Possession.g_r_8_1, Possession.noTransfer, Possession.g_def_throw,
      Possession.isThrowEvent, Possession.g_r_12_1, Possession.g_r_12_1_1, Possession.g_r_12_2,
      Possession.g_r_12_3, Possession.isPossEst, Possession.g_r_13_1_1, Possession.isDown,
      Possession.g_r_13_1_1_1, Possession.g_r_13_1_1_1_pull, Possession.g_r_13_1_2,
      Possession.g_r_13_1_3, Possession.g_r_13_1_4, Possession.g_r_13_2_1,
      Possession.g_r_13_2_2_atTen, Possession.g_r_13_2_k, Possession.call13_2Kind,
      Possession.g_r_13_2_deferred, Possession.any13_2Guard, Possession.g_r_13_2_accepted,
      Possession.g_fact_turnoverAccepted, Possession.g_fact_retracted, Possession.g_r_13_4_3_afterContest,
      Possession.contestPhys, Possession.g_r_13_4_3_afterPass, Possession.g_def_pickUp,
      Possession.isPickUp, Possession.g_r_13_5, Possession.g_r_13_6_drop, Possession.isDrop,
      Possession.g_r_13_6_transfer, Possession.g_r_13_6_pass, Possession.g_r_13_12,
      Possession.g_r_13_12_uncalled, Possession.g_r_8_1_2_end, Possession.isPivot,
      Possession.g_r_8_1_2_wrongLocation, Possession.g_r_8_1_3_checkIn, Possession.isCheck,
      Possession.g_fact_callMade, Stall.isCallEvent, Possession.g_r_1_12_disc,
      Possession.isReturnResponse, Possession.g_r_16_2_4_2_1_current,
      Possession.g_r_16_2_4_2_1_passer, Possession.returnsToThrower,
      Possession.g_r_16_2_4_1_stands, Possession.g_r_15_9_1_stands,
      Possession.g_r_16_3_stands, Possession.g_r_11_4, Possession.g_r_8_1_2_noCarry_pickUp,
      Possession.g_r_8_1_2_noCarry_catch, Possession.g_r_7_1, Possession.g_r_7_8,
      Possession.g_r_7_10_land, Possession.g_r_7_12_land,
      Possession.g_r_4_5, Possession.g_r_19_1_4, Possession.g_r_19_2_3,
      Possession.g_r_19_2_3_2] <;>
    (split at this <;> simp_all)

/-- **`coverage_P3`**: every new or changed event of P3 (T-E1) except `uncoveredP3` is handled
by a Possession Core clause in a state reachable from `start₃` under `full`. -/
theorem coverage_P3 :
    (∀ c, CoveredPos (.catchDisc c)) ∧ CoveredPos .catchLost ∧ CoveredPos .discOut ∧
    (∀ b, CoveredPos (.intentionalDrop b)) ∧ CoveredPos .handover ∧
    CoveredPos .unknowingContinuation ∧ (∀ b, CoveredPos (.pickUp b)) ∧
    CoveredPos (.delayWarning .retrieval .defence) ∧
    CoveredPos (.delayWarning .preStall .defence) := by
  refine ⟨fun c => ?_, ?_, ?_, fun b => ?_, ?_, ?_, fun b => ?_, ?_, ?_⟩
  · cases c <;> exact coveredPos_of (p := base ++ [ev .pass]) (by decide) (by decide)
  · exact coveredPos_of (p := base ++ [ev .pass, ev (.catchDisc .offence)]) (by decide)
      (by decide)
  · exact coveredPos_of (p := []) (by decide) (by decide)
  · cases b <;> exact coveredPos_of (p := [ev (.pickUp false)]) (by decide) (by decide)
  · exact coveredPos_of (p := [ev (.pickUp false)]) (by decide) (by decide)
  · exact coveredPos_of (p := pB17) (by decide) (by decide)
  · cases b
    · exact coveredPos_of (p := []) (by decide) (by decide)
    · exact coveredPos_of (p := pB14) (by decide) (by decide)
  · exact coveredPos_of (p := []) (by decide) (by decide)
  · exact coveredPos_of (p := [ev .discOut]) (by decide) (by decide)

/-! ## Composite verdicts (Calls + Possession + StallCount, reduced stand-in) -/

theorem envCands_ne_nil (g : G3) (e : E3) (oc : CallOutcome) : envCands g e oc ≠ [] := by
  unfold envCands
  split <;> (repeat' (first | split | simp))

theorem total3_from {g₀ : G3} : Total (Step3 .full) g₀ := by
  intro g _ e
  obtain ⟨⟨cs, oc, c1⟩, h1⟩ : ∃ x, x ∈ callsC .full g e := by
    rcases e with e | e
    · obtain ⟨cs, oc, c1, h⟩ := Calls.total_full (cview g, g.calls) e () trivial
      exact ⟨_, Calls.rules_iff.1 h⟩
    · exact ⟨(g.calls, .quiet, false), by simp [callsC, FrameMode.alphabetOn]⟩
  obtain ⟨⟨en, to⟩, h2⟩ := List.exists_mem_of_ne_nil _ (envCands_ne_nil g e oc)
  obtain ⟨⟨ps, po, c2⟩, h3⟩ : ∃ x, x ∈ posC .full g e oc := by
    rcases e with e | e
    · obtain ⟨ps, po, c2, h⟩ := Possession.total_full (pview g, g.pos) e oc trivial
      exact ⟨_, Possession.rules_iff.1 h⟩
    · exact ⟨(g.pos, quiet, false), by simp [posC, FrameMode.alphabetOn]⟩
  obtain ⟨⟨st, c3⟩, h4⟩ : ∃ x, x ∈ stallC .full g e (((), oc), ⟨po.turnover, to⟩) := by
    rcases e with e | e
    · obtain ⟨st, u, c3, h⟩ :=
        Stall.total_full (sview g, g.stall) e (((), oc), ⟨po.turnover, to⟩) trivial
      exact ⟨_, Stall.rules_iff.1 h⟩
    · exact ⟨(g.stall, false), by simp [stallC, FrameMode.alphabetOn]⟩
  refine ⟨⟨en, cs, ps, st⟩, step3_iff.2 ?_⟩
  simp only [cands3, cands3C, List.mem_map, List.mem_flatMap]
  exact ⟨_, ⟨(cs, oc, c1), h1, (en, to), h2, (ps, po, c2), h3, (st, c3), h4, rfl⟩, rfl⟩

/-- **`total3_full`**: the composite is total under `full`, from both starts. -/
theorem total3_full : Total (Step3 .full) start₃ ∧ Total (Step3 .full) start₃air :=
  ⟨total3_from, total3_from⟩

/-- Not total under `alphabet` (and `coreOnly`): from `start₃`, the pick-up of the pull has no
Calls result (QP1-5, P1's named class, not a gap). -/
theorem not_total3 {m : FrameMode} (hm : m ≠ .full) : ¬ Total (Step3 m) start₃ := by
  intro h
  obtain ⟨g', hg'⟩ := h start₃ .start (.inl (.pickUp false))
  rw [step3_iff] at hg'
  cases m with
  | full => exact hm rfl
  | alphabet =>
    have : cands3 .alphabet start₃ (.inl (.pickUp false)) = [] := by decide
    rw [this] at hg'; exact List.not_mem_nil hg'
  | coreOnly =>
    have : cands3 .coreOnly start₃ (.inl (.pickUp false)) = [] := by decide
    rw [this] at hg'; exact List.not_mem_nil hg'

def twoSucc3B (m : FrameMode) (g : G3) (e : E3) : Bool :=
  let cs := cands3 m g e
  cs.any fun a => cs.any fun b => a != b

theorem twoSucc3_of {m : FrameMode} {g : G3} {e : E3} (h : twoSucc3B m g e = true) :
    TwoSuccessors (Step3 m) g e := by
  simp only [twoSucc3B, List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨a, ha, b, hb, hne⟩ := h
  exact ⟨a, b, step3_iff.2 ha, step3_iff.2 hb, hne⟩

/-- **Not deterministic, under every frame mode** (candidate B3): at `start₃`, a 13.2.3
"handover" call gives the transfer at the call (reading a) and the deferred snapshot
(reading b). -/
theorem not_det3 (m : FrameMode) : ¬ Deterministic (Step3 m) start₃ := by
  apply not_deterministic_of (g := start₃) (e := .inl (.call (.turnover .handover) .marker false .plain)) .start
  apply twoSucc3_of
  cases m <;> decide

/-! ## The respond-contest no-result class (proposal §7.3) -/

/-- `respond contest` is in both alphabets since P3 (Possession: `r_13_4_3_afterPass`;
StallCount, T-S1: `r_9_4_turnover` on path (b)). Outside those situations neither module has a
clause, so under `alphabet` both have no result (named classes QP3-contest and T-S1
"respond contest without a turnover signal"; not gaps). Witness: the stall-out call before any
pass, then the contest. -/
def pContest : List (E3 × Nat) := toTen ++ [ev stallOutCall 3]

theorem w_respondContest_noResult :
    PosNoResultWitness (wit pContest) (.respond .contest) ∧
      (stallClauses.cands3Inputs (wit pContest) (.respond .contest)).all (fun i =>
        (Stall.candidates .alphabet (sview (wit pContest), (wit pContest).stall)
          (.respond .contest) i).isEmpty) = true :=
  ⟨.mk' (reach_wit (by decide)) (by decide), by decide⟩

end UltimateLEAN.Play.P3
