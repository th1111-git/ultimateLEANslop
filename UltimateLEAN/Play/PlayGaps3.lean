import UltimateLEAN.Play.PossPrecedence

/-!
# Carried gaps on the P3 harness (proposal P3 §7.3; DEFERRED-003 item 1)

Every P2 witness of `PlayGaps.lean` is translated onto the P3 harness (`EnvEvt.catch` →
`catchDisc`; candidate indices re-chosen: the "ten" `utter` takes reading (a)/(b)
`r_13_2_2_notAtUtter`, index 2; the stall-out call takes reading (b) with Calls'
`r_13_2_stop`, index 3) and re-run with `runPath3` from `start₃`. The failing step is shown on
the StallCount stage under `alphabet`, for the inputs (Calls outcome, Possession's turnover
signal, the stand-in's time-out signal) actually produced under `full`.

Verdicts (persists / changes / gone):
* GAP-001, 002, 004, 005, 006, 008 (a, b), 009 (live, dead), 010, 012 (receiver, thrower), and
  003 (injury): **persist**.
* GAP-003 (receiving foul by the marker): **changes**. Possession now decides the stand-in's
  optional turnover: 13.2.1 transfers (`r_13_2_1`), so StallCount's 9.4 gives "one"; under the
  8.1 reading (`r_8_1`, no transfer) the 9.5.2 no-result persists. The refuter's weakening is
  confirmed as a D1 split, not removed.
* GAP-007 (accepted claim): **persists** (9.5.1 vs 9.5.3). The first P3 run also gave 9.4, an
  encoding artefact (13.2 reading (b) fired on the accepted fast-count claim); since DEC-007
  Possession has no clause there (frame-covered under `full`), so no 9.4.

These are carried gaps; their IDs and legacy witnesses are unchanged. Witnesses that pass
through reading (b) depend on E-P3-2 (D1, no DEC), those with an `awarded` disc on DEC-004.
-/

namespace UltimateLEAN.Play.P3

set_option maxRecDepth 100000

/-! ## StallCount stage checks on the P3 harness -/

/-- The StallCount inputs produced from `g` on `e` under `full`. -/
abbrev stallInputs3 (g : G3) (e : Event) : List Stall.Input := stallClauses.cands3Inputs g e

def StallInput3 (g : G3) (e : Event) (i : Stall.Input) : Prop := i ∈ stallInputs3 g e

/-- On every produced input, StallCount has no result under `alphabet`. -/
def stallNoResB (g : G3) (e : Event) : Bool :=
  !(stallInputs3 g e).isEmpty &&
  (stallInputs3 g e).all fun i => (Stall.candidates .alphabet (sview g, g.stall) e i).isEmpty

/-- On some produced input, StallCount has no result under `alphabet`. -/
def stallSomeNoResB (g : G3) (e : Event) : Bool :=
  (stallInputs3 g e).any fun i => (Stall.candidates .alphabet (sview g, g.stall) e i).isEmpty

/-- On some produced input, StallCount has two different Core results under `alphabet`. -/
def stallTwoB (g : G3) (e : Event) : Bool :=
  (stallInputs3 g e).any fun i =>
    let rs := (Stall.candidates .alphabet (sview g, g.stall) e i).filter (·.2)
    rs.any fun a => rs.any fun b => a.1 != b.1

theorem stallSomeNoRes_of {g : G3} {e : Event} (h : stallSomeNoResB g e = true) :
    ∃ i, StallInput3 g e i ∧ NoResult Stall.stage.rel .alphabet (sview g, g.stall) e i := by
  simp only [stallSomeNoResB, List.any_eq_true, List.isEmpty_iff] at h
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, hi, fun s o c hs => ?_⟩
  have hm := Stall.rules_iff.1 hs
  rw [he] at hm
  exact List.not_mem_nil hm

theorem stallNoRes_of {g : G3} {e : Event} (h : stallNoResB g e = true) :
    ∀ i, StallInput3 g e i → NoResult Stall.stage.rel .alphabet (sview g, g.stall) e i := by
  simp only [stallNoResB, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  intro i hi s o c hs
  have hm := Stall.rules_iff.1 hs
  rw [h.2 i hi] at hm
  exact List.not_mem_nil hm

theorem stallTwo_of {g : G3} {e : Event} (h : stallTwoB g e = true) :
    ∃ i, StallInput3 g e i ∧ TwoResults Stall.stage.rel .alphabet (sview g, g.stall) e i := by
  simp only [stallTwoB, List.any_eq_true, List.mem_filter, bne_iff_ne, ne_eq] at h
  obtain ⟨i, hi, ⟨⟨s₁, c₁⟩, ⟨h₁, hc₁⟩, ⟨s₂, c₂⟩, ⟨h₂, hc₂⟩, hne⟩⟩ := h
  exact ⟨i, hi, s₁, (), c₁, s₂, (), c₂, Stall.rules_iff.2 h₁, Stall.rules_iff.2 h₂,
    fun h => hne (Prod.mk.inj h).1⟩

/-- A carried NoResult gap on the P3 harness (every produced input). -/
structure Carried3NoResult (g : G3) (e : Event) : Prop where
  reach : Reach3 .full g
  noAlphabet : ∀ i, StallInput3 g e i → NoResult Stall.stage.rel .alphabet (sview g, g.stall) e i

/-- A carried two-result gap on the P3 harness. -/
structure Carried3Two (g : G3) (e : Event) : Prop where
  reach : Reach3 .full g
  two : ∃ i, StallInput3 g e i ∧ TwoResults Stall.stage.rel .alphabet (sview g, g.stall) e i

theorem Carried3NoResult.mk' {p : List (E3 × Nat)} {e : Event}
    (h₀ : (runPath3 .full start₃ p).isSome = true) (h : stallNoResB (wit p) e = true) :
    Carried3NoResult (wit p) e := ⟨reach_wit h₀, stallNoRes_of h⟩

theorem Carried3Two.mk' {p : List (E3 × Nat)} {e : Event}
    (h₀ : (runPath3 .full start₃ p).isSome = true) (h : stallTwoB (wit p) e = true) :
    Carried3Two (wit p) e := ⟨reach_wit h₀, stallTwo_of h⟩

/-! ## Translated paths and events -/

def foulByMarker : Event := .call (.foul .receiving) .marker false .plain
def pickByMarker : Event := .call (.violation .pick) .marker false .plain
def travelByMarker : Event := .call (.infraction .travel) .marker true .plain
def injuryByMarker : Event := .call (.injury .notByOpponent) .marker false .plain
def stallOutByMarker : Event := .call (.turnover .stallOut) .marker false .plain
def straddleByThrower : Event := .call (.infraction .straddle) .thrower false .plain
def checkVioByMarker : Event := .call (.violation .check) .marker false .plain
def injuryByReceiver : Event := .call (.injury .notByOpponent) .receiver false .plain
def injuryByThrower : Event := .call (.injury .notByOpponent) .thrower false .plain

def p007 : List (E3 × Nat) := counted 9 ++ [ev .utter 2, ev stallOutByMarker 3]
def p010 : List (E3 × Nat) :=
  counted 7 ++ [ev foulByMarker, ev (.respond .contest), ev (.respond (.cannotAgree .current)),
    ev (.check .defenderTouch true), ev .utter]

/-! ## Verdicts -/

theorem gap001_P3 : Carried3NoResult (wit (base ++ [ev .markerLeaves])) .utter :=
  .mk' (by decide) (by decide)

theorem gap002_P3 :
    Carried3NoResult (wit (counted 5 ++ [ev .pass, ev (.catchDisc .offence)]))
      (.possessionEstablished false .rep false) :=
  .mk' (by decide) (by decide)

/-- GAP-003 **changes**: on one produced input (8.1 reading, no transfer) the 9.5.2 no-result
persists; on the other (13.2.1 transfer) StallCount's 9.4 gives a result. -/
theorem gap003_P3_changes :
    Reach3 .full (wit (base ++ [ev foulByMarker])) ∧
    (∃ i, StallInput3 (wit (base ++ [ev foulByMarker])) (.respond .accept) i ∧
      NoResult Stall.stage.rel .alphabet (sview (wit (base ++ [ev foulByMarker])),
        (wit (base ++ [ev foulByMarker])).stall) (.respond .accept) i) ∧
    stallClauses (wit (base ++ [ev foulByMarker])) (.respond .accept) = [.r_9_4_turnover] :=
  ⟨reach_wit (by decide), stallSomeNoRes_of (by decide), by decide⟩

theorem gap003_injury_P3 : Carried3NoResult (wit (base ++ [ev injuryByThrower])) (.respond .accept) :=
  .mk' (by decide) (by decide)

theorem gap004_P3 : Carried3Two (wit (counted 7 ++ [ev pickByMarker])) (.respond .retract) :=
  .mk' (by decide) (by decide)

theorem gap005_P3 : Carried3NoResult (wit (counted 5 ++ [ev travelByMarker])) (.respond .retract) :=
  .mk' (by decide) (by decide)

theorem gap006_P3 :
    Carried3Two (wit (counted 5 ++ [ev injuryByMarker, ev (.respond .accept)])) (.substitute .marker false) :=
  .mk' (by decide) (by decide)

theorem gap007_P3 :
    Carried3Two (wit (p007 ++ [ev .claimFastCount, ev (.respond .contest)]))
      (.respond (.cannotAgree .current)) :=
  .mk' (by decide) (by decide)

/-- GAP-007 (accepted claim) **persists** (9.5.1 vs 9.5.3), with no 9.4 result: since DEC-007
Possession sees the pending 13.4.1 claim (`fastClaimPending`), so `r_13_2_accepted` does not fire
and Possession has no Core clause on this acceptance (D2: no rule moves the disc there; under
`full` the situational frame covers it, so no turnover signal). The 9.4 result reported in the
first P3 run was an encoding artefact (13.2 reading (b) firing on an accepted fast-count claim).
Provisional (D5, DEC-007). -/
theorem gap007_accepted_P3 :
    Carried3Two (wit (p007 ++ [ev .claimFastCount])) (.respond .accept) ∧
    (stallClauses (wit (p007 ++ [ev .claimFastCount])) (.respond .accept)).eraseDups.contains
      .r_9_4_turnover = false ∧
    PosNoResultWitness (wit (p007 ++ [ev .claimFastCount])) (.respond .accept) :=
  ⟨.mk' (by decide) (by decide), by decide, .mk' (reach_wit (by decide)) (by decide)⟩

/-- **GAP-002, new consequence (DEC-008; provisional, D5: DEC-006, DEC-008).** Same-marker
case: the stalled thrower's late pass is caught, the same defender marks the receiver (no 9.4
restart, GAP-002), the count stays at "ten"; a stall-out is called and the receiver claims a
fast count (13.4.1). Both readings of GAP-002 are live: Calls' `r_13_4_2` (13.4.2, "the thrower
made a completed pass") handles the contest, and StallCount's `r_13_4_1_defBreach` /
`r_13_4_1_contested` (13.4.1, "the thrower still has possession") handle the acceptance. -/
theorem gap002_13_4_overlap :
    Reach3 .full (wit (pSameMarker ++ [ev .claimFastCount])) ∧
    (cview (wit (pSameMarker ++ [ev .claimFastCount]))).completedPass = true ∧
    ((Calls.coreCandidates (cview (wit (pSameMarker ++ [ev .claimFastCount])))
        (wit (pSameMarker ++ [ev .claimFastCount])).calls (.respond .contest)).map (·.1)).contains
      .r_13_4_2 = true ∧
    (stallClauses (wit (pSameMarker ++ [ev .claimFastCount])) (.respond .accept)).contains
      .r_13_4_1_defBreach = true ∧
    (stallClauses (wit (pSameMarker ++ [ev .claimFastCount])) (.respond .accept)).contains
      .r_13_4_1_contested = true :=
  ⟨reach_wit (by decide), by decide, by decide, by decide, by decide⟩

theorem gap008a_P3 : Carried3NoResult (wit (base ++ [ev straddleByThrower])) (.respond .accept) :=
  .mk' (by decide) (by decide)

/-- GAP-008 (b) persists: "Stalling zero" by `r_18_1_3`, the only clause. -/
theorem gap008b_P3 :
    Reach3 .full (wit (counted 1 ++ [ev straddleByThrower])) ∧
    stallClauses (wit (counted 1 ++ [ev straddleByThrower])) (.respond .accept) = [.r_18_1_3] :=
  ⟨reach_wit (by decide), by decide⟩

/-- GAP-009 persists (live and dead): the input where the time-out is not granted has no
result. -/
theorem gap009_P3 :
    (Reach3 .full (wit (counted 5)) ∧
      ∃ i, StallInput3 (wit (counted 5)) (.timeOut .thrower) i ∧
        NoResult Stall.stage.rel .alphabet (sview (wit (counted 5)), (wit (counted 5)).stall)
          (.timeOut .thrower) i) ∧
    (Reach3 .full (wit (counted 5 ++ [ev foulByMarker])) ∧
      ∃ i, StallInput3 (wit (counted 5 ++ [ev foulByMarker])) (.timeOut .thrower) i ∧
        NoResult Stall.stage.rel .alphabet (sview (wit (counted 5 ++ [ev foulByMarker])),
          (wit (counted 5 ++ [ev foulByMarker])).stall) (.timeOut .thrower) i) :=
  ⟨⟨reach_wit (by decide), stallSomeNoRes_of (by decide)⟩,
   ⟨reach_wit (by decide), stallSomeNoRes_of (by decide)⟩⟩

theorem gap010_P3 : Carried3Two (wit (p010 ++ [ev checkVioByMarker])) (.respond .accept) :=
  .mk' (by decide) (by decide)

theorem gap012_P3 :
    Carried3Two (wit (counted 7 ++ [ev injuryByReceiver, (.inr .injuryChoiceTO, 0)]))
      (.respond .accept) ∧
    Carried3Two (wit (counted 7 ++ [ev injuryByThrower, (.inr .injuryChoiceTO, 0)]))
      (.respond .accept) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

end UltimateLEAN.Play.P3
