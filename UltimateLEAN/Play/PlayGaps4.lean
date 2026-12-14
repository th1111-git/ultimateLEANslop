import UltimateLEAN.Play.FieldWitness
import UltimateLEAN.Play.PlayGaps3

/-!
# Carried gaps on the P4 harness (proposal P4 §7.4)

Every P3 carried-gap witness of `PlayGaps3.lean` (`gap001_P3` … `gap012_P3`) is translated onto
the P4 harness (`runPath4` from `start₄`, the same events and the same candidate indices; the
pick-up of `base` takes index 0, Possession's `def_pickUp`, i.e. 8.1.2 reading I1, as on the P3
harness where `discAtPivot` is always false) and re-run with the `AfterGoal` layer **on**; by
`reach4_mono` each witness state is reachable with the layer off as well, and the failing step
does not read the layer. The failing step is shown on the StallCount stage under `alphabet`, for
the inputs actually produced under `full`.

Verdicts: every item **persists** with the layer on and off (no path passes a goal, so nothing is
masked pending P5): GAP-001, 002, 003 (injury), 004, 005, 006, 007 (contested and accepted claim),
008 (a, b), 009 (live, dead), 010, 012 (receiver, thrower); GAP-003 (receiving foul by the marker)
keeps its P3 form (**changes** relative to P2, unchanged relative to P3). As expected, no
StallCount clause reads Field.
-/

namespace UltimateLEAN.Play.P4

open UltimateLEAN.Play.P3 (foulByMarker pickByMarker travelByMarker injuryByMarker
  stallOutByMarker straddleByThrower checkVioByMarker injuryByReceiver injuryByThrower)

set_option maxRecDepth 100000

/-- The StallCount inputs produced from `g` on `e` under `full`. -/
def stallInputs4 (g : G4) (e : Event) : List Stall.Input :=
  (callsC .full g (.inl e)).flatMap fun (_, oc, _) =>
    (envCands g (.inl e) oc).flatMap fun (_, to) =>
      (posC .full g (.inl e) oc).map fun (_, po, _) => (((), oc), ⟨po.turnover, to⟩)

def StallInput4 (g : G4) (e : Event) (i : Stall.Input) : Prop := i ∈ stallInputs4 g e

def stallNoResB4 (g : G4) (e : Event) : Bool :=
  !(stallInputs4 g e).isEmpty &&
    (stallInputs4 g e).all fun i => (Stall.candidates .alphabet (sview g, g.stall) e i).isEmpty

def stallSomeNoResB4 (g : G4) (e : Event) : Bool :=
  (stallInputs4 g e).any fun i => (Stall.candidates .alphabet (sview g, g.stall) e i).isEmpty

def stallTwoB4 (g : G4) (e : Event) : Bool :=
  (stallInputs4 g e).any fun i =>
    let rs := Stall.candidates .alphabet (sview g, g.stall) e i
    rs.any fun a => rs.any fun b => a.1 != b.1

def stallClauses4 (g : G4) (e : Event) : List Stall.Clause :=
  (stallInputs4 g e).flatMap fun i => (Stall.coreCandidates (sview g) g.stall e i).map (·.1)

theorem stallNoRes4_of {g : G4} {e : Event} (h : stallNoResB4 g e = true) :
    ∀ i, StallInput4 g e i → NoResult Stall.stage.rel .alphabet (sview g, g.stall) e i := by
  simp only [stallNoResB4, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  intro i hi s o c hs
  have hm := Stall.rules_iff.1 hs
  rw [h.2 i hi] at hm
  exact List.not_mem_nil hm

theorem stallSomeNoRes4_of {g : G4} {e : Event} (h : stallSomeNoResB4 g e = true) :
    ∃ i, StallInput4 g e i ∧ NoResult Stall.stage.rel .alphabet (sview g, g.stall) e i := by
  simp only [stallSomeNoResB4, List.any_eq_true, List.isEmpty_iff] at h
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, hi, fun s o c hs => ?_⟩
  have hm := Stall.rules_iff.1 hs
  rw [he] at hm
  exact List.not_mem_nil hm

theorem stallTwo4_of {g : G4} {e : Event} (h : stallTwoB4 g e = true) :
    ∃ i, StallInput4 g e i ∧ TwoResults Stall.stage.rel .alphabet (sview g, g.stall) e i := by
  simp only [stallTwoB4, List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨i, hi, ⟨s₁, c₁⟩, h₁, ⟨s₂, c₂⟩, h₂, hne⟩ := h
  exact ⟨i, hi, s₁, (), c₁, s₂, (), c₂, Stall.rules_iff.2 h₁, Stall.rules_iff.2 h₂,
    fun h => hne (Prod.mk.inj h).1⟩

structure Carried4NoResult (g : G4) (e : Event) : Prop where
  reach : Reach4 true .full g
  reachOff : Reach4 false .full g
  noAlphabet : ∀ i, StallInput4 g e i → NoResult Stall.stage.rel .alphabet (sview g, g.stall) e i

structure Carried4Two (g : G4) (e : Event) : Prop where
  reach : Reach4 true .full g
  reachOff : Reach4 false .full g
  two : ∃ i, StallInput4 g e i ∧ TwoResults Stall.stage.rel .alphabet (sview g, g.stall) e i

theorem Carried4NoResult.mk' {p : List (E4 × Nat)} {e : Event}
    (h₀ : (runPath4 true .full start₄ p).isSome = true) (h : stallNoResB4 (wit p) e = true) :
    Carried4NoResult (wit p) e :=
  ⟨reach_wit h₀, reach4_mono (reach_wit h₀), stallNoRes4_of h⟩

theorem Carried4Two.mk' {p : List (E4 × Nat)} {e : Event}
    (h₀ : (runPath4 true .full start₄ p).isSome = true) (h : stallTwoB4 (wit p) e = true) :
    Carried4Two (wit p) e :=
  ⟨reach_wit h₀, reach4_mono (reach_wit h₀), stallTwo4_of h⟩

def counted (n : Nat) : List (E4 × Nat) := base ++ List.replicate n (ev .utter)

def p007 : List (E4 × Nat) := counted 9 ++ [ev .utter 2, ev stallOutByMarker 3]
def p010 : List (E4 × Nat) :=
  counted 7 ++ [ev foulByMarker, ev (.respond .contest), ev (.respond (.cannotAgree .current)),
    ev (.check .defenderTouch true), ev .utter]

theorem gap001_P4 : Carried4NoResult (wit (base ++ [ev .markerLeaves])) .utter :=
  .mk' (by decide) (by decide)

theorem gap002_P4 :
    Carried4NoResult (wit (counted 5 ++ [ev .pass, ev (.catchDisc .offence)]))
      (.possessionEstablished false .rep false) :=
  .mk' (by decide) (by decide)

theorem gap003_P4_changes :
    Reach4 true .full (wit (base ++ [ev foulByMarker])) ∧
    (∃ i, StallInput4 (wit (base ++ [ev foulByMarker])) (.respond .accept) i ∧
      NoResult Stall.stage.rel .alphabet (sview (wit (base ++ [ev foulByMarker])),
        (wit (base ++ [ev foulByMarker])).stall) (.respond .accept) i) ∧
    stallClauses4 (wit (base ++ [ev foulByMarker])) (.respond .accept) = [.r_9_4_turnover] :=
  ⟨reach_wit (by decide), stallSomeNoRes4_of (by decide), by decide⟩

theorem gap003_injury_P4 :
    Carried4NoResult (wit (base ++ [ev injuryByThrower])) (.respond .accept) :=
  .mk' (by decide) (by decide)

theorem gap004_P4 : Carried4Two (wit (counted 7 ++ [ev pickByMarker])) (.respond .retract) :=
  .mk' (by decide) (by decide)

theorem gap005_P4 :
    Carried4NoResult (wit (counted 5 ++ [ev travelByMarker])) (.respond .retract) :=
  .mk' (by decide) (by decide)

theorem gap006_P4 :
    Carried4Two (wit (counted 5 ++ [ev injuryByMarker, ev (.respond .accept)]))
      (.substitute .marker false) :=
  .mk' (by decide) (by decide)

theorem gap007_P4 :
    Carried4Two (wit (p007 ++ [ev .claimFastCount, ev (.respond .contest)]))
      (.respond (.cannotAgree .current)) :=
  .mk' (by decide) (by decide)

theorem gap007_accepted_P4 :
    Carried4Two (wit (p007 ++ [ev .claimFastCount])) (.respond .accept) ∧
    (stallClauses4 (wit (p007 ++ [ev .claimFastCount])) (.respond .accept)).contains
      .r_9_4_turnover = false :=
  ⟨.mk' (by decide) (by decide), by decide⟩

theorem gap008a_P4 :
    Carried4NoResult (wit (base ++ [ev straddleByThrower])) (.respond .accept) :=
  .mk' (by decide) (by decide)

theorem gap008b_P4 :
    Reach4 true .full (wit (counted 1 ++ [ev straddleByThrower])) ∧
    stallClauses4 (wit (counted 1 ++ [ev straddleByThrower])) (.respond .accept) = [.r_18_1_3] :=
  ⟨reach_wit (by decide), by decide⟩

theorem gap009_P4 :
    (Reach4 true .full (wit (counted 5)) ∧
      ∃ i, StallInput4 (wit (counted 5)) (.timeOut .thrower) i ∧
        NoResult Stall.stage.rel .alphabet (sview (wit (counted 5)), (wit (counted 5)).stall)
          (.timeOut .thrower) i) ∧
    (Reach4 true .full (wit (counted 5 ++ [ev foulByMarker])) ∧
      ∃ i, StallInput4 (wit (counted 5 ++ [ev foulByMarker])) (.timeOut .thrower) i ∧
        NoResult Stall.stage.rel .alphabet (sview (wit (counted 5 ++ [ev foulByMarker])),
          (wit (counted 5 ++ [ev foulByMarker])).stall) (.timeOut .thrower) i) :=
  ⟨⟨reach_wit (by decide), stallSomeNoRes4_of (by decide)⟩,
   ⟨reach_wit (by decide), stallSomeNoRes4_of (by decide)⟩⟩

theorem gap010_P4 : Carried4Two (wit (p010 ++ [ev checkVioByMarker])) (.respond .accept) :=
  .mk' (by decide) (by decide)

theorem gap012_P4 :
    Carried4Two (wit (counted 7 ++ [ev injuryByReceiver, (.inr .injuryChoiceTO, 0)]))
      (.respond .accept) ∧
    Carried4Two (wit (counted 7 ++ [ev injuryByThrower, (.inr .injuryChoiceTO, 0)]))
      (.respond .accept) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

end UltimateLEAN.Play.P4
