import UltimateLEAN.Play.Refinement5
import UltimateLEAN.Play.PlayGaps4

/-!
# Carried gaps from the global start (proposal P5 §6.2 step 5)

Every carried-gap witness of `PlayGaps4.lean` (`gap001_P4` … `gap012_P4`) is replayed from the
global start `start₅ ⟨A, _⟩` with the `AfterGoal` layer **on** (by `reach5_mono` it is reachable
with the layer off as well). Preference order (§6.2): the paths start with `catchBase` (the pull
caught by the receiving team, possession established in the central zone, the pivot
established), which uses no reading of K14; P4's `base` (a pick-up of the landed pull) would need
`landPrefix` (via K14 reading R). The failing step is re-stated on the StallCount stage **with the
P5 views and the P5 inputs** at the end state (`stallInputs5`, `sview`), never on `proj₄ t`.
-/

namespace UltimateLEAN.Play.P5

open UltimateLEAN.Play.P3 (foulByMarker pickByMarker travelByMarker injuryByMarker
  stallOutByMarker straddleByThrower checkVioByMarker injuryByReceiver injuryByThrower)

set_option maxRecDepth 100000

/-- The StallCount inputs produced from `g` on `e` under `full` (P5 views and inputs). -/
def stallInputs5 (g : G5) (e : Event) : List Stall.Input :=
  (callsC .full g (.inl e)).flatMap fun (_, oc, _) =>
    (envCands g (.inl e) oc).flatMap fun (_, to) =>
      (posC .full g (.inl e) oc).map fun (_, po, _) => (((), oc), ⟨po.turnover, to⟩)

def StallInput5 (g : G5) (e : Event) (i : Stall.Input) : Prop := i ∈ stallInputs5 g e

def stallNoResB5 (g : G5) (e : Event) : Bool :=
  !(stallInputs5 g e).isEmpty &&
    (stallInputs5 g e).all fun i => (Stall.candidates .alphabet (sview g, g.stall) e i).isEmpty

def stallSomeNoResB5 (g : G5) (e : Event) : Bool :=
  (stallInputs5 g e).any fun i => (Stall.candidates .alphabet (sview g, g.stall) e i).isEmpty

def stallTwoB5 (g : G5) (e : Event) : Bool :=
  (stallInputs5 g e).any fun i =>
    let rs := Stall.candidates .alphabet (sview g, g.stall) e i
    rs.any fun a => rs.any fun b => a.1 != b.1

def stallClauses5 (g : G5) (e : Event) : List Stall.Clause :=
  (stallInputs5 g e).flatMap fun i => (Stall.coreCandidates (sview g) g.stall e i).map (·.1)

theorem stallNoRes5_of {g : G5} {e : Event} (h : stallNoResB5 g e = true) :
    ∀ i, StallInput5 g e i → NoResult Stall.stage.rel .alphabet (sview g, g.stall) e i := by
  simp only [stallNoResB5, Bool.and_eq_true, List.all_eq_true, List.isEmpty_iff] at h
  intro i hi s o c hs
  have hm := Stall.rules_iff.1 hs
  rw [h.2 i hi] at hm
  exact List.not_mem_nil hm

theorem stallSomeNoRes5_of {g : G5} {e : Event} (h : stallSomeNoResB5 g e = true) :
    ∃ i, StallInput5 g e i ∧ NoResult Stall.stage.rel .alphabet (sview g, g.stall) e i := by
  simp only [stallSomeNoResB5, List.any_eq_true, List.isEmpty_iff] at h
  obtain ⟨i, hi, he⟩ := h
  refine ⟨i, hi, fun s o c hs => ?_⟩
  have hm := Stall.rules_iff.1 hs
  rw [he] at hm
  exact List.not_mem_nil hm

theorem stallTwo5_of {g : G5} {e : Event} (h : stallTwoB5 g e = true) :
    ∃ i, StallInput5 g e i ∧ TwoResults Stall.stage.rel .alphabet (sview g, g.stall) e i := by
  simp only [stallTwoB5, List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨i, hi, ⟨s₁, c₁⟩, h₁, ⟨s₂, c₂⟩, h₂, hne⟩ := h
  exact ⟨i, hi, s₁, (), c₁, s₂, (), c₂, Stall.rules_iff.2 h₁, Stall.rules_iff.2 h₂,
    fun h => hne (Prod.mk.inj h).1⟩

/-- A global witness of a StallCount no-result: the state is reachable from the global start
(layer on and off) and every produced input has no StallCount result under `alphabet`. -/
structure Carried5NoResult (g : G5) (e : Event) : Prop where
  reach : Reach5 true .full g
  reachOff : Reach5 false .full g
  noAlphabet : ∀ i, StallInput5 g e i → NoResult Stall.stage.rel .alphabet (sview g, g.stall) e i

structure Carried5Two (g : G5) (e : Event) : Prop where
  reach : Reach5 true .full g
  reachOff : Reach5 false .full g
  two : ∃ i, StallInput5 g e i ∧ TwoResults Stall.stage.rel .alphabet (sview g, g.stall) e i

theorem Carried5NoResult.mk' {p : List (E5 × Nat)} {e : Event}
    (h₀ : (runPath5 true .full startA p).isSome = true) (h : stallNoResB5 (wit5 .A p) e = true) :
    Carried5NoResult (wit5 .A p) e :=
  ⟨reach_wit5 .A h₀, reach5_mono (reach_wit5 .A h₀), stallNoRes5_of h⟩

theorem Carried5Two.mk' {p : List (E5 × Nat)} {e : Event}
    (h₀ : (runPath5 true .full startA p).isSome = true) (h : stallTwoB5 (wit5 .A p) e = true) :
    Carried5Two (wit5 .A p) e :=
  ⟨reach_wit5 .A h₀, reach5_mono (reach_wit5 .A h₀), stallTwo5_of h⟩

/-- The pull caught by the receiving team, possession established in the central zone, and the
pivot established (no reading of K14 is used). -/
def catchBase : List (E5 × Nat) := catchPrefix ++ [ev (.pivotEstablished true)]

def counted5 (n : Nat) : List (E5 × Nat) := catchBase ++ List.replicate n (ev .utter)

def p007₅ : List (E5 × Nat) := counted5 9 ++ [ev .utter 2, ev stallOutByMarker 3]
def p010₅ : List (E5 × Nat) :=
  counted5 7 ++ [ev foulByMarker, ev (.respond .contest), ev (.respond (.cannotAgree .current)),
    ev (.check .defenderTouch true), ev .utter]

theorem gap001_P5 : Carried5NoResult (wit5 .A (catchBase ++ [ev .markerLeaves])) .utter :=
  .mk' (by decide) (by decide)

theorem gap002_P5 :
    Carried5NoResult (wit5 .A (counted5 5 ++ [ev .pass, ev (.catchDisc .offence)]))
      (.possessionEstablished false .rep false) :=
  .mk' (by decide) (by decide)

theorem gap003_P5 :
    Reach5 true .full (wit5 .A (catchBase ++ [ev foulByMarker])) ∧
    (∃ i, StallInput5 (wit5 .A (catchBase ++ [ev foulByMarker])) (.respond .accept) i ∧
      NoResult Stall.stage.rel .alphabet (sview (wit5 .A (catchBase ++ [ev foulByMarker])),
        (wit5 .A (catchBase ++ [ev foulByMarker])).stall) (.respond .accept) i) ∧
    stallClauses5 (wit5 .A (catchBase ++ [ev foulByMarker])) (.respond .accept) =
      [.r_9_4_turnover] :=
  ⟨reach_wit5 .A (by decide), stallSomeNoRes5_of (by decide), by decide⟩

theorem gap003_injury_P5 :
    Carried5NoResult (wit5 .A (catchBase ++ [ev injuryByThrower])) (.respond .accept) :=
  .mk' (by decide) (by decide)

theorem gap004_P5 : Carried5Two (wit5 .A (counted5 7 ++ [ev pickByMarker])) (.respond .retract) :=
  .mk' (by decide) (by decide)

theorem gap005_P5 :
    Carried5NoResult (wit5 .A (counted5 5 ++ [ev travelByMarker])) (.respond .retract) :=
  .mk' (by decide) (by decide)

theorem gap006_P5 :
    Carried5Two (wit5 .A (counted5 5 ++ [ev injuryByMarker, ev (.respond .accept)]))
      (.substitute .marker false) :=
  .mk' (by decide) (by decide)

theorem gap007_P5 :
    Carried5Two (wit5 .A (p007₅ ++ [ev .claimFastCount, ev (.respond .contest)]))
      (.respond (.cannotAgree .current)) :=
  .mk' (by decide) (by decide)

theorem gap007_accepted_P5 :
    Carried5Two (wit5 .A (p007₅ ++ [ev .claimFastCount])) (.respond .accept) ∧
    (stallClauses5 (wit5 .A (p007₅ ++ [ev .claimFastCount])) (.respond .accept)).contains
      .r_9_4_turnover = false :=
  ⟨.mk' (by decide) (by decide), by decide⟩

theorem gap008a_P5 :
    Carried5NoResult (wit5 .A (catchBase ++ [ev straddleByThrower])) (.respond .accept) :=
  .mk' (by decide) (by decide)

theorem gap008b_P5 :
    Reach5 true .full (wit5 .A (counted5 1 ++ [ev straddleByThrower])) ∧
    stallClauses5 (wit5 .A (counted5 1 ++ [ev straddleByThrower])) (.respond .accept) =
      [.r_18_1_3] :=
  ⟨reach_wit5 .A (by decide), by decide⟩

theorem gap009_P5 :
    (Reach5 true .full (wit5 .A (counted5 5)) ∧
      ∃ i, StallInput5 (wit5 .A (counted5 5)) (.timeOut .thrower) i ∧
        NoResult Stall.stage.rel .alphabet (sview (wit5 .A (counted5 5)),
          (wit5 .A (counted5 5)).stall) (.timeOut .thrower) i) ∧
    (Reach5 true .full (wit5 .A (counted5 5 ++ [ev foulByMarker])) ∧
      ∃ i, StallInput5 (wit5 .A (counted5 5 ++ [ev foulByMarker])) (.timeOut .thrower) i ∧
        NoResult Stall.stage.rel .alphabet (sview (wit5 .A (counted5 5 ++ [ev foulByMarker])),
          (wit5 .A (counted5 5 ++ [ev foulByMarker])).stall) (.timeOut .thrower) i) :=
  ⟨⟨reach_wit5 .A (by decide), stallSomeNoRes5_of (by decide)⟩,
   ⟨reach_wit5 .A (by decide), stallSomeNoRes5_of (by decide)⟩⟩

theorem gap010_P5 : Carried5Two (wit5 .A (p010₅ ++ [ev checkVioByMarker])) (.respond .accept) :=
  .mk' (by decide) (by decide)

/-- GAP-012 (provisional P6: the path uses the stand-in event `injuryChoiceTO`). -/
theorem gap012_P5 :
    Carried5Two (wit5 .A (counted5 7 ++ [ev injuryByReceiver, (.inr .injuryChoiceTO, 0)]))
      (.respond .accept) ∧
    Carried5Two (wit5 .A (counted5 7 ++ [ev injuryByThrower, (.inr .injuryChoiceTO, 0)]))
      (.respond .accept) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

end UltimateLEAN.Play.P5
