import UltimateLEAN.Play.FieldWitness

/-!
# `coverage_P4` (proposal P4 §5.1, CLAUDE.md "Coverage")

Every event added or changed in P4 (T-E1) is handled by a FieldLoc Core clause, on an input that
Calls and Possession produce, in a state reachable from `start₄` / `start₄air` under `full` with
the `AfterGoal` layer on. `possessionEstablished`'s new parameters are covered for every value.
The meaningless inputs of `Meaningless_Field` (§4.1) are not needed: each event has a
non-meaningless witness.
-/

namespace UltimateLEAN.Play.P4

set_option maxRecDepth 100000

/-- `e` is handled by some FieldLoc Core clause at a reachable state, on a produced input. -/
def CoveredLoc (e : Event) : Prop :=
  ∃ g, Reach4 true .full g ∧ ∃ i ∈ locInputs g e, Field.Loc.coreCandidates (lview g) g.loc e i ≠ []

def coveredLocB (g : G4) (e : Event) : Bool :=
  (locInputs g e).any fun i => !(Field.Loc.coreCandidates (lview g) g.loc e i).isEmpty

theorem covered_of {g : G4} {e : Event} (hr : Reach4 true .full g) (h : coveredLocB g e = true) :
    CoveredLoc e := by
  simp only [coveredLocB, List.any_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
  obtain ⟨i, hi, hne⟩ := h
  exact ⟨g, hr, i, hi, hne⟩

theorem reach_start₄ : Reach4 true .full start₄ := Or.inl .start
theorem reach_start₄air : Reach4 true .full start₄air := Or.inr .start

/-- A turnover in the new offence's defending end zone, the disc on the ground (13.11 pending). -/
def p1311 : List (E4 × Nat) := base ++ [ev .pass, ev (.discDown .attackEZ)]
/-- An interception in the interceptor's defending end zone, the disc held (13.11 pending). -/
def p1311held : List (E4 × Nat) :=
  pF4 ++ [ev (.possessionEstablished false (.field .attackEZ) false)]

theorem coverage_P4 :
    (∀ z, CoveredLoc (.discRolls z)) ∧ (∀ sd a, CoveredLoc (.discContact sd a)) ∧
    (∀ g, CoveredLoc (.requestContactPoint g)) ∧ CoveredLoc .pivotDispute ∧
    CoveredLoc .signalBrick ∧ CoveredLoc .signalGoalLine ∧ CoveredLoc .fake ∧
    (∀ b, CoveredLoc (.stayOrMove b)) ∧ (∀ z, CoveredLoc (.turnoverLocationIn z)) ∧
    (∀ b sp gc, CoveredLoc (.possessionEstablished b sp gc)) := by
  refine ⟨fun z => ?_, fun sd a => ?_, fun g => ?_, ?_, ?_, ?_, ?_, fun b => ?_, fun z => ?_,
    fun b sp gc => ?_⟩
  · cases z <;> exact covered_of reach_start₄ (by decide)
  · cases sd <;> cases a <;> exact covered_of reach_start₄ (by decide)
  · cases g
    · exact covered_of (g := wit pF8) (reach_wit (by decide)) (by decide)
    · exact covered_of (g := wit [ev (.discContact .offence true)]) (reach_wit (by decide))
        (by decide)
  · exact covered_of reach_start₄ (by decide)
  · exact covered_of (g := witAir [ev .discOut]) (reach_witAir (by decide)) (by decide)
  · exact covered_of (g := wit p1311) (reach_wit (by decide)) (by decide)
  · exact covered_of (g := wit p1311held) (reach_wit (by decide)) (by decide)
  · cases b <;> exact covered_of (g := wit p1311) (reach_wit (by decide)) (by decide)
  · cases z <;> exact covered_of (g := wit pF19) (reach_wit (by decide)) (by decide)
  · cases b <;> cases gc <;> rcases sp with z | z <;> cases z <;>
      exact covered_of (g := wit pF5) (reach_wit (by decide)) (by decide)

end UltimateLEAN.Play.P4
