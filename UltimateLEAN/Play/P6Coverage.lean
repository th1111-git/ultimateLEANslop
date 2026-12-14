import UltimateLEAN.Play.P6Witness

/-!
# `coverage_P6` (proposal P6 §5.4, CLAUDE.md "Coverage")

Every event added or changed in P6 (T-E1) is handled by a Core clause of some module on a global
step from a state reachable from `start₆ ⟨A, _⟩ n` (`AfterGoal` on, `TOAccounting` on, `full`),
for some n. `timeOut r` for a non-thrower is now covered (20.2 before the pull). No P6 event is
uncovered (`uncovered₆` adds nothing to P5's list: `limitExceeded pullPrep`, and the `check`
variants and `limitExceeded playOnWindow` of P1, `scripts/global6-search-output.txt`). The P1–P5
coverage theorems stay as regression.
-/

namespace UltimateLEAN.Play.P6

set_option maxRecDepth 100000

/-- Some Core clause of some module fires on a global step on `e` from a reachable state. -/
def CoveredG6 (e : Event) : Prop :=
  ∃ n g, Reach6 true true .full n g ∧ ∃ x ∈ cands6C true .full g e, x.2 = true

theorem coveredG6_of {n : Fin 3} {p : List (Event × Nat)} {e : Event}
    (h₀ : (runPath6 true true .full (start₆ ⟨.A, .e1⟩ n) p).isSome = true)
    (h : coreFiresB true (w n p) e = true) : CoveredG6 e := by
  simp only [coreFiresB, List.any_eq_true] at h
  obtain ⟨x, hx, h⟩ := h
  exact ⟨n, w n p, reach_wit6 .A h₀, x, hx, h⟩

/-- The P6 events without a Core step from the global start: none. -/
def uncovered₆ : List Event := []

theorem coverage_P6 :
    (∀ c r a tm, CoveredG6 (.call (.injury c) r a tm)) ∧
    (∀ r eq, CoveredG6 (.substitute r eq)) ∧
    (∀ c, CoveredG6 (.playerChoice c)) ∧
    (∀ b, CoveredG6 (.affectsPlay b)) ∧
    CoveredG6 .injuryDrop ∧ (∀ r, CoveredG6 (.equipmentFix r)) ∧
    (∀ r, CoveredG6 (.limitExceeded (.wound r))) ∧
    (∀ r, CoveredG6 (.timeOut r)) := by
  refine ⟨fun c r a tm => ?_, fun r eq => ?_, fun c => ?_, fun b => ?_, ?_, fun r => ?_,
    fun r => ?_, fun r => ?_⟩
  · exact coveredG6_of (n := 1) (p := catchBase6) (by decide) (by cases c <;> cases r <;>
      cases a <;> cases tm <;> decide)
  · exact coveredG6_of (n := 1) (p := []) (by decide) (by cases r <;> cases eq <;> decide)
  · cases c
    · exact coveredG6_of (n := 1) (p := counted6 7 ++ [ev (injT .byOpponent)]) (by decide)
        (by decide)
    · exact coveredG6_of (n := 1) (p := pInjT) (by decide) (by decide)
    · exact coveredG6_of (n := 1) (p := pInjT) (by decide) (by decide)
  · exact coveredG6_of (n := 1) (p := pTechAir) (by decide) (by cases b <;> decide)
  · exact coveredG6_of (n := 1) (p := counted6 3 ++ [ev (injT)]) (by decide) (by decide)
  · exact coveredG6_of (n := 1) (p := catchBase6 ++ [ev foulM]) (by decide) (by cases r <;> decide)
  · exact coveredG6_of (n := 1) (p := catchBase6 ++ [ev techM]) (by decide) (by cases r <;> decide)
  · exact coveredG6_of (n := 1) (p := []) (by decide) (by cases r <;> decide)

end UltimateLEAN.Play.P6
