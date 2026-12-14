import UltimateLEAN.Play.P5Witness

/-!
# `coverage_P5` (proposal P5 §5.4, CLAUDE.md "Coverage")

Every event added in P5 (T-E1) is handled by a Core clause of some module on a global step from a
state reachable from the global start `start₅ ⟨A, _⟩` (`AfterGoal` layer on, `full`), except
`limitExceeded pullPrep` (K4, `uncovered₅`, `wK4`: no Core clause fires in any module at the
start). For the events of P1–P4 the coverage claim from the global start is the global search's
coverage list (`scripts/global-search-output.txt`, executable evidence); the stand-in-based
theorems `coverage`, `coverage_P2`, `coverage_P3`, `coverage_P4` stay as regression.
-/

namespace UltimateLEAN.Play.P5

set_option maxRecDepth 100000

/-- Some Core clause of some module fires on a global step on `e` from a reachable state. -/
def CoveredG (e : Event) : Prop :=
  ∃ g, Reach5 true .full g ∧ ∃ x ∈ cands5C .full g (.inl e), x.2 = true

def coveredGB (g : G5) (e : Event) : Bool := (cands5C .full g (.inl e)).any (·.2)

theorem coveredG_of {g : G5} {e : Event} (hr : Reach5 true .full g) (h : coveredGB g e = true) :
    CoveredG e := by
  simp only [coveredGB, List.any_eq_true] at h
  obtain ⟨x, hx, h⟩ := h
  exact ⟨g, hr, x, hx, h⟩

theorem reach_startA : Reach5 true .full startA := reach_wit5 (p := []) .A (by decide)

/-- The events of P5 without a Core step from the global start (K4). -/
def uncovered₅ : List Event := [.limitExceeded .pullPrep]

theorem coverage_P5 :
    (∀ sd, CoveredG (.signalReady sd)) ∧ CoveredG .pullReleased ∧ CoveredG .pointStarts ∧
    (∀ r, CoveredG (.substitute r false)) := by
  refine ⟨fun sd => ?_, ?_, ?_, fun r => ?_⟩
  · cases sd <;> exact coveredG_of reach_startA (by decide)
  · exact coveredG_of (g := wit5 .A rdy) (reach_wit5 .A (by decide)) (by decide)
  · exact coveredG_of (g := wit5 .A goalPathO) (reach_wit5 .A (by decide)) (by decide)
  · cases r <;> exact coveredG_of (g := wit5 .A goalPathO) (reach_wit5 .A (by decide)) (by decide)

/-- **`uncovered₅` is uncovered at the start**: no module's Core clause fires on it (`wK4`). -/
theorem uncovered₅_start : ∀ e ∈ uncovered₅, noCoreB startA (.inl e) = true := by
  decide

end UltimateLEAN.Play.P5
