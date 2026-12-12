import UltimateLEAN.Play.Refinement

/-!
# Refinement findings (proposal P2 §6.2: "If the Step B proof needs a seventh class, that is a
finding")

`Theorem1` with the fixed six Δ classes is **false**, and theorem 3 (ii) with the approved
exclusions is **false**; both are proved here with reachable counterexamples from `start₂`
(`not_theorem1`, `not_thm3`). Every counterexample below is one family of
`scripts/stall-search-output.txt`:

Theorem 1 (steps that are no stutter, no legacy step and in no Δ class):
* `t1_checkAfterTimeOut`: a time-out taken before the pivot (8.1.2 dead play) ends with a check;
  play is still dead under 8.1.2. Δ-checkPivot's guard names the Calls status only, not the
  time-out stoppage (`otherStoppage`).
* `t1_stallOutNoStop`: a stall-out call that does not stop play (made before the pick-up, P1's
  13.3 path), then the fast-count claim and acceptance: the count becomes "eight" (13.4.1)
  with no phase change; every legacy stall-out step stops play.
* `t1_pivotInStoppage`: a pivot established during a time-out (8.1.2 and 8.1.3 both hold): the
  stand-in resets `retrievalWarned` (contract row `pivotEstablished`) while play stays
  stopped; legacy changes `delayWarned` only from `awaitingPivot`.
* `t1_pivotResumes`: an accepted travel before the pivot pauses the count (18.2.5.2); the pivot
  then both ends 8.1.2 and resumes the count in one step (legacy needs two `pivotEstablished`
  events: `r_8_1_2`, then `r_18_2_5_2_resume`).
* `t1_warnInStoppage`: the 8.5.2 warning during a time-out before the pivot (stand-in row
  `warn85`, guarded by `pivotRequired` only); legacy `r_8_5_2` needs `awaitingPivot`.
* `t1_passInStoppage`: a pass while a stopping call made with the disc on the ground is
  pending; Calls leaves `stopped` and play is dead under 8.1.2. Δ-deadTransfer names
  `discDown` / `possessionEstablished`, not `pass`.

Theorem 3 (ii) (legacy steps from a canonical state with no matching τ run):
* `t3_markingInStoppage`: a marking infraction accepted while play is stopped: legacy 18.1.3
  ("one less"), Play 9.5.1 (the call is resolved during a stoppage).
* `t3_checkHiddenPivot`: the check after a stoppage that began before the pivot: legacy
  `r_10_1` makes play live, Play keeps 8.1.2 (the Δ-checkPivot difference, which theorem 3's
  exclusion list does not name).
* `t3_delayWarningHiddenPivot`: `delayWarning` in such a stoppage: legacy frame (unchanged),
  Play sets the warning (theorem 4 restricted `frame_delayWarning` to "outside
  `pivotRequired`", which `Corr` does not express).
* `t3_pivotPaused`: `pivotEstablished` from `awaitingPivot` with the count paused: legacy
  `r_8_1_2` keeps the pause, Play also resumes the count (as `t1_pivotResumes`).

These are differences between the legacy single `phase` field and the Play model's
disjunction of 8.1.x dead-play conditions plus the stand-in contract; none is a new rules gap.
They are reported as findings for review (QUESTIONS.md), not added as Δ classes or exclusions.
-/

namespace UltimateLEAN.Play.P2

open UltimateLEAN (State)

set_option maxRecDepth 100000

/-! ## Theorem 1 -/

/-- A step that refutes `Theorem1`. -/
structure T1Counter (g : G2) (e : E2) (g' : G2) : Prop where
  reach : Reach2 .full g
  step : Step2 .full g e g'
  dom : domB g = true
  moved : alpha g' ≠ alpha g
  noLegacy : ¬ ∃ e₀, UltimateLEAN.Rules true (alpha g) e₀ (alpha g')
  noDelta : deltaB g e = false

def t1ViolB (g : G2) (e : E2) (g' : G2) : Bool :=
  domB g && (cands2 .full g e).contains g' && alpha g' != alpha g &&
    !legacyMatchB (alpha g) (alpha g') && !deltaB g e

theorem T1Counter.mk' {p : List (E2 × Nat)} {e : E2} {g' : G2}
    (h₀ : (runPath2 .full start₂ p).isSome = true) (h : t1ViolB (wit p) e g' = true) :
    T1Counter (wit p) e g' := by
  simp only [t1ViolB, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨⟨hd, hm⟩, hne⟩, hl⟩, hδ⟩ := h
  refine ⟨reach_wit h₀, step2_iff.2 hm, hd, hne, fun hx => ?_, hδ⟩
  rw [← legacyMatch_iff, hl] at hx
  cases hx

theorem not_theorem1_of {g : G2} {e : E2} {g' : G2} (h : T1Counter g e g') : ¬ Theorem1 := by
  intro h1
  rcases h1 g e g' h.reach h.step h.dom with hx | hx | hx
  · exact h.moved hx
  · exact h.noLegacy hx
  · rw [h.noDelta] at hx; cases hx

def p_TO : List (E2 × Nat) := [ev (.pickUp false), ev (.timeOut .thrower), (.inr .warn85, 0)]

theorem t1_checkAfterTimeOut :
    T1Counter (wit p_TO) (.inl (.check .defenderTouch true))
      (wit (p_TO ++ [ev (.check .defenderTouch true)])) :=
  T1Counter.mk' (by decide) (by decide)

def p_SO : List (E2 × Nat) :=
  [ev (.call (.turnover .stallOut) .thrower false .plain), ev (.pickUp false), ev .claimFastCount]

theorem t1_stallOutNoStop :
    T1Counter (wit p_SO) (.inl (.respond .accept)) (wit (p_SO ++ [(.inl (.respond .accept), 1)])) :=
  T1Counter.mk' (by decide) (by decide)

theorem t1_pivotInStoppage :
    T1Counter (wit p_TO) (.inl (.pivotEstablished true))
      (wit (p_TO ++ [ev (.pivotEstablished true)])) :=
  T1Counter.mk' (by decide) (by decide)

def p_TR : List (E2 × Nat) := [ev (.call (.infraction .travel) .thrower false .plain), ev (.respond .accept)]

theorem t1_pivotResumes :
    T1Counter (wit p_TR) (.inl (.pivotEstablished true))
      (wit (p_TR ++ [ev (.pivotEstablished true)])) :=
  T1Counter.mk' (by decide) (by decide)

def p_TO2 : List (E2 × Nat) := [ev (.pickUp false), ev (.timeOut .thrower)]

theorem t1_warnInStoppage :
    T1Counter (wit p_TO2) (.inr .warn85) (wit (p_TO2 ++ [(.inr .warn85, 0)])) :=
  T1Counter.mk' (by decide) (by decide)

def p_PS : List (E2 × Nat) :=
  [ev (.call (.foul .receiving) .thrower true .plain), ev (.pickUp false), (.inr .warn85, 0)]

theorem t1_passInStoppage :
    T1Counter (wit p_PS) (.inl .pass) (wit (p_PS ++ [ev .pass])) :=
  T1Counter.mk' (by decide) (by decide)

/-- **Theorem 1 as approved fails** (six fixed Δ classes; a finding, proposal §6.2). -/
theorem not_theorem1 : ¬ Theorem1 := not_theorem1_of t1_checkAfterTimeOut

/-! ## Theorem 3 (ii) -/

theorem cands2S_complete {g g' : G2} {e : E2} (h : Step2 .full g e g') :
    ∃ a b, (g', a, b) ∈ cands2S g e := by
  have hm := step2_iff.1 h
  simp only [cands2, cands2C, List.mem_map, List.mem_flatMap] at hm
  obtain ⟨⟨g₁, c⟩, ⟨⟨cs, oc, c1⟩, h1, ⟨en, sig⟩, h2, ⟨st, c2⟩, h3, he⟩, rfl⟩ := hm
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  refine ⟨c1 || c2, c2, ?_⟩
  simp only [cands2S, List.mem_flatMap, List.mem_map]
  exact ⟨(cs, oc, c1), h1, (en, sig), h2, (st, c2), h3, rfl⟩

theorem tauRuns_complete {g h : G2} {l : List E2} (hs : Steps (Step2 .full) g l h) :
    ∃ a b, (h, a, b) ∈ tauRuns g l := by
  induction hs with
  | nil => exact ⟨false, false, by simp [tauRuns]⟩
  | cons hstep _ ih =>
    obtain ⟨a, b, hm⟩ := cands2S_complete hstep
    obtain ⟨a', b', hm'⟩ := ih
    refine ⟨a || a', b || b', ?_⟩
    simp only [tauRuns, List.mem_flatMap, List.mem_map]
    exact ⟨(_, a, b), hm, (_, a', b'), hm', rfl⟩

/-- A legacy step from a canonical reachable state, not excluded, that no τ run matches. -/
structure T3Counter (g : G2) (e₀ : UltimateLEAN.Event) (s₁ : State) : Prop where
  corr : Corr g (alpha g)
  notExcluded : excluded g e₀ = false
  legacy : UltimateLEAN.Rules true (alpha g) e₀ s₁
  noMatch : ∀ l g', tau g e₀ = some l → Steps (Step2 .full) g l g' → ¬ Corr g' s₁

theorem T3Counter.mk' {p : List (E2 × Nat)} {e₀ : UltimateLEAN.Event} {s₁ : State}
    (h₀ : (runPath2 .full start₂ p).isSome = true) (hc : canonB (wit p) = true)
    (hx : excluded (wit p) e₀ = false)
    (hl : (UltimateLEAN.candidates true (alpha (wit p)) e₀).contains s₁ = true)
    (hm : matchB (fun _ _ => true) (wit p) e₀ s₁ = false) : T3Counter (wit p) e₀ s₁ := by
  have hR := reach_wit h₀
  refine ⟨⟨hR, reach_dom hR, rfl, hc⟩, hx,
    (UltimateLEAN.rules_iff _ _ _ _).2 (List.contains_iff_mem.1 hl), ?_⟩
  intro l g' ht hs hC
  obtain ⟨a, b, hmem⟩ := tauRuns_complete hs
  unfold matchB at hm
  rw [ht] at hm
  simp only [List.any_eq_false, Bool.and_eq_true, beq_iff_eq] at hm
  exact hm _ hmem (by simp [hC.2.2.1, hC.2.2.2, hC.2.1])

/-- **Theorem 3 (ii) as approved fails** at a counterexample. -/
def Theorem3ii : Prop :=
  ∀ g s₀ e₀ s₁, Corr g s₀ → excluded g e₀ = false → UltimateLEAN.Rules true s₀ e₀ s₁ →
    ∃ l g', tau g e₀ = some l ∧ Steps (Step2 .full) g l g' ∧ Corr g' s₁

theorem not_thm3_of {g : G2} {e₀ : UltimateLEAN.Event} {s₁ : State} (h : T3Counter g e₀ s₁) :
    ¬ Theorem3ii := by
  intro h3
  obtain ⟨l, g', hl, hs, hc⟩ := h3 g _ e₀ s₁ h.corr h.notExcluded h.legacy
  exact h.noMatch l g' hl hs hc

def p_MS : List (E2 × Nat) :=
  [ev (.pickUp false), (.inr .warn85, 0), ev .utter, ev (.call (.violation .check) .marker false .plain),
   (.inl (.respond .accept), 1)]

theorem t3_markingInStoppage :
    T3Counter (wit p_MS) (.call (.marking .straddle) .accepted)
      { alpha (wit p_MS) with count := .restartAt 0 } :=
  T3Counter.mk' (by decide) (by decide) (by decide) (by decide) (by decide)

def p_HP : List (E2 × Nat) :=
  [ev (.pickUp false), ev (.call (.turnover .stallOut) .marker false .plain), ev (.respond .contest),
   ev (.respond (.cannotAgree .current))]

theorem t3_checkHiddenPivot :
    T3Counter (wit p_HP) .check { alpha (wit p_HP) with phase := .live } :=
  T3Counter.mk' (by decide) (by decide) (by decide) (by decide) (by decide)

theorem t3_delayWarningHiddenPivot :
    T3Counter (wit p_HP) .delayWarning (alpha (wit p_HP)) :=
  T3Counter.mk' (by decide) (by decide) (by decide) (by decide) (by decide)

def p_PP : List (E2 × Nat) :=
  [ev (.pickUp false), ev (.call (.infraction .travel) .marker true .plain), ev (.respond .accept)]

theorem t3_pivotPaused :
    T3Counter (wit p_PP) .pivotEstablished { alpha (wit p_PP) with phase := .live } :=
  T3Counter.mk' (by decide) (by decide) (by decide) (by decide) (by decide)

theorem not_thm3 : ¬ Theorem3ii := not_thm3_of t3_checkHiddenPivot

end UltimateLEAN.Play.P2

/-! ## Theorems 3 (ii), 3b and 4 at anchor states (positive part)

At each anchor (a canonical state on the carried-gap paths: the start, after the pivot, at
"five" and "nine", `sInjured` (GAP-006), `sTen` (GAP-007), and the stoppage after an accepted
foul at "five"), **every** non-excluded legacy step (Core or Frame) is matched by a τ run
(theorem 3 (ii)), every legacy Core step other than `moved3b` by a τ run with a StallCount
Core step (3b), and every legacy Frame step by a τ run with no Core step (theorem 4). -/

namespace UltimateLEAN.Play.P2

set_option maxRecDepth 100000

def anchors : List (List (E2 × Nat)) :=
  [[], base, counted 5, counted 9, p006, p007, counted 5 ++ [ev foulByMarker, ev (.respond .accept)]]

def anchorOkB (p : List (E2 × Nat)) : Bool :=
  (runPath2 .full start₂ p).isSome && canonB (wit p) && thm3B (wit p) && thm3bB (wit p) &&
    thm4B (wit p)

theorem anchor0 : anchorOkB [] = true := by decide
theorem anchor1 : anchorOkB base = true := by decide
theorem anchor2 : anchorOkB (counted 5) = true := by decide
theorem anchor3 : anchorOkB (counted 9) = true := by decide
theorem anchor4 : anchorOkB p006 = true := by decide
theorem anchor5 : anchorOkB p007 = true := by decide
theorem anchor6 : anchorOkB (counted 5 ++ [ev foulByMarker, ev (.respond .accept)]) = true := by
  decide

theorem anchors_ok : ∀ p ∈ anchors, anchorOkB p = true := by
  intro p hp
  simp only [anchors, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact anchor0
  · exact anchor1
  · exact anchor2
  · exact anchor3
  · exact anchor4
  · exact anchor5
  · exact anchor6

/-- **Theorem 3 (ii) at the anchors.** -/
theorem thm3_anchors {p : List (E2 × Nat)} (hp : p ∈ anchors)
    {e₀ : UltimateLEAN.Event} {s₁ : State} (hx : excluded (wit p) e₀ = false)
    (hs : UltimateLEAN.Rules true (alpha (wit p)) e₀ s₁) :
    ∃ l g', tau (wit p) e₀ = some l ∧ Steps (Step2 .full) (wit p) l g' ∧ Corr g' s₁ := by
  have h := anchors_ok p hp
  simp only [anchorOkB, Bool.and_eq_true] at h
  exact thm3_of (reach_wit h.1.1.1.1) h.1.1.2 hx hs

/-- **Theorem 3b at the anchors.** -/
theorem thm3b_anchors {p : List (E2 × Nat)} (hp : p ∈ anchors)
    {e₀ : UltimateLEAN.Event} {s₁ : State} (hx : excluded (wit p) e₀ = false)
    (hm : moved3b (alpha (wit p)) e₀ = false) (hs : UltimateLEAN.Core (alpha (wit p)) e₀ s₁) :
    ∃ l g' a, tau (wit p) e₀ = some l ∧ (g', a, true) ∈ tauRuns (wit p) l ∧ Corr g' s₁ := by
  have h := anchors_ok p hp
  simp only [anchorOkB, Bool.and_eq_true] at h
  exact thm3b_of (reach_wit h.1.1.1.1) h.1.2 hx hm hs

/-- **Theorem 4 at the anchors.** -/
theorem thm4_anchors {p : List (E2 × Nat)} (hp : p ∈ anchors)
    {e₀ : UltimateLEAN.Event} {s₁ : State} (hx : excluded (wit p) e₀ = false)
    (hs : UltimateLEAN.Frame (alpha (wit p)) e₀ s₁) :
    ∃ l g' b, tau (wit p) e₀ = some l ∧ (g', false, b) ∈ tauRuns (wit p) l ∧ Corr g' s₁ := by
  have h := anchors_ok p hp
  simp only [anchorOkB, Bool.and_eq_true] at h
  exact thm4_of (reach_wit h.1.1.1.1) h.2 hx hs

end UltimateLEAN.Play.P2
