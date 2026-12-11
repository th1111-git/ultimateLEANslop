import UltimateLEAN.Play.RefineDefs
import UltimateLEAN.Play.PlayGaps

/-!
# Refinement (PLAN.md §5.1; proposal P2 §6.2)

What is proved here:
* `corr_start` (theorem 3 (i), in `RefineDefs`) and `alpha_start₂` (the base lemma; theorem 2
  is DEFERRED-001);
* `reachable_abs₂`: the corollary of theorem 1, **conditional on `Theorem1`, which is refuted
  (`not_theorem1`, DEC-003), so it proves nothing until restated**: every state reached
  without Δ steps abstracts to a legacy-reachable state;
* the executable checks `thm3B` (theorem 3 (ii) on all legacy `Core` and `Frame` steps from one
  state), `thm3bB` (3b: the matching τ path has a StallCount **Core** step) and `thm4B`
  (theorem 4: legacy frame steps are matched by a τ path on which no Core clause fires), with
  soundness lemmas `thm3_of`, `thm3b_of`, `thm4_of`;
* in `RefineFindings.lean`: theorems 3 (ii), 3b and 4 at seven anchor states (`anchors`), by
  `decide`; and the refutations `not_theorem1` / `not_thm3` (the approved statements are false;
  QUESTIONS.md Q-P2-1).

What is **not** proved (DEFERRED-002, DECISIONS.md, D8): corrected versions of `Theorem1` and
theorem 3 (ii) / 3b / 4 for every state. `scripts/StallSearch.lean`
checks both exhaustively on the states reached within its BFS bound
(`scripts/stall-search-output.txt`).

This file contains no rules.
-/

namespace UltimateLEAN.Play.P2

open UltimateLEAN (State)

set_option maxRecDepth 100000

/-! ## Corollary of theorem 1 (conditional) -/

/-- The composite relation restricted to reachable `full` steps that are not Δ steps. -/
def StepNoDelta (g : G2) (e : E2) (g' : G2) : Prop :=
  Reach2 .full g ∧ Step2 .full g e g' ∧ deltaB g e = false

theorem stepNoDelta_reach {g : G2} (h : Reachable StepNoDelta start₂ g) : Reach2 .full g := by
  induction h with
  | start => exact .start
  | step _ hs _ => exact .step hs.1 hs.2.1

/-- **Corollary `reachable_abs₂` -- CONDITIONAL ON A REFUTED HYPOTHESIS.** Its hypothesis
`Theorem1` is false (`not_theorem1`, `RefineFindings.lean`; DEC-003), so as stated this theorem
proves nothing about the Play model. It is kept only as the proof skeleton for a restated
theorem 1 (`Theorem1R`, pending reviewer approval). Statement: if `Theorem1` held, then on
`Reach2 full` paths that take no Δ step, `alpha` of every state would be legacy-reachable. -/
theorem reachable_abs₂ (h1 : Theorem1) {g : G2} (h : Reachable StepNoDelta start₂ g) :
    UltimateLEAN.Reachable true (alpha g) := by
  -- the StutterSim is over the states of `Reachable StepNoDelta`
  have hsim : StutterSim alpha (fun g => Reachable StepNoDelta start₂ g ∧ domB g = true)
      StepNoDelta (fun s (_ : UltimateLEAN.Event) s' => ∃ e₀, UltimateLEAN.Rules true s e₀ s') := by
    refine ⟨fun g e g' hd hs => ⟨.step hd.1 hs, dom_closed hd.2 hs.2.1⟩, ?_⟩
    intro g e g' hd hs
    rcases h1 g e g' hs.1 hs.2.1 hd.2 with h | h | h
    · exact .inl h
    · exact .inr ⟨.utter, h⟩
    · rw [hs.2.2] at h; cases h
  have := reachable_abs (Ra := fun s (_ : UltimateLEAN.Event) s' => ∃ e₀, UltimateLEAN.Rules true s e₀ s')
    (startA := UltimateLEAN.start) hsim ⟨.start, domB_start₂⟩ alpha_start₂ (g := g) ?_
  · -- convert the abstract reachability
    have key : ∀ s, Reachable (fun s (_ : UltimateLEAN.Event) s' =>
        ∃ e₀, UltimateLEAN.Rules true s e₀ s') UltimateLEAN.start s → UltimateLEAN.Reachable true s := by
      intro s hs
      induction hs with
      | start => exact .start
      | step _ hr ih => obtain ⟨e₀, he⟩ := hr; exact .step ih he
    exact key _ this.2
  · -- lift the path into the relation restricted to `dom`
    induction h with
    | start => exact .start
    | step hr hs ih => exact .step ih hs

/-! ## Executable τ runs -/

/-- Composite results under `full` with two flags: some Core clause fired (any module), and a
StallCount Core clause fired. -/
def cands2S (g : G2) (e : E2) : List (G2 × Bool × Bool) :=
  (callsC .full g e).flatMap fun (cs, oc, c1) =>
    (envCands g e oc).flatMap fun (en, sig) =>
      (stallC .full g e (((), oc), sig)).map fun (st, c2) => (⟨en, cs, st⟩, c1 || c2, c2)

theorem step_of_cands2S {g g' : G2} {e : E2} {a b : Bool} (h : (g', a, b) ∈ cands2S g e) :
    Step2 .full g e g' := by
  apply step2_iff.2
  simp only [cands2S, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
  obtain ⟨⟨cs, oc, c1⟩, h1, ⟨en, sig⟩, h2, ⟨st, c2⟩, h3, rfl, -, -⟩ := h
  simp only [cands2, cands2C, List.mem_map, List.mem_flatMap]
  exact ⟨(⟨en, cs, st⟩, c1 || c2), ⟨(cs, oc, c1), h1, (en, sig), h2, (st, c2), h3, rfl⟩, rfl⟩

/-- All results of running the events `l` from `g` under `full`, with the flags "some Core
clause fired on the way" and "some StallCount Core clause fired on the way". -/
def tauRuns (g : G2) : List E2 → List (G2 × Bool × Bool)
  | [] => [(g, false, false)]
  | e :: l => (cands2S g e).flatMap fun (g', a, b) =>
      (tauRuns g' l).map fun (h, a', b') => (h, a || a', b || b')

theorem steps_of_tauRuns {g h : G2} {l : List E2} {a b : Bool} (hm : (h, a, b) ∈ tauRuns g l) :
    Steps (Step2 .full) g l h := by
  induction l generalizing g a b with
  | nil =>
    simp only [tauRuns, List.mem_singleton, Prod.mk.injEq] at hm
    rw [hm.1]; exact .nil
  | cons e l ih =>
    simp only [tauRuns, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨⟨g', a₁, b₁⟩, h1, ⟨h', a', b'⟩, h2, rfl, -, -⟩ := hm
    exact .cons (step_of_cands2S h1) (ih h2)

/-! ## Excluded legacy steps (proposal §6.2) -/

/-- At `sTen`, the legacy events still matched: the stall-out responses and
`markerLeaves` / `markerReturns` / `positioning`. -/
def allowedAtTen : UltimateLEAN.Event → Bool
  | .call (.stallOut _) _ | .markerLeaves | .markerReturns | .positioning _ => true
  | _ => false

/-- The excluded legacy steps of theorem 3 (proposal §6.2):
* `call offsettingFouls _` (P7, two slots);
* contested injury / technical calls (P1's A11);
* from `sTen` (the stall-out call is pending), every event but `allowedAtTen`;
* `pass _` from `stopped` / `awaitingPivot` (8.3; A14, P3);
* `timeOut false _` (not granted; stated separately: GAP-009). -/
def excluded (g : G2) : UltimateLEAN.Event → Bool
  | .call .offsettingFouls _ => true
  | .call (.injury _ _) .contested | .call (.technical _) .contested => true
  | .timeOut false _ => true
  | e₀ => (isStallOutSlot g.calls.slot && !allowedAtTen e₀) ||
      (match e₀ with | .pass _ => (alpha g).phase != .live | _ => false)

/-- A τ run of `e₀` from `g` reaching a `dom`, canonical state with abstraction `s₁`, with the
flag condition `ok`. -/
def matchB (ok : Bool → Bool → Bool) (g : G2) (e₀ : UltimateLEAN.Event) (s₁ : State) : Bool :=
  match tau g e₀ with
  | some l => (tauRuns g l).any fun (h, a, b) => alpha h == s₁ && canonB h && domB h && ok a b
  | none => false

/-- Theorem 3 (ii) and theorem 4 at `g` (all legacy steps, Core or Frame, frames on). -/
def thm3B (g : G2) : Bool :=
  legacyEvents.all fun e₀ => excluded g e₀ ||
    (UltimateLEAN.candidates true (alpha g) e₀).all fun s₁ => matchB (fun _ _ => true) g e₀ s₁

/-- The three legacy Core constructors moved out of StallCount (3b): `r_8_1_2`
(`pivotEstablished` from `awaitingPivot`), `r_8_5_2` (`delayWarning`), `r_10_1` (`check`). -/
def moved3b (s : State) : UltimateLEAN.Event → Bool
  | .pivotEstablished => s.phase == .awaitingPivot
  | .delayWarning | .check => true
  | _ => false

/-- Theorem 3b at `g`: every legacy Core step (other than `moved3b`) is matched by a τ run on
which a StallCount Core clause fires. -/
def thm3bB (g : G2) : Bool :=
  legacyEvents.all fun e₀ => excluded g e₀ || moved3b (alpha g) e₀ ||
    (UltimateLEAN.coreCandidates (alpha g) e₀).all fun s₁ => matchB (fun _ b => b) g e₀ s₁

/-- Theorem 4 at `g`: every legacy Frame step is matched by a τ run on which no Core clause
fires. -/
def thm4B (g : G2) : Bool :=
  legacyEvents.all fun e₀ => excluded g e₀ ||
    (UltimateLEAN.frameCandidates (alpha g) e₀).all fun s₁ => matchB (fun a _ => !a) g e₀ s₁

theorem matchB_sound {ok : Bool → Bool → Bool} {g : G2} {e₀ : UltimateLEAN.Event} {s₁ : State}
    (hR : Reach2 .full g) (h : matchB ok g e₀ s₁ = true) :
    ∃ l g' a b, tau g e₀ = some l ∧ (g', a, b) ∈ tauRuns g l ∧ Steps (Step2 .full) g l g' ∧
      Corr g' s₁ ∧ ok a b = true := by
  unfold matchB at h
  split at h
  · rename_i l hl
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨g', a, b⟩, hm, ⟨⟨⟨ha, hc⟩, hd⟩, hok⟩⟩ := h
    have hs := steps_of_tauRuns hm
    exact ⟨l, g', a, b, hl, hm, hs, ⟨reachable_of_steps hR hs, hd, ha, hc⟩, hok⟩
  · cases h

/-- **Theorem 3 (ii) at a state** (Core and Frame steps; frames on). -/
theorem thm3_of {g : G2} (hR : Reach2 .full g) (h : thm3B g = true)
    {e₀ : UltimateLEAN.Event} {s₁ : State} (hx : excluded g e₀ = false)
    (hs : UltimateLEAN.Rules true (alpha g) e₀ s₁) :
    ∃ l g', tau g e₀ = some l ∧ Steps (Step2 .full) g l g' ∧ Corr g' s₁ := by
  simp only [thm3B, List.all_eq_true, Bool.or_eq_true] at h
  rcases h e₀ (mem_legacyEvents e₀) with h | h
  · rw [hx] at h; cases h
  · obtain ⟨l, g', -, -, hl, -, hst, hc, -⟩ :=
      matchB_sound hR (h s₁ ((UltimateLEAN.rules_iff _ _ _ _).1 hs))
    exact ⟨l, g', hl, hst, hc⟩

/-- **Theorem 3b at a state**: a StallCount Core clause fires on the matching τ run. -/
theorem thm3b_of {g : G2} (hR : Reach2 .full g) (h : thm3bB g = true)
    {e₀ : UltimateLEAN.Event} {s₁ : State} (hx : excluded g e₀ = false)
    (hm : moved3b (alpha g) e₀ = false) (hs : UltimateLEAN.Core (alpha g) e₀ s₁) :
    ∃ l g' a, tau g e₀ = some l ∧ (g', a, true) ∈ tauRuns g l ∧ Corr g' s₁ := by
  simp only [thm3bB, List.all_eq_true, Bool.or_eq_true] at h
  rcases h e₀ (mem_legacyEvents e₀) with (h | h) | h
  · rw [hx] at h; cases h
  · rw [hm] at h; cases h
  · obtain ⟨l, g', a, b, hl, hmem, -, hc, hb⟩ :=
      matchB_sound hR (h s₁ ((UltimateLEAN.core_iff _ _ _).1 hs))
    subst hb
    exact ⟨l, g', a, hl, hmem, hc⟩

/-- **Theorem 4 at a state**: a legacy Frame step is matched by a τ run on which no Core clause
fires (in any module). -/
theorem thm4_of {g : G2} (hR : Reach2 .full g) (h : thm4B g = true)
    {e₀ : UltimateLEAN.Event} {s₁ : State} (hx : excluded g e₀ = false)
    (hs : UltimateLEAN.Frame (alpha g) e₀ s₁) :
    ∃ l g' b, tau g e₀ = some l ∧ (g', false, b) ∈ tauRuns g l ∧ Corr g' s₁ := by
  simp only [thm4B, List.all_eq_true, Bool.or_eq_true] at h
  rcases h e₀ (mem_legacyEvents e₀) with h | h
  · rw [hx] at h; cases h
  · obtain ⟨l, g', a, b, hl, hmem, -, hc, ha⟩ :=
      matchB_sound hR (h s₁ ((UltimateLEAN.frame_iff _ _ _).1 hs))
    simp only [Bool.not_eq_true'] at ha
    subst ha
    exact ⟨l, g', b, hl, hmem, hc⟩

end UltimateLEAN.Play.P2
