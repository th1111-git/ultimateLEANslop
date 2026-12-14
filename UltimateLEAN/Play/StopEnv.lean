import UltimateLEAN.Play.StopStage
import UltimateLEAN.Play.StallEnv

/-!
# Stoppages: Assume, Meaningless, env-reachable slices, module verdicts (proposal P6 §4.1, §5.1)

* `assumeB` (**Assume_Stop**): AS-oc (Calls' outcome has a shape Calls can give,
  `Stall.ocShapeB`).
* `meaninglessB` (**Meaningless_Stop**, its own class, never a gap): `timeOutEnds` with no
  time-out running (`phase ∉ {pre, running}` and no 7.5.1 restart); `affectsPlay _` without
  `techAfter`; `playerChoice _` with no record; `limitExceeded (wound _)` with no stoppage open;
  `pointStarts` without `newPointDue`. (`injuryDrop` is outside the alphabet, DEC-035 addendum.)
* `ReachableEnv m s`: slices reachable from some `init n` with free views and inputs satisfying
  `Assume_Stop`.
* Module verdicts (witnesses proved by `decide`; no separate module search was run: the module's
  no-result and two-result sets are reported per state by the global search,
  `scripts/GlobalSearch6.lean`): not total under `coreOnly` / `alphabet` (`not_total`, L2); total
  under `full` (`total_full`); **not deterministic** in every mode (`not_det`, L36: `r_20_3` /
  `r_20_4` at 0), with the expected pairs witnessed one by one (`pair_*`).
-/

namespace UltimateLEAN.Play.Stop

open Calls (CallOutcome PlayStatus SlotKind DiscView)

/-- **`Assume_Stop`**: AS-oc. -/
def assumeB (_ : View) (e : Event) (i : Input) : Bool := Stall.ocShapeB e i

/-- **`Meaningless_Stop`** (§4.1). -/
def meaninglessB (v : View) (s : Slice) (e : Event) : Bool :=
  match e with
  | .timeOutEnds => !(s.phase == .pre || s.phase == .running) && !v.fsRestart
  | .affectsPlay _ => !s.techAfter
  | .playerChoice _ => s.inj.isNone
  | .limitExceeded (.wound _) => !stoppage813 v s
  | .pointStarts => !v.newPointDue
  | _ => false

/-- **QP6-option** (review round 1; a named situational class, never gap evidence): a
`playerChoice` that the applicable clause does not offer: "stay" when 19.1.2 / 19.2.1.2 offer only
"be substituted" or "charge … a time-out"; a time-out charge when 19.1.3 offers only "stay" or "be
substituted"; or a second choice after the choice was made. (A choice while 19.1.6's play continues
is not in this class: it belongs to GAP-026 (a).) -/
def qp6Option (s : Slice) (e : Event) : Bool :=
  match e, s.inj with
  | .playerChoice c, some q =>
    if q.status == .choice then
      match q.kind, c with
      | .injury .notByOpponent, .stay | .wound, .stay => true
      | .injury .byOpponent, .chargeTO | .injury .byOpponentFoul, .chargeTO => true
      | _, _ => false
    else q.status != .continuing
  | _, _ => false

/-- Slices reachable from some `init n` with any view and input satisfying `Assume_Stop`. -/
inductive ReachableEnv (m : FrameMode) : Slice → Prop
  | init (n : Fin 3) : ReachableEnv m (init n)
  | step {s : Slice} {v : View} {e : Event} {i : Input} {s' : Slice} {o : Bool} {c : Bool} :
      ReachableEnv m s → assumeB v e i = true → stage.Step m (v, s) e i s' o c →
      ReachableEnv m s'

def EnvP (m : FrameMode) (g : View × Slice) (e : Event) (i : Input) : Prop :=
  ReachableEnv m g.2 ∧ assumeB g.1 e i = true ∧ meaninglessB g.1 g.2 e = false

/-! ## Views used by the module witnesses -/

/-- Live play, team `A` in possession, the thrower holds the disc. -/
def vLive : View :=
  { callsStatus := .clear, slotKind := none, disc := .held false, offence := .A,
    checkRequired := false, readyBoth := false, fsRestart := false, goal := false, live := true,
    newPointDue := false }

/-- Before the pull, both teams have signalled readiness. -/
def vReady : View :=
  { vLive with disc := .notInPlay, readyBoth := true, live := false }

/-- Play stopped by a pending injury call (Calls `stopped`). -/
def vStopped : View := { vLive with callsStatus := .stopped, slotKind := some .injury, live := false }

/-- The injury call by the thrower, opened by Calls (16.1's stop). -/
def injCall : Event := .call (.injury .notByOpponent) .thrower false .plain
def injMade : Input := .made .injury (some .offence) true

/-- After the injury call: the thrower's record, choice due. -/
def sInj (n : Fin 3) : Slice :=
  { init n with inj := some { team := .A, kind := .injury .notByOpponent, thrower := true,
                              status := .choice } }

theorem reach_sInj (m : FrameMode) (n : Fin 3) : ReachableEnv m (sInj n) := by
  have h : stage.Step m (vLive, init n) injCall injMade (sInj n) false true :=
    .core ⟨.r_19_1_1, .r_19_1_1 rfl⟩
  exact .step (.init n) (by decide) h

/-! ## Module verdicts -/

/-- **`not_total`** (L2 = GAP-015 (d) / GAP-016): under `coreOnly` and `alphabet`, a time-out
called after both teams signalled readiness and before the pull has no Stoppages result (20.2
ends at the signals, 20.3 starts "After the pull"). Under `full` the situational frame covers it. -/
theorem not_total {m : FrameMode} (hm : m ≠ .full) : ¬ TotalOn stage.rel m (EnvP m) := by
  intro ht
  obtain ⟨s, o, c, h⟩ := ht (vReady, init 1) (.timeOut .receiver) .quiet
    ⟨.init 1, by decide, by decide⟩
  replace h := rules_iff.1 h
  cases m with
  | full => exact hm rfl
  | coreOnly =>
    have : candidates .coreOnly (vReady, init 1) (.timeOut .receiver) .quiet = [] := by decide
    rw [this] at h; exact List.not_mem_nil h
  | alphabet =>
    have : candidates .alphabet (vReady, init 1) (.timeOut .receiver) .quiet = [] := by decide
    rw [this] at h; exact List.not_mem_nil h

/-- Two different Core results on one input (module level). -/
def TwoCore (v : View) (s : Slice) (e : Event) (i : Input) (c₁ c₂ : Clause) : Prop :=
  ∃ s₁ o₁ s₂ o₂, Core c₁ v s e i s₁ o₁ ∧ Core c₂ v s e i s₂ o₂ ∧ (s₁, o₁) ≠ (s₂, o₂)

theorem twoCore_of {v : View} {s : Slice} {e : Event} {i : Input} {c₁ c₂ : Clause}
    (h₁ : guard c₁ v s e i = true) (h₂ : guard c₂ v s e i = true)
    (hne : (eff c₁ v s e i, out c₁) ≠ (eff c₂ v s e i, out c₂)) : TwoCore v s e i c₁ c₂ :=
  ⟨_, _, _, _, core_iff.2 (by simp [fire, Calls.guardIf, h₁]),
    core_iff.2 (by simp [fire, Calls.guardIf, h₂]), hne⟩

/-- **L36 at module level**: at 0, live, the thrower holding the disc, `r_20_3` (granted, the 75 s
run) and `r_20_4` (play stopped) both fire. -/
theorem pair_20_3_20_4 : TwoCore vLive (init 0) (.timeOut .thrower) .quiet .r_20_3 .r_20_4 :=
  twoCore_of (by decide) (by decide) (by decide)

/-- **GAP-012 at module level**: the two readings of "charge their own team with a time-out". -/
theorem pair_charge : TwoCore vStopped (sInj 1) (.playerChoice .chargeTO) .quiet
    .r_19_1_2_charge .r_19_1_2_chargeTO :=
  twoCore_of (by decide) (by decide) (by decide)

/-- After the wound limit: the thrower's wound record, choice due (a technical call pending). -/
def sWound (n : Fin 3) : Slice :=
  { init n with inj := some { team := .A, kind := .wound, thrower := true, status := .choice } }

def vTech : View := { vStopped with slotKind := some .technical }

theorem reach_sWound (m : FrameMode) (n : Fin 3) : ReachableEnv m (sWound n) := by
  have h : stage.Step m (vTech, init n) (.limitExceeded (.wound .thrower)) .quiet (sWound n)
      false true :=
    .core ⟨.r_19_2_1_2_limit, .r_19_2_1_2_limit rfl⟩
  exact .step (.init n) (by decide) h

/-- **GAP-012 (c) at module level**: the wound twin. -/
theorem pair_charge_wound : TwoCore vTech (sWound 1) (.playerChoice .chargeTO) .quiet
    .r_19_2_1_2_charge .r_19_2_1_2_chargeTO :=
  twoCore_of (by decide) (by decide) (by decide)

/-- **L11 at module level**: the wounded thrower is substituted: `r_19_3_wound` (the opponent may
substitute) vs `r_19_2_1_2_subbed` (no 19.3 right). -/
theorem pair_wound_sub : TwoCore vTech (sWound 1) (.substitute .thrower false) .quiet
    .r_19_3_wound .r_19_2_1_2_subbed :=
  twoCore_of (by decide) (by decide) (by decide)

/-- After a 19.3 substitution by team `A`: team `B` may substitute. -/
def sOpp (n : Fin 3) : Slice := { init n with oppMay := some .B }

theorem reach_sOpp (m : FrameMode) (n : Fin 3) : ReachableEnv m (sOpp n) := by
  have h : stage.Step m (vStopped, init n) (.substitute .receiver true) .quiet (sOpp n) false true :=
    .core ⟨.r_19_3, .r_19_3 rfl⟩
  exact .step (.init n) (by decide) h

/-- **L32 at module level**: team `B` (defence) uses its 19.3 substitution for a player with
faulty equipment: `r_19_3_opp` (the right is used) and `r_19_3` (a new right for `A`). -/
theorem pair_19_3_opp : TwoCore vStopped (sOpp 1) (.substitute .marker true) .quiet
    .r_19_3 .r_19_3_opp :=
  twoCore_of (by decide) (by decide) (by decide)

/-- **`not_det`**: Stoppages is not deterministic, in every mode (L36 at module level). -/
theorem not_det (m : FrameMode) : ¬ DetOn stage.rel m (EnvP m) := by
  intro hd
  obtain ⟨s₁, o₁, s₂, o₂, h₁, h₂, hne⟩ := pair_20_3_20_4
  have := hd (vLive, init 0) (.timeOut .thrower) .quiet s₁ o₁ true s₂ o₂ true
    ⟨.init 0, by decide, by decide⟩ (.core ⟨_, h₁⟩) (.core ⟨_, h₂⟩)
  exact hne (Prod.ext this.1 this.2)

/-- **L37 at module level**: the thrower has just released a pass (in the air), play live, a
time-out left: no Stoppages clause (20.3 needs possession, 20.4 none remaining). -/
theorem l37_noCore : NoCore { vLive with disc := .inAir false } (init 1) (.timeOut .thrower) .quiet :=
  noCore_iff.2 (by decide)

/-- **L6 / GAP-013 at module level**: injured (not by an opponent), no time-out left: the charge
has no clause (the decrement is undefined). ("Stay" has no clause either, but 19.1.2 does not offer
it: class QP6-option, not gap evidence.) -/
theorem l6_noCore :
    NoCore vStopped (sInj 0) (.playerChoice .chargeTO) .quiet ∧
    qp6Option (sInj 0) (.playerChoice .chargeTO) = false ∧
    NoCore vStopped (sInj 0) (.playerChoice .stay) .quiet ∧
    qp6Option (sInj 0) (.playerChoice .stay) = true :=
  ⟨noCore_iff.2 (by decide), by decide, noCore_iff.2 (by decide), by decide⟩

/-- **L27 (a) at module level**: a check-in with the choice pending or the chosen substitution not
made: `fact_checkedIn` has no clause. -/
theorem l27a_noCore :
    NoCore vStopped (sInj 1) (.check .defenderTouch true) (.checkedIn false) ∧
    NoCore vStopped (setStatus (sInj 1) .subChosen) (.check .defenderTouch true)
      (.checkedIn false) :=
  ⟨noCore_iff.2 (by decide), noCore_iff.2 (by decide)⟩

/-- **`r_20_4_held_incl`** (V1, L36): on the held-disc overlap the inclusion holds: `r_20_4`'s
guard with the disc held implies `r_20_3`'s. (`r_20_4`'s full guard is not included in
`r_20_3`'s: `r_20_4_not_incl`.) It feeds no precedence layer. -/
theorem r_20_4_held_incl {v : View} {s : Slice} {e : Event} (h : g_r_20_4 v s e = true)
    (hd : v.disc.isHeld = true) : g_r_20_3 v e = true := by
  simp only [g_r_20_4, g_r_20_3, Bool.and_eq_true, beq_iff_eq] at h ⊢
  exact ⟨h.1.1, hd⟩

/-- `r_20_4`'s guard is not included in `r_20_3`'s: the pass in the air (Definitions
"Thrower": "or the player who has just thrown the disc"). -/
theorem r_20_4_not_incl :
    g_r_20_4 { vLive with disc := .inAir false } (init 0) (.timeOut .thrower) = true ∧
    g_r_20_3 { vLive with disc := .inAir false } (.timeOut .thrower) = false := by decide

end UltimateLEAN.Play.Stop
