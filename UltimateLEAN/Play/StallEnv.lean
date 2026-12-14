import UltimateLEAN.Play.PlayGaps

/-!
# StallCount: Assume, Meaningless, env-reachable slices, module verdicts, coverage
(proposal P2 §5, §6.1)

* `assumeB` (**Assume_SC**): AS-oc (the outcome has a shape Calls can give on the event;
  `calls_outcome_shape` proves the edge `Guarantee_Calls ⇒ AS-oc`), AS-turn, AS-int, AS-to and
  AS-view.
* `meaninglessB` (**Meaningless_SC**): `utter` at "ten", `claimFastCount` without a pending
  stall-out or without possession, `timeOutEnds` without a time-out snapshot, a resolution
  with no snapshot.
* `ReachableEnv m s`: slices reachable from `init` with free views and inputs satisfying
  `Assume_SC`.
* Module verdicts (env-reachable, non-meaningless inputs): total under `full`
  (`Stall.total_full`); not total under `coreOnly` / `alphabet`; not deterministic in any
  mode.
* **Coverage** (D2) on the composite: every new event is handled by a StallCount Core clause
  in a state reachable from `start₂`, except `pivotEstablished false` (S11) and
  `timeOut r` for `r ≠ thrower` (20.2 / 20.3, P5 / P6), which no Core clause of Calls or
  StallCount handles in any state.

In P2 every module-level failure is a candidate (D7); the carried gaps of `PlayGaps.lean` are
the ones with harness witnesses.
-/

namespace UltimateLEAN.Play.Stall

open UltimateLEAN (StallCount nextUtter? maxN? minusOne?)
open Calls (CallOutcome DiscView)

/-! ## Assume_SC -/

/-- AS-oc: the shape of Calls' outcome on an event. -/
def ocShapeB : Event → CallOutcome → Bool
  | _, .quiet => true
  /- P6 touch (DEC-036): a non-call stop attempt opens a slot (`made attempt`). -/
  | .timeOut _, o | .equipmentFix _, o =>
    match o with
    | .made .attempt _ true => true
    | _ => false
  | .call .., o | .discuss, o =>
    match o with
    | .made .. | .continues | .possessionResult _ => true
    | _ => false
  | .respond .contest, o =>
    match o with
    | .contestOpened .. => true
    | _ => false
  | .respond _, o | .playOn, o =>
    match o with
    | .resolved .. => true
    | _ => false
  | .claimAffected, o =>
    match o with
    | .directive _ => true
    | _ => false
  | .check .., o =>
    match o with
    | .checkedIn _ => true
    | _ => false
  | .pass, o =>
    match o with
    | .continues => true
    | _ => false
  | .possessionEstablished _ _ _, o | .pickUp _, o | .discDown _, o =>
    match o with
    | .possessionResult _ | .continuationEnded .. => true
    | _ => false
  | _, _ => false

/-- **`calls_outcome_shape`**: every Calls step (any mode) satisfies AS-oc, so the edge
`Guarantee_Calls ⇒ AS-oc` is a theorem. -/
theorem calls_outcome_shape {m : FrameMode} {v : Calls.CallsView} {s : Calls.CallsSlice}
    {e : Event} {s' : Calls.CallsSlice} {o : CallOutcome} {c : Bool}
    (h : Calls.stage.Step m (v, s) e () s' o c) : ocShapeB e o = true := by
  rcases Calls.step_cases h with ⟨-, cl, hc⟩ | ⟨-, -, rfl, -⟩
  · cases hc <;> first
      | rfl
      | (simp [ocShapeB, Calls.resolvedOut]; done)
      | (cases e <;> simp_all (config := { decide := true }) [ocShapeB,
          Calls.establishingTeam, Calls.incompletePass, Event.endsInjuryContinuation,
          Calls.attemptCaller])
  · simp [ocShapeB]

/-- The disc caught by the defence (an interception). -/
def caughtByDefence : DiscView → Bool
  | .caught .defence _ => true
  | _ => false

/-- A resolution of a turnover-kind call. -/
def turnoverResolution : CallOutcome → Bool
  | .resolved (.turnover _) .. => true
  | _ => false

/-- **`Assume_SC`** (proposal §5):
* AS-oc: `ocShapeB`;
* AS-turn (P3 touch T-S3): the turnover signal only on the events of `turnoverEvent₃`
  (Possession's G1), and on `possessionEstablished` only with the disc caught by the defence.
  (P2's AS-turn allowed `discDown`, `possessionEstablished` after an interception, and a
  response other than "Contest" resolving a turnover-kind call; it is kept as `asTurnP2` for
  `stall_P2inputs_unchanged`.)
* AS-int: not `possessionEstablished false` after an interception (Definitions, "Defensive
  player": the old marker is now an offensive player);
* AS-to: the time-out signal only on `timeOut`;
* AS-view: the physical preconditions of `Assume_Calls` that the view can express (pass →
  held, possession → caught, pick-up → on the ground or awarded (T-S3, DEC-004), disc down →
  in the air or caught, A-wf), and `pivotRequired → disc ∈ {held, onGround, caught, awarded}`
  (T-S3: P2 had `{held, onGround}`; `caught` arises after 13.1.1 from a defender's catch,
  `awarded` after DEC-004), `retrievalWarned → pivotRequired`,
  `pivotAfterTurnover → ¬ pivotRequired`. -/
def assumeB (v : View) (e : Event) (i : Input) : Bool :=
  let oc := i.1.2
  let sig := i.2
  ocShapeB e oc &&
  (!sig.turnover ||
    (turnoverEvent₃ e &&
      match e with
      | .possessionEstablished _ _ _ => caughtByDefence v.disc
      | _ => true)) &&
  !((match e with
     | .possessionEstablished false _ _ => true
     | _ => false) && caughtByDefence v.disc) &&
  (!sig.timeOutAvailable || match e with | .timeOut _ => true | _ => false) &&
  (match e with
    | .pass => v.disc.isHeld
    | .possessionEstablished _ _ _ => v.disc.isCaught
    | .pickUp _ => v.disc.isOnGround || v.disc.isAwarded
    | .discDown _ => v.disc.isInAir || v.disc.isCaught
    | .call t _ a _ => t.wfAgainst a
    | _ => true) &&
  (!v.pivotRequired || v.disc.isHeld || v.disc.isOnGround || v.disc.isCaught ||
    v.disc.isAwarded) &&
  (!v.retrievalWarned || v.pivotRequired) &&
  (!v.pivotAfterTurnover || !v.pivotRequired)

/-! ## P2 regression for the T-S2 touch (proposal P3 §7.2) -/

/-- P2's AS-turn (before T-S3): the turnover signal only on `discDown`, on
`possessionEstablished` with the disc caught by the defence, or on a response other than
"Contest" resolving a turnover-kind call. -/
def asTurnP2 (v : View) (e : Event) (i : Input) : Bool :=
  !i.2.turnover ||
    match e with
    | .discDown _ => true
    | .possessionEstablished _ _ _ => caughtByDefence v.disc
    | .respond r => r != .contest && turnoverResolution i.1.2
    | _ => false

/-- P2's `fact_callMade` (before T-S2). -/
def fire_fact_callMade_P2 (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  Calls.guardIf (isCallEvent e && opensCall i.1.2)
    { s with pending := some (snapshot v s (StallClass.ofEvent e)) }

/-- P2's `r_9_4_turnover` (before T-S1 / T-S2). -/
def fire_r_9_4_turnover_P2 (_ : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  Calls.guardIf (turnoverEvent e && i.2.turnover) (restartCount s 1)

/-- **`stall_P2inputs_unchanged`** (T-S2 check): on every input allowed by P2's AS-turn, the two
touched clauses `fact_callMade` and `r_9_4_turnover` give exactly their P2 results. Every other
StallCount clause is unchanged by P3, so the whole StallCount Core step is unchanged on those
inputs. -/
theorem stall_P2inputs_unchanged (v : View) (s : Slice) (e : Event) (i : Input)
    (h : asTurnP2 v e i = true) :
    fire .fact_callMade v s e i = fire_fact_callMade_P2 v s e i ∧
      fire .r_9_4_turnover v s e i = fire_r_9_4_turnover_P2 v s e i := by
  obtain ⟨⟨u, oc⟩, ⟨t, ta⟩⟩ := i
  cases t
  · simp [fire, fire_fact_callMade, fire_fact_callMade_P2, fire_r_9_4_turnover,
      fire_r_9_4_turnover_P2, Calls.guardIf]
  · simp only [asTurnP2, Bool.not_true, Bool.false_or] at h
    cases e <;> simp_all [fire, fire_fact_callMade, fire_fact_callMade_P2, fire_r_9_4_turnover,
      fire_r_9_4_turnover_P2, turnoverEvent, turnoverEvent₃, isCallEvent, isResolveEvent,
      turnoverResult, Calls.guardIf]

/-! ## Meaningless_SC -/

/-- **`Meaningless_SC`** (its own class, never a gap). -/
def meaninglessB (v : View) (s : Slice) (e : Event) (i : Input) : Bool :=
  match e with
  | .utter => s.count == .uttered 10
  | .claimFastCount => !(s.pending.any (·.cls == .stallOut)) || !v.disc.isHeld
  | .timeOutEnds => !(s.pending.any (·.cls == .timeOut))
  | .pointStarts => !v.newPointDue
  | _ => (resolvedOf e i).isSome && s.pending.isNone

/-- No Core clause fires on a meaningless input except those that need no snapshot
(9.5.4, 17.6.1.3, 18.2.5.2 and 9.4 on a resolution), which is checked by the search; for
`utter` at "ten", `claimFastCount` and `timeOutEnds` no clause fires at all.
P3 regression (T-S1): `utter` is a turnover event since P3 (13.2.2 reading (a0)), so on `utter`
at "ten" with a turnover signal `r_9_4_turnover` fires; the lemma now assumes no turnover
signal. Possession never sends one there (`r_13_2_2_atTen` needs the count at nine). -/
theorem meaningless_utter_noCore {v : View} {s : Slice} {i : Input}
    (h : s.count = .uttered 10) (ht : i.2.turnover = false) : NoCore v s .utter i := by
  intro c s' hc
  cases hc <;> simp_all (config := { decide := true }) [nextUtter?, resolvedOf, g_r_4_5,
    g_r_7_5_1, g_r_7_5_1_check]

/-! ## Env-reachable slices -/

/-- Slices reachable from `init` under mode `m`, with any view and input satisfying
`Assume_SC` at each step. -/
inductive ReachableEnv (m : FrameMode) : Slice → Prop
  | init : ReachableEnv m init
  | step {s : Slice} {v : View} {e : Event} {i : Input} {s' : Slice} {c : Bool} :
      ReachableEnv m s → assumeB v e i = true → stage.Step m (v, s) e i s' () c →
      ReachableEnv m s'

/-- Frames only add self-loops, so every frame mode reaches the same slices. -/
theorem reachableEnv_iff {m : FrameMode} {s : Slice} :
    ReachableEnv m s ↔ ReachableEnv .coreOnly s := by
  constructor
  · intro h
    induction h with
    | init => exact .init
    | step _ ha hs ih =>
      rcases step_cases hs with ⟨rfl, cl, hc⟩ | ⟨rfl, rfl, -⟩
      · exact .step ih ha (.core ⟨cl, hc⟩)
      · exact ih
  · intro h
    induction h with
    | init => exact .init
    | step _ ha hs ih =>
      exact .step ih ha (Stage.step_mono (m := .coreOnly) (m' := m)
        (by cases m <;> simp [FrameMode.le, FrameMode.rank]) hs)

/-- The inputs of the module-level theorems. -/
def EnvP (m : FrameMode) (g : View × Slice) (e : Event) (i : Input) : Prop :=
  ReachableEnv m g.2 ∧ assumeB g.1 e i = true ∧ meaninglessB g.1 g.2 e i = false

/-- Run a path of (view, event, input, clause) steps from `s`, firing the named clause. -/
def runEnv : Slice → List (View × Event × Input × Clause) → Option Slice
  | s, [] => some s
  | s, (v, e, i, c) :: rest =>
      if assumeB v e i then
        match fire c v s e i with
        | some s' => runEnv s' rest
        | none => none
      else none

theorem reachableEnv_of_run {m : FrameMode} {s t : Slice}
    {path : List (View × Event × Input × Clause)} (hs : ReachableEnv m s)
    (h : runEnv s path = some t) : ReachableEnv m t := by
  induction path generalizing s with
  | nil => simp only [runEnv, Option.some.injEq] at h; subst h; exact hs
  | cons x rest ih =>
    obtain ⟨v, e, i, c⟩ := x
    simp only [runEnv] at h
    split at h
    · rename_i ha
      split at h
      · rename_i s' hf
        exact ih (.step hs ha (.core ⟨c, fire_core hf⟩)) h
      · cases h
    · cases h

/-! ## Module verdicts -/

/-- A live view: team `A` on offence holding the disc, play clear. -/
def vLive : View :=
  { callsStatus := .clear, disc := .held false, offence := .A, pivotRequired := false,
    retrievalWarned := false, pivotAfterTurnover := false, otherStoppage := false,
    injuryChargedTO := false, markerSwitchedInTO := false }

/-- The quiet input. -/
def iq : Input := (((), .quiet), .none)

/-- After "Stalling one" (from `init`, live). -/
def sOne : Slice := { init with count := .uttered 1 }

theorem reach_sOne (m : FrameMode) : ReachableEnv m sOne :=
  reachableEnv_of_run (path := [(vLive, .utter, iq, .r_9_1)]) .init (by decide)

/-- **Not deterministic, under every frame mode** (module level; GAP-006 shape): after
"one", `substitute marker` gives "one" (9.4) and "Stalling one" said (19.3.1). -/
theorem not_det (m : FrameMode) : ¬ DetOn stage.rel m (EnvP m) := by
  intro hd
  have h1 : stage.Step m (vLive, sOne) (.substitute .marker false) iq
      (restartCount sOne 1) () true := .core ⟨_, .r_9_4_sub _⟩
  have h2 : stage.Step m (vLive, sOne) (.substitute .marker false) iq sOne () true :=
    .core ⟨_, .r_19_3_1 _ _⟩
  have := (hd _ _ _ _ _ _ _ _ _ ⟨reach_sOne m, by decide, by decide⟩ h1 h2).1
  exact absurd this (by decide)

/-- The disc caught by a receiver (team `A`). -/
def vCaught : View := { vLive with disc := .caught .offence false }

/-- **Not total under `coreOnly` / `alphabet`** (module level; GAP-002 shape: a completed
pass, same marker). -/
theorem not_total {m : FrameMode} (hm : m ≠ .full) : ¬ TotalOn stage.rel m (EnvP m) := by
  intro ht
  obtain ⟨s, o, c, h⟩ := ht (vCaught, init) (.possessionEstablished false .rep false) iq
    ⟨.init, by decide, by decide⟩
  change stage.Step m _ _ _ _ _ _ at h
  rw [rules_iff] at h
  cases m with
  | full => exact hm rfl
  | coreOnly =>
    have : candidates .coreOnly (vCaught, init) (.possessionEstablished false .rep false) iq = [] := by decide
    rw [this] at h; exact List.not_mem_nil h
  | alphabet =>
    have : candidates .alphabet (vCaught, init) (.possessionEstablished false .rep false) iq = [] := by decide
    rw [this] at h; exact List.not_mem_nil h

end UltimateLEAN.Play.Stall

namespace UltimateLEAN.Play.P2

/-! ## Coverage of the new events (D2), on the composite from `start₂` -/

/-- Executable check: after `path`, some composite result of `e` fires a Core clause. -/
def coveredB (path : List (E2 × Nat)) (e : Event) : Bool :=
  match runPath2 .full start₂ path with
  | some g => (cands2C .full g (.inl e)).any (·.2)
  | none => false

theorem covered_of {path : List (E2 × Nat)} {e : Event} (h : coveredB path e = true) :
    Covered pipeline pack .full start₂ (.inl e) := by
  unfold coveredB at h
  split at h
  · rename_i g hg
    obtain ⟨⟨g', c⟩, hm, hc⟩ := List.any_eq_true.1 h
    simp only at hc
    subst hc
    exact covered_of_steps (steps_of_run hg) (step2C_iff.2 hm)
  · cases h

/-- The events no Core clause of Calls or StallCount handles, in any state (D2 findings):
`pivotEstablished false` (S11, P3: travel 18.2.4.1) and a time-out called by anyone but the
thrower (20.2 before the pull, P5 / P6; after the pull 20.3 allows only the thrower). -/
def uncoveredP2 : List Event :=
  [.pivotEstablished false, .timeOut .marker, .timeOut .receiver, .timeOut .otherDefender]

/-- P5 regression: `pivotEstablished _` is handled by `Stall.r_7_5_1` when StartOfPlay waits for
the 7.5.1 pivot (`fsAwaitPivot`, never set in the P2–P4 harnesses), so the statement is now
restricted to those views. -/
theorem uncoveredP2_stall (e : Event) (he : e ∈ uncoveredP2) (c : Stall.Clause) (v : Stall.View)
    (s : Stall.Slice) (i : Stall.Input) (s' : Stall.Slice) (hv : v.fsAwaitPivot = false) :
    ¬ Stall.Core c v s e i s' := by
  simp only [uncoveredP2, List.mem_cons, List.not_mem_nil, or_false] at he
  intro h
  rcases he with rfl | rfl | rfl | rfl <;> cases h <;>
    simp_all [Stall.turnoverEvent₃, Stall.isResolveEvent, Stall.isCallEvent, Stall.resolvedOf,
      Stall.g_r_4_5, Stall.g_r_7_5_1, Stall.g_r_7_5_1_check]

/-- P6 touch (DEC-036): with play not live (`v.live = false`, as in every P2–P5 harness) Calls
has no clause on these events; in live play the time-outs are 16.1 attempts
(`Calls.Core.r_16_1_attempt_noCall`). -/
theorem uncoveredP2_calls (e : Event) (he : e ∈ uncoveredP2) (c : Calls.Clause)
    (v : Calls.CallsView) (s s' : Calls.CallsSlice) (o : Calls.CallOutcome)
    (hl : v.live = false) :
    ¬ Calls.Core c v s e s' o := by
  simp only [uncoveredP2, List.mem_cons, List.not_mem_nil, or_false] at he
  intro h
  rcases he with rfl | rfl | rfl | rfl
  · have := Calls.core_alphabet h
    simp [Calls.alphabet] at this
  all_goals (cases h <;> simp_all [Calls.establishingTeam, Calls.incompletePass,
    Event.endsInjuryContinuation])

/-- **Coverage of the P2 events**: every event added in P2 (and `possessionEstablished b`),
except `uncoveredP2`, is handled by a Core clause in a state reachable from `start₂` under
`full`. -/
theorem coverage_P2 :
    Covered pipeline pack .full start₂ (.inl .utter) ∧
    Covered pipeline pack .full start₂ (.inl .markerLeaves) ∧
    Covered pipeline pack .full start₂ (.inl .markerReturns) ∧
    Covered pipeline pack .full start₂ (.inl .markerSwitch) ∧
    (∀ r, Covered pipeline pack .full start₂ (.inl (.substitute r false))) ∧
    (∀ b, Covered pipeline pack .full start₂ (.inl (.positioning b))) ∧
    Covered pipeline pack .full start₂ (.inl (.pivotEstablished true)) ∧
    Covered pipeline pack .full start₂ (.inl .claimFastCount) ∧
    Covered pipeline pack .full start₂ (.inl (.timeOut .thrower)) ∧
    Covered pipeline pack .full start₂ (.inl .timeOutEnds) ∧
    (∀ b, Covered pipeline pack .full start₂ (.inl (.possessionEstablished b .rep false))) := by
  refine ⟨covered_of (path := base) (by decide), covered_of (path := []) (by decide),
    covered_of (path := []) (by decide), covered_of (path := []) (by decide),
    fun r => ?_, fun b => ?_,
    covered_of (path := counted 1 ++ [ev travelByMarker, ev (.respond .accept)]) (by decide),
    covered_of (path := p007) (by decide), covered_of (path := counted 1) (by decide),
    covered_of (path := counted 1 ++ [ev (.timeOut .thrower)]) (by decide), fun b => ?_⟩
  · cases r <;> exact covered_of (path := []) (by decide)
  · cases b <;> exact covered_of (path := []) (by decide)
  · cases b
    · -- an interception: the defence catches a pass (9.4 after a turnover)
      exact covered_of (path := counted 1 ++ [ev .pass, (.inr (.catch .defence), 0)]) (by decide)
    · exact covered_of (path := counted 1 ++ [ev .pass, (.inr (.catch .offence), 0)]) (by decide)

end UltimateLEAN.Play.P2
