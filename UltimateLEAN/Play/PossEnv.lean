import UltimateLEAN.Play.PossStage
import UltimateLEAN.Play.StallEnv

/-!
# Possession: Assume, Meaningless, env-reachable slices, module verdicts (proposal P3 §5, §6.1)

* `assumeB` (**Assume_Pos**): AP-oc (`Stall.ocShapeB`: the outcome has a shape Calls can give on
  the event; the edge `Guarantee_Calls ⇒ AP-oc` is `Stall.calls_outcome_shape`), AP-phys, AP-int.
  AP-view is free (StallCount's and P6's pre-state).
* `meaninglessB` (**Meaningless_Pos**, its own class, never a gap).
* `ReachableEnv m s`: slices reachable from the two stand-in starts (`posStart`, the pull has
  landed; `posStartAir`, the pull is in the air) with free views and inputs satisfying
  `Assume_Pos`.
* Module verdicts (env-reachable, non-meaningless inputs): total under `full`
  (`Possession.total_full`); not total under `coreOnly` / `alphabet`; not deterministic in any
  mode.

Every module-level failure is a candidate (D7): there is no global `start` until P5
(DEFERRED-001).
-/

namespace UltimateLEAN.Play.Possession

open Calls (CallOutcome)

/-! ## Assume_Pos -/

/-- **`Assume_Pos`** (proposal §5.1):
* AP-oc: `Stall.ocShapeB e i` (extended with the P3 events, on which Calls is quiet);
* AP-phys: `pass`, `intentionalDrop`, `handover`, `pivotEstablished` → held; `catchDisc` → in
  the air; `catchLost`, `possessionEstablished` → caught; `pickUp` → on the ground or awarded
  (DEC-004); `discDown` → in the air or caught (B19); `discOut` → in the air, on the ground, or
  caught (P4 touch T-P2, DEC-009: 11.4.2 "after an airborne catch, the receiver's first contact
  is out-of-bounds"; never held, 11.3.3);
  a call is well formed (A-wf); no 13.2.3 handover call while the disc is in the air: 13.2.3 "the
  disc is intentionally transferred from one offensive player to another" needs a player with the
  disc (P3 Step B round 1, G3 #2: a handover call with the pull in the air; a call after the
  receiver dropped the disc, `onGround` / `awarded`, stays admitted, round 2);
* AP-int: not `possessionEstablished false` from `caught defence` (P2's AS-int). -/
def assumeB (s : Slice) (e : Event) (i : Input) : Bool :=
  Stall.ocShapeB e i &&
  (match e with
    | .pass | .intentionalDrop _ | .handover | .pivotEstablished _ => s.disc.isHeld
    | .catchDisc _ => s.disc.isInAir
    | .catchLost | .possessionEstablished _ _ _ => s.disc.isCaught
    | .pickUp _ => s.disc.isLoose
    | .discDown _ => s.disc.isInAir || s.disc.isCaught
    | .discOut => s.disc.isInAir || s.disc.isOnGround || s.disc.isCaught
    | .call (.turnover .handover) _ a _ =>
      CallType.wfAgainst (.turnover .handover) a && !s.disc.isInAir
    | .call t _ a _ => t.wfAgainst a
    | .pullReleased => s.disc == .notInPlay
    | _ => true) &&
  !(match e, s.disc with
    | .possessionEstablished false _ _, .caught .defence _ => true
    | _, _ => false)

/-! ## Meaningless_Pos -/

/-- **`Meaningless_Pos`** (proposal §5.1): the offence giving a delay warning (8.5.2: "the
defence may give a warning"); a `pickUp true` (by the designated player) with nobody
designated; `unknowingContinuation` with no turnover to continue after (the event presupposes
one; A34-type reasoning). P5 (proposal §4.1): `pointStarts` without `newPointDue` (the view's
bit, passed as the last argument; the shared predicate `P5.meaninglessPointStarts`). -/
def meaninglessB (s : Slice) (e : Event) (newPointDue : Bool := false) : Bool :=
  match e with
  | .pointStarts => !newPointDue
  | .delayWarning .retrieval .offence | .delayWarning .preStall .offence => true
  | .pickUp true => !s.designated
  | .unknowingContinuation => !s.acceptedTurnover && !s.uncalledTurnover
  | _ => false

/-! ## Starts (stand-ins for P5, DEFERRED-001) -/

/-- The pull has landed: team `A` receives, the disc is on the ground, the pivot must be
established (8.1.2); the puller (team `B`) is the last thrower. -/
def posStart : Slice :=
  { offence := .A, disc := .onGround true, lastThrower := some .B, prevThrower := none,
    lastThrowLate := false, firstPossessor := false, pivotReq := .afterPull,
    pivotAfterTurnover := false, retrievalWarned := false, designated := false,
    checkRequired := false, acceptedTurnover := false, uncalledTurnover := false,
    pcall := .none, stalledPassCompleted := false }

/-- The pull is in the air, untouched (needed for 13.1.4 and DEC-001 R2). -/
def posStartAir : Slice := { posStart with disc := .inAir (.pull false), pivotReq := .none }

/-- **`posStart₅ r`** (P5, proposal §4.5): the real module start, team `r` receives the pull,
which has not been released (8.1.1). -/
def posStart₅ (r : Team) : Slice := freshPoint r

/-- `posStart₅` is `posStart` with the receiver, the disc not in play, no thrower and no pivot
requirement (proposal §4.5). -/
theorem posStart₅_eq (r : Team) :
    posStart₅ r =
      { posStart with
          offence := r
          disc := .notInPlay
          lastThrower := Option.none
          pivotReq := PivotReq.none } := by
  cases r <;> rfl

/-! ## Env-reachable slices -/

/-- Slices reachable from `posStart` or `posStartAir` under mode `m`, with any view and input
satisfying `Assume_Pos` at each step. -/
inductive ReachableEnv (m : FrameMode) : Slice → Prop
  | start : ReachableEnv m posStart
  | startAir : ReachableEnv m posStartAir
  | step {s : Slice} {v : View} {e : Event} {i : Input} {s' : Slice} {o : PosOut} {c : Bool} :
      ReachableEnv m s → assumeB s e i = true → stage.Step m (v, s) e i s' o c →
      ReachableEnv m s'

/-- The inputs of the module-level theorems. -/
def EnvP (m : FrameMode) (g : View × Slice) (e : Event) (i : Input) : Prop :=
  ReachableEnv m g.2 ∧ assumeB g.2 e i = true ∧ meaninglessB g.2 e g.1.newPointDue = false

/-- Run a path of (view, event, input, clause) steps from `s`, firing the named clause. -/
def runEnv : Slice → List (View × Event × Input × Clause) → Option Slice
  | s, [] => some s
  | s, (v, e, i, c) :: rest =>
      if assumeB s e i then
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
        exact ih (.step hs ha (.core ⟨⟨c, core_iff.2 hf⟩, rfl⟩)) h
      · cases h
    · cases h

/-! ## Module verdicts -/

/-- A live view: play clear, the count not at nine or ten. -/
def vLive : View :=
  { callsStatus := .clear, otherStoppage := false, countAt := .other, offenceAtCall := none,
    stallOutContested := false, fastClaimPending := false }

/-- After the pick-up of the landed pull (`def_pickUp`) and the pivot (`r_8_1_2_end`): team A
holds the disc in live play. -/
def sHeld : Slice :=
  { posStart with disc := .held true, firstPossessor := true, pivotReq := .none }

theorem reach_sHeld (m : FrameMode) : ReachableEnv m sHeld :=
  reachableEnv_of_run (path := [(vLive, .pickUp false, .quiet, .def_pickUp),
    (vLive, .pivotEstablished true, .quiet, .r_8_1_2_end)]) .start (by decide)

/-- Calls' outcome on a 13.2.3 "handover" turnover call by the defence (opens a stopping
slot). -/
def iHandover : Input := .made (.turnover true) (some .defence) true

/-- **Not deterministic, under every frame mode** (module level; candidate B3, E-P3-2): a
"handover" turnover call gives the transfer at the call (reading (a), `r_13_2_3`) and the
deferred snapshot (reading (b), `r_13_2_deferred`). -/
theorem not_det (m : FrameMode) : ¬ DetOn stage.rel m (EnvP m) := by
  intro hd
  let e : Event := .call (.turnover .handover) .marker false .plain
  have h1 : stage.Step m (vLive, sHeld) e iHandover (eff13_2 sHeld false)
      (out e sHeld (eff13_2 sHeld false)) true :=
    .core ⟨⟨_, .r_13_2_3 (by decide)⟩, rfl⟩
  have h2 : stage.Step m (vLive, sHeld) e iHandover (e_r_13_2_deferred sHeld e)
      (out e sHeld (e_r_13_2_deferred sHeld e)) true :=
    .core ⟨⟨_, .r_13_2_deferred (by decide)⟩, rfl⟩
  have := (hd _ _ _ _ _ _ _ _ _ ⟨reach_sHeld m, by decide, by decide⟩ h1 h2).1
  exact absurd this (by decide)

/-- **Not total under `coreOnly` / `alphabet`** (module level; class QP3-pivot): a second
pivot while nothing requires one. -/
theorem not_total {m : FrameMode} (hm : m ≠ .full) : ¬ TotalOn stage.rel m (EnvP m) := by
  intro ht
  obtain ⟨s, o, c, h⟩ := ht (vLive, sHeld) (.pivotEstablished true) .quiet
    ⟨reach_sHeld m, by decide, by decide⟩
  change stage.Step m _ _ _ _ _ _ at h
  rw [rules_iff] at h
  cases m with
  | full => exact hm rfl
  | coreOnly =>
    have : candidates .coreOnly (vLive, sHeld) (.pivotEstablished true) .quiet = [] := by decide
    rw [this] at h; exact List.not_mem_nil h
  | alphabet =>
    have : candidates .alphabet (vLive, sHeld) (.pivotEstablished true) .quiet = [] := by decide
    rw [this] at h; exact List.not_mem_nil h

end UltimateLEAN.Play.Possession
