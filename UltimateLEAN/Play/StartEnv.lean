import UltimateLEAN.Play.StartStage
import UltimateLEAN.Play.StallEnv

/-!
# StartOfPlay: Assume, Meaningless, env-reachable slices, module verdicts (proposal P5 §4.1, §5.1)

* `assumeB` (**Assume_Start**): AS-oc (Calls' outcome has a shape Calls can give,
  `Stall.ocShapeB`); AS-phys (`signalReady _`, `pullReleased` only with the disc not in play).
* `meaninglessB` (**Meaningless_Start**, its own class, never a gap): `pointStarts` without
  `newPointDue` (the shared predicate `P5.meaninglessPointStarts`, `P5Defs.lean`).
* `ReachableEnv m s`: slices reachable from `init` with free views and inputs satisfying
  `Assume_Start`.
* Module verdicts: total under `full` (`total_full`); not total under `coreOnly` / `alphabet`
  (`not_total`: K3, the pull released before both signals); deterministic in every mode (`det`).
-/

namespace UltimateLEAN.Play.Start

/-- **`Assume_Start`**. -/
def assumeB (v : View) (e : Event) (i : Input) : Bool :=
  Stall.ocShapeB e i &&
  match e with
  | .signalReady _ | .pullReleased => v.disc == .notInPlay
  | _ => true

/-- **`Meaningless_Start`**: `pointStarts` without a goal to start after (4.4: the first point is
the global start). -/
def meaninglessB (v : View) (e : Event) : Bool :=
  match e with
  | .pointStarts => !v.newPointDue
  | _ => false

/-- Slices reachable from `init` with any view and input satisfying `Assume_Start`. -/
inductive ReachableEnv (m : FrameMode) : Slice → Prop
  | init : ReachableEnv m init
  | step {s : Slice} {v : View} {e : Event} {i : Input} {s' : Slice} {o : Unit} {c : Bool} :
      ReachableEnv m s → assumeB v e i = true → stage.Step m (v, s) e i s' o c →
      ReachableEnv m s'

def EnvP (m : FrameMode) (g : View × Slice) (e : Event) (i : Input) : Prop :=
  ReachableEnv m g.2 ∧ assumeB g.1 e i = true ∧ meaninglessB g.1 e = false

/-- The view before the pull: team `A` receives, nothing scored. -/
def vPre : View :=
  { disc := .notInPlay, offence := .A, pivotReq := .none, goal := none, newPointDue := false }

/-- **`not_total`** (K3): under `coreOnly` and `alphabet`, the pull released before both teams
have signalled readiness has no StartOfPlay result (7.2 "may be made only after"; no consequence
is stated). Under `full` the situational frame covers it. -/
theorem not_total {m : FrameMode} (hm : m ≠ .full) : ¬ TotalOn stage.rel m (EnvP m) := by
  intro ht
  obtain ⟨s, o, c, h⟩ := ht (vPre, init) .pullReleased .quiet ⟨.init, by decide, by decide⟩
  replace h := rules_iff.1 h
  cases m with
  | full => exact hm rfl
  | coreOnly =>
    have : candidates .coreOnly (vPre, init) .pullReleased .quiet = [] := by decide
    rw [this] at h; exact List.not_mem_nil h
  | alphabet =>
    have : candidates .alphabet (vPre, init) .pullReleased .quiet = [] := by decide
    rw [this] at h; exact List.not_mem_nil h

/-- **K4** (D2 coverage): `limitExceeded pullPrep` (7.1.1 "without unreasonable delay") is in the
alphabet and no clause fires on it, in any state. -/
theorem pullPrep_noCore (v : View) (s : Slice) (i : Input) :
    NoCore v s (.limitExceeded .pullPrep) i := by
  intro c s' h
  have := (core_iff.1 h)
  simp only [fire, Calls.guardIf_eq_some] at this
  have hk := guard_kind this.1
  cases c <;> simp [evKind, Clause.kind] at hk

/-- K4 under `alphabet`: no StartOfPlay result at all. -/
theorem pullPrep_noResult (v : View) (s : Slice) (i : Input) :
    candidates .alphabet (v, s) (.limitExceeded .pullPrep) i = [] := by
  have h := pullPrep_noCore v s i
  rw [noCore_iff] at h
  simp [candidates, h, alphabet, FrameMode.alphabetOn, FrameMode.situationalOn]

end UltimateLEAN.Play.Start
