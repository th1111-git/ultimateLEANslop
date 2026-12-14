import UltimateLEAN.Play.FieldStage
import UltimateLEAN.Play.StallEnv

/-!
# FieldLoc: Assume, Meaningless, env-reachable slices, module verdicts (proposal P4 §4.1, §5.1)

* `assumeB` (**Assume_Field**): AF-oc (Calls' outcome has a shape Calls can give,
  `Stall.ocShapeB`; Possession's signal has a cause exactly when it is a turnover, and a turnover
  only on `Stall.turnoverEvent₃`, Possession's G1 and DEC-011's `causeOf`); AF-phys (`discRolls`,
  `discContact` → on the ground; `fake` → held; `discOut` → in the air, on the ground or caught,
  never held, 11.3.3; `possessionEstablished` → caught; `pickUp` → loose). AF-view is free.
* `meaninglessB` (**Meaningless_Field**, its own class, never a gap).
* `ReachableEnv m s`: slices reachable from the two stand-in starts (`locStart`: the pull has
  landed in the central zone; `Loc.empty`: the pull is in the air) with free views and inputs
  satisfying `Assume_Field`.
* Module verdicts (env-reachable, non-meaningless inputs): total under `full`
  (`Loc.total_full`); not total under `coreOnly` / `alphabet`; not deterministic in any mode.

Every module-level failure is a candidate (D7): there is no global `start` until P5.
-/

namespace UltimateLEAN.Play.Field.Loc

open Possession (DiscState PosOut TCause)

/-- AF-oc, Possession's half: the cause is present exactly on a turnover, and a turnover is
signalled only on `Stall.turnoverEvent₃` (Possession's G1, `causeOf`). -/
def posOutShape (e : Event) (o : PosOut) : Bool :=
  (o.turnover == o.cause.isSome) && (!o.turnover || Stall.turnoverEvent₃ e)

/-- **`Assume_Field`** (proposal §4.1). -/
def assumeB (v : View) (e : Event) (i : Input) : Bool :=
  Stall.ocShapeB e i.1 && posOutShape e i.2 &&
  match e with
  | .discRolls _ | .discContact _ _ => v.disc.isOnGround
  | .fake => v.disc.isHeld
  | .discOut => v.disc.isInAir || v.disc.isOnGround || v.disc.isCaught
  | .possessionEstablished _ _ _ => v.disc.isCaught
  | .pickUp _ => v.disc.isLoose
  | _ => true

/-- The catcher's defending end zone, relative to the offence (the zones are relative to the
team in possession; a defender's defending end zone is the offence's attacking one). -/
def inCatchersDefendEZ (d : DiscState) (sp : Spot) : Bool :=
  let z := match sp with
    | .field z => z
    | .outside z => z
  match d with
  | .caught .defence _ => z == .attackEZ
  | .caught _ _ => z == .defendEZ
  | _ => false

/-- **`Meaningless_Field`** (proposal §4.1): a request with no altered contact by the
opposition; a turnover-location zone with none pending; a pivot dispute with no pivot location
to dispute; the 14.1.1 judgment `goalContacts = true` for a catcher who stops in their own
defending end zone (all their catch contacts cannot have been in their attacking end zone,
about 64 m away, 2.1); P5: `pointStarts` without `newPointDue` (`P5.meaninglessPointStarts`). -/
def meaninglessB (v : View) (s : Slice) (e : Event) : Bool :=
  match e with
  | .requestContactPoint g => s.altered != some g.other
  | .turnoverLocationIn _ => !pendingTL s
  | .pivotDispute => s.pivotLoc == .none || s.pivotLoc == .established
  | .possessionEstablished _ sp true => inCatchersDefendEZ v.disc sp
  | .pointStarts => !v.newPointDue
  | _ => false

/-! ## Starts (stand-ins for P5, DEFERRED-001) -/

/-- The pull has landed in the central zone (7.10: the pivot is where the disc stops). -/
def locStart : Slice := { empty with discZone := some .central, pull := .field, pivotLoc := .discStop }

/-! ## Env-reachable slices -/

inductive ReachableEnv (m : FrameMode) : Slice → Prop
  | start : ReachableEnv m locStart
  | startAir : ReachableEnv m empty
  | step {s : Slice} {v : View} {e : Event} {i : Input} {s' : Slice} {o : Unit} {c : Bool} :
      ReachableEnv m s → assumeB v e i = true → stage.Step m (v, s) e i s' o c →
      ReachableEnv m s'

def EnvP (m : FrameMode) (g : View × Slice) (e : Event) (i : Input) : Prop :=
  ReachableEnv m g.2 ∧ assumeB g.1 e i = true ∧ meaninglessB g.1 g.2 e = false

/-! ## Module verdicts -/

/-- A view with the untouched pull in the air. -/
def vPullAir : View :=
  { disc := .inAir (.pull false), pivotReq := .none, pcall := .none, acceptedTurnover := false,
    uncalledTurnover := false }

/-- A view with the disc held, no pivot requirement. -/
def vHeld : View := { vPullAir with disc := .held false }

/-- Possession's signal for a 13.1.3 out (B4 / 13.1.3: the untouched pull goes straight out). -/
def iOutStop : Input := (.quiet, ⟨true, some .stop⟩)

/-- **Not deterministic, under every frame mode** (module level; candidate F10, and the 7.12
options): the untouched pull goes straight out-of-bounds. Possession transfers (13.1.3), so
FieldLoc gets a turnover with cause `stop`: 7.12 gives the open options (`r_7_12_options`) and
13.7.1 + 13.8 the central-zone location nearest to where the disc went out (`r_13_8`). -/
theorem not_det (m : FrameMode) : ¬ DetOn stage.rel m (EnvP m) := by
  intro hd
  have h1 : stage.Step m (vPullAir, empty) .discOut iOutStop
      (withLoc vPullAir empty .discOut iOutStop .choice7_12 false) () true :=
    .core ⟨_, .r_7_12_options (by decide)⟩
  have h2 : stage.Step m (vPullAir, empty) .discOut iOutStop
      (withLoc vPullAir empty .discOut iOutStop .centralNearestOB false) () true :=
    .core ⟨_, .r_13_8 (by decide)⟩
  have := (hd _ _ _ _ _ _ _ _ _ ⟨.startAir, by decide, by decide⟩ h1 h2).1
  exact absurd this (by decide)

/-- **Not total under `coreOnly` / `alphabet`** (module level; class QP4-act): a fake while no
13.11 choice is pending. -/
theorem not_total {m : FrameMode} (hm : m ≠ .full) : ¬ TotalOn stage.rel m (EnvP m) := by
  intro ht
  obtain ⟨s, o, c, h⟩ := ht (vHeld, locStart) .fake (.quiet, ⟨false, none⟩)
    ⟨.start, by decide, by decide⟩
  change stage.Step m _ _ _ _ _ _ at h
  replace h := rules_iff.1 h
  cases m with
  | full => exact hm rfl
  | coreOnly =>
    have : candidates .coreOnly (vHeld, locStart) .fake (.quiet, ⟨false, none⟩) = [] := by decide
    rw [this] at h; exact List.not_mem_nil h
  | alphabet =>
    have : candidates .alphabet (vHeld, locStart) .fake (.quiet, ⟨false, none⟩) = [] := by decide
    rw [this] at h; exact List.not_mem_nil h

/-! ## Score module verdicts -/

end UltimateLEAN.Play.Field.Loc

namespace UltimateLEAN.Play.Field.Score

/-- At most one Score clause fires (P5: `r_14_1` and `r_4_5` fire on different events). -/
theorem not_both (v : View) (e : Event) (h : goal_14_1 v.disc e = true) : g_r_4_5 v e = false := by
  cases e <;> first | rfl | simp [goal_14_1] at h

theorem fire_cases (v : View) (sl : Slice) (e : Event) :
    fire v sl e = [] ∨ ∃ s', fire v sl e = [s'] := by
  unfold fire
  cases h1 : goal_14_1 v.disc e <;> cases h2 : g_r_4_5 v e <;> simp
  exact absurd (not_both v e h1) (by simp [h2])

/-- Every candidate of the Score stage has the same slice. -/
theorem cand_slice {m : FrameMode} {v : View} {sl : Slice} {e : Event} {x : Slice × Unit × Bool}
    (hx : x ∈ candidates m (v, sl) e) : x.1 = (fire v sl e).headD sl := by
  simp only [candidates] at hx
  rcases fire_cases v sl e with h | ⟨s', h⟩
  · rw [h] at hx ⊢
    simp only [List.map_nil, List.nil_append, List.mem_append] at hx
    rcases hx with hx | hx <;> (split at hx <;> simp_all)
  · rw [h] at hx ⊢
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.mem_append] at hx
    rcases hx with hx | hx | hx
    · simp [hx]
    · split at hx
      · rename_i hc
        exfalso
        have : alphabet e = true := by
          obtain ⟨c, hc'⟩ := (mem_fire (i := ((.quiet : Calls.CallOutcome), (⟨false, none⟩ :
            Possession.PosOut)))).1 (h ▸ List.mem_cons_self)
          exact core_alphabet hc'
        simp_all
      · simp at hx
    · split at hx
      · simp_all
      · simp at hx

/-- **Score is deterministic** in every mode (one clause; the frames apply only when it does not
fire). -/
theorem det (m : FrameMode) : DetOn stage.rel m (fun _ _ _ => True) := by
  intro g e i s₁ o₁ c₁ s₂ o₂ c₂ _ h₁ h₂
  replace h₁ := cand_slice (rules_iff.1 h₁)
  replace h₂ := cand_slice (rules_iff.1 h₂)
  exact ⟨h₁.trans h₂.symm, rfl⟩

/-- **Score is not total under `coreOnly` / `alphabet`** (QP4-noScore): a catch without the
14.1.1 judgment. -/
theorem not_total {m : FrameMode} (hm : m ≠ .full) :
    ¬ TotalOn stage.rel m (fun _ _ _ => True) := by
  intro ht
  obtain ⟨s, o, c, h⟩ := ht ({ disc := .caught .offence .pass }, ⟨none⟩)
    (.possessionEstablished true .rep false) (.quiet, ⟨false, none⟩) trivial
  change stage.Step m _ _ _ _ _ _ at h
  replace h := rules_iff.1 h
  cases m with
  | full => exact hm rfl
  | coreOnly => simp [candidates, fire, goal_14_1, g_r_4_5, FrameMode.alphabetOn,
      FrameMode.situationalOn] at h
  | alphabet => simp [candidates, fire, goal_14_1, g_r_4_5, alphabet, FrameMode.alphabetOn,
      FrameMode.situationalOn] at h

end UltimateLEAN.Play.Field.Score
