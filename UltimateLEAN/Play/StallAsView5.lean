import UltimateLEAN.Play.StallEnv

/-!
# StallCount's AS-view, P2 and P5 versions (DEC-021; DEFERRED-003 item 5)

DEC-021 widens StallCount's AS-view as a **new** definition, `asViewP5`, which also admits
`disc = inAir _` with `pivotRequired` (B12: a pass in dead play before the pivot; B24: a 13.2
turnover during a flight). The approved one stays as `asViewP2` (`Stall.assumeB` uses it). No
StallCount Core guard or effect changes. `reachableEnv_P2_P5`: every slice reachable under the
approved Assume is reachable under the widened one, so a P2 verdict stated over `ReachableEnv`
quantifies over a subset of the widened domain. The P2 module verdicts are **not** re-proved over
the widened domain in P5 Step B (escalated with DEFERRED-003 item 5, QUESTIONS.md); every
no-result that appears only on the widened views is a candidate (D2, D7).

This file contains no rules.
-/

namespace UltimateLEAN.Play.Stall

/-- The approved AS-view clause of `Assume_SC` (P2, with P3's T-S3). -/
def asViewP2 (v : View) : Bool :=
  !v.pivotRequired || v.disc.isHeld || v.disc.isOnGround || v.disc.isCaught || v.disc.isAwarded

/-- The widened AS-view clause (DEC-021): also `inAir _` with a pivot requirement. -/
def asViewP5 (v : View) : Bool := asViewP2 v || (v.pivotRequired && v.disc.isInAir)

theorem asViewP2_imp (v : View) (h : asViewP2 v = true) : asViewP5 v = true := by
  simp [asViewP5, h]

/-- `Assume_SC` with the widened AS-view (`assumeB` with `asViewP2` replaced by `asViewP5`). -/
def assumeBP5 (v : View) (e : Event) (i : Input) : Bool :=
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
  asViewP5 v &&
  (!v.retrievalWarned || v.pivotRequired) &&
  (!v.pivotAfterTurnover || !v.pivotRequired)

/-- The approved Assume implies the widened one. -/
theorem assumeB_P5 {v : View} {e : Event} {i : Input} (h : assumeB v e i = true) :
    assumeBP5 v e i = true := by
  simp only [assumeB, assumeBP5, asViewP5, asViewP2, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  exact ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, by simp [h6]⟩, h7⟩, h8⟩

/-- Slices reachable under the widened Assume. -/
inductive ReachableEnvP5 (m : FrameMode) : Slice → Prop
  | init : ReachableEnvP5 m init
  | step {s : Slice} {v : View} {e : Event} {i : Input} {s' : Slice} {c : Bool} :
      ReachableEnvP5 m s → assumeBP5 v e i = true → stage.Step m (v, s) e i s' () c →
      ReachableEnvP5 m s'

/-- **`reachableEnv_P2_P5`**: the approved env-reachable slices are among the widened ones. -/
theorem reachableEnv_P2_P5 {m : FrameMode} {s : Slice} (h : ReachableEnv m s) :
    ReachableEnvP5 m s := by
  induction h with
  | init => exact .init
  | step _ ha hs ih => exact .step ih (assumeB_P5 ha) hs

end UltimateLEAN.Play.Stall
