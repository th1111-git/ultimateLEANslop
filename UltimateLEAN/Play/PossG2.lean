import UltimateLEAN.Play.PossEnv
import UltimateLEAN.Play.CallsEnv

/-!
# Guarantee G2 (`view_assumeCalls`) as a kernel proof (DEFERRED-003 item 5, revisited in P4)

Possession's Assume (on its own slice, event and Calls' outcome) implies Calls' Assume on the
view Calls receives, provided A-goal ("a goal scored → the disc is not in the air") holds on that
view. In the P3 harness `goalScored` is always `false`; in the P4 harness it is Score's `goal`, and
A-goal is established on reachable states only with the `AfterGoal` layer on (proposal P4 §4.2:
Calls verdicts lifted through A-goal are conditional on the layer).
-/

namespace UltimateLEAN.Play.Possession

open Calls (CallsView)

set_option maxHeartbeats 2000000 in
/-- **G2** (`view_assumeCalls`). -/
theorem view_assumeCalls {s : Slice} {e : Event} {i : Calls.CallOutcome} {v : CallsView}
    (hd : v.disc = s.disc.view) (hgoal : v.goalScored = false ∨ v.disc.isInAir = false)
    (h : assumeB s e i = true) : Calls.assumeB v e = true := by
  have hg : (!v.goalScored || !v.disc.isInAir) = true := by
    rcases hgoal with h | h <;> simp [h]
  simp only [Calls.assumeB, hg, Bool.true_and, hd]
  simp only [assumeB, Bool.and_eq_true] at h
  obtain ⟨⟨-, h⟩, -⟩ := h
  rcases hs : s.disc with _ | p | f | ⟨c, f⟩ | p | p <;>
    (try cases c) <;> cases e <;> simp_all [DiscState.view, DiscState.isHeld, DiscState.isInAir,
      DiscState.isCaught, DiscState.isOnGround, DiscState.isLoose, Calls.DiscView.isHeld,
      Calls.DiscView.isInAir, Calls.DiscView.isCaught, Calls.DiscView.isOnGround,
      Calls.DiscView.isAwarded] <;>
    (try (rename_i t _ _ _; cases t <;> (try (rename_i k; cases k)) <;> simp_all))

end UltimateLEAN.Play.Possession
