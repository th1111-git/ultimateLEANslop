import UltimateLEAN.Precedence

/-!
# Robustness of the GAP-006 precedence verdict to the event encoding

Precedence by specificity depends only on the two clauses' guards, and both guards depend only
on the event. So it is enough to compare the guards of 9.4 and 19.3.1 under two encodings.

**Encoding A (main model).** Substitution is a flag on a marker change:
`markerSwitch (bySubstitution : Bool)`. 9.4 applies to every `markerSwitch _`; 19.3.1 to
`markerSwitch true`. 19.3.1's guard is strictly inside 9.4's (`r_19_3_1_inside_r_9_4`), so
SpecificEncoding resolves GAP-006 in favour of 19.3.1 (`gap006_TSE`).

**Encoding B (this file).** Substitution is its own event, for any role, matching 19.3.1's
own scope: "Substitute players take on the full state (location, possession, stall count etc)
of the player they are substituting". 9.4 applies whenever "a different player becomes the
marker": a plain marker change, or the marker being substituted.
-/

namespace UltimateLEAN.Robustness

inductive Role
  | marker
  | thrower
  | other
  deriving DecidableEq, Repr

inductive EventB
  /-- A different defender takes over as marker (no substitution). -/
  | markerSwitch
  /-- A player in `role` is substituted (19.3). -/
  | substitute (role : Role)
  deriving DecidableEq, Repr

/-- 9.4: "a different player becomes the marker". -/
def appl_9_4 : EventB → Bool
  | .markerSwitch => true
  | .substitute .marker => true
  | .substitute _ => false

/-- 19.3.1: "Substitute players take on the full state ...". -/
def appl_19_3_1 : EventB → Bool
  | .markerSwitch => false
  | .substitute _ => true

def allEventsB : List EventB :=
  [.markerSwitch, .substitute .marker, .substitute .thrower, .substitute .other]

theorem mem_allEventsB (e : EventB) : e ∈ allEventsB := by
  cases e with
  | markerSwitch => simp [allEventsB]
  | substitute r => cases r <;> simp [allEventsB]

/-- Strict guard inclusion in encoding B (the condition for a Specific* precedence pair). -/
def StrictlyInsideB (hi lo : EventB → Bool) : Prop :=
  (∀ e, hi e = true → lo e = true) ∧ ∃ e, lo e = true ∧ hi e = false

/-- The two clauses still overlap (a substituted marker), and give different results there:
9.4 restarts at one, 19.3.1 keeps the count. -/
theorem overlapB : appl_9_4 (.substitute .marker) = true ∧
    appl_19_3_1 (.substitute .marker) = true := ⟨rfl, rfl⟩

/-- Neither guard contains the other: a substituted thrower is 19.3.1 but not 9.4; a plain
marker change is 9.4 but not 19.3.1. -/
theorem incomparableB :
    ¬ StrictlyInsideB appl_19_3_1 appl_9_4 ∧ ¬ StrictlyInsideB appl_9_4 appl_19_3_1 := by
  refine ⟨fun ⟨h, _⟩ => ?_, fun ⟨h, _⟩ => ?_⟩
  · exact absurd (h (.substitute .thrower) rfl) (by decide)
  · exact absurd (h .markerSwitch rfl) (by decide)

/-- Verdict in encoding B: no layer contains the pair. SpecificText / SpecificEncoding admit a
pair only with a proof of strict inclusion (`specText_sound`, `specEnc_sound`), which
`incomparableB` rules out in both directions, and Textual has no sentence ranking 9.4 and
19.3.1. So GAP-006 stands under every configuration in encoding B. -/
theorem gap006_verdict_changes :
    -- encoding A: resolved under full precedence
    resolvedCands cTSE false sInjured (.markerSwitch true) = [sInjured] ∧
    -- encoding B: no strict inclusion either way, so no Specific* pair is admissible
    (¬ StrictlyInsideB appl_19_3_1 appl_9_4 ∧ ¬ StrictlyInsideB appl_9_4 appl_19_3_1) :=
  ⟨gap006_TSE, incomparableB⟩

end UltimateLEAN.Robustness
