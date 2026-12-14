import UltimateLEAN.Play.P6Harness

/-!
# P6: per-module diagnostics on the global model (for the witnesses, proposal P6 §6)

For a global state `g` and an event `e`, the inputs each module receives on the global step
(`full`, the `TOAccounting` setting `ta`), and the Core clauses that fire. Every witness is a
path from `start₆` (`reach_wit6`) and a `decide`-checked property of these lists at the end
state; failures are restated on the module's own candidates (never on a projection).
-/

namespace UltimateLEAN.Play.P6

open Calls (CallOutcome)

set_option maxRecDepth 100000

/-- Calls' outcomes on the step. -/
def outcomes (g : G6) (e : Event) : List CallOutcome :=
  (callsC .full g e).map fun (_, oc, _) => oc

/-- Stoppages' Core clauses, per Calls outcome. -/
def stopClauses (g : G6) (e : Event) : List (List Stop.Clause) :=
  (outcomes g e).map fun oc => Stop.clauses (stview g) g.stop e oc

/-- Stoppages has no result under `alphabet` for every Calls outcome. -/
def stopNoResB (g : G6) (e : Event) : Bool :=
  !(outcomes g e).isEmpty &&
    (outcomes g e).all fun oc => (Stop.candidates .alphabet (stview g, g.stop) e oc).isEmpty

/-- Stoppages gives two different results for some Calls outcome. -/
def stopTwoB (g : G6) (e : Event) : Bool :=
  (outcomes g e).any fun oc =>
    let rs := Stop.candidates .alphabet (stview g, g.stop) e oc
    rs.any fun a => rs.any fun b => (a.1, a.2.1) != (b.1, b.2.1)

/-- Possession's Core clauses, per Calls outcome. -/
def posClauses (g : G6) (e : Event) : List (List Possession.Clause) :=
  (outcomes g e).map fun oc => (Possession.coreCandidates (pview g) g.pos e oc).map (·.1)

def posNoResB (g : G6) (e : Event) : Bool :=
  !(outcomes g e).isEmpty &&
    (outcomes g e).all fun oc => (Possession.candidates .alphabet (pview g, g.pos) e oc).isEmpty

/-- The StallCount inputs produced on the step (`full`, layer `ta`). -/
def stallInputs (ta : Bool) (g : G6) (e : Event) : List Stall.Input :=
  (callsC .full g e).flatMap fun (_, oc, _) =>
    (stopC ta .full g e oc).flatMap fun (_, gr, _) =>
      (posC .full g e oc).map fun (_, po, _) => (((), oc), ⟨po.turnover, gr⟩)

def stallClauses (ta : Bool) (g : G6) (e : Event) : List (List Stall.Clause) :=
  (stallInputs ta g e).map fun i => (Stall.coreCandidates (sview g) g.stall e i).map (·.1)

/-- StallCount has no result under `alphabet` for some produced input. -/
def stallSomeNoResB (ta : Bool) (g : G6) (e : Event) : Bool :=
  (stallInputs ta g e).any fun i => (Stall.candidates .alphabet (sview g, g.stall) e i).isEmpty

/-- StallCount has no result under `alphabet` for every produced input (and there is one). -/
def stallNoResB (g : G6) (e : Event) : Bool :=
  !(stallInputs true g e).isEmpty &&
    (stallInputs true g e).all fun i => (Stall.candidates .alphabet (sview g, g.stall) e i).isEmpty

/-- StallCount gives two different results on some produced input. -/
def stallTwoB (g : G6) (e : Event) : Bool :=
  (stallInputs true g e).any fun i =>
    let rs := Stall.candidates .alphabet (sview g, g.stall) e i
    rs.any fun a => rs.any fun b => a.1 != b.1

/-- StartOfPlay's no-result under `alphabet` for every Calls outcome. -/
def startNoResB (g : G6) (e : Event) : Bool :=
  !(outcomes g e).isEmpty &&
    (outcomes g e).all fun oc => (Start.candidates .alphabet (spview g, g.sop) e oc).isEmpty

/-- DEC-036 touch: Calls' non-call 16.1 attempt clause fires on `e`. -/
def callsAttemptB (g : G6) (e : Event) : Bool :=
  (Calls.fire .r_16_1_attempt_noCall (cview g) g.calls e).isSome

/-- Calls has no result under `alphabet`. -/
def callsNoResB (g : G6) (e : Event) : Bool := (Calls.candidates .alphabet (cview g, g.calls) e).isEmpty

/-- **QP1-noAttempt** (named Calls situational class, DEC-036 touch, review round 2 B4): exactly a
`timeOut _` / `equipmentFix _` with play not live (16.1's attempt clause needs live play). The other
Calls no-result on these events, live play with the slot occupied, is the existing one-slot class
A21 (Q5, artefact). -/
def qp1NoAttempt (g : G6) (e : Event) : Bool := Calls.isAttemptEvent e && !(cview g).live

/-- The A21 case for an attempt event: live play, the slot occupied. -/
def a21Attempt (g : G6) (e : Event) : Bool :=
  Calls.isAttemptEvent e && (cview g).live && g.calls.slot.isSome

/-- **QP6-attempt** (named Stoppages situational class, DEC-036 touch): Stoppages has no result on a
time-out or "equipment" attempt that Calls handles as a 16.1 attempt (play stops; 15.9 on
`respond incorrect`). -/
def qp6Attempt (g : G6) (e : Event) : Bool := callsAttemptB g e && stopNoResB g e

/-- No global successor under mode `m`. -/
def noSuccB (ag ta : Bool) (m : FrameMode) (g : G6) (e : Event) : Bool := (cands6 ag ta m g e).isEmpty

/-- Two different global successors under mode `m`. -/
def twoSuccB (ag ta : Bool) (m : FrameMode) (g : G6) (e : Event) : Bool :=
  let rs := cands6 ag ta m g e
  rs.any fun a => rs.any fun b => a != b

/-- Some Core clause of some module fires on the global step. -/
def coreFiresB (ta : Bool) (g : G6) (e : Event) : Bool := (cands6C ta .full g e).any (·.2)

theorem noSucc_of {ag ta : Bool} {m : FrameMode} {g : G6} {e : Event}
    (h : noSuccB ag ta m g e = true) : NoSuccessor (Step6 ag ta m) g e := by
  intro g' hs
  have := step6_iff.1 hs
  simp only [noSuccB, List.isEmpty_iff] at h
  rw [h] at this
  exact List.not_mem_nil this

theorem twoSucc_of {ag ta : Bool} {m : FrameMode} {g : G6} {e : Event}
    (h : twoSuccB ag ta m g e = true) : TwoSuccessors (Step6 ag ta m) g e := by
  simp only [twoSuccB, List.any_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨a, ha, b, hb, hne⟩ := h
  exact ⟨a, b, step6_iff.2 ha, step6_iff.2 hb, hne⟩

/-- A global witness: the end state of path `p` from `start₆ ⟨A, e1⟩ n` (layer settings `ag`,
`ta`, mode `full`) is reachable, and the property holds there. -/
structure GW (ag ta : Bool) (n : Fin 3) (p : List (Event × Nat)) (P : Prop) : Prop where
  reach : Reach6 ag ta .full n (wit6 ag ta n .A p)
  prop : P

theorem GW.mk' {ag ta : Bool} {n : Fin 3} {p : List (Event × Nat)} {P : Prop}
    (h₀ : (runPath6 ag ta .full (start₆ ⟨.A, .e1⟩ n) p).isSome = true) (h : P) : GW ag ta n p P :=
  ⟨reach_wit6 .A h₀, h⟩

end UltimateLEAN.Play.P6
