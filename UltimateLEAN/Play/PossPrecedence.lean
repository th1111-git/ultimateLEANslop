import UltimateLEAN.Play.PossWitness

/-!
# Possession: local precedence layers (proposal P3 §6.3)

"specific overrides general" (Introduction) as a switchable layer, local to Possession (merged
into the global clause order at P8). Never part of a Core guard.

* `textual`: `r_13_1_1_1` over `r_13_1_1`. 13.1.1.1: "**however** it is not “down” if a
  receiver catches a pass before the disc contacts the ground, and maintains the catch while
  the disc is in contact with the ground." The "however" ranks the exception over 13.1.1 only
  for a *pass*; whether a pull is a pass is DEC-001's D1 split (R1 / R2), so
  `r_13_1_1_1_pull` is not ranked (rules-reviewer, P3 Step B round 1).
* `specificText`:
  - `r_13_6_drop` over `def_throw`: guard inclusion on `intentionalDrop false`
    (`drop_incl`), and 13.6's narrower situation: "If the player in possession after a
    turnover, or after a pull that has already hit the ground, intentionally drops the disc";
  - `r_13_2_1` over `r_8_1`: guard inclusion **given stopped play** (`r13_2_1_incl`), and
    13.2's narrower scope: "A turnover that transfers possession of the disc from one team to
    the other, and results in a stoppage of play, occurs when: 13.2.1. there is an accepted
    offensive receiving foul".
* `specificEncoding`: `r_13_2_accepted`, `r_13_4_3_afterContest`, `r_13_4_3_afterPass`,
  `r_1_12_disc`, `r_16_2_4_2_1_current`, `r_16_2_4_2_1_passer` over `r_8_1`. Their inclusion in
  `dead` holds only because resolutions are encoded as events in stopped play.

Not resolved by any layer (expected): `r_8_1` vs `r_13_1_3` / `r_13_1_1` (B1); `r_13_2_k` vs
`r_13_2_deferred` and `r_13_2_2_atTen` vs `_notAtUtter` (B3); `r_13_4_3_afterContest` vs
`r_13_1_x` (DEC-005); B8; B10's `r_13_6_pass`; B20.
-/

namespace UltimateLEAN.Play.Possession

inductive Layer
  | textual
  | specificText
  | specificEncoding
  deriving DecidableEq, Repr

def encodingOver81 : List Clause :=
  [.r_13_2_accepted, .r_13_4_3_afterContest, .r_13_4_3_afterPass, .r_1_12_disc,
   .r_16_2_4_2_1_current, .r_16_2_4_2_1_passer]

/-- `dominates L c1 c2`: under layer `L`, clause `c1` overrides clause `c2`. -/
def dominates : Layer → Clause → Clause → Bool
  | .textual, c1, c2 => c1 == .r_13_1_1_1 && c2 == .r_13_1_1
  | .specificText, c1, c2 =>
    (c1 == .r_13_6_drop && c2 == .def_throw) || (c1 == .r_13_2_1 && c2 == .r_8_1)
  | .specificEncoding, c1, c2 => encodingOver81.contains c1 && c2 == .r_8_1

def domIn (L : List Layer) (c1 c2 : Clause) : Bool := L.any fun l => dominates l c1 c2

/-- Dominated clauses rank 0, dominating ones 1. -/
def rank (c : Clause) : Nat :=
  if c == .r_13_1_1 || c == .def_throw || c == .r_8_1 then 0 else 1

/-- **Acyclicity** of every union of layers (every edge decreases `rank`). -/
theorem layers_acyclic :
    Clause.all.all (fun c1 => Clause.all.all fun c2 =>
      !domIn [.textual, .specificText, .specificEncoding] c1 c2 ||
        decide (rank c2 < rank c1)) = true := by
  decide

/-- SpecificText, `r_13_6_drop` over `def_throw`: on an intentional drop (not placed) the
narrower clause's guard implies the general one. -/
theorem drop_incl {s : Slice} (h : g_r_13_6_drop s (.intentionalDrop false) = true) :
    g_def_throw s (.intentionalDrop false) = true := by
  simp_all [g_r_13_6_drop, g_def_throw, isDrop, isThrowEvent]

/-- SpecificText, `r_13_2_1` over `r_8_1`: given stopped play, the 13.2.1 guard implies
`r_8_1`'s. -/
theorem r13_2_1_incl {v : View} {s : Slice} {e : Event} {i : Input}
    (h : g_r_13_2_1 v s e i = true) (hs : v.callsStatus = .stopped) : g_r_8_1 v s e i = true := by
  have he : e = .respond .accept := by
    simp only [g_r_13_2_1, Bool.and_eq_true, beq_iff_eq] at h; exact h.1
  subst he
  simp [g_r_8_1, noTransfer, h, dead, deadFacts, DeadFacts.dead, DeadFacts.d_8_1_3, hs]

/-- The clause results that survive layers `L`. -/
def survivors (L : List Layer) (v : View) (s : Slice) (e : Event) (i : Input) :
    List (Clause × Slice) :=
  let cc := coreCandidates v s e i
  cc.filter fun (c, _) => !cc.any fun (c', _) => domIn L c' c

theorem survivors_sub {L : List Layer} {v : View} {s : Slice} {e : Event} {i : Input}
    {c : Clause} {s' : Slice} (h : (c, s') ∈ survivors L v s e i) : Core c v s e i s' :=
  (mem_coreCandidates.1 (List.mem_filter.1 h).1)

end UltimateLEAN.Play.Possession

namespace UltimateLEAN.Play.P3

open Possession (Layer survivors)

set_option maxRecDepth 100000

def allLayers : List Layer := [.textual, .specificText, .specificEncoding]

/-- Under layers `L`, the Possession stage at `g` on `e` still gives two different results on
some produced input (the candidate **stands**). -/
def standsB (L : List Layer) (g : G3) (e : Event) : Bool :=
  (posInputs g e).any fun i =>
    ((survivors L (pview g) g.pos e i).map (·.2)).eraseDups.length ≥ 2

/-- Under layers `L`, every produced input leaves exactly one result (**resolved**). -/
def resolvedB (L : List Layer) (g : G3) (e : Event) : Bool :=
  (posInputs g e).all fun i =>
    ((survivors L (pview g) g.pos e i).map (·.2)).eraseDups.length == 1

/-- B1 stands under every union of layers (8.1 vs 13.1.3: no layer ranks them). -/
theorem B1_stands_all : standsB allLayers (wit []) .discOut = true := by decide

/-- B2 is resolved by SpecificText (13.2.1 over 8.1). -/
theorem B2_resolved_ST :
    standsB [] (wit pB2) (.respond .accept) = true ∧
    resolvedB [.specificText] (wit pB2) (.respond .accept) = true := by decide

/-- B3 stands under every union of layers (D1 readings). -/
theorem B3_stands_all :
    standsB allLayers (wit pB3) (.call (.turnover .handover) .marker false .plain) = true ∧
    standsB allLayers (wit (counted 9)) .utter = true := by decide

/-- B5 stands under every union of layers: no layer ranks `r_13_1_1_1_pull` over `r_13_1_1`
(the "however" of 13.1.1.1 covers a pass; pull-as-pass is DEC-001's D1 split). Replaces the
earlier `B5_resolved_T`, which used a Textual edge for the pull (removed, reviewer round 1). -/
theorem B5_stands_all :
    standsB allLayers (witAir [ev (.catchDisc .offence)]) (.discDown .central) = true := by
  decide

/-- B8 stands under every union of layers. -/
theorem B8_stands_all : standsB allLayers (wit pB8) .claimAffected = true := by decide

/-- B10 stands under every union of layers (`r_13_6_pass` vs `def_throw` is not ranked). -/
theorem B10_stands_all : standsB allLayers (wit base) .pass = true := by decide

/-- B20 stands under every union of layers. -/
theorem B20_stands_all :
    standsB allLayers (wit [ev (.pickUp false)]) (.pivotEstablished false) = true := by decide

/-- B22: SpecificEncoding removes `r_8_1`; 13.4.3 vs 13.1.1 still stands. -/
theorem B22_stands_all : standsB allLayers (wit pB22) (.discDown .central) = true := by decide

end UltimateLEAN.Play.P3
