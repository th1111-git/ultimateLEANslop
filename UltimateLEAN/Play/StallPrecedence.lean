import UltimateLEAN.Play.PlayGaps

/-!
# StallCount: local precedence layers (proposal P2 §6.4)

"specific overrides general" (Introduction) as a switchable layer, local to StallCount (merged
into the global clause order at P8). Never part of a Core guard.

* `textual`: `r_9_5_4` over every other resolution clause. 16.3: "If a player calls a foul,
  violation or infraction and the opposing team agrees that the call had no effect on the
  outcome of the play, ... This rule is not superseded by any other rule". This is the legacy
  reading step (`UltimateLEAN.Precedence`, layer T).
* On the record (Textual, already in the Core guard as the text's own carve-out, not a layer
  edge): `g_9_5_5` excludes `cls = check`, because 9.5.5.2 sits under 9.5.5 "However:" and
  replaces 9.5.5 for "a violation called related to The Check". The text ranks the two
  clauses itself, so no precedence edge is needed; GAP-010 (9.5.2 vs 9.5.5.2) is untouched.
* `specificText`: none.
* `specificEncoding`: none. `r_9_4_sub` and `r_19_3_1` are incomparable: a substituted thrower
  is 19.3.1 only, a plain `markerSwitch` is 9.4 only (and a substituted marker is 9.4 only).

Verdicts (`*_stands`, `*_resolved`) are stated at the carried witnesses of `PlayGaps.lean`.
-/

namespace UltimateLEAN.Play.Stall

inductive Layer
  | textual
  deriving DecidableEq, Repr

/-- The resolution clauses (fired by a call's resolution, proposal §4). -/
def resolutionClauses : List Clause :=
  [.r_9_5_1, .r_9_5_2, .r_9_5_3, .r_9_5_4, .r_9_5_5, .r_9_5_5_2, .r_19_1_2_timeOut,
   .r_13_4_1_defBreach, .r_13_4_1_contested, .r_15_9_3_def, .r_15_9_3_off, .r_15_11_def,
   .r_15_11_off, .r_17_6_1_3, .r_18_1_3, .r_18_2_5_2]

/-- `dominates L c1 c2`: under layer `L`, clause `c1` overrides clause `c2`. -/
def dominates : Layer → Clause → Clause → Bool
  | .textual, c1, c2 => c1 == .r_9_5_4 && c2 != .r_9_5_4 && resolutionClauses.contains c2

def domIn (L : List Layer) (c1 c2 : Clause) : Bool := L.any fun l => dominates l c1 c2

def rank (c : Clause) : Nat := if c == .r_9_5_4 then 1 else 0

/-- **Acyclicity** of every union of layers (one layer: every edge decreases `rank`). -/
theorem layers_acyclic :
    Clause.all.all (fun c1 => Clause.all.all fun c2 =>
      !domIn [.textual] c1 c2 || decide (rank c2 < rank c1)) = true := by
  decide

/-- The clause results that survive layers `L` (no clause firing on the same input overrides
them). -/
def survivors (L : List Layer) (v : View) (s : Slice) (e : Event) (i : Input) :
    List (Clause × Slice) :=
  let cc := coreCandidates v s e i
  cc.filter fun (c, _) => !cc.any fun (c', _) => domIn L c' c

theorem survivors_sub {L : List Layer} {v : View} {s : Slice} {e : Event} {i : Input}
    {c : Clause} {s' : Slice} (h : (c, s') ∈ survivors L v s e i) : Core c v s e i s' :=
  (mem_coreCandidates.1 (List.mem_filter.1 h).1)

end UltimateLEAN.Play.Stall

namespace UltimateLEAN.Play.P2

open Stall (Layer survivors)

set_option maxRecDepth 100000

/-- Under layers `L`, the StallCount stage at `g` on `e` still gives two different results on
some produced input (the gap **stands**). -/
def standsB (L : List Layer) (g : G2) (e : Event) : Bool :=
  (stageInputs g e).any fun i =>
    ((survivors L (sview g) g.stall e i).map (·.2)).eraseDups.length ≥ 2

/-- Under layers `L`, every produced input leaves exactly one result (the overlap is
**resolved**). -/
def resolvedB (L : List Layer) (g : G2) (e : Event) : Bool :=
  (stageInputs g e).all fun i =>
    ((survivors L (sview g) g.stall e i).map (·.2)).eraseDups.length == 1

/-- GAP-004 (residual) stands under Textual: "one" (15.11) vs "six" (9.5.5). -/
theorem gap004_T_stands : standsB [.textual] (wit (counted 7 ++ [ev pickByMarker])) (.respond .retract) = true := by
  decide

/-- GAP-006 stands under every layer (`[]` and `[textual]`; there are no others): 9.4 "one"
vs 19.3.1 "six" after a substituted marker. Legacy encoding A was resolved under TSE
(`UltimateLEAN.gap006_TSE`); see `PlayRobustness.lean`. -/
theorem gap006_stands_all :
    standsB [] (wit p006) (.substitute .marker false) = true ∧
    standsB [.textual] (wit p006) (.substitute .marker false) = true := by
  decide

/-- GAP-007 stands under Textual: "one" vs "eight" on the unresolved contested stall-out. -/
theorem gap007_T_stands : standsB [.textual] (wit (p007 ++ pre007)) (.respond (.cannotAgree .current)) = true := by
  decide

/-- GAP-010 stands under Textual: "seven" (9.5.2) vs "six" (9.5.5.2 snapshot). -/
theorem gap010_T_stands : standsB [.textual] (wit (p010 ++ [ev checkVioByMarker])) (.respond .accept) = true := by
  decide

/-- GAP-012 stands under Textual: "six" vs "eight". -/
theorem gap012_T_stands : standsB [.textual] (wit (counted 7 ++ pre012)) (.respond .accept) = true := by
  decide

/-- 16.3 "no effect" on a pick at "six": two results without layers ("one" by 9.5.4, "six" by
9.5.5); Textual resolves it to 9.5.4 (mirrors `UltimateLEAN.textual_noEffect_T`). -/
theorem textual_noEffect :
    standsB [] (wit (counted 6 ++ [ev pickByMarker])) (.respond .noEffect) = true ∧
    resolvedB [.textual] (wit (counted 6 ++ [ev pickByMarker])) (.respond .noEffect) = true := by
  decide

end UltimateLEAN.Play.P2
