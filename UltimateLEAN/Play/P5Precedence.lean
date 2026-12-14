import UltimateLEAN.Play.P5Witness
import UltimateLEAN.Play.FieldPrecedence

/-!
# Precedence rows added in P5 (proposal P5 §5.3)

Introduction ("some rules cover specific situations and override the general case") as switchable
layers. Never part of a Core guard. The
P3 / P4 layers (`Possession.dominates`, `Field.Prec`) are unchanged (regression baseline); the P5
layers extend them:

| Row | Layer | Verdict |
|---|---|---|
| `Pos.r_7_10_land`, `Pos.r_7_12_land` over `Pos.r_13_1_1`, `Pos.r_13_1_3` (K14 = B4) | SpecificText | K14 resolved under SpecificText; stands with precedence off |
| (withdrawn, DEC-025) `Pos.r_7_8_oob` over `Pos.r_11_4` (K15 = F25) | — | `r_7_8_oob` is no longer a Core clause; nothing to rank |
| `FL.r_7_5_2_brick` over `FL.r_7_10`, `FL.r_7_12_options` (K11) | SpecificText | resolved only with the K14 SpecificText row on as well (`r_13_9` vs the brick on the reading-L input) |
| `SP.r_7_5_1_*` over Calls' 16.2.4.2.1 return | Textual (documentary) | vacuous on the encoding: different modules, never ranked within a module |
| `Pos.r_7_8` over `Pos.r_8_1`, only with a 7.5 call pending and `r_8_1` firing only through 8.1.3 (K7 ii) | Textual, **approved** (`textualK7`; rules-reviewer P5 round 2: text-backed by 7.5 "(7.8 still applies)") | resolved under Textual; stands with precedence off (GAP-017 (ii), settled by the text) |

`layers_acyclic₅`: every union of the P5 layers is acyclic.
-/

namespace UltimateLEAN.Play.Possession

namespace P5Prec

inductive Layer5
  | textual
  | specificText
  | specificEncoding
  /-- K7 (ii): 7.5 "(7.8 still applies)" ranks 7.8 over the call's stop; an approved Textual row
  (rules-reviewer, P5 round 2), applied only in the K7 situation. -/
  | textualK7
  deriving DecidableEq, Repr

/-- The P5 SpecificText edges (K14; the K15 edge was withdrawn with `r_7_8_oob`, DEC-025). -/
def specificText5 : List (Clause × Clause) :=
  [(.r_7_10_land, .r_13_1_1), (.r_7_12_land, .r_13_1_3), (.r_7_12_land, .r_13_1_1)]

def dominates5 : Layer5 → Clause → Clause → Bool
  | .textual, c1, c2 => dominates .textual c1 c2
  | .specificText, c1, c2 => dominates .specificText c1 c2 || specificText5.contains (c1, c2)
  | .specificEncoding, c1, c2 => dominates .specificEncoding c1 c2
  | .textualK7, c1, c2 => c1 == .r_7_8 && c2 == .r_8_1

def domIn5 (L : List Layer5) (c1 c2 : Clause) : Bool := L.any fun l => dominates5 l c1 c2

def rank5 (c : Clause) : Nat :=
  if c == .r_13_1_1 || c == .def_throw || c == .r_8_1 || c == .r_13_1_3 || c == .r_11_4 then 0
  else 1

/-- **Acyclicity** of every union of the P5 layers (every edge decreases `rank5`). -/
theorem layers_acyclic₅ :
    Clause.all.all (fun c1 => Clause.all.all fun c2 =>
      !domIn5 [.textual, .specificText, .specificEncoding, .textualK7] c1 c2 ||
        decide (rank5 c2 < rank5 c1)) = true := by
  decide

/-- The results that survive layers `L`; the `textualK7` edge applies only in the K7 situation
`k7` (a 7.5 call pending, `r_8_1` firing only through 8.1.3), the guard approved for the row. -/
def survivors5 (L : List Layer5) (k7 : Bool) (v : View) (s : Slice) (e : Event) (i : Input) :
    List (Clause × Slice) :=
  let L' := if k7 then L else L.filter (· != .textualK7)
  let cc := coreCandidates v s e i
  cc.filter fun (c, _) => !cc.any fun (c', _) => domIn5 L' c' c

end P5Prec

end UltimateLEAN.Play.Possession

namespace UltimateLEAN.Play.Field.Prec

/-- The P5 SpecificText edges for FieldLoc (K11): 7.5.2 "as if a brick has been called" names the
offside case of the landing. -/
def specificText5 : List (Loc.Clause × Loc.Clause) :=
  specificText ++ [(.r_7_5_2_brick, .r_7_10), (.r_7_5_2_brick, .r_7_12_options)]

def domIn5 (L : List Layer) (c1 c2 : Loc.Clause) : Bool :=
  L.any fun
    | .textual => textual.contains (c1, c2)
    | .specificText => specificText5.contains (c1, c2)
    | .specificEncoding => false

def rank5 (c : Loc.Clause) : Nat :=
  if c == .r_13_8 || c == .r_14_3 || c == .r_8_4_1 || c == .r_7_5_2_brick then 1 else 0

theorem layers_acyclic₅ :
    Loc.Clause.all.all (fun c1 => Loc.Clause.all.all fun c2 =>
      !domIn5 [.textual, .specificText, .specificEncoding] c1 c2 ||
        decide (rank5 c2 < rank5 c1)) = true := by
  decide

def survivors5 (L : List Layer) (v : Loc.View) (s : Loc.Slice) (e : Event) (i : Loc.Input) :
    List (Loc.Clause × Loc.Slice) :=
  let cc := Loc.coreCandidates v s e i
  cc.filter fun (c, _) => !cc.any fun (c', _) => domIn5 L c' c

end UltimateLEAN.Play.Field.Prec

namespace UltimateLEAN.Play.P5

open Possession.P5Prec (Layer5 survivors5)

set_option maxRecDepth 100000

/-- K7's situation (the guard of the candidate row): a 7.5 call (false start or offside) is
pending in Calls, and of 8.1's reasons only 8.1.3 holds. -/
def k7Sit (g : G5) : Bool :=
  g.calls.slot.any (fun p => p.kind == .violation .falseStart || p.kind == .violation .offside) &&
    (let f := Possession.deadFacts (pview g) g.pos
     f.d_8_1_3 && !f.d_8_1_1 && !f.d_8_1_2 && !f.d_8_1_4)

def posInputs5 (g : G5) (e : Event) : List Possession.Input :=
  ((callsC .full g (.inl e)).map (·.2.1)).eraseDups

def allLayers5 : List Layer5 := [.textual, .specificText, .specificEncoding, .textualK7]
def noK7 : List Layer5 := [.textual, .specificText, .specificEncoding]

def standsB5 (L : List Layer5) (g : G5) (e : Event) : Bool :=
  (posInputs5 g e).any fun i =>
    ((survivors5 L (k7Sit g) (pview g) g.pos e i).map (·.2)).eraseDups.length ≥ 2

def resolvedB5 (L : List Layer5) (g : G5) (e : Event) : Bool :=
  (posInputs5 g e).all fun i =>
    ((survivors5 L (k7Sit g) (pview g) g.pos e i).map (·.2)).eraseDups.length ≤ 1

/-- **K14**: the untouched pull lands in the central zone. Precedence off: two results
(`r_7_10_land`, `r_13_1_1`); SpecificText resolves it. -/
theorem K14_prec :
    standsB5 [] (wit5 .A airPrefix) (.discDown .central) = true ∧
    resolvedB5 [.specificText] (wit5 .A airPrefix) (.discDown .central) = true := by
  decide

/-- K14, out of bounds: `r_7_12_land` vs `r_13_1_3`; SpecificText resolves it. -/
theorem K14_oob_prec :
    standsB5 [] (wit5 .A airPrefix) .discOut = true ∧
    resolvedB5 [.specificText] (wit5 .A airPrefix) .discOut = true := by
  decide

/-- **K15** (= F25), after DEC-025 (`K15_prec` withdrawn): the caught pull goes out of bounds; only
`r_11_4` fires, so nothing stands even with precedence off. -/
theorem K15_resolved_off :
    resolvedB5 [] (wit5 .A (airPrefix ++ [ev (.catchDisc .offence)])) .discOut = true := by
  decide

/-- **K7 (ii)**: with the false start pending the dropped pull touches the ground. Precedence off
and with every layer but the K7 row: two results stand; with the approved Textual `textualK7` row
the case is resolved. Reported as "resolved under Textual; stands with precedence off". -/
theorem K7ii_prec :
    k7Sit (wit5 .A pK7ii) = true ∧
    standsB5 [] (wit5 .A pK7ii) (.discDown .central) = true ∧
    standsB5 noK7 (wit5 .A pK7ii) (.discDown .central) = true ∧
    resolvedB5 allLayers5 (wit5 .A pK7ii) (.discDown .central) = true := by
  decide

/-- FieldLoc's inputs produced at `g` on `e`. -/
def locInputs5 (g : G5) (e : Event) : List Field.Loc.Input :=
  (posInputs5 g e).flatMap fun oc => ((posC .full g (.inl e) oc).map fun x => (oc, x.2.1)).eraseDups

def locStandsB5 (L : List Field.Prec.Layer) (g : G5) (e : Event) : Bool :=
  (locInputs5 g e).any fun i =>
    ((Field.Prec.survivors5 L (lview g) g.loc e i).map (·.2)).eraseDups.length ≥ 2

def locResolvedB5 (L : List Field.Prec.Layer) (g : G5) (e : Event) : Bool :=
  (locInputs5 g e).all fun i =>
    ((Field.Prec.survivors5 L (lview g) g.loc e i).map (·.2)).eraseDups.length ≤ 1

/-- **K11**: offside called before the release, the pull lands. Precedence off: FieldLoc gives
`r_7_10`, `r_13_9` and `r_7_5_2_brick` on the input where Possession reads the landing as a
turnover (K14 reading L), and `r_7_10`, `r_7_5_2_brick` on the reading-R input. Under SpecificText
the brick removes `r_7_10` on both inputs, and the reading-R input is resolved; on the reading-L
input `r_13_9` (13.9, the turnover location) and the brick still give two results. With the
Possession SpecificText row of K14 on as well, the reading-L input is not produced
(`K14_prec`), so K11 is resolved only when both SpecificText rows are on. -/
theorem K11_prec :
    locStandsB5 [] (wit5 .A pK11) (.discDown .central) = true ∧
    (locInputs5 (wit5 .A pK11) (.discDown .central)).map (fun i =>
      (Field.Prec.survivors5 [.specificText] (lview (wit5 .A pK11)) (wit5 .A pK11).loc
        (.discDown .central) i).map (·.1)) =
      [[.r_13_9, .r_7_5_2_brick], [.r_7_5_2_brick]] ∧
    locStandsB5 [.specificText] (wit5 .A pK11) (.discDown .central) = true := by
  decide

end UltimateLEAN.Play.P5
