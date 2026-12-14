import UltimateLEAN.Play.P6Witness
import UltimateLEAN.Play.P5Precedence

/-!
# Precedence in P6 (proposal P6 §5.3)

Introduction ("some rules cover specific situations and override the general case") as switchable
layers, never part of a Core guard. **P6 adds no precedence row** that resolves anything:

| Row | Layer | Verdict |
|---|---|---|
| `ST.r_20_4` vs `ST.r_20_3` (Core overlap at 0, live, disc held; both `TOAccounting` settings, DEC-026) | **none** (row withdrawn, R5) | L36: a Core overlap that no layer resolves, only because SpecificText needs full guard inclusion (`Stop.r_20_4_not_incl`: `r_20_4` also covers a thrower whose pass is in the air); on the overlap the inclusion holds (`Stop.r_20_4_held_incl`) and 20.4's scope is narrower ("when their team has no remaining time-outs"). Flagged for the refutation pass, never headlined. |
| `Pos.r_19_1_4` vs `Pos.r_13_1_1` | SpecificEncoding (reported, not added to a layer that resolves anything) | no overlap, only because the drop is its own event (E-P6-9): `r_19_1_4_disjoint_encoding` |
| `ST.r_19_1_2_charge` vs `ST.r_19_1_2_chargeTO`; the wound twins; `ST.r_19_3_wound` vs `ST.r_19_2_1_2_subbed` | none, never | two readings of one text are never ranked: GAP-012, L11 stand under every layer |
| L10 (reading (ii) not encoded) | — | no row |

`layers_acyclic₆`: Stoppages has no layer edge (trivially acyclic); the P1–P5 layer theorems
(`Possession.P5Prec.layers_acyclic₅`, `Field.Prec.layers_acyclic₅`, the P1–P4 ones) are re-proved
by the build with the three new Possession clauses (they have no edge).
-/

namespace UltimateLEAN.Play.P6

/-- Stoppages' precedence edges: none (the `r_20_4` / `r_20_3` SpecificText row was withdrawn, R5). -/
def stopEdges : List (Stop.Clause × Stop.Clause) := []

/-- **`layers_acyclic₆`** (Stoppages): no edge, so every union of layers is acyclic; the three new
Possession clauses have no edge in any Possession layer. -/
theorem layers_acyclic₆ :
    stopEdges = [] ∧
    (Possession.Clause.all.all fun c =>
      [Possession.Clause.r_19_1_4, .r_19_2_3_1, .r_19_2_3_2].all fun d =>
        !Possession.P5Prec.domIn5 [.textual, .specificText, .specificEncoding, .textualK7] c d &&
        !Possession.P5Prec.domIn5 [.textual, .specificText, .specificEncoding, .textualK7] d c) =
      true := by
  decide

/-- **SpecificEncoding (reported, not used)**: `Pos.r_19_1_4` and `Pos.r_13_1_1` never fire on the
same event, only because 19.1.4's drop is its own event `injuryDrop` (E-P6-9, DEC-035; 13.1.1 "the
disc contacts the ground while it is not in the possession of an offensive player"). -/
theorem r_19_1_4_disjoint_encoding (v : Possession.View) (s : Possession.Slice) (e : Event)
    (i : Possession.Input) (h : Possession.guard .r_19_1_4 v s e i = true) :
    Possession.guard .r_13_1_1 v s e i = false := by
  cases e <;> simp_all [Possession.guard, Possession.g_r_19_1_4, Possession.g_r_13_1_1,
    Possession.isDown]

/-- **L36 stands under every layer** (no Stoppages edge): at the GAP-009 primary witness both
`r_20_3` and `r_20_4` survive. -/
theorem L36_stands :
    stopEdges = [] ∧
    stopClauses (w 0 (counted6 5)) (.timeOut .thrower) = [[.r_20_3, .r_20_4]] :=
  ⟨rfl, gap009_P6.prop.1⟩

end UltimateLEAN.Play.P6
