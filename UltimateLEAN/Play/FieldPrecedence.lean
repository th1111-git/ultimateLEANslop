import UltimateLEAN.Play.FieldWitness
import UltimateLEAN.Play.PossPrecedence

/-!
# FieldLoc: local precedence layers (proposal P4 §5.3)

"Specific overrides general" (Introduction) as a switchable layer, local to FieldLoc (merged into
the global clause order at P8). Never part of a Core guard.

* `textual`:
  - `r_13_8` over `r_13_9`, `r_13_10`, `r_13_11`, `r_13_11_1_stay`, `r_13_11_1_fake`,
    `r_13_11_2`, `r_13_11_2_1`. 13.8.1: "If 13.8 does not apply, a pivot point must be
    established according to 13.9, 13.10, or 13.11."
  - `r_14_3` over `r_11_3_2_1`. 11.3.2.1: "... where they crossed the perimeter line (unless 14.3
    is in effect)." They never co-fire (`r_14_3` needs a stop on the playing field, F5); the D1
    reading `r_14_3_crossed` is not ranked (as P3 did for B5's `r_13_1_1_1_pull`).
* `specificText`: `r_8_4_1` over `r_13_9` and `r_7_10`: 8.4.1's narrower situation "If, in
  attempting to stop such a disc, a player significantly alters the disc's position, the
  opposition may request that the pivot point be established at the location where the disc was
  contacted." They never co-fire (the request is its own event, after the contact), so the edge
  is vacuous on the encoding. F15 (13.11.3 over the Definition "Pivot") has no clause for the
  Definition's reading and so no edge.
* `specificEncoding`: none.

Not resolved by any layer (expected): F1, F4, F5, F6, F7, F8, F10, F24, B6; F25 (no encoded
competitor; see the F25 section).
-/

namespace UltimateLEAN.Play.Field.Prec

open Loc (Clause)

inductive Layer
  | textual
  | specificText
  | specificEncoding
  deriving DecidableEq, Repr

/-- The Textual edges (13.8.1; 11.3.2.1's "unless 14.3 is in effect"). -/
def textual : List (Clause × Clause) :=
  [(.r_13_8, .r_13_9), (.r_13_8, .r_13_10), (.r_13_8, .r_13_11), (.r_13_8, .r_13_11_1_stay),
   (.r_13_8, .r_13_11_1_fake), (.r_13_8, .r_13_11_2), (.r_13_8, .r_13_11_2_1),
   (.r_14_3, .r_11_3_2_1)]

/-- The SpecificText edges (8.4.1). -/
def specificText : List (Clause × Clause) := [(.r_8_4_1, .r_13_9), (.r_8_4_1, .r_7_10)]

def dominates : Layer → Clause → Clause → Bool
  | .textual, c1, c2 => textual.contains (c1, c2)
  | .specificText, c1, c2 => specificText.contains (c1, c2)
  | .specificEncoding, _, _ => false

def domIn (L : List Layer) (c1 c2 : Clause) : Bool := L.any fun l => dominates l c1 c2

/-- Dominating clauses rank 1, every other clause 0. -/
def rank (c : Clause) : Nat :=
  if c == .r_13_8 || c == .r_14_3 || c == .r_8_4_1 then 1 else 0

/-- **Acyclicity** of every union of layers (every edge decreases `rank`). -/
theorem layers_acyclic :
    Clause.all.all (fun c1 => Clause.all.all fun c2 =>
      !domIn [.textual, .specificText, .specificEncoding] c1 c2 ||
        decide (rank c2 < rank c1)) = true := by
  decide

/-- The clause results that survive layers `L`. -/
def survivors (L : List Layer) (v : Loc.View) (s : Loc.Slice) (e : Event) (i : Loc.Input) :
    List (Clause × Loc.Slice) :=
  let cc := Loc.coreCandidates v s e i
  cc.filter fun (c, _) => !cc.any fun (c', _) => domIn L c' c

theorem survivors_sub {L : List Layer} {v : Loc.View} {s : Loc.Slice} {e : Event}
    {i : Loc.Input} {c : Clause} {s' : Loc.Slice} (h : (c, s') ∈ survivors L v s e i) :
    Loc.Core c v s e i s' :=
  Loc.mem_coreCandidates.1 (List.mem_filter.1 h).1

end UltimateLEAN.Play.Field.Prec

namespace UltimateLEAN.Play.P4

open Field.Prec (Layer survivors)

set_option maxRecDepth 100000

def allLayers : List Layer := [.textual, .specificText, .specificEncoding]

/-- Under layers `L`, FieldLoc at `g` on `e` still gives two different results on some produced
input (the candidate **stands**). -/
def standsB (L : List Layer) (g : G4) (e : Event) : Bool :=
  (locInputs g e).any fun i => ((survivors L (lview g) g.loc e i).map (·.2)).eraseDups.length ≥ 2

/-- Under layers `L`, every produced input with a Core result leaves exactly one result. -/
def resolvedB (L : List Layer) (g : G4) (e : Event) : Bool :=
  (locInputs g e).all fun i =>
    (Field.Loc.coreCandidates (lview g) g.loc e i).isEmpty ||
      ((survivors L (lview g) g.loc e i).map (·.2)).eraseDups.length == 1

theorem F1_stands_all : standsB allLayers (wit pF1) (.discRolls .attackEZ) = true := by decide

/-- 13.8 vs 13.9 (F1's reading L puts the stop out-of-bounds, 13.7.3 in the central zone): the
Textual layer (13.8.1) resolves it. -/
theorem r13_8_resolved_T :
    standsB [] (wit pF1) .discOut = true ∧ resolvedB [.textual] (wit pF1) .discOut = true := by
  decide

theorem F4_stands_all :
    standsB allLayers (wit pF4) (.possessionEstablished false (.outside .central) false) = true := by
  decide

theorem F5_stands_all :
    standsB allLayers (wit pF5) (.possessionEstablished true (.outside .attackEZ) false) = true := by
  decide

theorem F6_stands_all :
    standsB allLayers (witAir [ev (.catchDisc .offence)])
      (.possessionEstablished true (.outside .central) false) = true ∧
    standsB allLayers (witAir [ev (.catchDisc .offence)])
      (.possessionEstablished true (.field .attackEZ) false) = true := by decide

/-- F7 stands; the Textual layer removes nothing (13.8 does not rank the 7.12 clauses). -/
theorem F7_stands_all : standsB allLayers (witAir [ev .discOut]) (.pickUp false) = true := by
  decide

theorem F8_stands_all : standsB allLayers (wit pF8) (.requestContactPoint .offence) = true := by
  decide

theorem F10_stands_all : standsB allLayers (witAir pF10) (.discDown .central) = true := by decide

/-! ## F25 through the precedence layers (refutation round 1, item 2)

7.8 is pull-specific: "If an offensive player, in-bounds or out-of-bounds, touches the disc
before it hits the ground, and the offensive team fails to subsequently establish possession,
that is a turnover". 7.9: "If an offensive player catches the pull and subsequently establishes
possession, they must establish a pivot point at the location on the playing field nearest to
where possession is established". 11.4 is general ("an offensive receiver"). The Introduction:
"some rules cover specific situations and override the general case".

* **Guard inclusion** (`F25_pull_incl`): the pull situation (an offensive catch of the pull,
  then `discOut`) lies inside `r_11_4`'s guard, so 7.8 / 7.9 have the narrower scope. That is
  the SpecificText shape.
* **No competitor** (`F25_no_competitor`): on the witness event no Possession clause other than
  `r_11_4` fires (7.8's "fails to subsequently establish possession" and 7.9's retention are not
  Possession Core clauses; `r_7_9` is a FieldLoc label that fires on `possessionEstablished`),
  and FieldLoc gives `r_13_8` alone. So **no encoded layer** (Possession's or FieldLoc's, any
  union) removes F25.
* **Verdict:** F25 stands under every encoded layer. It depends on the SpecificText reading
  "7.8 / 7.9 over 11.4" (narrower scope proved; quotation above), which cannot be encoded as an
  edge because no clause transcribing 7.8 / 7.9's retention competes with `r_11_4`. The weakest
  layer it depends on is **SpecificText (unencoded)**: F25 **stands only with precedence off**. -/

theorem F25_pull_incl (v : Possession.View) (s : Possession.Slice) (i : Possession.Input)
    (f : Possession.Flight) (hf : f.isPull = true) (hs : s.disc = .caught .offence f) :
    Possession.g_r_11_4 s .discOut = true := by
  simp [Possession.g_r_11_4, hs]

/-- P4's statement, re-checked on the P5 model. In P5 round 2 it was false (7.8's reading R-b,
`r_7_8_oob`, competed with `r_11_4`; `F25_competitor_P5`); DEC-025 removed `r_7_8_oob` from Core and
`F25_competitor_P5` is withdrawn, so P4's statement holds again. -/
theorem F25_no_competitor :
    let g := witAir [ev (.catchDisc .offence)]
    ((callsC .full g (.inl .discOut)).all fun x =>
      (Possession.survivors P3.allLayers (pview g) g.pos .discOut x.2.1).map (·.1) ==
        [Possession.Clause.r_11_4]) = true ∧
    ((locInputs g .discOut).all fun i =>
      (survivors allLayers (lview g) g.loc .discOut i).map (·.1) == [Field.Loc.Clause.r_13_8]) = true := by
  decide

end UltimateLEAN.Play.P4
