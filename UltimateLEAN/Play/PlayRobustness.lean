import UltimateLEAN.Play.StallPrecedence
import UltimateLEAN.Robustness

/-!
# GAP-006 across encodings (proposal P2 §6.4)

The legacy model encoded a substituted marker as `markerSwitch true` (encoding A); there the
SpecificEncoding layer resolved GAP-006 (`UltimateLEAN.gap006_TSE`). The legacy robustness
file already showed that in encoding B (substitution as its own event) no Specific* pair is
admissible (`UltimateLEAN.Robustness.incomparableB`). The Play model uses encoding B
(`substitute`, PLAN §8), and GAP-006 stands under every StallCount layer
(`gap006_stands_all`). This is a change of verdict between encodings, reported as a new column
of GAPS.md's precedence table, not as a reclassification of the gap.
-/

namespace UltimateLEAN.Play.P2

theorem gap006_encodings :
    -- legacy encoding A: resolved under T + SpecificText + SpecificEncoding
    UltimateLEAN.resolvedCands UltimateLEAN.cTSE false UltimateLEAN.sInjured (.markerSwitch true) =
      [UltimateLEAN.sInjured] ∧
    -- Play encoding B: the witness state is `sInjured` and the gap stands under every layer
    alpha (wit p006) = UltimateLEAN.sInjured ∧
    standsB [] (wit p006) (.substitute .marker false) = true ∧
    standsB [.textual] (wit p006) (.substitute .marker false) = true :=
  ⟨UltimateLEAN.gap006_TSE, p006_alpha, gap006_stands_all.1, gap006_stands_all.2⟩

end UltimateLEAN.Play.P2
