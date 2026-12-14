import UltimateLEAN.Play.P6Witness
import UltimateLEAN.Play.PlayGaps5

/-!
# Carried gaps from `start₆` (proposal P6 §6)

Every carried-gap witness of `PlayGaps5.lean` is replayed on the P6 model (the real Stoppages
module, no stand-in) from `start₆ ⟨A, _⟩ n` with the event translation `injuryChoiceTO ↦
playerChoice chargeTO`, `.injury ↦ .injury notByOpponent`, `.substitute r ↦ .substitute r false`;
`AfterGoal` on, `TOAccounting` on, mode `full`. The failing step is re-stated on StallCount's own
candidates with the P6 views and the P6 inputs (`stallInputs`), never on a projection. Unless
stated, n = 1 (a time-out available: the P2–P5 stand-in always granted `timeOut thrower` in some
alternative).
-/

namespace UltimateLEAN.Play.P6

open UltimateLEAN.Play.P3 (foulByMarker pickByMarker travelByMarker injuryByMarker
  stallOutByMarker straddleByThrower checkVioByMarker injuryByReceiver injuryByThrower)

set_option maxRecDepth 100000

def p007₆ : List (Event × Nat) := counted6 9 ++ [ev .utter 2, ev stallOutByMarker 3]
def p010₆ : List (Event × Nat) :=
  counted6 7 ++ [ev foulByMarker, ev (.respond .contest), ev (.respond (.cannotAgree .current)),
    ev (.check .defenderTouch true), ev .utter]

theorem gap001_P6 : GW true true 1 (catchBase6 ++ [ev .markerLeaves])
    (stallNoResB (w 1 (catchBase6 ++ [ev .markerLeaves])) .utter = true) :=
  .mk' (by decide) (by decide)

theorem gap002_P6 : GW true true 1 (counted6 5 ++ [ev .pass, ev (.catchDisc .offence)])
    (stallNoResB (w 1 (counted6 5 ++ [ev .pass, ev (.catchDisc .offence)]))
      (.possessionEstablished false .rep false) = true) :=
  .mk' (by decide) (by decide)

theorem gap003_P6 : GW true true 1 (catchBase6 ++ [ev foulByMarker])
    (stallSomeNoResB true (w 1 (catchBase6 ++ [ev foulByMarker])) (.respond .accept) = true) :=
  .mk' (by decide) (by decide)

theorem gap003_injury_P6 : GW true true 1 (catchBase6 ++ [ev injuryByThrower])
    (stallNoResB (w 1 (catchBase6 ++ [ev injuryByThrower])) (.respond .accept) = true) :=
  .mk' (by decide) (by decide)

theorem gap004_P6 : GW true true 1 (counted6 7 ++ [ev pickByMarker])
    (stallTwoB (w 1 (counted6 7 ++ [ev pickByMarker])) (.respond .retract) = true) :=
  .mk' (by decide) (by decide)

theorem gap005_P6 : GW true true 1 (counted6 5 ++ [ev travelByMarker])
    (stallNoResB (w 1 (counted6 5 ++ [ev travelByMarker])) (.respond .retract) = true) :=
  .mk' (by decide) (by decide)

/-- GAP-006 (P6 plan `gap006_P6`): the injured marker (not by an opponent) chooses to be
substituted and is substituted: StallCount `r_9_4_sub` vs `r_19_3_1` (two results); Stoppages
adds only the 19.3 right of the other team (`oppMay`). -/
theorem gap006_P6 :
    GW true true 1 (counted6 5 ++ [ev injuryByMarker, ev (.respond .accept), ev (.playerChoice .sub)])
      (stallTwoB (w 1 (counted6 5 ++ [ev injuryByMarker, ev (.respond .accept),
          ev (.playerChoice .sub)])) (.substitute .marker false) = true ∧
       stopClauses (w 1 (counted6 5 ++ [ev injuryByMarker, ev (.respond .accept),
          ev (.playerChoice .sub)])) (.substitute .marker false) = [[.r_19_3]]) :=
  .mk' (by decide) (by decide)

theorem gap007_P6 : GW true true 1 (p007₆ ++ [ev .claimFastCount, ev (.respond .contest)])
    (stallTwoB (w 1 (p007₆ ++ [ev .claimFastCount, ev (.respond .contest)]))
      (.respond (.cannotAgree .current)) = true) :=
  .mk' (by decide) (by decide)

theorem gap008a_P6 : GW true true 1 (catchBase6 ++ [ev straddleByThrower])
    (stallNoResB (w 1 (catchBase6 ++ [ev straddleByThrower])) (.respond .accept) = true) :=
  .mk' (by decide) (by decide)

theorem gap010_P6 : GW true true 1 (p010₆ ++ [ev checkVioByMarker])
    (stallTwoB (w 1 (p010₆ ++ [ev checkVioByMarker])) (.respond .accept) = true) :=
  .mk' (by decide) (by decide)

end UltimateLEAN.Play.P6
