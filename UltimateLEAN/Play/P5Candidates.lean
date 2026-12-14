import UltimateLEAN.Play.P5Witness
import UltimateLEAN.Play.StallAsView5

/-!
# P1 (A*) and P2 (S*) candidates re-witnessed from the global start (proposal P5 §6.2 steps 2–3)

Each P1 Calls-module witness (`CallsWitness.lean`, free Calls views) and each P2 StallCount
candidate is replayed as a global path from `start₅ ⟨A, _⟩` (layer on, hence off), and the
module-level failure is re-stated on the module's own candidates at the end state, with the P5
views and inputs. Paths use `catchBase` (the pull caught, possession established, pivot
established: no reading of K14) unless stated. Verdicts are listed in the P5 Step B report.
-/

namespace UltimateLEAN.Play.P5

set_option maxRecDepth 100000

/-- The Calls Core clauses at `g` on `e` (P5 Calls view). -/
def callsCl (g : G5) (e : Event) : List Calls.Clause :=
  (Calls.coreCandidates (cview g) g.calls e).map (·.1)

/-- Calls' statuses after `e` on the global model. -/
def statusAfter (g : G5) (e : Event) : List Calls.PlayStatus :=
  ((cands5 true .full g (.inl e)).map (·.calls.status)).eraseDups

def foulByR (r : Role) (tm : CallTiming) : Event := .call (.foul .receiving) r false tm
def accepted : List (E5 × Nat) := [ev (foulByR .thrower .plain), ev (.respond .accept)]

/-! ## A-series (P1, Calls) -/

/-- A1: a foul called with the disc held, then the pass: play continues (16.2.1) though the call
stopped play (16.1). -/
theorem wA1 : GW (wit5 .A (catchBase ++ [ev (.call (.foul .receiving) .marker true .plain)]))
    (callsCl (wit5 .A (catchBase ++ [ev (.call (.foul .receiving) .marker true .plain)])) .pass =
        [.r_16_2_1] ∧
     statusAfter (wit5 .A (catchBase ++ [ev (.call (.foul .receiving) .marker true .plain)])) .pass =
        [.continuing]) := .mk' (by decide) (by decide)

/-- A2: an incomplete pass during a 16.2 continuation: no Calls clause on the landing. -/
theorem wA2 : GW (wit5 .A (catchBase ++ [ev .pass, ev (foulByR .receiver .plain)]))
    (callsCl (wit5 .A (catchBase ++ [ev .pass, ev (foulByR .receiver .plain)]))
      (.discDown .central) = []) := .mk' (by decide) (by decide)

/-- A3 / A3b: after 16.2.4.1 (a late foul, the play stands) and before "Play on": the play-on
window elapses, or the thrower passes: no Calls clause. -/
theorem wA3 : GW (wit5 .A (catchBase ++ [ev (foulByR .receiver .breachInAir)]))
    (callsCl (wit5 .A (catchBase ++ [ev (foulByR .receiver .breachInAir)]))
        (.limitExceeded .playOnWindow) = [] ∧
     callsCl (wit5 .A (catchBase ++ [ev (foulByR .receiver .breachInAir)])) .pass = []) :=
  .mk' (by decide) (by decide)

/-- A5 (DEC-001): a foul called while the pull is in the air gives 16.1 (stop) and 16.2.3
(continue); on the 16.2.3 branch the receiving team catches the pull and establishes possession:
only the reading-R2 clause `r_16_2_4_1_pull` fires. -/
theorem wA5 :
    callsCl (wit5 .A airPrefix) (foulByR .receiver .plain) = [.r_16_1_call, .r_16_2_3_called] ∧
    GW (wit5 .A (airPrefix ++ [ev (foulByR .receiver .plain) 1, ev (.catchDisc .offence)]))
      (callsCl (wit5 .A (airPrefix ++ [ev (foulByR .receiver .plain) 1, ev (.catchDisc .offence)]))
        (.possessionEstablished false (.field .central) false) = [.r_16_2_4_1_pull]) :=
  ⟨by decide, .mk' (by decide) (by decide)⟩

/-- A6: an infraction agreed to have had no effect: 16.3.2 stops play that never stopped. -/
theorem wA6 : GW (wit5 .A (catchBase ++ [ev (.call (.infraction .fastCount) .thrower false .plain)]))
    ((wit5 .A (catchBase ++ [ev (.call (.infraction .fastCount) .thrower false .plain)])).calls.status
        = .clear ∧
     statusAfter (wit5 .A (catchBase ++ [ev (.call (.infraction .fastCount) .thrower false .plain)]))
        (.respond .noEffect) = [.stopped]) := .mk' (by decide) (by decide)

/-- A8: a discussion stoppage cannot be retracted; A11 / A25: an injury or Spirit call cannot be
contested: no Calls clause. -/
theorem wA8_A11_A25 :
    GW (wit5 .A (catchBase ++ [ev .discuss]))
      (callsCl (wit5 .A (catchBase ++ [ev .discuss])) (.respond .retract) = []) ∧
    GW (wit5 .A (catchBase ++ [ev (.call (.injury .notByOpponent) .thrower false .plain)]))
      (callsCl (wit5 .A (catchBase ++ [ev (.call (.injury .notByOpponent) .thrower false .plain)])) (.respond .contest)
        = []) ∧
    GW (wit5 .A (catchBase ++ [ev (.call .spirit .thrower false .plain)]))
      (callsCl (wit5 .A (catchBase ++ [ev (.call .spirit .thrower false .plain)])) (.respond .contest)
        = []) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

/-- A13: a check while the call is pending; A21 (artefact, one slot): a second call; both with no
Calls clause. -/
theorem wA13_A21 : GW (wit5 .A (catchBase ++ [ev (foulByR .thrower .plain)]))
    (callsCl (wit5 .A (catchBase ++ [ev (foulByR .thrower .plain)])) (.check .defenderTouch true) = [] ∧
     callsCl (wit5 .A (catchBase ++ [ev (foulByR .thrower .plain)])) (foulByR .receiver .plain) = []) :=
  .mk' (by decide) (by decide)

/-- A14: play stopped awaiting a check and the thrower passes; A34 (artefact): a 10.5 "Disc In"
with no warning: no Calls clause. -/
theorem wA14_A34 : GW (wit5 .A (catchBase ++ accepted))
    (callsCl (wit5 .A (catchBase ++ accepted)) .pass = [] ∧
     callsCl (wit5 .A (catchBase ++ accepted)) (.check (.warnedDiscIn true) false) = []) :=
  .mk' (by decide) (by decide)

/-- A15 (via K14 reading R: the landed pull): a check by a defender touch with the disc on the
ground: no Calls clause. -/
theorem wA15 : GW (wit5 .A (landPrefix ++ accepted))
    ((wit5 .A (landPrefix ++ accepted)).pos.disc = .onGround true ∧
     callsCl (wit5 .A (landPrefix ++ accepted)) (.check .defenderTouch true) = []) :=
  .mk' (by decide) (by decide)

/-- A19 (a): an injury called while a pass is in the air: 16.1 vs 19.1.6, two successors. -/
theorem wA19a : GW (wit5 .A (catchBase ++ [ev .pass]))
    (callsCl (wit5 .A (catchBase ++ [ev .pass])) (.call (.injury .notByOpponent) .receiver false .plain) =
        [.r_16_1_attempt, .r_19_1_6] ∧
     (cands5 true .full (wit5 .A (catchBase ++ [ev .pass])) (.inl (.call (.injury .notByOpponent) .receiver false .plain))).length
        = 2) := .mk' (by decide) (by decide)

/-- A19 (b): an offside called during the pull; the pull lands: play resumes with no check
(7.5.2). -/
theorem wA19b : GW (wit5 .A (airPrefix ++ [ev (.call (.violation .offside) .receiver false .plain)]))
    (callsCl (wit5 .A (airPrefix ++ [ev (.call (.violation .offside) .receiver false .plain)]))
        (.discDown .central) = [.r_7_5_2_ground] ∧
     statusAfter (wit5 .A (airPrefix ++ [ev (.call (.violation .offside) .receiver false .plain)]))
        (.discDown .central) = [.clear]) := .mk' (by decide) (by decide)

/-- A22: a marking infraction claimed by a receiver (not entitled, 15.5) is handled like an
entitled one (`r_15_2`). -/
theorem wA22 : GW (wit5 .A catchBase)
    (callsCl (wit5 .A catchBase) (.call (.infraction .fastCount) .receiver false .plain) = [.r_15_2]) :=
  .mk' (by decide) (by decide)

/-- A23: players cannot agree about an infraction while play runs: 1.12, play stays clear. -/
theorem wA23 : GW (wit5 .A (catchBase ++ [ev (.call (.infraction .fastCount) .thrower false .plain)]))
    (callsCl (wit5 .A (catchBase ++ [ev (.call (.infraction .fastCount) .thrower false .plain)]))
        (.respond (.cannotAgree .current)) = [.r_1_12] ∧
     statusAfter (wit5 .A (catchBase ++ [ev (.call (.infraction .fastCount) .thrower false .plain)]))
        (.respond (.cannotAgree .current)) = [.clear]) := .mk' (by decide) (by decide)

/-- A26: a contested contact infraction: 18.1.2's reading vs 15.10, two successors. -/
theorem wA26 : GW (wit5 .A (catchBase ++ [ev (.call (.infraction .contact) .thrower false .plain)]))
    (callsCl (wit5 .A (catchBase ++ [ev (.call (.infraction .contact) .thrower false .plain)]))
        (.respond .contest) = [.r_15_10, .r_18_1_2_contactReading]) := .mk' (by decide) (by decide)

/-- A27: an egregious marking violation or a travel violation called while the pass is in the
air: 16.1 / 18.1.4 or 18.2.6 "play stops" vs 16.2.3 "play continues". -/
theorem wA27 : GW (wit5 .A (catchBase ++ [ev .pass]))
    (callsCl (wit5 .A (catchBase ++ [ev .pass]))
        (.call (.violation (.marking (some .egregious))) .thrower false .plain) =
        [.r_16_1_call, .r_18_1_4, .r_16_2_3_called] ∧
     callsCl (wit5 .A (catchBase ++ [ev .pass])) (.call (.violation .travel) .marker false .plain) =
        [.r_16_1_call, .r_18_2_6, .r_16_2_3_called]) := .mk' (by decide) (by decide)

/-- A31: play stopped awaiting a check, the thrower passes anyway (a frame under `full`), and a foul
is called with the pass in the air: 16.1 and 16.2.3 both fire. -/
theorem wA31 : GW (wit5 .A (catchBase ++ accepted ++ [ev .pass]))
    (callsCl (wit5 .A (catchBase ++ accepted ++ [ev .pass])) (foulByR .receiver .plain) =
        [.r_16_1_call, .r_16_2_3_called]) := .mk' (by decide) (by decide)

/-- A32: after a delay warning, "Disc In" while not stationary: no Calls clause. -/
theorem wA32 : GW (wit5 .A (catchBase ++ accepted ++ [ev (.delayWarning .check .defence)]))
    (callsCl (wit5 .A (catchBase ++ accepted ++ [ev (.delayWarning .check .defence)]))
        (.check (.warnedDiscIn false) false) = []) := .mk' (by decide) (by decide)

/-- A33: the late call is retracted before "Play on": "Play on" has no clause. -/
theorem wA33 : GW (wit5 .A (catchBase ++ [ev (foulByR .receiver .breachInAir), ev (.respond .retract)]))
    (callsCl (wit5 .A (catchBase ++ [ev (foulByR .receiver .breachInAir), ev (.respond .retract)]))
        .playOn = []) := .mk' (by decide) (by decide)

/-- A35: the call is accepted during a continuation; possession is then established: no Calls
clause. -/
theorem wA35 : GW (wit5 .A (catchBase ++ [ev .pass, ev (foulByR .receiver .plain),
      ev (.respond .accept), ev (.catchDisc .offence)]))
    (callsCl (wit5 .A (catchBase ++ [ev .pass, ev (foulByR .receiver .plain),
      ev (.respond .accept), ev (.catchDisc .offence)])) (.possessionEstablished false (.field .central) false)
        = []) := .mk' (by decide) (by decide)

/-! ## S-series (P2, StallCount) -/

/-- S1: an infraction is called and the marker keeps counting before any response (9.3 lists no
halt; 18.1.3 "resume" presupposes one): the count goes on. -/
theorem wS1 : GW (wit5 .A (counted5 3 ++ [ev (.call (.infraction .fastCount) .thrower false .plain)]))
    (stallClauses5 (wit5 .A (counted5 3 ++ [ev (.call (.infraction .fastCount) .thrower false .plain)]))
      .utter = [.r_9_1]) := .mk' (by decide) (by decide)

/-- S3 (provisional DEC-002): a breach called while the pass is in the air, the defence
intercepts, then the call is accepted: 9.5.1, 9.5.2 and 9.4 give different counts. -/
theorem wS3 : GW (wit5 .A (counted5 3 ++ [ev .pass, ev (foulByR .receiver .plain),
      ev (.catchDisc .defence), ev (.possessionEstablished false (.field .central) false)]))
    (stallTwoB5 (wit5 .A (counted5 3 ++ [ev .pass, ev (foulByR .receiver .plain),
      ev (.catchDisc .defence), ev (.possessionEstablished false (.field .central) false)]))
      (.respond .accept) = true) := .mk' (by decide) (by decide)

/-- S5: counting while the pass is in the air (9.3 does not forbid it). -/
theorem wS5 : GW (wit5 .A (counted5 3 ++ [ev .pass]))
    (stallClauses5 (wit5 .A (counted5 3 ++ [ev .pass])) .utter = [.r_9_1]) :=
  .mk' (by decide) (by decide)

/-- S6 (= B18): an accepted receiving foul that transfers possession: 9.5.2 (five) vs 9.4 (one). -/
theorem wS6 : GW (wit5 .A (counted5 4 ++ [ev .pass, ev (.catchDisc .offence),
      ev (.call (.foul .receiving) .otherDefender false .plain)]))
    (stallTwoB5 (wit5 .A (counted5 4 ++ [ev .pass, ev (.catchDisc .offence),
      ev (.call (.foul .receiving) .otherDefender false .plain)])) (.respond .accept) = true) :=
  .mk' (by decide) (by decide)

/-- S7: "Play on" closes nothing in StallCount (no clause). -/
theorem wS7 : GW (wit5 .A (counted5 3 ++ [ev (foulByR .receiver .breachInAir)]))
    (stallClauses5 (wit5 .A (counted5 3 ++ [ev (foulByR .receiver .breachInAir)])) .playOn = []) :=
  .mk' (by decide) (by decide)

/-- S8 (changes): a travel infraction contested, then accepted: on this global path only 18.2.5.2
fires (the 9.5.2 alternative of the P2 module witness does not occur here). -/
theorem wS8 : GW (wit5 .A (counted5 3 ++ [ev (.call (.infraction .travel) .marker true .plain),
      ev (.respond .contest)]))
    (stallClauses5 (wit5 .A (counted5 3 ++ [ev (.call (.infraction .travel) .marker true .plain),
      ev (.respond .contest)])) (.respond .accept) = [.r_18_2_5_2, .r_18_2_5_2] ∧
     stallTwoB5 (wit5 .A (counted5 3 ++ [ev (.call (.infraction .travel) .marker true .plain),
      ev (.respond .contest)])) (.respond .accept) = false) := .mk' (by decide) (by decide)

/-- S11: a pivot at an incorrect location while the count is paused (18.2.5.2): no StallCount
result. -/
theorem wS11 : GW (wit5 .A (counted5 3 ++ [ev (.call (.infraction .travel) .marker true .plain),
      ev (.respond .accept)]))
    (stallClauses5 (wit5 .A (counted5 3 ++ [ev (.call (.infraction .travel) .marker true .plain),
      ev (.respond .accept)])) (.pivotEstablished false) = [] ∧
     stallSomeNoResB5 (wit5 .A (counted5 3 ++ [ev (.call (.infraction .travel) .marker true .plain),
      ev (.respond .accept)])) (.pivotEstablished false) = true) := .mk' (by decide) (by decide)

/-- S13 (persists, reading R-a): a dropped pass (turnover) and the pick-up: no count yet (9.3.1);
the pivot is then established (StallCount has no Core clause for it when not paused: the P2
situational frame `frame_pivot`, so no result under `alphabet`); after it the count is uttered by
the plain `r_9_1` (play is live, 8.1.2/8.1.3), never by `r_9_1_pivotAfterTurnover`. -/
theorem wS13 :
    GW (wit5 .A (catchBase ++ [ev .pass, ev (.discDown .central), ev (.pickUp false)]))
      (stallClauses5 (wit5 .A (catchBase ++ [ev .pass, ev (.discDown .central), ev (.pickUp false)]))
          .utter = [] ∧
       stallClauses5 (wit5 .A (catchBase ++ [ev .pass, ev (.discDown .central), ev (.pickUp false)]))
          (.pivotEstablished true) = [] ∧
       stallSomeNoResB5 (wit5 .A (catchBase ++ [ev .pass, ev (.discDown .central), ev (.pickUp false)]))
          (.pivotEstablished true) = true) ∧
    GW (wit5 .A (catchBase ++ [ev .pass, ev (.discDown .central), ev (.pickUp false),
        ev (.pivotEstablished true)]))
      ((sview (wit5 .A (catchBase ++ [ev .pass, ev (.discDown .central), ev (.pickUp false),
        ev (.pivotEstablished true)]))).pivotAfterTurnover = true ∧
       stallClauses5 (wit5 .A (catchBase ++ [ev .pass, ev (.discDown .central), ev (.pickUp false),
        ev (.pivotEstablished true)])) .utter = [.r_9_1]) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

/-! ## G3 / Inv-P violations from the global search (DEC-023 step 2)

Each statement checked by `scripts/GlobalSearch.lean` (`g3InvViolations`) that the search found
violated gets a path from `start₅ ⟨A, _⟩` and a kernel check. These are findings about the
module-level assumptions (P2's `Assume_SC` AS-view widened by DEC-021, and P3's Inv-P), not rule
gaps by themselves. The statements not violated within the search bound are DEFERRED-005. -/

def isAwarded : Possession.DiscState → Bool
  | .awarded _ => true
  | _ => false

/-- G3 (AS-view): Possession's produced StallCount view satisfies `Stall.asViewP5`. -/
def g3AsViewB (g : G5) : Bool := Stall.asViewP5 (sview g)
/-- G3: a retrieval warning (8.5.2) is only held while a pivot is required. -/
def g3WarnB (g : G5) : Bool := !g.pos.retrievalWarned || g.pos.pivotReq != .none
/-- G3: 9.3.1's "once a pivot point is established after a turnover" flag excludes a pending pivot requirement. -/
def g3PATB (g : G5) : Bool := !(g.pos.pivotAfterTurnover && g.pos.pivotReq != .none)
/-- Inv-P (restated): an awarded disc has the turnover pivot requirement. -/
def invAwardB (g : G5) : Bool := !isAwarded g.pos.disc || g.pos.pivotReq == .afterTurnover
/-- Inv-P (restated): a 13.2 / stall-out call snapshot only while Calls' slot is pending. -/
def invSnapB (g : G5) : Bool :=
  !((match g.pos.pcall with | .called13_2 _ _ | .stallOutIncomplete _ => true | _ => false) &&
    g.calls.slot.isNone)

def handoverCall : Event := .call (.turnover .handover) .thrower false .plain

/-- G3-1 (AS-view): before the pull, the thrower calls a handover turnover (13.2.3); Calls opens
the call (`r_13_3_call`, `r_13_2_stop`) and Possession's `r_13_2_3` (transfer reading) fires with
the disc not in play, so StallCount sees "pivot required" with no disc in play: outside the AS-view.
The same pre-pull call gives the G3-2 and Inv-P-2 violations. -/
theorem wG3_asView : GW (wit5 .A [ev handoverCall 1])
    (callsCl startA handoverCall = [.r_13_3_call, .r_13_2_stop] ∧
     posClauses5 startA handoverCall =
       [[.r_8_1, .r_13_2_3, .r_13_2_deferred], [.r_8_1, .r_13_2_3, .r_13_2_deferred]] ∧
     (wit5 .A [ev handoverCall 1]).pos.disc = .notInPlay ∧
     g3AsViewB (wit5 .A [ev handoverCall 1]) = false) := .mk' (by decide) (by decide)

/-- G3-2 (`pivotAfterTurnover` stale): after that pre-pull call and a pivot, the pull is released
and lands: the landing sets the pull's pivot requirement while 9.3.1's "after a turnover" flag is
still set. -/
theorem wG3_pAT : GW (wit5 .A [ev handoverCall 1, ev (.pivotEstablished false), ev .pullReleased,
      ev (.discDown .central) 2])
    (g3PATB (wit5 .A [ev handoverCall 1, ev (.pivotEstablished false), ev .pullReleased,
      ev (.discDown .central) 2]) = false) := .mk' (by decide) (by decide)

/-- G3-3 (retrieval warning stale): the pull lands, the defence warns for slow retrieval (8.5.2),
and the pick-up takes the B6 reading-I2 successor (`r_8_1_2_noCarry_pickUp`: picked up at the
pivot location, so the pivot requirement ends); the 8.5.2 warning flag stays set with no pivot
required. -/
theorem wG3_warn : GW (wit5 .A [ev .pullReleased, ev (.discDown .central),
      ev (.delayWarning .retrieval .defence), ev (.pickUp false) 2])
    (posClauses5 (wit5 .A [ev .pullReleased, ev (.discDown .central),
        ev (.delayWarning .retrieval .defence)]) (.pickUp false) =
        [[.def_pickUp, .r_13_5, .r_8_1_2_noCarry_pickUp]] ∧
     g3WarnB (wit5 .A [ev .pullReleased, ev (.discDown .central),
      ev (.delayWarning .retrieval .defence), ev (.pickUp false) 2]) = false) :=
  .mk' (by decide) (by decide)

/-- Inv-P-1 (awarded): the pull is caught, the disc goes out of bounds (awarded, 11.x), and a pivot
is set at an incorrect location: `r_8_1_2_end` / `r_8_1_2_wrongLocation` end the pivot requirement
while the disc stays "awarded". -/
theorem wInvP_award : GW (wit5 .A [ev .pullReleased, ev (.catchDisc .offence), ev .discOut,
      ev (.pivotEstablished false)])
    (posClauses5 (wit5 .A [ev .pullReleased, ev (.catchDisc .offence), ev .discOut])
        (.pivotEstablished false) = [[.r_8_1_2_end, .r_8_1_2_wrongLocation]] ∧
     invAwardB (wit5 .A [ev .pullReleased, ev (.catchDisc .offence), ev .discOut,
      ev (.pivotEstablished false)]) = false) := .mk' (by decide) (by decide)

/-- Inv-P-2 (call snapshot): the pre-pull handover call is answered "incorrect": Calls closes the
slot, Possession has no clause (the `full` frame keeps the 13.2 snapshot). -/
theorem wInvP_snap : GW (wit5 .A [ev handoverCall, ev (.respond (.incorrect .current))])
    (posClauses5 (wit5 .A [ev handoverCall]) (.respond (.incorrect .current)) = [[]] ∧
     invSnapB (wit5 .A [ev handoverCall, ev (.respond (.incorrect .current))]) = false) :=
  .mk' (by decide) (by decide)

/-! ## Residue of the search triage (no named class, no candidate) -/

/-- Residue R1: a defender catches the untouched pull (K12) or a pass, and the disc then goes out
of bounds before possession is established: no Calls clause, no Possession clause. -/
theorem wRes_pos :
    GW (wit5 .A [ev .pullReleased, ev (.catchDisc .defence)])
      (callsCl (wit5 .A [ev .pullReleased, ev (.catchDisc .defence)]) .discOut = [] ∧
       posClauses5 (wit5 .A [ev .pullReleased, ev (.catchDisc .defence)]) .discOut = [[]] ∧
       posNoResB (wit5 .A [ev .pullReleased, ev (.catchDisc .defence)]) .discOut = true) ∧
    GW (wit5 .A (catchBase ++ [ev .pass, ev (.catchDisc .defence)]))
      (posClauses5 (wit5 .A (catchBase ++ [ev .pass, ev (.catchDisc .defence)])) .discOut = [[]] ∧
       posNoResB (wit5 .A (catchBase ++ [ev .pass, ev (.catchDisc .defence)])) .discOut = true) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

/-- Residue R2 (K20 follow-on): after the false start accepted before the release (K20: Calls
stopped, no call pending, `fs = awaitPivot`, disc not in play), a further "accept" has no Calls
clause and StartOfPlay has no result. -/
theorem wRes_start :
    GW (wit5 .A [ev (.call (.violation .falseStart) .marker false .plain), ev (.respond .accept)])
      (callsCl (wit5 .A [ev (.call (.violation .falseStart) .marker false .plain),
          ev (.respond .accept)]) (.respond .accept) = [] ∧
       (wit5 .A [ev (.call (.violation .falseStart) .marker false .plain),
          ev (.respond .accept)]).pos.disc = .notInPlay ∧
       startNoResB (wit5 .A [ev (.call (.violation .falseStart) .marker false .plain),
          ev (.respond .accept)]) (.respond .accept) = true) :=
  .mk' (by decide) (by decide)

/-! ## `fs_sync` (a) at depth 4: a time-out inside the 7.5.1 procedure (reviewer round 1)

The depth-4 G-seed run reported "Start's pivot step without a StallCount snapshot" here. That was
the search's proxy (the pending snapshot unchanged), not the statement of `fs_sync_a`: StallCount's
`r_7_5_1` does fire; its snapshot ("as if a time-out", class `timeOut`) equals the time-out snapshot
already pending. The situation itself, a time-out called by the thrower after the false start is
accepted and before the pivot, is logged as a candidate in the GAP-015 (d) / P6 family (20.3 inside
7.5.1's procedure). -/

def fsByMarker : Event := .call (.violation .falseStart) .marker false .plain

def pFsTO : List (E5 × Nat) :=
  catchPrefix ++ [ev fsByMarker, ev (.respond .accept), ev (.timeOut .thrower)]

theorem wFsSyncA_timeOut : GW (wit5 .A pFsTO)
    ((wit5 .A pFsTO).sop.fs = .awaitPivot ∧
     ((wit5 .A pFsTO).stall.pending.map (·.cls)) = some .timeOut ∧
     stallClauses5 (wit5 .A pFsTO) (.pivotEstablished false) = [.r_7_5_1, .r_7_5_1] ∧
     ((cands5 true .full (wit5 .A pFsTO) (.inl (.pivotEstablished false))).any fun g' =>
        g'.sop.fs == .restartAsTO && g'.stall.pending == (wit5 .A pFsTO).stall.pending) = true) :=
  .mk' (by decide) (by decide)

end UltimateLEAN.Play.P5
