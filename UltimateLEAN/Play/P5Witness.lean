import UltimateLEAN.Play.PlayGaps5

/-!
# P5 candidates from the global start (proposal P5 §2, §6.2 step 4)

Every witness starts at `start₅ ⟨A, _⟩` and is run with the `AfterGoal` layer **on** under `full`
(`Reach5 true .full`, hence also with the layer off by `reach5_mono`). The failing step is stated
on `Step5`'s own stage candidates at the end state (P5 views and inputs). Unless a witness says
"via K14 reading R", its path uses no reading of K14 (`airPrefix`, `catchPrefix`).

None of these is a GAP entry yet: new IDs are assigned after the P5 refutation pass and the
reviewer's approval of the family map (proposal §6.1). Provisional dependencies are stated per
witness.
-/

namespace UltimateLEAN.Play.P5

open UltimateLEAN.Play.P3 (foulByMarker)
open Calls (CallOutcome)

set_option maxRecDepth 100000

/-! ## Helpers: module verdicts at a global state, on produced inputs -/

/-- The Calls outcomes produced at `g` on `e` (under `full`). -/
def ocs (g : G5) (e : Event) : List CallOutcome := ((callsC .full g (.inl e)).map (·.2.1)).eraseDups

/-- StartOfPlay has no result under `alphabet` for every produced outcome. -/
def startNoResB (g : G5) (e : Event) : Bool :=
  !(ocs g e).isEmpty && (ocs g e).all fun oc => (Start.candidates .alphabet (spview g, g.sop) e oc).isEmpty

/-- Possession has no result under `alphabet` for some produced outcome. -/
def posNoResB (g : G5) (e : Event) : Bool :=
  (ocs g e).any fun oc => (Possession.candidates .alphabet (pview g, g.pos) e oc).isEmpty

/-- Possession's Core clauses per produced outcome. -/
def posClauses5 (g : G5) (e : Event) : List (List Possession.Clause) :=
  (ocs g e).map fun oc => (Possession.coreCandidates (pview g) g.pos e oc).map (·.1)

/-- Possession gives two different Core results for some produced outcome. -/
def posTwoB5 (g : G5) (e : Event) : Bool :=
  (ocs g e).any fun oc =>
    let rs := Possession.coreCandidates (pview g) g.pos e oc
    rs.any fun a => rs.any fun b => a.2 != b.2

/-- FieldLoc's Core clauses per produced input. -/
def locClauses5 (g : G5) (e : Event) : List (List Field.Loc.Clause) :=
  (ocs g e).flatMap fun oc => ((posC .full g (.inl e) oc).map (·.2.1)).eraseDups.map fun po =>
    (Field.Loc.coreCandidates (lview g) g.loc e (oc, po)).map (·.1)

def locTwoB5 (g : G5) (e : Event) : Bool :=
  (ocs g e).any fun oc => ((posC .full g (.inl e) oc).map (·.2.1)).any fun po =>
    let rs := Field.Loc.coreCandidates (lview g) g.loc e (oc, po)
    rs.any fun a => rs.any fun b => a.2 != b.2

/-- No global successor under `alphabet` (layer on). -/
def globalNoResB (g : G5) (e : E5) : Bool := (cands5 true .alphabet g e).isEmpty

/-- No Core clause fires in any module on any global step under `full`. -/
def noCoreB (g : G5) (e : E5) : Bool := (cands5C .full g e).all fun x => !x.2

def rdy : List (E5 × Nat) := [ev (.signalReady .offence), ev (.signalReady .defence)]
def falseStartD : Event := .call (.violation .falseStart) .marker false .plain
def offsideO : Event := .call (.violation .offside) .receiver false .plain
/-- The goal call by the offence (the catcher, now the thrower), P5 review: the defence contests. -/
def goalCall : Event := .call .goal .thrower false .plain

/-- A global witness: reachable from the start (layer on, hence off) and the check holds. -/
structure GW (g : G5) (P : Prop) : Prop where
  reach : Reach5 true .full g
  reachOff : Reach5 false .full g
  holds : P

theorem GW.mk' {p : List (E5 × Nat)} {P : Prop} (h₀ : (runPath5 true .full startA p).isSome = true)
    (h : P) : GW (wit5 .A p) P :=
  ⟨reach_wit5 .A h₀, reach5_mono (reach_wit5 .A h₀), h⟩

/-! ## K1 (4.5.1 vs 14.2), K2 check (DEC-020) -/

def pK1 : List (E5 × Nat) := goalPathO ++ [ev goalCall, ev (.respond .contest)]

/-- **K1** [GAP-014] (provisional DEC-012, DEC-019): a goal by the receiving team; the catcher calls
"goal" (14.2) and the defence contests (P5 review: the offence calls, the defence contests; the
verdict is unchanged from the earlier form with the marker calling); `pointStarts` is admitted (4.5.1 "immediately") and Calls'
`r_4_5` discards the contested goal call: the old point is never restarted with a check. -/
theorem wK1 :
    GW (wit5 .A pK1)
      ((wit5 .A pK1).score.goal = some .A ∧
       (wit5 .A pK1).calls.slot.any (fun p => p.kind == .goal && p.wasContested) = true ∧
       (cands5 true .full (wit5 .A pK1) (.inl .pointStarts)).map (·.calls) = [Calls.init]) :=
  .mk' (by decide) (by decide)

def pK2 : List (E5 × Nat) := pK1 ++ [ev (.respond (.cannotAgree .previous))]

/-- **K2 check** [GAP-014] (DEC-020): after the contested goal call cannot be agreed (1.12: return to the
previous thrower), Score's goal is still recorded (`some A`), and `pointStarts` still gives the
next pull to team B. K2's failing step is gone (DEC-020); the remaining finding, "the goal is
disputed and the disc returned, yet the goal stands and the next point can start", is filed
under K1. -/
theorem wK2 :
    GW (wit5 .A pK2)
      ((wit5 .A pK2).score.goal = some .A ∧
       (cands5 true .full (wit5 .A pK2) (.inl .pointStarts)).map (·.pos.offence) = [.B]) :=
  .mk' (by decide) (by decide)

/-! ## K3, K4, K5, K6 -/

/-- **K3** [GAP-015] (7.2): the pull is released before either team signals readiness: StartOfPlay has no
result under `alphabet` (no global successor); under `full` its situational frame covers it. -/
theorem wK3 :
    GW startA (startNoResB startA .pullReleased = true ∧
      globalNoResB startA (.inl .pullReleased) = true) :=
  .mk' (p := []) (by decide) (by decide)

/-- **K4** [GAP-015] (7.1.1, D2 coverage): `limitExceeded pullPrep` has no result in StartOfPlay under
`alphabet`, and no Core clause in any module fires on it under `full`. -/
theorem wK4 :
    GW startA (startNoResB startA (.limitExceeded .pullPrep) = true ∧
      noCoreB startA (.inl (.limitExceeded .pullPrep)) = true) :=
  .mk' (p := []) (by decide) (by decide)

/-- **K5** [GAP-015 (d), merged from GAP-016] (20.2 vs 20.3; provisional P6): a time-out by the thrower after both teams signalled
readiness and before the pull: StallCount has no result under `alphabet` for every produced
input. -/
theorem wK5 : GW (wit5 .A rdy) (stallNoResB5 (wit5 .A rdy) (.timeOut .thrower) = true) :=
  .mk' (by decide) (by decide)

/-- **K6** [GAP-015] (5.3): (a) a substitution after the receiving team signalled readiness and before the
pull; (b) a substitution before the first point of the game (no goal yet): StartOfPlay has no
result under `alphabet`. -/
theorem wK6 :
    GW (wit5 .A [ev (.signalReady .offence)])
      (startNoResB (wit5 .A [ev (.signalReady .offence)]) (.substitute .thrower false) = true) ∧
    GW startA (startNoResB startA (.substitute .thrower false) = true) :=
  ⟨.mk' (by decide) (by decide), .mk' (p := []) (by decide) (by decide)⟩

/-! ## K7 (7.5, 16.1, 8.1.3) -/

def pK7 : List (E5 × Nat) := rdy ++ [ev falseStartD]

/-- **K7 (i)** [GAP-017]: a false start is called before the release (play stops, 16.1); the pull is then
released while Calls is stopped: StartOfPlay's 7.2 permission and Possession's 7.1 release fire,
the pull is in the air in dead play (8.1.3), and nothing restarts play. -/
theorem wK7i :
    GW (wit5 .A pK7)
      ((wit5 .A pK7).calls.status = .stopped ∧
       (cands5 true .full (wit5 .A pK7) (.inl .pullReleased)).map
          (fun g => (g.calls.status, g.pos.disc)) = [(.stopped, .inAir (.pull false))]) :=
  .mk' (by decide) (by decide)

def pK7ii : List (E5 × Nat) :=
  pK7 ++ [ev .pullReleased, ev (.catchDisc .offence), ev .catchLost]

/-- **K7 (ii)** [GAP-017] (precedence open: the Textual candidate row): with the false-start call pending,
the receiving team touches the pull and drops it: Possession gives `r_8_1` (dead play, no
turnover, 16.1) and `r_7_8` / `r_13_1_4` (dropped-pull turnover, 7.5 "(7.8 still applies)"). -/
theorem wK7ii :
    GW (wit5 .A pK7ii)
      (posClauses5 (wit5 .A pK7ii) (.discDown .central) =
          [[.r_13_1_1, .r_13_1_4, .r_8_1, .r_7_8]] ∧
       posTwoB5 (wit5 .A pK7ii) (.discDown .central) = true) :=
  .mk' (by decide) (by decide)

/-! ## K8, K9 (7.5.1) -/

def pK9 : List (E5 × Nat) :=
  airPrefix ++ [ev falseStartD, ev (.catchDisc .offence),
    ev (.possessionEstablished false (.field .central) false), ev (.respond .accept),
    ev (.pivotEstablished true)]

/-- **K9** [GAP-003] (7.5.1, 20.3.6; GAP-003's 7.5.1 instance; provisional DEC-014, DEC-017): a false
start called while the pull is in the air, the receiver catches, the call is accepted, the pivot
is established: StallCount's 7.5.1 snapshot holds a count with no number said (`restartAt 1`).
At the check-in StartOfPlay restarts play (`r_7_5_1_restart`) but StallCount has no result:
20.3.6's "maximum nine" has no x (`fs_sync` (b)'s converse fails here). -/
theorem wK9 :
    GW (wit5 .A pK9)
      ((wit5 .A pK9).sop.fs = .restartAsTO ∧
       (wit5 .A pK9).stall.pending.map (fun p => (p.cls, p.x)) =
          some (.timeOut, .restartAt 1) ∧
       stallNoResB5 (wit5 .A pK9) (.check .defenderTouch true) = true ∧
       (ocs (wit5 .A pK9) (.check .defenderTouch true)).all
          (fun oc => Start.g_r_7_5_1_restart (wit5 .A pK9).sop (.check .defenderTouch true) oc)
          = true) :=
  .mk' (by decide) (by decide)

/-- **`fs_sync_b_converse_fails`**: the step of `wK9` is a reachable state where StartOfPlay's
7.5.1 restart fires and StallCount's does not. -/
theorem fs_sync_b_converse_fails :
    ∃ g i, Reach5 true .full g ∧ Start.g_r_7_5_1_restart g.sop (.check .defenderTouch true) i.1.2 = true ∧
      Stall.g_r_7_5_1_check (sview g) g.stall (.check .defenderTouch true) i = false :=
  ⟨wit5 .A pK9, (((), .checkedIn false), ⟨false, false⟩), wK9.reach, by decide, by decide⟩

def pK8pre : List (E5 × Nat) :=
  airPrefix ++ [ev falseStartD, ev (.catchDisc .offence), ev .catchLost, ev (.discDown .central)]

/-- **K8** [GAP-018] (7.5, 7.5.1 vs 7.8 / 13.7; provisional DEC-014): a false start is called while the pull
is in the air; the receiving team touches and drops the pull (7.8 "still applies": a turnover, the
pulling team is now the offence) and the false start is then accepted. Calls resolves the call
with the caller on the side that is now the **offence**, so StartOfPlay's 7.5.1 resolution does
not fire and StartOfPlay and Possession have no result on the acceptance under `alphabet` (under
`full` frames keep `fs = none` and the turnover pivot): 7.5.1's remedy (7.5.1: "If the defence chooses to call a false start, the thrower must establish a pivot point as per
7.9, 7.10, 7.11, or 7.12 and then play restarts as soon as possible as if a time-out had been
called at that location")
and the dropped-pull turnover are not reconciled. -/
theorem wK8 :
    GW (wit5 .A pK8pre)
      ((wit5 .A pK8pre).pos.offence = .B ∧ (wit5 .A pK8pre).pos.pivotReq = .afterTurnover ∧
       startNoResB (wit5 .A pK8pre) (.respond .accept) = true ∧
       posNoResB (wit5 .A pK8pre) (.respond .accept) = true ∧
       (cands5 true .full (wit5 .A pK8pre) (.inl (.respond .accept))).map (·.sop.fs) = [.none]) :=
  .mk' (by decide) (by decide)

/-- **K20** [GAP-017 (i), merged from GAP-018 (a)] (7.5.1, 7.3): a false start called and accepted **before the pull is
released**: StartOfPlay records the 7.5.1 remedy (`fs := awaitPivot`) while no thrower holds the
disc (Inv-SP "fs ≠ none → disc ≠ notInPlay" violated), and Possession and StallCount have no
result on the acceptance. 7.5.1 ("If the defence chooses to call a false start, the thrower must establish a pivot point as per
7.9, 7.10, 7.11, or 7.12 and then play restarts as soon as possible as if a time-out had been
called at that location")
presupposes a thrower who can establish a pivot point. -/
theorem wK20 :
    GW (wit5 .A pK7)
      (posNoResB (wit5 .A pK7) (.respond .accept) = true ∧
       stallNoResB5 (wit5 .A pK7) (.respond .accept) = true ∧
       (cands5 true .full (wit5 .A pK7) (.inl (.respond .accept))).map
          (fun g => (g.sop.fs, g.pos.disc)) = [(.awaitPivot, .notInPlay)]) :=
  .mk' (by decide) (by decide)

/-! ## K10, K11 (7.5.2) -/

def pK10 : List (E5 × Nat) := airPrefix ++ [ev offsideO]

/-- **K10** [GAP-019] (7.5.2; provisional DEC-001): the receiving team calls offside while the pull is in
the air and then catches it anyway ("must let the disc hit the ground untouched"): the catch is
an ordinary catch in every module, with the offside call still pending; no consequence is stated
or encoded. -/
theorem wK10 :
    GW (wit5 .A pK10)
      ((cands5 true .full (wit5 .A pK10) (.inl (.catchDisc .offence))).map
          (fun g => (g.pos.disc, g.calls.slot.map (·.kind))) =
        [(.caught .offence (.pull true), some (.violation .offside))]) :=
  .mk' (by decide) (by decide)

def pK11 : List (E5 × Nat) := rdy ++ [ev offsideO, ev .pullReleased]

/-- **K11** [not in GAPS.md, precedence only] (7.5.2 vs 7.10; precedence): offside called before the release, the pull lands:
FieldLoc gives `r_7_10` and `r_7_5_2_brick` (resolved by the P5 SpecificText row). -/
theorem wK11 :
    GW (wit5 .A pK11)
      (locClauses5 (wit5 .A pK11) (.discDown .central) =
          [[.r_7_10, .r_13_9, .r_7_5_2_brick], [.r_7_10, .r_7_5_2_brick]] ∧
       locTwoB5 (wit5 .A pK11) (.discDown .central) = true) :=
  .mk' (by decide) (by decide)

/-! ## K12, K14, K15, K16 -/

def pK12 : List (E5 × Nat) := airPrefix ++ [ev (.catchDisc .defence)]

/-- **K12** [GAP-019] (7.7, 13.1.2): a defender catches the untouched pull (7.7 forbids it, no consequence
stated). Possession has no result on the defender's `possessionEstablished` under `alphabet`
(13.1.2 needs "a pass"; "The pull is not considered a legal pass"). StartOfPlay also has no result
on the catch itself (QP5-touch). -/
theorem wK12 :
    GW (wit5 .A pK12)
      (posNoResB (wit5 .A pK12) (.possessionEstablished false (.field .central) false) = true) ∧
    GW (wit5 .A airPrefix) (startNoResB (wit5 .A airPrefix) (.catchDisc .defence) = true) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

/-- **K14** [GAP-020] (= B4; 13.1.1 vs 7.10, DEC-015): the untouched pull lands in the central zone:
Possession gives `r_13_1_1` (turnover, reading L) and `r_7_10_land` (retention, reading R). -/
theorem wK14 :
    GW (wit5 .A airPrefix)
      (posClauses5 (wit5 .A airPrefix) (.discDown .central) = [[.r_13_1_1, .r_7_10_land]] ∧
       posTwoB5 (wit5 .A airPrefix) (.discDown .central) = true ∧
       posClauses5 (wit5 .A airPrefix) .discOut = [[.r_13_1_3, .r_7_12_land]]) :=
  .mk' (by decide) (by decide)

/-- **K15** [GAP-021] (= F25; provisional DEC-009, DEC-025): the receiver catches the pull and the
catch is out of bounds: only `r_11_4` (turnover) fires. (P5 round 2 also had 7.8's reading R-b,
`r_7_8_oob`, removed from Core by DEC-025.) -/
theorem wK15 :
    GW (wit5 .A (airPrefix ++ [ev (.catchDisc .offence)]))
      (posClauses5 (wit5 .A (airPrefix ++ [ev (.catchDisc .offence)])) .discOut = [[.r_11_4]] ∧
       posTwoB5 (wit5 .A (airPrefix ++ [ev (.catchDisc .offence)])) .discOut = false) :=
  .mk' (by decide) (by decide)

def pDrop : List (E5 × Nat) := airPrefix ++ [ev (.catchDisc .offence), ev .catchLost]

/-- **R-a on `discOut`** (Step B observation, encoding): the touched pull goes out of bounds after
a drop: both `r_7_8` (reading R-a, the 13.1.4 effect) and `r_13_1_3` fire. At this state their results
coincide (no determinism failure); the pair is in `overlapList` because the symbolic overlap
proof finds views where the disc states differ (not witnessed from the global start). -/
theorem w_r_7_8_out :
    GW (wit5 .A pDrop)
      (posClauses5 (wit5 .A pDrop) .discOut = [[.r_13_1_3, .r_7_8]] ∧
       posTwoB5 (wit5 .A pDrop) .discOut = false) :=
  .mk' (by decide) (by decide)

/-- **K16** [folded into GAP-018] (7.5 "the offence"): after the dropped-pull turnover the pulling team (B) is the
offence, and `offTouched` keeps the original receivers' touch. -/
theorem wK16 :
    GW (wit5 .A (pDrop ++ [ev (.discDown .central)]))
      ((wit5 .A (pDrop ++ [ev (.discDown .central)])).pos.offence = .B ∧
       (wit5 .A (pDrop ++ [ev (.discDown .central)])).sop.offTouched = true) :=
  .mk' (by decide) (by decide)

/-! ## G1 at `pointStarts`, the turnover signal (K19) -/

/-- **`possession_G1_pointStarts`** (finding): at the goal state, `pointStarts` changes the team in
possession (4.5.3) and Possession's signal reports a turnover with cause `returned`, on an event
outside `Stall.turnoverEvent₃` (G1 as stated in P3 fails; StallCount's AS-turn is violated on
the produced input). -/
theorem possession_G1_pointStarts :
    GW (wit5 .A goalPathO)
      (Stall.turnoverEvent₃ .pointStarts = false ∧
       (posC .full (wit5 .A goalPathO) (.inl .pointStarts) .quiet).map
          (fun x => (x.1.offence, x.2.1.turnover, x.2.1.cause)) =
        [(.B, true, some .returned)]) :=
  .mk' (by decide) (by decide)

/-! ## Theorem 2 does not depend on K14's reading (correction to the Step A claim) -/

/-- **`theorem2_readingL`**: the abstraction `alpha₅` forgets which team holds the disc, so
"α after pull, land, pick up = `Legacy.start`" (PLAN §5.1 theorem 2) also holds through the
reading-L landings (`r_13_1_1`, the pulling team picks up): every landing successor abstracts to
`Legacy.start`, and from each a pick-up step leads to a state abstracting to `Legacy.start`.
What depends on reading R is only `prefix_land` (the projection is `start₄` / `posStart`, whose
receivers are the receiving team), not theorem 2 itself. -/
theorem theorem2_readingL :
    (∀ g ∈ landSuccs, alpha₅ g = UltimateLEAN.start) ∧
    (∀ g ∈ landSuccs, ∃ g' ∈ cands5 true .full g (.inl (.pickUp false)),
      alpha₅ g' = UltimateLEAN.start) := by
  decide

end UltimateLEAN.Play.P5
