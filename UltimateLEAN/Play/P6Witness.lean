import UltimateLEAN.Play.P6Sync

/-!
# P6 witnesses from the global start `start₆` (proposal P6 §2, §5.2, §6)

Every path starts at `start₆ ⟨A, e1⟩ n` (team `A` receives, both teams `n` time-outs). Unless
stated otherwise: `AfterGoal` on, `TOAccounting` on (the default, DEC-026), mode `full`; the
property at the end state is checked by `decide` on the modules' own candidates. A failure is
stated per module (which stage has no result, or two).

* Prefixes (`catchBase6` = the pull caught, possession established, the pivot established: no
  reading of K14).
* The DEC-026 / DEC-033 lemmas: `allot_matters` (L1), `noDecrement_core` (L31),
  `unequal_reach`.
* The L items, GAP-009 / 012 / 013 / 006 / 015 (d) witnesses, the QP6-fsTO changes (§6.2).
-/

namespace UltimateLEAN.Play.P6

set_option maxRecDepth 100000

/-! ## Prefixes -/

def rdy6 : List (Event × Nat) := [ev (.signalReady .offence), ev (.signalReady .defence)]
def airPrefix6 : List (Event × Nat) := rdy6 ++ [ev .pullReleased]
def catchPrefix6 : List (Event × Nat) :=
  airPrefix6 ++ [ev (.catchDisc .offence), ev (.possessionEstablished false (.field .central) false)]
def catchBase6 : List (Event × Nat) := catchPrefix6 ++ [ev (.pivotEstablished true)]
def counted6 (k : Nat) : List (Event × Nat) := catchBase6 ++ List.replicate k (ev .utter)

/-- The state a path reaches with the default layers (`AfterGoal` on, `TOAccounting` on). -/
abbrev w (n : Fin 3) (p : List (Event × Nat)) : G6 := wit6 true true n .A p

/-- **`prefix6_proj`**: the prefixes reach, for every `n`, states whose projection onto the P5
harness is P5's prefix state (the stand-in facts are all false on them). -/
theorem prefix6_proj :
    (∀ n, proj₅env (w n airPrefix6) = P5.wit5 .A P5.airPrefix) ∧
    (∀ n, proj₅env (w n catchPrefix6) = P5.wit5 .A P5.catchPrefix) := by
  refine ⟨fun n => ?_, fun n => ?_⟩ <;> (revert n; decide)

/-! ## Injury and technical events -/

def injT (c : InjuryCause := .notByOpponent) : Event := .call (.injury c) .thrower false .plain
def injR (c : InjuryCause := .notByOpponent) : Event := .call (.injury c) .receiver false .plain
def injM (c : InjuryCause := .notByOpponent) : Event := .call (.injury c) .marker false .plain
def techM : Event := .call .technical .marker false .plain
def foulM : Event := .call (.foul .receiving) .marker false .plain
def fsM : Event := .call (.violation .falseStart) .marker false .plain

/-! ## L1 (`allot_matters`), L31 (`noDecrement_core`), DEC-033 (`unequal_reach`) -/

/-- **`allot_matters`** (L1, Q1): the same path, `catchBase6 ++ [timeOut thrower]`, gives
Stoppages `[r_20_3, r_20_4]` at n = 0 and `[r_20_3]` alone at n = 1, 2 (Core; either
`TOAccounting` setting). -/
theorem allot_matters :
    GW true true 0 catchBase6
      (stopClauses (w 0 catchBase6) (.timeOut .thrower) = [[.r_20_3, .r_20_4]]) ∧
    GW true true 1 catchBase6
      (stopClauses (w 1 catchBase6) (.timeOut .thrower) = [[.r_20_3]]) ∧
    GW true true 2 catchBase6
      (stopClauses (w 2 catchBase6) (.timeOut .thrower) = [[.r_20_3]]) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

def pTO : List (Event × Nat) := catchBase6 ++ [ev (.timeOut .thrower), ev .timeOutEnds]

/-- **`noDecrement_core`** (L31, DEC-026): with `TOAccounting` off, a granted time-out and its
end leave the allotment at n; with the layer on it falls by one. -/
theorem noDecrement_core :
    GW true false 1 pTO ((wit6 true false 1 .A pTO).stop.toLeftA = 1) ∧
    GW true true 1 pTO ((w 1 pTO).stop.toLeftA = 0) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

def pCharge : List (Event × Nat) := catchBase6 ++ [ev (injT), ev (.playerChoice .chargeTO)]

/-- **`unequal_reach`** (DEC-033's condition): for n = 1 and n = 2, a 19.1.2 charge (Core, under
both `TOAccounting` settings) reaches `toLeftA ≠ toLeftB`. -/
theorem unequal_reach :
    GW true false 1 pCharge ((wit6 true false 1 .A pCharge).stop.toLeftA = 0 ∧
      (wit6 true false 1 .A pCharge).stop.toLeftB = 1) ∧
    GW true false 2 pCharge ((wit6 true false 2 .A pCharge).stop.toLeftA = 1 ∧
      (wit6 true false 2 .A pCharge).stop.toLeftB = 2) ∧
    GW true true 1 pCharge ((w 1 pCharge).stop.toLeftA = 0 ∧ (w 1 pCharge).stop.toLeftB = 1) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

/-! ## GAP-009, L24, L36, L37 (20.3 / 20.4) -/

/-- **GAP-009** (`gap009_P6`, primary: live, the disc **held**, n = 0, not provisional): at
"Stalling five" the thrower attempts a time-out with none left. Stoppages gives `[r_20_3, r_20_4]`
(L36, never headlined); on `r_20_4`'s branch (not granted) StallCount has no result. -/
theorem gap009_P6 : GW true true 0 (counted6 5)
    (stopClauses (w 0 (counted6 5)) (.timeOut .thrower) = [[.r_20_3, .r_20_4]] ∧
     stallSomeNoResB true (w 0 (counted6 5)) (.timeOut .thrower) = true) :=
  .mk' (by decide) (by decide)

def p009n1 : List (Event × Nat) :=
  counted6 5 ++ [ev (.timeOut .thrower), ev .timeOutEnds, ev (.check .defenderTouch true)]

/-- GAP-009 at n = 1 after one granted time-out (**provisional, depends on DEC-026**: reaching 0
needs `TOAccounting` on). -/
theorem gap009_P6_n1 : GW true true 1 p009n1
    ((w 1 p009n1).stop.toLeftA = 0 ∧
     stopClauses (w 1 p009n1) (.timeOut .thrower) = [[.r_20_3, .r_20_4]] ∧
     stallSomeNoResB true (w 1 p009n1) (.timeOut .thrower) = true) :=
  .mk' (by decide) (by decide)

/-- GAP-009, extra witness (the pass in the air, n = 0): only `r_20_4` fires, and StallCount has
no result: GAP-009's no-result stands alone. -/
theorem gap009_P6_air : GW true true 0 (counted6 5 ++ [ev .pass])
    (stopClauses (w 0 (counted6 5 ++ [ev .pass])) (.timeOut .thrower) = [[.r_20_4]] ∧
     stallSomeNoResB true (w 0 (counted6 5 ++ [ev .pass])) (.timeOut .thrower) = true) :=
  .mk' (by decide) (by decide)

/-- **L24** (GAP-009's dead-play part, re-stated, DEC-026; **changes**): with none left and play
dead (a stopping foul call pending), `r_20_3` fires alone: the time-out is granted, and
StallCount takes the snapshot. **Changes (QP1-noAttempt)** (provisional DEC-036): Calls has no
result under `alphabet` (play is dead). -/
theorem wL24 : GW true true 0 (counted6 5 ++ [ev foulM])
    (stopClauses (w 0 (counted6 5 ++ [ev foulM])) (.timeOut .thrower) = [[.r_20_3]] ∧
     qp1NoAttempt (w 0 (counted6 5 ++ [ev foulM])) (.timeOut .thrower) = true ∧
     stallSomeNoResB true (w 0 (counted6 5 ++ [ev foulM])) (.timeOut .thrower) = false) :=
  .mk' (by decide) (by decide)

/-- **L37** (review round 2: **QP6-attempt**, provisional DEC-036): the thrower has just released
a pass (in the air), play live, a time-out left: Calls' 16.1 attempt clause stops play
(`r_16_1_attempt_noCall`); Stoppages has no result (class QP6-attempt); under `alphabet` no global
successor (the Stoppages no-result). Leftover, pending (DEC-036 condition 5): nothing says what
happens to the pass in the air when play stops on a time-out attempt. **The `thrower` role denotes the
releaser while the disc is in the air** (Definitions "Thrower": "or the player who has just thrown
the disc prior to when the result of the throw has been determined"): Possession's current
thrower is the releaser's team (`lastThrower`, `throwerTeam current`), and Calls' entitlement and
StallCount's view read the same role. -/
theorem wL37 : GW true true 1 (catchBase6 ++ [ev .pass])
    (stopNoResB (w 1 (catchBase6 ++ [ev .pass])) (.timeOut .thrower) = true ∧
     qp6Attempt (w 1 (catchBase6 ++ [ev .pass])) (.timeOut .thrower) = true ∧
     noSuccB true true .alphabet (w 1 (catchBase6 ++ [ev .pass])) (.timeOut .thrower) = true ∧
     (w 1 (catchBase6 ++ [ev .pass])).pos.lastThrower = some .A ∧
     Possession.throwerTeam (w 1 (catchBase6 ++ [ev .pass])).pos .current = some .A ∧
     (w 1 (catchBase6 ++ [ev .pass])).pos.offence = .A) :=
  .mk' (by decide) (by decide)

/-! ## L2 (= GAP-015 (d) / GAP-016), L3, L4, L25 -/

/-- **L2** (`wL2`): after both readiness signals, before the pull, a time-out by any role has no
Stoppages result ("pending P6" answered). **Changes (QP1-noAttempt)** (review round 2, provisional
DEC-036): play is dead (8.1.1), so Calls has no result either under `alphabet`: two module
no-results (Calls' in the named class QP1-noAttempt, Stoppages' L2). -/
theorem wL2 : GW true true 1 rdy6
    (callsNoResB (w 1 rdy6) (.timeOut .receiver) = true ∧
     qp1NoAttempt (w 1 rdy6) (.timeOut .receiver) = true ∧
     stopNoResB (w 1 rdy6) (.timeOut .thrower) = true ∧
     stopNoResB (w 1 rdy6) (.timeOut .receiver) = true ∧
     stopNoResB (w 1 rdy6) (.timeOut .marker) = true ∧
     stopNoResB (w 1 rdy6) (.timeOut .otherDefender) = true) :=
  .mk' (by decide) (by decide)

/-- **L3** (re-stated, DEC-026): a time-out before the pull with none left is granted (`r_20_2`).
**Changes (QP1-noAttempt)** (provisional DEC-036): Calls has no result under `alphabet` (play is
dead), so under `alphabet` the step has no global successor; under `full` Calls' frame covers it. -/
theorem wL3 : GW true true 0 []
    (stopClauses (w 0 []) (.timeOut .receiver) = [[.r_20_2]] ∧
     qp1NoAttempt (w 0 []) (.timeOut .receiver) = true ∧
     callsNoResB (w 0 []) (.timeOut .receiver) = true ∧
     noSuccB true true .alphabet (w 0 []) (.timeOut .receiver) = true ∧
     noSuccB true true .full (w 0 []) (.timeOut .receiver) = false) :=
  .mk' (by decide) (by decide)

/-- **L4** (review round 2: **QP6-attempt**, provisional DEC-036): after the pull a receiver (or a
defender) calls a time-out in live play: Calls' 16.1 attempt clause stops play; Stoppages has no
clause (class QP6-attempt). -/
theorem wL4 : GW true true 1 catchBase6
    (qp6Attempt (w 1 catchBase6) (.timeOut .receiver) = true ∧
     qp6Attempt (w 1 catchBase6) (.timeOut .marker) = true) :=
  .mk' (by decide) (by decide)

/-- **L25**: a time-out during a running time-out: `r_20_3` fires again. -/
theorem wL25 : GW true true 2 (catchBase6 ++ [ev (.timeOut .thrower)])
    (stopClauses (w 2 (catchBase6 ++ [ev (.timeOut .thrower)])) (.timeOut .thrower) =
      [[.r_20_3]]) :=
  .mk' (by decide) (by decide)

/-! ## GAP-012, GAP-013 (19.1.2, 19.2.1.2) -/

def pInjT : List (Event × Nat) := counted6 7 ++ [ev (injT)]
def pWound : List (Event × Nat) := counted6 7 ++ [ev techM, ev (.limitExceeded (.wound .thrower))]

/-- **GAP-012** (`gap012_P6`, thrower; **provisional, depends on DEC-027**: the charge reads cause
`notByOpponent`): the two readings give two Stoppages results; on the R-charge branch, the
acceptance gives StallCount "six" (9.5.5) and "eight" (20.3.6 via 19.1.2). -/
theorem gap012_P6 :
    GW true true 1 pInjT
      (stopClauses (w 1 pInjT) (.playerChoice .chargeTO) =
        [[.r_19_1_2_charge, .r_19_1_2_chargeTO]]) ∧
    GW true true 1 (pInjT ++ [ev (.playerChoice .chargeTO)])
      (stallTwoB (w 1 (pInjT ++ [ev (.playerChoice .chargeTO)])) (.respond .accept) = true) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

/-- GAP-012, the receiver (L5: an injured receiver charges a time-out, "a 20.3 time-out that no
thrower called" under R-full; provisional DEC-027). -/
theorem gap012_receiver_P6 :
    GW true true 1 (counted6 7 ++ [ev (injR), ev (.playerChoice .chargeTO)])
      (stallTwoB (w 1 (counted6 7 ++ [ev (injR), ev (.playerChoice .chargeTO)]))
        (.respond .accept) = true) :=
  .mk' (by decide) (by decide)

/-- **GAP-012 (c)** (`gap012c_P6`, the wound, 19.2.1.2: **cause-free, not provisional,
primary**): the two readings of "charge their own team with a time-out" give two global
successors. -/
theorem gap012c_P6 : GW true true 1 pWound
    (stopClauses (w 1 pWound) (.playerChoice .chargeTO) =
       [[.r_19_2_1_2_charge, .r_19_2_1_2_chargeTO]] ∧
     twoSuccB true true .full (w 1 pWound) (.playerChoice .chargeTO) = true) :=
  .mk' (by decide) (by decide)

/-- **GAP-013** (`gap013w_P6`, the wound at n = 0: **cause-free, not provisional, primary**, the
first Lean witness of GAP-013; n = 0 is the standing Q1 parameter): no time-out left; "charge" has
no Stoppages result; under `alphabet` no global successor. ("Stay" also has no result, but 19.2.1.2
does not offer it: class QP6-option, not evidence; review round 1.) -/
theorem gap013w_P6 : GW true true 0 pWound
    (stopNoResB (w 0 pWound) (.playerChoice .chargeTO) = true ∧
     noSuccB true true .alphabet (w 0 pWound) (.playerChoice .chargeTO) = true ∧
     Stop.qp6Option (w 0 pWound).stop (.playerChoice .stay) = true) :=
  .mk' (by decide) (by decide)

/-- GAP-013 (`gap013_P6`, the injury at n = 0; **provisional, depends on DEC-027**). "Stay" is
QP6-option (19.1.2 does not offer it). -/
theorem gap013_P6 : GW true true 0 pInjT
    (stopNoResB (w 0 pInjT) (.playerChoice .chargeTO) = true ∧
     Stop.qp6Option (w 0 pInjT).stop (.playerChoice .stay) = true) :=
  .mk' (by decide) (by decide)

/-- GAP-013 at n = 1 after one earlier 19.1.2 charge (provisional DEC-027): the second injured
player of the same team finds none left. -/
def p013n1 : List (Event × Nat) :=
  pInjT ++ [ev (.playerChoice .chargeTO), ev (.respond .accept), ev (.check .defenderTouch true),
    ev (injT)]

theorem gap013_P6_n1 : GW true true 1 p013n1
    ((w 1 p013n1).stop.toLeftA = 0 ∧ stopNoResB (w 1 p013n1) (.playerChoice .chargeTO) = true) :=
  .mk' (by decide) (by decide)

/-- **L7** (= S10, provisional DEC-027): the choice made **after** Calls resolved the injury call:
the acceptance first, then the charge: StallCount has nothing on `playerChoice` (only 9.5.5's
count applied at the acceptance). -/
theorem wL7 : GW true true 1 (pInjT ++ [ev (.respond .accept)])
    (stallClauses true (w 1 (pInjT ++ [ev (.respond .accept)])) (.playerChoice .chargeTO) =
      [[], []]) :=
  .mk' (by decide) (by decide)

/-- **L29** (refuted in review round 1): an injury caused by an opponent and the player charges a
time-out: no Stoppages clause, but 19.1.3 does not offer a charge: class QP6-option, not a gap. -/
theorem wL29 : GW true true 1 (counted6 7 ++ [ev (injT .byOpponent)])
    (stopNoResB (w 1 (counted6 7 ++ [ev (injT .byOpponent)])) (.playerChoice .chargeTO) = true ∧
     Stop.qp6Option (w 1 (counted6 7 ++ [ev (injT .byOpponent)])).stop
       (.playerChoice .chargeTO) = true) :=
  .mk' (by decide) (by decide)

/-! ## 19.1.6 (L8, L34), 19.1.4 -/

/-- The receiver is injured while the pass is in the air; Calls lets play continue (19.1.6). -/
def pInjAir (c : InjuryCause) : List (Event × Nat) :=
  catchBase6 ++ [ev .pass, ev (injR c) 1, ev (.catchDisc .offence)]

/-- **L8** (provisional DEC-027, P7): the injury is the result of a foul by an opponent; the
receiver establishes possession: Calls ends the continuation, Stoppages has no clause. -/
theorem wL8 : GW true true 1 (pInjAir .byOpponentFoul)
    (stopNoResB (w 1 (pInjAir .byOpponentFoul))
      (.possessionEstablished false (.field .central) false) = true) :=
  .mk' (by decide) (by decide)

/-- `r_19_1_6` fires on the same path with an injury not caused by a foul (the choice becomes
due; the completion stands, `stands_19_1_6` on this path). -/
theorem w_r_19_1_6 : GW true true 1 (pInjAir .notByOpponent)
    (stopClauses (w 1 (pInjAir .notByOpponent))
      (.possessionEstablished false (.field .central) false) = [[.r_19_1_6]]) :=
  .mk' (by decide) (by decide)

/-- The injured receiver catches the pass for a goal (19.1.6's continuation). -/
def pInjGoal : List (Event × Nat) :=
  catchBase6 ++ [ev .pass, ev (injR) 1, ev (.catchDisc .offence),
    ev (.possessionEstablished true (.field .attackEZ) true)]

/-- **L34 (a)** (Core no-result, both `AfterGoal` settings; a gap candidate): the choice is still
pending at the next point: Stoppages has no `r_4_5` result. **L34 (b)** (a layer effect, never a
gap): with `AfterGoal` on, `playerChoice` after the goal has no successor; with it off it has. -/
theorem wL34 :
    GW true true 1 pInjGoal
      ((w 1 pInjGoal).score.goal.isSome = true ∧
       stopNoResB (w 1 pInjGoal) .pointStarts = true ∧
       noSuccB true true .full (w 1 pInjGoal) (.playerChoice .sub) = true) ∧
    GW false true 1 pInjGoal
      (stopNoResB (wit6 false true 1 .A pInjGoal) .pointStarts = true ∧
       noSuccB false true .full (wit6 false true 1 .A pInjGoal) (.playerChoice .sub) = false) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

/-- **19.1.4** (`r_19_1_4`): the injured thrower drops the disc due to the injury: Possession
keeps the slice ("retains possession"); `injuryDrop` is outside Stoppages' alphabet. -/
theorem w_r_19_1_4 : GW true true 1 (counted6 3 ++ [ev (injT)])
    (posClauses (w 1 (counted6 3 ++ [ev (injT)])) .injuryDrop = [[.r_19_1_4]]) :=
  .mk' (by decide) (by decide)

/-! ## 19.2.3 (L10, L39), the check-in (L27, L35) -/

/-- A technical called while the pass is in the air, then the pass comes down during the
stopped play (Possession: the 13.1.1 transfer and `r_8_1`'s withheld transfer, the known
`(r_13_1_1, r_8_1)` pair; the index takes `r_8_1`'s withheld branch). -/
def pTechAir : List (Event × Nat) :=
  catchBase6 ++ [ev .pass, ev techM, ev (.discDown .central) 1]

/-- **L10** (= A20; provisional DEC-030, DEC-032, DEC-034): 8.1 withheld the turnover ("no
turnover is possible"); the judgment "did not affect play" makes 19.2.3.1's "the completion or
turnover stands" transfer possession (`Pos.r_19_2_3_1`), and Stoppages' `r_19_2_3_1` fires on the
same step (`tech_sync_1`). -/
theorem wL10 : GW true true 1 pTechAir
    ((w 1 pTechAir).pos.offence = .A ∧
     stopClauses (w 1 pTechAir) (.affectsPlay false) = [[.r_19_2_3_1]] ∧
     posClauses (w 1 pTechAir) (.affectsPlay false) = [[.r_19_2_3_1]] ∧
     (cands6 true true .full (w 1 pTechAir) (.affectsPlay false)).all (·.pos.offence == .B)) :=
  .mk' (by decide) (by decide)

/-- The same path on 8.1's other branch: the 13.1.1 transfer during the stopped play
(`lastThrower := none`, the known `(r_13_1_1, r_8_1)` pair). -/
def pTechAir0 : List (Event × Nat) :=
  catchBase6 ++ [ev .pass, ev techM, ev (.discDown .central) 0]

/-- **L39** (review rounds 1–2). With the passer reading of 19.2.3.2's "the thrower" (Q3,
`Pos.r_19_2_3_2_passer`), the disc goes back to the passer on 8.1's withholding branch
(`pTechAir`), so the round-0 one-sided firing was an artefact. On 8.1's **transferring** branch
(`pTechAir0`) Possession has no result: a **modelling artefact, a limitation of Possession's
state** (the 13.1.1 transfer clears `lastThrower`, though the text has a referent: the player who
threw the pass), tied to the `(r_13_1_1, r_8_1)` overlap pair; not a candidate. -/
theorem wL39 :
    GW true true 1 pTechAir
      (stopClauses (w 1 pTechAir) (.affectsPlay true) = [[.r_19_2_3_2]] ∧
       posClauses (w 1 pTechAir) (.affectsPlay true) = [[.r_19_2_3_2_passer]]) ∧
    GW true true 1 pTechAir0
      (stopClauses (w 1 pTechAir0) (.affectsPlay true) = [[.r_19_2_3_2]] ∧
       posNoResB (w 1 pTechAir0) (.affectsPlay true) = true) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

/-- **L39 (b)** (review round 2, a **weak candidate**): a technical called before the pull, and
play "continued unknowingly"; the players agree it affected play: 19.2.3.2 "the disc goes back to
the thrower", but before the pull there is no thrower (a pull "is not considered a legal pass",
Definitions "Pull"). Stoppages' `r_19_2_3_2` fires; Possession has no result under either reading. -/
def pPrePullTech : List (Event × Nat) :=
  [ev (.call .technical .marker false .plain), ev .unknowingContinuation]

theorem wL39_prePull : GW true true 1 pPrePullTech
    (stopClauses (w 1 pPrePullTech) (.affectsPlay true) = [[.r_19_2_3_2]] ∧
     posNoResB (w 1 pPrePullTech) (.affectsPlay true) = true) :=
  .mk' (by decide) (by decide)

/-- **L27 (a)** (not provisional): the check-in while the injured player's choice is pending,
and after the choice to be substituted before the substitution: no Stoppages clause.
**L27 (b)**: the check-in before the 19.2.3 judgment. -/
theorem wL27 :
    GW true true 1 (pInjT ++ [ev (.respond .accept)])
      (stopNoResB (w 1 (pInjT ++ [ev (.respond .accept)])) (.check .defenderTouch true) = true) ∧
    GW true true 1 (pInjT ++ [ev (.respond .accept), ev (.playerChoice .sub)])
      (stopNoResB (w 1 (pInjT ++ [ev (.respond .accept), ev (.playerChoice .sub)]))
        (.check .defenderTouch true) = true) ∧
    GW true true 1 (pTechAir ++ [ev (.respond .accept)])
      (stopNoResB (w 1 (pTechAir ++ [ev (.respond .accept)])) (.check .defenderTouch true) =
        true) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

/-- **L40** (review round 1: an artefact of the earlier "technical call pending" guard, now
removed): the technical call is resolved (accepted) before the 19.2.3 judgment; "did not affect
play" now fires in both modules (`techAfter` alone, as 19.2.3 states). -/
theorem wL40 : GW true true 1 (pTechAir ++ [ev (.respond .accept)])
    (stopClauses (w 1 (pTechAir ++ [ev (.respond .accept)])) (.affectsPlay false) =
       [[.r_19_2_3_1]] ∧
     posClauses (w 1 (pTechAir ++ [ev (.respond .accept)])) (.affectsPlay false) =
       [[.r_19_2_3_1]]) :=
  .mk' (by decide) (by decide)

/-- **L35** (review round 2): with the DEC-036 touch the granted time-out also opens Calls'
attempt slot (play stopped), so the check-in during the 75 s is a check-in directly (10.1 closes the
attempt slot); Stoppages has no clause (`phase = running`). (The round-1 path, a foul called during
the 75 s, now finds the slot occupied: A21.) Provisional DEC-036. -/
def pL35 : List (Event × Nat) :=
  catchBase6 ++ [ev (.timeOut .thrower)]

theorem wL35 : GW true true 1 pL35
    (outcomes (w 1 pL35) (.check .defenderTouch true) = [.checkedIn false] ∧
     stopNoResB (w 1 pL35) (.check .defenderTouch true) = true) :=
  .mk' (by decide) (by decide)

/-! ## 19.3, 10.3, 19.2.1.2 (L11, L12, L13, L17, L19, L32, L33, L38) -/

/-- **L11**: the wounded thrower is substituted: `r_19_3_wound` vs `r_19_2_1_2_subbed`: two
global successors. -/
theorem wL11 : GW true true 1 pWound
    (stopClauses (w 1 pWound) (.substitute .thrower false) =
       [[.r_19_3_wound, .r_19_2_1_2_subbed]] ∧
     twoSuccB true true .full (w 1 pWound) (.substitute .thrower false) = true) :=
  .mk' (by decide) (by decide)

/-- **L12** (review round 1: ambiguous wording, two readings of 19.2.1.2's scope, not ranked): a
wound issue during a stoppage that is not technical (a foul call): the technical-only reading
`r_19_2_1_2_limit` has no clause, the any-stoppage reading `r_19_2_1_2_limit_any` fires. -/
theorem wL12 : GW true true 1 (catchBase6 ++ [ev foulM])
    (stopClauses (w 1 (catchBase6 ++ [ev foulM])) (.limitExceeded (.wound .thrower)) =
      [[.r_19_2_1_2_limit_any]]) :=
  .mk' (by decide) (by decide)

/-- **L33** (limitation of the single record, not a gap candidate): a second wound limit while the
first record is open: no clause. -/
theorem wL33 : GW true true 1 pWound
    (stopNoResB (w 1 pWound) (.limitExceeded (.wound .marker)) = true) :=
  .mk' (by decide) (by decide)

/-- **L13** (both scopes): after a 20.3 time-out (`phase = after`), the injured thrower is
substituted: 19.3 fires (`r_19_3`) while 20.3.3 "The thrower must remain the same" is broken
(`throwerSame_20_3_3` false). DEC-036 touch (provisional): the time-out also opened Calls' attempt
slot, which blocks any call until it closes (A21, one slot); here 16.3's agreement closes it before
the injury call (the check-in would also end `phase = after`). -/
def pL13 : List (Event × Nat) :=
  catchBase6 ++ [ev (.timeOut .thrower), ev .timeOutEnds, ev (.respond .noEffect), ev (injT)]

theorem wL13 : GW true true 1 pL13
    ((w 1 pL13).stop.phase = .after ∧
     stopClauses (w 1 pL13) (.substitute .thrower false) = [[.r_19_3]] ∧
     Stop.throwerSame_20_3_3 false (w 1 pL13).stop (.substitute .thrower false) = false ∧
     Stop.subForbidden_20_3_1 false (w 1 pL13).stop true = false) :=
  .mk' (by decide) (by decide)

/-- **L19**: a substitution during the point with no injury, wound, equipment or 19.3 right: no
Stoppages clause (and StartOfPlay's QP5-sub). -/
theorem wL19 : GW true true 1 (catchBase6 ++ [ev foulM])
    (stopNoResB (w 1 (catchBase6 ++ [ev foulM])) (.substitute .receiver false) = true) :=
  .mk' (by decide) (by decide)

/-- **L32**: the opposing team (defence, `B`) uses its 19.3 substitution for a player with faulty
equipment: `r_19_3` (a new right for `A`) and `r_19_3_opp` (the right is used): two results. -/
def pL32 : List (Event × Nat) := catchBase6 ++ [ev foulM, ev (.substitute .receiver true)]

theorem wL32 : GW true true 1 pL32
    (stopClauses (w 1 pL32) (.substitute .marker true) = [[.r_19_3, .r_19_3_opp]] ∧
     twoSuccB true true .full (w 1 pL32) (.substitute .marker true) = true) :=
  .mk' (by decide) (by decide)

/-- **L17** (`equipmentFix` in live play; review round 2: **QP6-attempt**, provisional DEC-036:
Calls' 16.1 attempt clause stops play) and **L38** (in dead play without a stoppage, before the
pull: Calls QP1-noAttempt, no Stoppages clause; GAP-028 (b), unaffected). -/
theorem wL17_L38 :
    GW true true 1 catchBase6 (qp6Attempt (w 1 catchBase6) (.equipmentFix .receiver) = true) ∧
    GW true true 1 [] (stopNoResB (w 1 []) (.equipmentFix .receiver) = true ∧
      qp1NoAttempt (w 1 []) (.equipmentFix .receiver) = true) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

/-- `r_10_3` fires during a stoppage (a foul call pending). -/
theorem w_r_10_3 : GW true true 1 (catchBase6 ++ [ev foulM])
    (stopClauses (w 1 (catchBase6 ++ [ev foulM])) (.equipmentFix .receiver) = [[.r_10_3]]) :=
  .mk' (by decide) (by decide)

/-! ## DEC-036 touch: how an attempt slot closes, and what StallCount does (review round 2 B1, B2) -/

/-- **Attempt closure** (provisional DEC-036). A receiver's refused time-out in live play opens an
attempt slot (`wL4`). Generic `respond accept` does not close it (Q4's acceptance and 15.11 concern a
call): Calls has no result (class QP1-attemptResponse). 15.9 closes it on `respond (incorrect _)`
(the receiver is on offence: 15.9.2, the disc back to the last non-disputed thrower); StallCount has
no result there (no snapshot for an attempt, 9.5.5 does not apply: 9.5's head with no sub-rule,
GAP-009's missing case). The check-in closes it too (10.1: "Whenever play stops during a point for
a ... stoppage ... play must restart as quickly as possible with a check"). -/
theorem wAttemptClose :
    GW true true 1 (catchBase6 ++ [ev (.timeOut .receiver)])
      ((w 1 (catchBase6 ++ [ev (.timeOut .receiver)])).calls.slot.map (·.kind) = some .attempt ∧
       callsNoResB (w 1 (catchBase6 ++ [ev (.timeOut .receiver)])) (.respond .accept) = true ∧
       outcomes (w 1 (catchBase6 ++ [ev (.timeOut .receiver)])) (.check .defenderTouch true) =
         [.checkedIn false] ∧
       stallSomeNoResB true (w 1 (catchBase6 ++ [ev (.timeOut .receiver)]))
         (.respond (.incorrect .current)) = true) :=
  .mk' (by decide) (by decide)

/-- **GAP-009 with the touch** (provisional DEC-036): on `r_20_4`'s branch Calls has also opened
an attempt slot on the same step; 20.4's "restarting play with a check" is the check-in, which closes
the slot (10.1) and ends Stoppages' `stopped20_4`; StallCount still has no result at the attempt
(GAP-009) and nothing at the check-in. -/
theorem gap009_P6_touch : GW true true 0 (counted6 5 ++ [ev (.timeOut .thrower) 1])
    ((w 0 (counted6 5 ++ [ev (.timeOut .thrower) 1])).stop.phase = .stopped20_4 ∧
     (w 0 (counted6 5 ++ [ev (.timeOut .thrower) 1])).calls.slot.map (·.kind) = some .attempt ∧
     outcomes (w 0 (counted6 5 ++ [ev (.timeOut .thrower) 1])) (.check .defenderTouch true) =
       [.checkedIn false] ∧
     stopClauses (w 0 (counted6 5 ++ [ev (.timeOut .thrower) 1])) (.check .defenderTouch true) =
       [[.fact_checkedIn]]) :=
  .mk' (by decide) (by decide)

/-! ## L20 and QP6-fsTO (§6.2) -/

/-- The P5 path `pFsTO` on G6: after the pull is caught, a false start is called by the marker and
accepted, and the thrower calls a time-out (granted, n = 1); then the pivot. -/
def pFsTO6 : List (Event × Nat) :=
  catchPrefix6 ++ [ev fsM, ev (.respond .accept), ev (.timeOut .thrower), ev (.pivotEstablished false)]

/-- **L20** (provisional DEC-014, DEC-017): with 7.5.1's restart pending (`fs = restartAsTO`) and
the real time-out running, the first `timeOutEnds` is the end of both time-outs at once:
Stoppages' `r_20_3_end` fires, and StallCount's clause for this step is 20.3.6 (`r_20_3_6`, the
R-full reading of 7.5.1 and the real time-out alike); no rule orders the two time-outs (reviewer
note: reported as part of L20, not settled by event order). On this path StallCount's pending
snapshot (taken at the time-out, and equal to 7.5.1's) has no number (`restartAt 1`: the count
never started before the false start), so 20.3.6's "maximum nine" is undefined and StallCount has
no result (GAP-003's 7.5.1 instance). The second `timeOutEnds` (7.5.1's "as if" time-out) has no
Stoppages result: QP6-fsTO. -/
theorem wL20 :
    GW true true 1 pFsTO6
      ((w 1 pFsTO6).sop.fs = .restartAsTO ∧ (w 1 pFsTO6).stop.phase = .running ∧
       stopClauses (w 1 pFsTO6) .timeOutEnds = [[.r_20_3_end]] ∧
       (w 1 pFsTO6).stall.pending.map (fun p => (p.cls, p.x)) = some (.timeOut, .restartAt 1) ∧
       stallSomeNoResB true (w 1 pFsTO6) .timeOutEnds = true) ∧
    GW true true 1 (pFsTO6 ++ [ev .timeOutEnds])
      ((w 1 (pFsTO6 ++ [ev .timeOutEnds])).stop.phase = .after ∧
       stopNoResB (w 1 (pFsTO6 ++ [ev .timeOutEnds])) .timeOutEnds = true) :=
  ⟨.mk' (by decide) (by decide), .mk' (by decide) (by decide)⟩

/-- P5's K9 path (`pK9`) on G6. -/
def pK9₆ : List (Event × Nat) :=
  airPrefix6 ++ [ev fsM, ev (.catchDisc .offence),
    ev (.possessionEstablished false (.field .central) false), ev (.respond .accept),
    ev (.pivotEstablished true)]

/-- **K9 / GAP-003 7.5.1 instance and the DEC-017 R-full continuation: changes (QP6-fsTO).**
`pK9` itself persists (the check: StartOfPlay restarts, StallCount has no result). Its R-full
continuation `timeOutEnds` now has no Stoppages result (QP6-fsTO; the P4/P5 stand-in always admitted
`timeOutEnds`), so under `alphabet` there is no global successor; under `full` there is one. -/
theorem wK9_P6 : GW true true 1 pK9₆
    ((w 1 pK9₆).sop.fs = .restartAsTO ∧
     stallSomeNoResB true (w 1 pK9₆) (.check .defenderTouch true) = true ∧
     stopNoResB (w 1 pK9₆) .timeOutEnds = true ∧
     noSuccB true true .alphabet (w 1 pK9₆) .timeOutEnds = true ∧
     noSuccB true true .full (w 1 pK9₆) .timeOutEnds = false) :=
  .mk' (by decide) (by decide)

/-! ## `possession_G1` restriction (P6) -/

/-- **`possession_G1_affectsPlay`** (finding): on `affectsPlay false` Possession changes the team
in possession (19.2.3.1's turnover stands), an event outside `Stall.turnoverEvent₃` (and outside
StallCount's and FieldLoc's alphabets: neither reacts to the turnover signal). -/
theorem possession_G1_affectsPlay : GW true true 1 pTechAir
    (Stall.turnoverEvent₃ (.affectsPlay false) = false ∧
     (cands6 true true .full (w 1 pTechAir) (.affectsPlay false)).all
       (fun g' => g'.pos.offence != (w 1 pTechAir).pos.offence &&
         g'.stall == (w 1 pTechAir).stall && g'.loc == (w 1 pTechAir).loc)) :=
  .mk' (by decide) (by decide)

end UltimateLEAN.Play.P6
