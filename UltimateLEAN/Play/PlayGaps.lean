import UltimateLEAN.Play.Alpha
import UltimateLEAN.Play.CallsWitness

/-!
# Carried gaps (PLAN.md §5.2; proposal P2 §6.3)

Witness form (option (a) of the review):
1. the witness state `g` is reached under `full` from `start₂` (`Reach2 .full g`, by `decide`
   on `runPath2`);
2. the failing step is shown **on the StallCount stage under `alphabet`**, for the inputs
   (Calls outcome, stand-in signal) that Calls and the stand-in actually produce from `g` under
   `full` (`StageInput`); "fails" is `NoResult` or two different Core results;
3. for two-result gaps the composite also has two successors under `full`;
4. `alpha` of the state before τ of the legacy event equals the legacy witness state.

The stand-in environment replaces P3–P7, so these witnesses show that GAP-001..012 persist in
the Play model **given the stand-in contract** (proposal §0.1, D7). Their GAP IDs and legacy
witnesses are unchanged. GAP-011 is deferred to P7 (two pending calls), GAP-013 to P6
(time-out accounting).

No witness here depends on DEC-002: on no path does the offence change between a call and its
resolution.
-/

namespace UltimateLEAN.Play.P2

open Calls (CallsSlice)

set_option maxRecDepth 100000

/-! ## Paths -/

/-- The receiving team picks up the pull and establishes a pivot (`start₂` has the pull on the
ground). -/
def base : List (E2 × Nat) := [ev (.pickUp false), ev (.pivotEstablished true)]

/-- ... then the marker says `n` numbers. -/
def counted (n : Nat) : List (E2 × Nat) := base ++ List.replicate n (ev .utter)

/-- The state a path reaches under `full` (or `start₂` if the path fails; every path below is
checked not to fail). -/
def wit (p : List (E2 × Nat)) : G2 := (runPath2 .full start₂ p).getD start₂

/-- Reachability of a witness, from the check that its path does not fail. -/
theorem reach_wit {p : List (E2 × Nat)} (h : (runPath2 .full start₂ p).isSome = true) :
    Reach2 .full (wit p) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  have : wit p = t := by simp [wit, ht]
  rw [this]
  exact reach_of_run p ht

/-- The Calls Core clauses that fire from `g` on `e`. -/
def callsClauses (g : G2) (e : Event) : List Calls.Clause :=
  (Calls.coreCandidates (cview g) g.calls e).map (·.1)

/-- The StallCount Core clauses that fire from `g` on `e`, over all produced inputs. -/
def stallClauses (g : G2) (e : Event) : List Stall.Clause :=
  (stageInputs g e).flatMap fun i => (Stall.coreCandidates (sview g) g.stall e i).map (·.1)

/-- The precise shape of a carried NoResult witness: `g₀` (with `alpha g₀` the legacy
witness state) reaches `g` by τ's first steps; at `g`, the StallCount stage has no result
under `alphabet` (and under `coreOnly`) on every produced input, and its situational frame
covers the step under `full`. -/
structure NoResultWitness (g₀ g : G2) (pre : List (E2 × Nat)) (e : Event) (s₀ : UltimateLEAN.State) :
    Prop where
  reach : Reach2 .full g₀
  alpha_eq : alpha g₀ = s₀
  path : Steps (Step2 .full) g₀ (pre.map Prod.fst) g
  inputs : ∃ i, StageInput g e i
  noAlphabet : ∀ i, StageInput g e i → NoResult Stall.stage.rel .alphabet (stallAt g) e i
  noCore : ∀ i, StageInput g e i → NoResult Stall.stage.rel .coreOnly (stallAt g) e i
  frameCovers : ∀ i, StageInput g e i → Stall.stage.Step .full (stallAt g) e i g.stall () false

theorem NoResultWitness.mk' {p pre : List (E2 × Nat)} {e : Event} {s₀ : UltimateLEAN.State}
    (h₀ : (runPath2 .full start₂ p).isSome = true) (ha : alpha (wit p) = s₀)
    (hp : runPath2 .full (wit p) pre = some (wit (p ++ pre)))
    (hn : noResB .alphabet (wit (p ++ pre)) e = true)
    (hc : noResB .coreOnly (wit (p ++ pre)) e = true)
    (hf : frameCoversB (wit (p ++ pre)) e = true) :
    NoResultWitness (wit p) (wit (p ++ pre)) pre e s₀ :=
  ⟨reach_wit h₀, ha, steps_of_run hp, (noRes_of hn).1, (noRes_of hn).2, (noRes_of hc).2,
    frameCovers_of hf⟩

/-- The precise shape of a carried two-result witness: as above, and at `g` the StallCount
stage has two different Core results `s₁ ≠ s₂` on one produced input, under `alphabet` and
under `full`; the composite has two successors under `full`. -/
structure TwoResultWitness (g₀ g : G2) (pre : List (E2 × Nat)) (e : Event)
    (s₀ : UltimateLEAN.State) (s₁ s₂ : Stall.Slice) : Prop where
  reach : Reach2 .full g₀
  alpha_eq : alpha g₀ = s₀
  path : Steps (Step2 .full) g₀ (pre.map Prod.fst) g
  alphabet : ∃ i, StageInput g e i ∧ Stall.stage.Step .alphabet (stallAt g) e i s₁ () true ∧
    Stall.stage.Step .alphabet (stallAt g) e i s₂ () true ∧ s₁ ≠ s₂
  full : ∃ i, StageInput g e i ∧ Stall.stage.Step .full (stallAt g) e i s₁ () true ∧
    Stall.stage.Step .full (stallAt g) e i s₂ () true ∧ s₁ ≠ s₂
  composite : TwoSuccessors (Step2 .full) g (.inl e)

theorem TwoResultWitness.mk' {p pre : List (E2 × Nat)} {e : Event} {s₀ : UltimateLEAN.State}
    {s₁ s₂ : Stall.Slice} {g₁ g₂ : G2}
    (h₀ : (runPath2 .full start₂ p).isSome = true) (ha : alpha (wit p) = s₀)
    (hp : runPath2 .full (wit p) pre = some (wit (p ++ pre)))
    (h1 : twoResB .alphabet (wit (p ++ pre)) e s₁ s₂ = true)
    (h2 : twoResB .full (wit (p ++ pre)) e s₁ s₂ = true)
    (h3 : twoSuccB .full (wit (p ++ pre)) (.inl e) g₁ g₂ = true) :
    TwoResultWitness (wit p) (wit (p ++ pre)) pre e s₀ s₁ s₂ :=
  ⟨reach_wit h₀, ha, steps_of_run hp, twoRes_of h1, twoRes_of h2, twoSucc_of h3⟩

/-! ## GAP-001: counting while out of range (9.3.2) -/

/-- GAP-001: the marker moves beyond 3 m (9.4) and then says a number: no clause (9.3 forbids
it, but gives no resulting state). Calls: `utter` is outside its alphabet. Under `full`
StallCount's situational frame covers it (the legacy frames did not). -/
theorem gap001 : NoResultWitness (wit (base ++ [ev .markerLeaves])) (wit (base ++ [ev .markerLeaves]))
    [] .utter { UltimateLEAN.sLive (.restartAt 1) with markerInRange := false } := by
  have h := NoResultWitness.mk' (p := base ++ [ev .markerLeaves]) (pre := []) (e := .utter)
    (s₀ := { UltimateLEAN.sLive (.restartAt 1) with markerInRange := false })
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

/-! ## GAP-002: completed pass, same marker (9.4) -/

def p002 : List (E2 × Nat) := counted 5 ++ [ev .pass, (.inr (.catch .offence), 0)]

/-- GAP-002: at "five", a completed pass, and the same defender marks the new thrower
(`possessionEstablished false`): no rule restarts the count. Calls: no clause (QP1-5, its
situational frame). -/
theorem gap002 : NoResultWitness (wit p002) (wit p002) [] (.possessionEstablished false .rep false)
    (UltimateLEAN.sLive (.uttered 5)) := by
  have h := NoResultWitness.mk' (p := p002) (pre := []) (e := .possessionEstablished false .rep false)
    (s₀ := UltimateLEAN.sLive (.uttered 5))
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

theorem gap002_calls : callsClauses (wit p002) (.possessionEstablished false .rep false) = [] := by decide

/-! ## GAP-003: 9.6.1's x does not exist -/

def foulByMarker : Event := .call (.foul .receiving) .marker false .plain

/-- GAP-003: pivot established, no number said yet; the defence calls an offensive receiving
foul, accepted: 9.5.2 has no x. Calls: `q4_accept` (resolved, accepted). -/
theorem gap003 : NoResultWitness (wit base) (wit (base ++ [ev foulByMarker])) [ev foulByMarker]
    (.respond .accept) (UltimateLEAN.sLive (.restartAt 1)) :=
  NoResultWitness.mk' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem gap003_calls : callsClauses (wit (base ++ [ev foulByMarker])) (.respond .accept) =
    [.q4_accept] := by decide

/-! ## GAP-004 (residual): retracted pick -/

def pickByMarker : Event := .call (.violation .pick) .marker false .plain

/-- GAP-004 residual: at "seven" the marker calls a pick and retracts it: 15.11 ("one") vs
9.5.5 "including pick" ("six"). -/
theorem gap004 : TwoResultWitness (wit (counted 7)) (wit (counted 7 ++ [ev pickByMarker]))
    [ev pickByMarker] (.respond .retract) (UltimateLEAN.sLive (.uttered 7))
    (Stall.restart (wit (counted 7 ++ [ev pickByMarker])).stall 1)
    (Stall.restart (wit (counted 7 ++ [ev pickByMarker])).stall 6) :=
  TwoResultWitness.mk' (g₁ := { wit (counted 7 ++ [ev pickByMarker]) with
      calls := { (wit (counted 7 ++ [ev pickByMarker])).calls with slot := none },
      stall := Stall.restart (wit (counted 7 ++ [ev pickByMarker])).stall 1 })
    (g₂ := { wit (counted 7 ++ [ev pickByMarker]) with
      calls := { (wit (counted 7 ++ [ev pickByMarker])).calls with slot := none },
      stall := Stall.restart (wit (counted 7 ++ [ev pickByMarker])).stall 6 })
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem gap004_clauses : stallClauses (wit (counted 7 ++ [ev pickByMarker])) (.respond .retract) =
    [.r_9_5_5, .r_15_11_def] := by decide

/-! ## GAP-005: retracted travel -/

def travelByMarker : Event := .call (.infraction .travel) .marker true .plain

/-- GAP-005: at "five" the marker calls travel (no stop, 15.2) and retracts it: 15.11 "as if
an accepted breach", but play never stopped, so 9.5 does not apply: no result. -/
theorem gap005 : NoResultWitness (wit (counted 5)) (wit (counted 5 ++ [ev travelByMarker]))
    [ev travelByMarker] (.respond .retract) (UltimateLEAN.sLive (.uttered 5)) :=
  NoResultWitness.mk' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## GAP-006: substituted marker (9.4 vs 19.3.1); stands under every layer (Q15) -/

def injuryByMarker : Event := .call (.injury .notByOpponent) .marker false .plain

def p006 : List (E2 × Nat) := counted 5 ++ [ev injuryByMarker, ev (.respond .accept)]

theorem p006_alpha : alpha (wit p006) = UltimateLEAN.sInjured := by decide

/-- GAP-006: at "five" the marker is injured (play stops, 9.5.5 sets "six"); the marker is
substituted (its own event, Q15): 9.4 restarts at "one", 19.3.1 keeps the "six". -/
theorem gap006 : TwoResultWitness (wit p006) (wit p006) [] (.substitute .marker false)
    UltimateLEAN.sInjured
    (Stall.restartCount (wit p006).stall 1) (wit p006).stall := by
  have h := TwoResultWitness.mk' (p := p006) (pre := []) (e := .substitute .marker false)
    (s₀ := UltimateLEAN.sInjured) (s₁ := (Stall.restartCount (wit p006).stall 1))
    (s₂ := (wit p006).stall)
    (g₁ := { wit p006 with stall := (Stall.restartCount (wit p006).stall 1) })
    (g₂ := wit p006)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simpa using h

theorem gap006_clauses : stallClauses (wit p006) (.substitute .marker false) =
    [.r_9_4_sub, .r_19_3_1] := by decide

/-- The pre-pickup witness of GAP-006 under `alphabet` for the **composite**: after a 8.5.2
warning the marker may count (8.5.2.1); the marker is then substituted. (Under `alphabet` the
composite has no result on the first `pickUp`, QP1-5, so this is the only kind of composite
witness in that mode.) -/
def p006A : List (E2 × Nat) := [(.inr .warn85, 0), ev .utter]

def witA (p : List (E2 × Nat)) : G2 := (runPath2 .alphabet start₂ p).getD start₂

theorem gap006_alphabet_composite :
    Reach2 .alphabet (witA p006A) ∧ TwoSuccessors (Step2 .alphabet) (witA p006A) (.inl (.substitute .marker false)) := by
  refine ⟨reach_of_run p006A (by decide), twoSucc_of (g₁ := { witA p006A with
    stall := Stall.restartCount (witA p006A).stall 1 }) (g₂ := witA p006A) (by decide)⟩

/-! ## GAP-007: 13.4.1 "either ... or" -/

def stallOutByMarker : Event := .call (.turnover .stallOut) .marker false .plain

/-- The stall-out call takes Calls' `r_13_2_stop` alternative (index 1; index 0 is the
encoding-induced `r_13_3_call` overlap of P1, which leaves the status unchanged). -/
def p007 : List (E2 × Nat) := counted 10 ++ [(.inl stallOutByMarker, 1)]

/-- After "ten" and the stall-out call, play is stopped at "ten": the legacy `sTen`. -/
theorem p007_alpha : alpha (wit p007) = UltimateLEAN.sTen := by decide

def pre007 : List (E2 × Nat) := [ev .claimFastCount, ev (.respond .contest)]

/-- GAP-007: the thrower claims a fast count (13.4.1), contests, and the players cannot agree:
"one" (9.5.1 reading) vs "eight" (9.5.3 reading, and 9.5.3 itself). -/
theorem gap007 : TwoResultWitness (wit p007) (wit (p007 ++ pre007)) pre007
    (.respond (.cannotAgree .current)) UltimateLEAN.sTen
    (Stall.restart (wit (p007 ++ pre007)).stall 1) (Stall.restart (wit (p007 ++ pre007)).stall 8) :=
  TwoResultWitness.mk' (g₁ := { wit (p007 ++ pre007) with
      calls := { (wit (p007 ++ pre007)).calls with slot := none },
      stall := Stall.restart (wit (p007 ++ pre007)).stall 1 })
    (g₂ := { wit (p007 ++ pre007) with
      calls := { (wit (p007 ++ pre007)).calls with slot := none },
      stall := Stall.restart (wit (p007 ++ pre007)).stall 8 })
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The clauses that fire (over both stand-in alternatives: no turnover, or the turnover
alternative, where 9.4 also fires, candidate S6). -/
theorem gap007_clauses :
    (stallClauses (wit (p007 ++ pre007)) (.respond (.cannotAgree .current))).eraseDups =
    [.r_9_5_3, .r_13_4_1_defBreach, .r_13_4_1_contested, .r_9_4_turnover] := by decide

/-! ## GAP-008: 18.1.3 "minus one" -/

def straddleByThrower : Event := .call (.infraction .straddle) .thrower false .plain

/-- GAP-008 (a): nothing uttered yet; an accepted straddle: "minus one" of nothing. -/
theorem gap008a : NoResultWitness (wit base) (wit (base ++ [ev straddleByThrower]))
    [ev straddleByThrower] (.respond .accept) (UltimateLEAN.sLive (.restartAt 1)) :=
  NoResultWitness.mk' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- GAP-008 (b): after "one", an accepted straddle: a Core transition to "Stalling zero"
(`r_18_1_3`, the only clause). Not a totality or determinism failure; the gap is the value. -/
theorem gap008b :
    Reach2 .full (wit (counted 1)) ∧ alpha (wit (counted 1)) = UltimateLEAN.sLive (.uttered 1) ∧
    runPath2 .full (wit (counted 1)) [ev straddleByThrower] = some (wit (counted 1 ++ [ev straddleByThrower])) ∧
    (stageInputs (wit (counted 1 ++ [ev straddleByThrower])) (.respond .accept)).all (fun i =>
      Stall.candidates .alphabet (stallAt (wit (counted 1 ++ [ev straddleByThrower]))) (.respond .accept) i ==
        [(Stall.restart (wit (counted 1 ++ [ev straddleByThrower])).stall 0, true)]) = true ∧
    stallClauses (wit (counted 1 ++ [ev straddleByThrower])) (.respond .accept) = [.r_18_1_3] :=
  ⟨reach_wit (by decide), by decide, by decide, by decide, by decide⟩

/-! ## GAP-009: time-out with none remaining (20.4) -/

/-- The produced input where the thrower's time-out is **not** granted has no StallCount
result under `alphabet`, and the situational frame covers it under `full`. -/
def noTOB (g : G2) : Bool :=
  (stageInputs g (.timeOut .thrower)).any fun i =>
    !i.2.timeOutAvailable && (Stall.candidates .alphabet (stallAt g) (.timeOut .thrower) i).isEmpty &&
    (Stall.candidates .full (stallAt g) (.timeOut .thrower) i).contains (g.stall, false)

theorem noTO_of {g : G2} (h : noTOB g = true) :
    ∃ i, StageInput g (.timeOut .thrower) i ∧ i.2.timeOutAvailable = false ∧
      NoResult Stall.stage.rel .alphabet (stallAt g) (.timeOut .thrower) i ∧
      Stall.stage.Step .full (stallAt g) (.timeOut .thrower) i g.stall () false := by
  simp only [noTOB, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    List.contains_iff_mem] at h
  obtain ⟨i, hi, ⟨⟨ht, he⟩, hf⟩⟩ := h
  refine ⟨i, stageInput_iff.2 hi, ht, fun s o c hs => ?_, Stall.rules_iff.2 hf⟩
  have hm := Stall.rules_iff.1 hs
  rw [he] at hm
  exact List.not_mem_nil hm

/-- GAP-009: at "five", play live, the thrower calls a time-out with none remaining. -/
theorem gap009 : Reach2 .full (wit (counted 5)) ∧ alpha (wit (counted 5)) = UltimateLEAN.sLive (.uttered 5) ∧
    ∃ i, StageInput (wit (counted 5)) (.timeOut .thrower) i ∧ i.2.timeOutAvailable = false ∧
      NoResult Stall.stage.rel .alphabet (stallAt (wit (counted 5))) (.timeOut .thrower) i ∧
      Stall.stage.Step .full (stallAt (wit (counted 5))) (.timeOut .thrower) i (wit (counted 5)).stall () false :=
  ⟨reach_wit (by decide), by decide, noTO_of (by decide)⟩

/-- GAP-009, dead-play part (new witness): at "five" the defence calls a foul (play stops);
the thrower calls a time-out with none remaining: the same, in dead play. -/
theorem gap009_dead : Reach2 .full (wit (counted 5 ++ [ev foulByMarker])) ∧
    (alpha (wit (counted 5 ++ [ev foulByMarker]))).phase = .stopped ∧
    ∃ i, StageInput (wit (counted 5 ++ [ev foulByMarker])) (.timeOut .thrower) i ∧
      i.2.timeOutAvailable = false ∧
      NoResult Stall.stage.rel .alphabet (stallAt (wit (counted 5 ++ [ev foulByMarker]))) (.timeOut .thrower) i ∧
      Stall.stage.Step .full (stallAt (wit (counted 5 ++ [ev foulByMarker]))) (.timeOut .thrower) i
        (wit (counted 5 ++ [ev foulByMarker])).stall () false :=
  ⟨reach_wit (by decide), by decide, noTO_of (by decide)⟩

/-! ## GAP-010: check violation after a restart (9.5.2 vs 9.5.5.2) -/

def p010 : List (E2 × Nat) :=
  counted 7 ++ [ev foulByMarker, ev (.respond .contest), ev (.respond (.cannotAgree .current)),
    ev (.check .defenderTouch true), ev .utter]

theorem p010_alpha : alpha (wit p010) = UltimateLEAN.sLive (.uttered 6) := by decide

def checkVioByMarker : Event := .call (.violation .check) .marker false .plain

/-- GAP-010: at "seven" an offensive foul is contested and unresolved (9.5.5: "six"); after
the check the marker says "six"; the defence calls a check violation by the offence, accepted:
9.5.2 gives "seven", 9.5.5.2 the snapshot "six". -/
theorem gap010 : TwoResultWitness (wit p010) (wit (p010 ++ [ev checkVioByMarker]))
    [ev checkVioByMarker] (.respond .accept) (UltimateLEAN.sLive (.uttered 6))
    (Stall.restart (wit (p010 ++ [ev checkVioByMarker])).stall 7)
    { (wit (p010 ++ [ev checkVioByMarker])).stall with count := .uttered 6, pending := none } :=
  TwoResultWitness.mk' (g₁ := { wit (p010 ++ [ev checkVioByMarker]) with
      calls := { (wit (p010 ++ [ev checkVioByMarker])).calls with slot := none },
      stall := Stall.restart (wit (p010 ++ [ev checkVioByMarker])).stall 7 })
    (g₂ := { wit (p010 ++ [ev checkVioByMarker]) with
      calls := { (wit (p010 ++ [ev checkVioByMarker])).calls with slot := none },
      stall := { (wit (p010 ++ [ev checkVioByMarker])).stall with count := .uttered 6, pending := none } })
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## GAP-012: injury with a charged time-out (9.5.5 vs 20.3.6 via 19.1.2) -/

def injuryByReceiver : Event := .call (.injury .notByOpponent) .receiver false .plain

def pre012 : List (E2 × Nat) := [ev injuryByReceiver, (.inr .injuryChoiceTO, 0)]

/-- GAP-012: at "seven" a receiver is injured (not by an opponent) and charges a time-out:
"six" (9.5.5) vs "eight" (20.3.6 via 19.1.2). -/
theorem gap012 : TwoResultWitness (wit (counted 7)) (wit (counted 7 ++ pre012)) pre012
    (.respond .accept) (UltimateLEAN.sLive (.uttered 7))
    (Stall.restart (wit (counted 7 ++ pre012)).stall 6)
    (Stall.restart (wit (counted 7 ++ pre012)).stall 8) :=
  TwoResultWitness.mk' (g₁ := { wit (counted 7 ++ pre012) with
      calls := { (wit (counted 7 ++ pre012)).calls with slot := none },
      stall := Stall.restart (wit (counted 7 ++ pre012)).stall 6 })
    (g₂ := { wit (counted 7 ++ pre012) with
      calls := { (wit (counted 7 ++ pre012)).calls with slot := none },
      stall := Stall.restart (wit (counted 7 ++ pre012)).stall 8 })
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## Witnesses added after the P2 refutation pass (proposals/P2-refutation.md)

The older witnesses above stay (D6); the refuter marked `gap003`, `gap007` and `gap012` as
**weakened** at their P2 paths:
* `gap003`: weakened (refuter, 15.4 / 13.2.1): the marker claims a receiving foul (15.4 "Only
  the player fouled may claim a foul"), and an accepted offensive receiving foul is a turnover
  with stoppage (13.2.1, 17.2.2), so 9.4 (new marker: one) may apply instead of 9.5.2.
* `gap007`: weakened (refuter, 9.5.3 "contested stall-out"): a contested fast-count claim
  with no agreement is the case 15.10 settles as "a contested stall-out (9.5.3)", "eight".
* `gap012`: weakened (refuter, 20.3 "After the pull only a thrower with possession of the disc
  may call a time-out"): an injured receiver cannot charge a time-out, so 20.3.6 is out of
  reach. -/

def injuryByThrower : Event := .call (.injury .notByOpponent) .thrower false .plain

/-- GAP-003 (no turnover involved): pivot established, nothing uttered, the thrower is injured
(not by an opponent) and the call is accepted: 9.5.5 ("maximum six") has no x. -/
theorem gap003_injury : NoResultWitness (wit base) (wit (base ++ [ev injuryByThrower]))
    [ev injuryByThrower] (.respond .accept) (UltimateLEAN.sLive (.restartAt 1)) :=
  NoResultWitness.mk' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

def pre007a : List (E2 × Nat) := [ev .claimFastCount]

/-- GAP-007 (accepted claim): at `sTen` the thrower claims a fast count and the defence
**accepts** the claim: "one" (`r_13_4_1_defBreach`, 9.5.1) vs "eight"
(`r_13_4_1_contested`, the stall-out was disputed, 9.5.3). -/
theorem gap007_accepted : TwoResultWitness (wit p007) (wit (p007 ++ pre007a)) pre007a
    (.respond .accept) UltimateLEAN.sTen
    (Stall.restart (wit (p007 ++ pre007a)).stall 1) (Stall.restart (wit (p007 ++ pre007a)).stall 8) :=
  TwoResultWitness.mk' (g₁ := { wit (p007 ++ pre007a) with
      calls := { (wit (p007 ++ pre007a)).calls with slot := none },
      stall := Stall.restart (wit (p007 ++ pre007a)).stall 1 })
    (g₂ := { wit (p007 ++ pre007a) with
      calls := { (wit (p007 ++ pre007a)).calls with slot := none },
      stall := Stall.restart (wit (p007 ++ pre007a)).stall 8 })
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem gap007_accepted_clauses :
    (stallClauses (wit (p007 ++ pre007a)) (.respond .accept)).eraseDups.contains .r_13_4_1_defBreach ∧
    (stallClauses (wit (p007 ++ pre007a)) (.respond .accept)).eraseDups.contains .r_13_4_1_contested := by
  decide

def pre012t : List (E2 × Nat) := [ev injuryByThrower, (.inr .injuryChoiceTO, 0)]

/-- GAP-012 (injured thrower, who may call a time-out under 20.3): at "seven" the thrower is
injured and charges a time-out: "six" (9.5.5) vs "eight" (20.3.6 via 19.1.2). -/
theorem gap012_thrower : TwoResultWitness (wit (counted 7)) (wit (counted 7 ++ pre012t)) pre012t
    (.respond .accept) (UltimateLEAN.sLive (.uttered 7))
    (Stall.restart (wit (counted 7 ++ pre012t)).stall 6)
    (Stall.restart (wit (counted 7 ++ pre012t)).stall 8) :=
  TwoResultWitness.mk' (g₁ := { wit (counted 7 ++ pre012t) with
      calls := { (wit (counted 7 ++ pre012t)).calls with slot := none },
      stall := Stall.restart (wit (counted 7 ++ pre012t)).stall 6 })
    (g₂ := { wit (counted 7 ++ pre012t) with
      calls := { (wit (counted 7 ++ pre012t)).calls with slot := none },
      stall := Stall.restart (wit (counted 7 ++ pre012t)).stall 8 })
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ## The legacy artefact "counting after ten" is gone -/

/-- `art_after_ten_gone`: "ten" with no call yet is live play (`alpha = sLive (uttered 10)`),
and a further `utter` there is `Meaningless_SC` (9.1: no number after ten). Once the stall-out
call is made, a check has no Calls Core clause (P1's A13: no check while a call is pending),
so play cannot restart at "ten" without resolving the call, which was the legacy artefact's
path. -/
theorem art_after_ten_gone :
    Reach2 .full (wit (counted 10)) ∧ alpha (wit (counted 10)) = UltimateLEAN.sLive (.uttered 10) ∧
    UltimateLEAN.nextUtter? (wit (counted 10)).stall.count = none ∧
    (∀ a w, Calls.coreCandidates (cview (wit p007)) (wit p007).calls (.check a w) = []) := by
  refine ⟨reach_wit (by decide), by decide, by decide, fun a w => ?_⟩
  cases a with
  | warnedDiscIn b => cases b <;> cases w <;> decide
  | _ => cases w <;> decide

/-! ## Headline verdicts (Play counterparts of the legacy `not_total` / `not_deterministic`) -/

/-- The StallCount stage at a `full`-reachable harness state, with an input actually produced
there. -/
def StageAt (gv : Stall.View × Stall.Slice) (e : Event) (i : Stall.Input) : Prop :=
  ∃ g, Reach2 .full g ∧ gv = stallAt g ∧ StageInput g e i

/-- **`not_total_stall_alphabet`**: the StallCount stage is not total under `alphabet` on
`full`-reachable states (witness GAP-002). -/
theorem not_total_stall_alphabet : ¬ TotalOn Stall.stage.rel .alphabet StageAt := by
  intro ht
  obtain ⟨i, hi⟩ := gap002.inputs
  obtain ⟨s, o, c, h⟩ := ht _ _ i ⟨_, gap002.reach, rfl, hi⟩
  exact gap002.noAlphabet i hi s o c h

/-- **`not_det_stall`**: the StallCount stage is not deterministic under `alphabet` nor under
`full` (witness GAP-006). -/
theorem not_det_stall_alphabet : ¬ DetOn Stall.stage.rel .alphabet StageAt := by
  intro hd
  obtain ⟨i, hi, h1, h2, hne⟩ := gap006.alphabet
  exact hne (hd _ _ _ _ _ _ _ _ _ ⟨_, gap006.reach, rfl, hi⟩ h1 h2).1

theorem not_det_stall_full : ¬ DetOn Stall.stage.rel .full StageAt := by
  intro hd
  obtain ⟨i, hi, h1, h2, hne⟩ := gap006.full
  exact hne (hd _ _ _ _ _ _ _ _ _ ⟨_, gap006.reach, rfl, hi⟩ h1 h2).1

/-- **`not_det2`**: the composite is not deterministic under `full` (GAP-006) nor under
`alphabet` (GAP-006, pre-pickup witness). -/
theorem not_det2_full : ¬ Deterministic (Step2 .full) start₂ :=
  fun h => not_deterministic_of gap006.reach gap006.composite h

theorem not_det2_alphabet : ¬ Deterministic (Step2 .alphabet) start₂ :=
  fun h => not_deterministic_of gap006_alphabet_composite.1 gap006_alphabet_composite.2 h

/-- **`total2_full`**: the composite is total under `full` (every stage is, and the stand-in
always has an alternative). -/
theorem total2_full : Total (Step2 .full) start₂ := by
  intro g _ e
  obtain ⟨⟨cs, oc, c1⟩, h1⟩ : ∃ x, x ∈ callsC .full g e := by
    rcases e with e | e
    · obtain ⟨cs, oc, c1, h⟩ := Calls.total_full (cview g, g.calls) e () trivial
      exact ⟨_, Calls.rules_iff.1 h⟩
    · exact ⟨(g.calls, .quiet, false), by simp [callsC, FrameMode.alphabetOn]⟩
  obtain ⟨⟨en, sig⟩, h2⟩ := List.exists_mem_of_ne_nil _ (envCands_ne_nil g e oc)
  obtain ⟨⟨st, c2⟩, h3⟩ : ∃ x, x ∈ stallC .full g e (((), oc), sig) := by
    rcases e with e | e
    · obtain ⟨st, u, c2, h⟩ := Stall.total_full (sview g, g.stall) e (((), oc), sig) trivial
      exact ⟨_, Stall.rules_iff.1 h⟩
    · exact ⟨(g.stall, false), by simp [stallC, FrameMode.alphabetOn]⟩
  refine ⟨⟨en, cs, st⟩, step2_iff.2 ?_⟩
  simp only [cands2, cands2C, List.mem_map, List.mem_flatMap]
  exact ⟨_, ⟨(cs, oc, c1), h1, (en, sig), h2, (st, c2), h3, rfl⟩, rfl⟩

/-- The composite is not total under `alphabet`: from `start₂`, the pick-up of the pull has no
Calls result (QP1-5, a named frame class, not a gap). -/
theorem not_total2_alphabet : ¬ Total (Step2 .alphabet) start₂ := by
  intro h
  obtain ⟨g', hg'⟩ := h start₂ .start (.inl (.pickUp false))
  rw [step2_iff] at hg'
  have : cands2 .alphabet start₂ (.inl (.pickUp false)) = [] := by decide
  rw [this] at hg'
  exact List.not_mem_nil hg'

end UltimateLEAN.Play.P2
