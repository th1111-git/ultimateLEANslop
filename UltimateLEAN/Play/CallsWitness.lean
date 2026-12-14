import UltimateLEAN.Play.CallsPrecedence

/-!
# Calls: witnesses and module-level verdicts (proposal §7)

Every witness is on an **env-reachable** slice: an explicit path from `init`, checked by
`runEnv` (which also checks `Assume_Calls` at each step). In P1 the view is a free
environment, so all of these are module-level **candidates** (D7); none is yet a gap.

* Determinism: one witness per overlap pair (`ow_*`), so `core_overlap` is exact;
  `not_det` for every frame mode.
* Totality: `total_full` (proved for all inputs); `not_total` for `coreOnly` and `alphabet`;
  one witness per failure class (`tw_*`), the classes being complete by the search
  (`scripts/CallsSearch.lean`).
* Coverage (D2): `coverage` for every event except five, which no Core clause ever handles
  (`uncovered_*`).
-/

namespace UltimateLEAN.Play.Calls

/-! ## Named views (team `A` on offence, no check due elsewhere, no goal) -/

def vw (d : DiscView) : CallsView :=
  { disc := d, offence := .A, checkPendingElsewhere := false, goalScored := false,
    completedPass := false }

abbrev vNone : CallsView := vw .notInPlay
abbrev vHeld : CallsView := vw (.held false)
/-- The disc is held and the last throw was the pull. -/
abbrev vHeldPull : CallsView := vw (.held true)
abbrev vAir : CallsView := vw (.inAir false)
abbrev vPull : CallsView := vw (.inAir true)
abbrev vCaughtO : CallsView := vw (.caught .offence false)
abbrev vCaughtD : CallsView := vw (.caught .defence false)
abbrev vGround : CallsView := vw (.onGround false)
/-- The pull has just been caught by the receiving team (team `A`). -/
abbrev vPullCaughtO : CallsView := vw (.caught .offence true)
/-- The pull has landed. -/
abbrev vPullGround : CallsView := vw (.onGround true)

/-- A foul call by a receiver (team `A`). -/
abbrev foulBy (r : Role) (tm : CallTiming) : Event := .call (.foul .receiving) r false tm

/-! ## Generic witness shapes -/

/-- Two clauses fire on the same env-reachable, non-meaningless input with different
results. -/
def OverlapWitness (c1 c2 : Clause) (path : List (CallsView × Event × Clause)) (v : CallsView)
    (e : Event) : Prop :=
  ∃ s r1 r2, runEnv init path = some s ∧ assumeB v e = true ∧ meaninglessB v s e = false ∧
    fire c1 v s e = some r1 ∧ fire c2 v s e = some r2 ∧ r1 ≠ r2

/-- On an env-reachable, non-meaningless input, exactly the clauses `cs` fire (used for the
two readings of DEC-001: when `cs` holds only reading-R2 clauses, reading R1 has no result). -/
def FiringWitness (path : List (CallsView × Event × Clause)) (v : CallsView) (e : Event)
    (cs : List Clause) : Prop :=
  ∃ s, runEnv init path = some s ∧ assumeB v e = true ∧ meaninglessB v s e = false ∧
    Clause.all.filter (fun c => (fire c v s e).isSome) = cs

/-- No Core clause fires on an env-reachable, non-meaningless input. -/
def NoCoreWitness (path : List (CallsView × Event × Clause)) (v : CallsView) (e : Event) : Prop :=
  ∃ s, runEnv init path = some s ∧ assumeB v e = true ∧ meaninglessB v s e = false ∧
    coreCandidates v s e = []

/-- An overlap witness is a determinism failure under every frame mode. -/
theorem OverlapWitness.twoResults {c1 c2 : Clause} {path : List (CallsView × Event × Clause)}
    {v : CallsView} {e : Event} (h : OverlapWitness c1 c2 path v e) (m : FrameMode) :
    ∃ s, EnvPM m (v, s) e () ∧ TwoResults stage.rel m (v, s) e () := by
  obtain ⟨s, ⟨s1, o1⟩, ⟨s2, o2⟩, hr, ha, hmn, h1, h2, hne⟩ := h
  exact ⟨s, ⟨⟨reachableEnv_path path hr, ha⟩, hmn⟩, s1, o1, true, s2, o2, true,
    .core ⟨c1, fire_core h1⟩, .core ⟨c2, fire_core h2⟩, hne⟩

/-! ## Determinism: one witness per overlap pair -/

/-- From `init`: a foul call by the thrower while throwing (16.1 stop vs 16.2.2 continue). -/
theorem ow_16_2_2 : OverlapWitness .r_16_2_2 .r_16_1_call [] vHeld (foulBy .thrower .duringThrow) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
/-- From `init`: a foul call while a pass is in the air (16.1 vs 16.2.3). -/
theorem ow_16_2_3_called : OverlapWitness .r_16_2_3_called .r_16_1_call [] vAir
    (foulBy .receiver .plain) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
/-- From `init`: a foul in the air, called after the disc hit the ground (16.1 vs 16.2.3). -/
theorem ow_16_2_3_occurs : OverlapWitness .r_16_2_3_occurs .r_16_1_call [] vGround
    (foulBy .receiver .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
/-- From `init`: a foul in the air, called by the offence after it established possession. -/
theorem ow_16_2_4_1_late : OverlapWitness .r_16_2_4_1_late .r_16_1_call [] vHeld
    (foulBy .receiver .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
/-- From `init`: a foul in the air, called by the defence after the offence established
possession. -/
theorem ow_16_2_4_2_late : OverlapWitness .r_16_2_4_2_late .r_16_1_call [] vHeld
    (foulBy .marker .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
/-- The same two situations after the pull (`held true`), reading R2 (DEC-001). -/
theorem ow_16_2_4_1_late_pull : OverlapWitness .r_16_2_4_1_late_pull .r_16_1_call [] vHeldPull
    (foulBy .receiver .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_16_2_4_2_late_pull : OverlapWitness .r_16_2_4_2_late_pull .r_16_1_call [] vHeldPull
    (foulBy .marker .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- A marking violation (egregious) by the thrower. -/
abbrev mvBy (r : Role) (tm : CallTiming) : Event :=
  .call (.violation (.marking (some .egregious))) r false tm
/-- A travel violation. -/
abbrev tvBy (r : Role) (tm : CallTiming) : Event := .call (.violation .travel) r false tm

/-- A27: the thrower calls a marking violation during the act of throwing: 18.1.4 "stop play"
vs 16.2.2 "play continues". -/
theorem ow_A27_18_1_4_a : OverlapWitness .r_16_2_2 .r_18_1_4 [] vHeld (mvBy .thrower .duringThrow) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_1_4_b : OverlapWitness .r_16_2_3_called .r_18_1_4 [] vAir (mvBy .thrower .plain) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_1_4_c : OverlapWitness .r_16_2_3_occurs .r_18_1_4 [] vGround
    (mvBy .thrower .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_1_4_d : OverlapWitness .r_16_2_4_1_late .r_18_1_4 [] vHeld
    (mvBy .thrower .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_1_4_e : OverlapWitness .r_16_2_4_2_late .r_18_1_4 [] vHeld
    (mvBy .marker .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_1_4_f : OverlapWitness .r_16_2_4_1_late_pull .r_18_1_4 [] vHeldPull
    (mvBy .thrower .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_1_4_g : OverlapWitness .r_16_2_4_2_late_pull .r_18_1_4 [] vHeldPull
    (mvBy .marker .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
/-- A27: the defence calls a travel violation while the pass is in the air: 18.2.6 "Play
stops" vs 16.2.3 "play continues". -/
theorem ow_A27_18_2_6_a : OverlapWitness .r_16_2_2 .r_18_2_6 [] vHeld (tvBy .thrower .duringThrow) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_2_6_b : OverlapWitness .r_16_2_3_called .r_18_2_6 [] vAir (tvBy .marker .plain) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_2_6_c : OverlapWitness .r_16_2_3_occurs .r_18_2_6 [] vGround
    (tvBy .marker .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_2_6_d : OverlapWitness .r_16_2_4_1_late .r_18_2_6 [] vHeld
    (tvBy .receiver .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_2_6_e : OverlapWitness .r_16_2_4_2_late .r_18_2_6 [] vHeld
    (tvBy .marker .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_2_6_f : OverlapWitness .r_16_2_4_1_late_pull .r_18_2_6 [] vHeldPull
    (tvBy .receiver .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
theorem ow_A27_18_2_6_g : OverlapWitness .r_16_2_4_2_late_pull .r_18_2_6 [] vHeldPull
    (tvBy .marker .breachInAir) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- [encoding-induced] A stall-out call while play is not stopped: 13.2 stops play, 13.3 is
silent (status copied). -/
theorem ow_13_2 : OverlapWitness .r_13_2_stop .r_13_3_call [] vHeld
    (.call (.turnover .stallOut) .marker false .plain) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- An infraction called by the thrower (play does not stop, 15.2). -/
def infPath (k : InfractionKind) (a : Bool) : List (CallsView × Event × Clause) :=
  [(vHeld, .call (.infraction k) .thrower a .plain, .r_15_2)]

/-- [encoding-induced] A contested marking infraction: 18.1.2 stops play, 15.10 is silent. -/
theorem ow_18_1_2 : OverlapWitness .r_18_1_2 .r_15_10 (infPath .fastCount false) vHeld
    (.respond .contest) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
/-- [encoding-induced] A contested travel infraction before the pass: 18.2.8 stops play, 15.10
is silent. -/
theorem ow_18_2_8 : OverlapWitness .r_18_2_8 .r_15_10
    [(vHeld, .call (.infraction .travel) .marker true .plain, .r_15_2)] vHeld (.respond .contest) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
/-- A26: a contested contact infraction: stops (contact read as a marking infraction, 18.1.2)
or not (15.2 "Infractions do not stop play"; 15.10). -/
theorem ow_A26 : OverlapWitness .r_18_1_2_contactReading .r_15_10 (infPath .contact false) vHeld
    (.respond .contest) := ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩
/-- A19 (a): an injury called while a pass is in the air: 16.1 "play stops immediately"
(exceptions: 15.9, 16.2, 16.3 only) vs 19.1.6 "play continues". -/
theorem ow_A19a : OverlapWitness .r_19_1_6 .r_16_1_attempt [] vAir (.call (.injury .notByOpponent) .receiver false .plain) :=
  ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- **Not deterministic, under every frame mode** (witness: `ow_16_2_3_called`, from `init`). -/
theorem not_det (m : FrameMode) : ¬ DetOn stage.rel m (EnvPM m) := by
  intro hd
  obtain ⟨s, hp, s1, o1, c1, s2, o2, c2, h1, h2, hne⟩ := ow_16_2_3_called.twoResults m
  obtain ⟨hs, ho⟩ := hd _ _ _ s1 o1 c1 s2 o2 c2 hp h1 h2
  exact hne (by rw [hs, ho])

/-! ## Totality -/

/-- **Total under `full`**, for every input: the situational frame fires exactly when no
Core clause does. -/
theorem total_full : TotalOn stage.rel .full (fun _ _ _ => True) := by
  intro g e _ _
  cases ha : alphabet e
  · exact ⟨g.2, .quiet, false, .alphabet rfl ha⟩
  rcases h : coreCandidates g.1 g.2 e with _ | ⟨⟨c, s', o⟩, _⟩
  · exact ⟨g.2, .quiet, false, .frame rfl ha (.situational (noCore_iff.2 h))⟩
  · exact ⟨s', o, true, .core ⟨c, mem_coreCandidates.1 (h ▸ List.mem_cons_self)⟩⟩

/-- A NoCore witness is a NoResult under `coreOnly` and `alphabet`. -/
theorem NoCoreWitness.noResult {path : List (CallsView × Event × Clause)} {v : CallsView}
    {e : Event} (h : NoCoreWitness path v e) {m : FrameMode} (hm : m ≠ .full)
    (hal : alphabet e = true) :
    ∃ s, EnvPM m (v, s) e () ∧ NoResult stage.rel m (v, s) e () := by
  obtain ⟨s, hr, ha, hmn, hc⟩ := h
  refine ⟨s, ⟨⟨reachableEnv_path path hr, ha⟩, hmn⟩, fun s' o c hs => ?_⟩
  change stage.Step m (v, s) e () s' o c at hs
  rw [rules_iff] at hs
  cases m with
  | full => exact hm rfl
  | _ => simp [candidates, hc, hal, FrameMode.alphabetOn, FrameMode.situationalOn] at hs

/-- A3 (QP1-3 (a)): "Play on" is never called. From `init` after 16.2.4.1 (a late call of a
foul in the air by the offence, which keeps possession): when the window has passed, no clause
applies (and none ever applies to this event, see `uncovered_playOnWindow`). -/
theorem tw_A3 : NoCoreWitness [(vHeld, foulBy .receiver .breachInAir, .r_16_2_4_1_late)] vHeld
    (.limitExceeded .playOnWindow) := ⟨_, rfl, rfl, rfl, by decide⟩

/-- **Not total under `coreOnly` / `alphabet`** (witness `tw_A3`). -/
theorem not_total {m : FrameMode} (hm : m ≠ .full) : ¬ TotalOn stage.rel m (EnvPM m) := by
  intro ht
  obtain ⟨s, hp, hn⟩ := tw_A3.noResult hm rfl
  obtain ⟨s', o, c, h⟩ := ht _ _ _ hp
  exact hn s' o c h

/-! ## Coverage (decision D2, module level) -/

/-- Clause `c` handles event `e` on an env-reachable slice reached by `path`, with view `v`. -/
def CoveredBy (path : List (CallsView × Event × Clause)) (v : CallsView) (c : Clause) (e : Event) :
    Prop :=
  ∃ s, runEnv init path = some s ∧ assumeB v e = true ∧ (fire c v s e).isSome = true

theorem CoveredBy.core {path : List (CallsView × Event × Clause)} {v : CallsView} {c : Clause}
    {e : Event} (h : CoveredBy path v c e) (m : FrameMode) :
    ∃ s, ReachableEnv m s ∧ assumeB v e = true ∧ ∃ s' o, Core c v s e s' o := by
  obtain ⟨s, hr, ha, hf⟩ := h
  obtain ⟨⟨s', o⟩, hso⟩ := Option.isSome_iff_exists.1 hf
  exact ⟨s, reachableEnv_path path hr, ha, s', o, fire_core hso⟩

/-- The events that satisfy A-wf for every view (A-wf only constrains calls). -/
def wfEvent : Event → Bool
  | .call t _ a _ => t.wfAgainst a
  | _ => true

/-- The five events no Core clause ever handles (D2 findings):
* `limitExceeded playOnWindow`: A3 (QP1-3 (a));
* `check defenderTouch false`: a defender touches the disc although none is within reach
  (10.6.1.1 needs one within reach; A15);
* `check throwerGroundTouch true`: the thrower touches the disc to the ground although a
  defender is within reach (10.6.1.2 needs none; A15);
* `check (warnedDiscIn false) w` (two events): after a 10.5 warning, "Disc In" while the team
  checking the disc in is not stationary and positioned (10.5 "but only if"; A32). -/
def uncoveredEvents : List Event :=
  [.limitExceeded .playOnWindow, .check .defenderTouch false, .check .throwerGroundTouch true,
   .check (.warnedDiscIn false) false, .check (.warnedDiscIn false) true]

/-- **No Core clause handles the uncovered events, in any state.** -/
theorem uncovered (e : Event) (he : e ∈ uncoveredEvents) (c : Clause) (v : CallsView)
    (s s' : CallsSlice) (o : CallOutcome) : ¬ Core c v s e s' o := by
  simp only [uncoveredEvents, List.mem_cons, List.not_mem_nil, or_false] at he
  intro h
  rcases he with rfl | rfl | rfl | rfl | rfl <;> cases h <;>
    simp_all [establishingTeam, incompletePass, Event.endsInjuryContinuation, attemptCaller,
      checkSlotOk]

/-- A foul call by the thrower (team `A`, on offence) with the disc held: play stops. -/
abbrev pStop : List (CallsView × Event × Clause) := [(vHeld, foulBy .thrower .plain, .r_16_1_call)]
/-- ... and the call is accepted: play stopped, no call pending, a check is due. -/
abbrev pCheck : List (CallsView × Event × Clause) :=
  pStop ++ [(vHeld, .respond .accept, .q4_accept)]

/-- **Coverage**: every other event satisfying A-wf is handled by a Core clause on an
env-reachable slice. -/
theorem coverage (e : Event) (hwf : wfEvent e = true) (hu : e ∉ uncoveredEvents)
    (hal : alphabet e = true) :
    ∃ path v c, CoveredBy path v c e := by
  cases e with
  | timeOut _ =>
    exact ⟨[], { vHeld with live := true }, .r_16_1_attempt_noCall, _, rfl, rfl,
      by simp [fire, fire_r_16_1_attempt_noCall, attemptCaller, guardIf, init]⟩
  | equipmentFix _ =>
    exact ⟨[], { vHeld with live := true }, .r_16_1_attempt_noCall, _, rfl, rfl,
      by simp [fire, fire_r_16_1_attempt_noCall, attemptCaller, guardIf, init]⟩
  | utter | markerLeaves | markerReturns | markerSwitch | substitute _ _ | positioning _
  | pivotEstablished _ | claimFastCount | timeOutEnds | catchDisc _ | catchLost | discOut
  | intentionalDrop _ | handover | unknowingContinuation | discRolls _ | discContact _ _
  | requestContactPoint _ | pivotDispute | signalBrick | signalGoalLine | fake | stayOrMove _
  | turnoverLocationIn _ | signalReady _ | pullReleased
  | playerChoice _ | affectsPlay _ | injuryDrop => simp [alphabet] at hal
  | pointStarts => exact ⟨[], { vNone with newPointDue := true }, .r_4_5, _, rfl, rfl, rfl⟩
  | call t r a tm =>
    simp only [wfEvent] at hwf
    cases t with
    | foul k => exact ⟨[], vNone, .r_16_1_call, _, rfl, by simp [assumeB, hwf, vw, DiscView.isInAir], rfl⟩
    | infraction k => exact ⟨[], vNone, .r_15_2, _, rfl, by simp [assumeB, hwf, vw, DiscView.isInAir], rfl⟩
    | violation k => exact ⟨[], vNone, .r_16_1_call, _, rfl, by simp [assumeB, hwf, vw, DiscView.isInAir], rfl⟩
    | turnover k => exact ⟨[], vNone, .r_13_3_call, _, rfl, by simp [assumeB, hwf, vw, DiscView.isInAir], rfl⟩
    | goal => exact ⟨[], vNone, .r_14_2_call, _, rfl, by simp [assumeB, hwf, vw, DiscView.isInAir], rfl⟩
    | injury _ => exact ⟨[], vNone, .r_16_1_attempt, _, rfl, by simp [assumeB, hwf, vw, DiscView.isInAir], rfl⟩
    | technical => exact ⟨[], vNone, .r_16_1_attempt, _, rfl, by simp [assumeB, hwf, vw, DiscView.isInAir], rfl⟩
    | spirit => exact ⟨[], vNone, .r_16_1_attempt, _, rfl, by simp [assumeB, hwf, vw, DiscView.isInAir], rfl⟩
  | discuss => exact ⟨[], vNone, .r_15_7, _, rfl, rfl, rfl⟩
  | respond r =>
    cases r with
    | accept => exact ⟨pStop, vHeld, .q4_accept, _, rfl, rfl, rfl⟩
    | contest => exact ⟨pStop, vHeld, .r_15_10, _, rfl, rfl, rfl⟩
    | retract => exact ⟨pStop, vHeld, .r_15_11, _, rfl, rfl, rfl⟩
    | noEffect => exact ⟨pStop, vHeld, .r_16_3_2, _, rfl, rfl, rfl⟩
    | incorrect t => exact ⟨pStop, vHeld, .r_15_9_2, _, rfl, rfl, rfl⟩
    | cannotAgree t => exact ⟨pStop, vHeld, .r_1_12, _, rfl, rfl, rfl⟩
  | claimAffected =>
    exact ⟨[(vHeld, foulBy .marker .breachInAir, .r_16_2_4_2_late)], vHeld, .r_16_2_4_2_1, _,
      rfl, rfl, rfl⟩
  | playOn =>
    exact ⟨[(vHeld, foulBy .receiver .breachInAir, .r_16_2_4_1_late)], vHeld,
      .r_16_2_4_1_playOn, _, rfl, rfl, rfl⟩
  | limitExceeded k =>
    cases k
    · exact absurd (by simp [uncoveredEvents]) hu
    · simp [alphabet] at hal
    · simp [alphabet] at hal
  | verify side => exact ⟨pStop, vHeld, .r_10_4, _, rfl, rfl, rfl⟩
  | delayWarning k giver =>
    cases k
    · exact ⟨pStop, vHeld, .r_10_5_warning, _, rfl, rfl, rfl⟩
    all_goals simp [alphabet] at hal
  | check act w =>
    cases act with
    | defenderTouch =>
      cases w
      · exact absurd (by simp [uncoveredEvents]) hu
      · exact ⟨pCheck, vHeld, .r_10_6_1_1, _, rfl, rfl, rfl⟩
    | throwerGroundTouch =>
      cases w
      · exact ⟨pCheck, vHeld, .r_10_6_1_2, _, rfl, rfl, rfl⟩
      · exact absurd (by simp [uncoveredEvents]) hu
    | groundDiscIn => exact ⟨pCheck, vGround, .r_10_6_2, _, rfl, rfl, rfl⟩
    | warnedDiscIn sp =>
      cases sp
      · cases w <;> exact absurd (by simp [uncoveredEvents]) hu
      · exact ⟨pCheck ++ [(vHeld, .delayWarning .check .defence, .r_10_5_warning)], vHeld,
          .r_10_5_discIn, _, rfl, rfl, rfl⟩
  | pass =>
    exact ⟨[(vHeld, .call (.foul .receiving) .marker true .plain, .r_16_1_call)], vHeld,
      .r_16_2_1, _, rfl, rfl, rfl⟩
  | possessionEstablished _ _ _ =>
    exact ⟨[(vAir, foulBy .receiver .plain, .r_16_2_3_called)], vCaughtO, .r_16_2_4_1, _, rfl,
      rfl, rfl⟩
  | pickUp _ =>
    exact ⟨[(vAir, foulBy .receiver .plain, .r_16_2_3_called)], vGround, .r_16_2_4_1, _, rfl,
      rfl, rfl⟩
  | discDown z =>
    exact ⟨[(vAir, .call (.injury .notByOpponent) .receiver false .plain, .r_19_1_6)], vAir, .r_19_1_6_end, _,
      rfl, rfl, rfl⟩

/-! ## Observations and invariant failures (all from `init`, env-reachable) -/

/-- The slice reached by a path (for stating facts about it). -/
def reach (path : List (CallsView × Event × Clause)) : Option CallsSlice := runEnv init path

/-- A1 (QP1-4, literal): a foul called against the thrower stops play (16.1); the thrower
then passes and play continues (16.2.1): play leaves `stopped` without a check, through a pass
in dead play (8.1.3, 8.3). -/
theorem w_A1 : (reach [(vHeld, .call (.foul .receiving) .marker true .plain, .r_16_1_call),
    (vHeld, .pass, .r_16_2_1)]).map (·.status) = some .continuing := by decide

/-- A6: an infraction (play does not stop, 15.2) agreed to have had no effect: 16.3.2
"restart play with a check" though play never stopped. -/
theorem w_A6 : (reach (infPath .fastCount false)).map (·.status) = some .clear ∧
    (reach (infPath .fastCount false ++ [(vHeld, .respond .noEffect, .r_16_3_2)])).map
      (·.status) = some .stopped := by decide

/-- A19 (b): an offside call during the pull stops play (16.1); when the disc hits the ground
play resumes with no check (7.5.2 "no check is required"), against 10.1. -/
theorem w_A19b : (reach [(vPull, .call (.violation .offside) .receiver false .plain, .r_16_1_call),
    (vPull, .discDown .central, .r_7_5_2_ground)]).map (·.status) = some .clear := by decide

/-- A22: a marking infraction claimed by a receiver (15.5: "only the thrower may claim an
infraction") is not entitled, yet behaves like an entitled call: no rule states a
consequence. -/
theorem w_A22 : entitled (.infraction .fastCount) .receiver false false = .no ∧
    (fire .r_15_2 vHeld init (.call (.infraction .fastCount) .receiver false .plain)).isSome =
      true := by decide

/-- A23: players cannot agree about an infraction while play runs: 1.12 "the disc must be
returned to the last non-disputed thrower", but play never stopped and no check is stated. -/
theorem w_A23 : (reach (infPath .fastCount false ++
    [(vHeld, .respond (.cannotAgree .current), .r_1_12)])).map (·.status) = some .clear := by
  decide

/-- A31 (new candidate): play is stopped with no call pending (a check is due, 10.1); a foul is
then called while a pass is in the air, and 16.2.3 lets play continue: play leaves `stopped`
without a check. (Needs P3 to show a pass can be in the air during a stoppage; cf. A14.) -/
theorem w_A31 : (reach (pCheck ++ [(vAir, foulBy .receiver .plain, .r_16_2_3_called)])).map
    (·.status) = some .continuing := by decide

/-- `Inv_Calls` (proposal §5) fails, part 1: a retraction during `awaitPlayOn` leaves
`awaitPlayOn` with no call; "Play on" then has no clause (A33). -/
theorem w_inv_awaitPlayOn : (reach [(vHeld, foulBy .receiver .breachInAir, .r_16_2_4_1_late),
    (vHeld, .respond .retract, .r_15_11)]).map (fun s => (s.status, s.slot)) =
      some (.awaitPlayOn, none) := by decide

theorem tw_A33 : NoCoreWitness [(vHeld, foulBy .receiver .breachInAir, .r_16_2_4_1_late),
    (vHeld, .respond .retract, .r_15_11)] vHeld .playOn := ⟨_, rfl, rfl, rfl, by decide⟩

/-- `Inv_Calls` fails, part 2: `after16242` without `stopped`: an offside call while a pass is
in the air continues (16.2.3); the defence gains possession (16.2.4.2, stopped); the disc then
"hits the ground" and 7.5.2 clears the stop. This uses a caught view with a `discDown` event,
a combination P3 would never produce, so it is a module-level observation whose realism
depends on P3. -/
theorem w_inv_after16242 : (reach [(vAir, .call (.violation .offside) .receiver false .plain,
    .r_16_2_3_called), (vCaughtD, .possessionEstablished false .rep false, .r_16_2_4_2),
    (vCaughtD, .discDown .central, .r_7_5_2_ground)]).map
      (fun s => (s.status, s.slot.map (·.after16242))) = some (.clear, some true) := by decide

/-- `Inv_Calls` fails, part 3: play becomes clear (no check due elsewhere) with a verification
flag still set: 7.5.2 resumes play after a 10.4 verification. This uses the in-air pull view
with `discDown` (which P3 can produce) but verifies while the pull is in the air; whether that
can happen is P3's to confirm, so it is a module-level observation whose realism depends on
P3. -/
theorem w_inv_flags : (reach [(vPull, .call (.violation .offside) .receiver false .plain,
    .r_16_1_call), (vPull, .verify .offence, .r_10_4),
    (vPull, .discDown .central, .r_7_5_2_ground)]).map (fun s => (s.status, s.verifiedO)) =
      some (.clear, true) := by decide

/-! ## One NoResult witness per totality class (coreOnly / alphabet; `full` covers all) -/

/-- `Meaningless_Calls` (§5): no Core clause fires on a meaningless input, so only the
situational frame applies (it is never a gap). -/
theorem meaningless_noCore {v : CallsView} {s : CallsSlice} {e : Event}
    (h : meaninglessB v s e = true) : NoCore v s e := by
  intro c s' o hc
  cases e <;> cases hc <;> simp_all [meaninglessB, checkPhase, incompletePass, establishingTeam,
    Event.endsInjuryContinuation, attemptCaller]

/-- A2: an incomplete pass during a 16.2 continuation: the disc hits the ground; nothing
applies until someone picks it up. -/
theorem tw_A2 : NoCoreWitness [(vAir, foulBy .receiver .plain, .r_16_2_3_called)] vAir
    (.discDown .central) := ⟨_, rfl, rfl, rfl, by decide⟩
/-- A3b: after 16.2.4.1 and before any "Play on", the thrower passes. -/
theorem tw_A3b : NoCoreWitness [(vHeld, foulBy .receiver .breachInAir, .r_16_2_4_1_late)] vHeld
    .pass := ⟨_, rfl, rfl, rfl, by decide⟩
/-- A5 (ambiguous wording, provisional, DEC-001): a foul called while the pull is in the air;
the receiving team then catches the pull and establishes possession. Only the reading-R2 clause
`r_16_2_4_1_pull` fires; under reading R1 (the pull is not "the pass" of 16.2.4) no clause
applies. -/
theorem tw_A5 : FiringWitness [(vPull, foulBy .receiver .plain, .r_16_2_3_called)] vPullCaughtO
    (.possessionEstablished false .rep false) [.r_16_2_4_1_pull] := ⟨_, rfl, rfl, rfl, by decide⟩
/-- A5, the 16.2.4.2 side: a foul by the receiving team called while the pull is in the air
(called by the pulling team, defence); the pull lands and the receiving team picks it up. Only
the reading-R2 clause `r_16_2_4_2_pull` fires. -/
theorem tw_A5b : FiringWitness [(vPull, foulBy .marker .plain, .r_16_2_3_called)] vPullGround
    (.pickUp false) [.r_16_2_4_2_pull] := ⟨_, rfl, rfl, rfl, by decide⟩
/-- A5, late call (DEC-001): the receiving team has established possession from the pull
(`held true`) and then calls a foul that occurred while the pull was in the air. Exactly 16.1
and the reading-R2 clause `r_16_2_4_1_late_pull` fire (the 16.1 / 16.2 overlap). -/
theorem tw_A5_late : FiringWitness [] vHeldPull (foulBy .receiver .breachInAir)
    [.r_16_1_call, .r_16_2_4_1_late_pull] := ⟨_, rfl, rfl, rfl, by decide⟩
/-- A5, late call, reading R1 alone: with the `_pull` clauses removed, no 16.2.4 clause fires
on `tw_A5_late` (only 16.1 "play stops" remains). -/
theorem tw_A5_late_R1 : ∃ s, runEnv init [] = some s ∧
    ([Clause.r_16_2_4_1_late, .r_16_2_4_2_late, .r_16_2_4_1, .r_16_2_4_2, .r_16_2_4_1_pull,
      .r_16_2_4_2_pull].filter
      (fun c => (fire c vHeldPull s (foulBy .receiver .breachInAir)).isSome)) = [] := by
  exact ⟨_, rfl, by decide⟩
/-- A5 under reading R1 alone: removing the R2 clauses leaves `tw_A5` without a result. -/
theorem tw_A5_R1 : ∃ s, runEnv init [(vPull, foulBy .receiver .plain, .r_16_2_3_called)] = some s ∧
    (coreCandidates vPullCaughtO s (.possessionEstablished false .rep false)).length = 1 ∧
    fire .r_16_2_4_1 vPullCaughtO s (.possessionEstablished false .rep false) = none ∧
    fire .r_16_2_4_2 vPullCaughtO s (.possessionEstablished false .rep false) = none := ⟨_, rfl, by decide, rfl, rfl⟩
/-- A8: a discussion stoppage (15.7) has no caller, so nobody can retract it. -/
theorem tw_A8 : NoCoreWitness [(vNone, .discuss, .r_15_7)] vNone (.respond .retract) :=
  ⟨_, rfl, rfl, rfl, by decide⟩
/-- A11: an injury call cannot be contested (no contest clause covers it). -/
theorem tw_A11 : NoCoreWitness [(vNone, .call (.injury .notByOpponent) .thrower false .plain, .r_16_1_attempt)]
    vNone (.respond .contest) := ⟨_, rfl, rfl, rfl, by decide⟩
/-- A13: a check while a call is still pending. -/
theorem tw_A13 : NoCoreWitness pStop vHeld (.check .defenderTouch true) :=
  ⟨_, rfl, rfl, rfl, by decide⟩
/-- A14: play is stopped awaiting a check and the thrower passes. -/
theorem tw_A14 : NoCoreWitness pCheck vHeld .pass := ⟨_, rfl, rfl, rfl, by decide⟩
/-- A15: a check by a defender touch while the disc is on the ground. -/
theorem tw_A15 : NoCoreWitness pCheck vGround (.check .defenderTouch true) :=
  ⟨_, rfl, rfl, rfl, by decide⟩
/-- A21 (artefact, one slot): a second call while one is pending. -/
theorem tw_A21 : NoCoreWitness pStop vHeld (foulBy .receiver .plain) :=
  ⟨_, rfl, rfl, rfl, by decide⟩
/-- A32: after a delay warning, "Disc In" while the team is not stationary and positioned. -/
theorem tw_A32 : NoCoreWitness (pCheck ++ [(vHeld, .delayWarning .check .defence, .r_10_5_warning)])
    vHeld (.check (.warnedDiscIn false) false) := ⟨_, rfl, rfl, rfl, by decide⟩
/-- A34: a 10.5 "Disc In" with no warning given. Artefact (A12 family, reason: the event
`warnedDiscIn` presupposes the 10.5 warning; with no warning given it describes a situation
that does not exist, and the ordinary "Disc In" is the 10.6 event). -/
theorem tw_A34 : NoCoreWitness pCheck vHeld (.check (.warnedDiscIn true) false) :=
  ⟨_, rfl, rfl, rfl, by decide⟩
/-- A35: the call is accepted during a 16.2 continuation; possession is then established and
nothing applies (status stays `continuing`). -/
theorem tw_A35 : NoCoreWitness [(vAir, foulBy .receiver .plain, .r_16_2_3_called),
    (vAir, .respond .accept, .q4_accept)] vCaughtO (.possessionEstablished false .rep false) :=
  ⟨_, rfl, rfl, rfl, by decide⟩
/-- QP1-5 (frame class): an ordinary pass, no call pending. -/
theorem tw_QP1_5 : NoCoreWitness [] vHeld .pass := ⟨_, rfl, rfl, rfl, by decide⟩
/-- QP1-5b (frame class): the thrower calls a foul during the throw (16.2.2, play continues);
the release itself has no clause. -/
theorem tw_QP1_5b : NoCoreWitness [(vHeld, foulBy .thrower .duringThrow, .r_16_2_2)] vHeld .pass :=
  ⟨_, rfl, rfl, rfl, by decide⟩

end UltimateLEAN.Play.Calls
