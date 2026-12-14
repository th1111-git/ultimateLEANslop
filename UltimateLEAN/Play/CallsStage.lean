import UltimateLEAN.Play.Calls

/-!
# Calls as a pipeline stage: frames, candidates, `rules_iff`

* `core_iff`: `Core` and the executable `fire` agree exactly.
* `alphabet`: every event of the current `Event` type is in the Calls alphabet (the other
  modules' events do not exist yet), so in P1 the `alphabet` frame mode adds nothing to
  `coreOnly` (`step_alphabet_iff_coreOnly`).
* `Frame`: the situational frame (mode `full`): an event in the alphabet, in a situation
  where no Core clause applies, leaves the slice unchanged and emits `quiet`. This is a
  silent default, never part of `Core`.
* `candidates` and `rules_iff`: the executable relation under each frame mode.
-/

namespace UltimateLEAN.Play.Calls

theorem core_fire {c : Clause} {v : CallsView} {s : CallsSlice} {e : Event} {s' : CallsSlice}
    {o : CallOutcome} (h : Core c v s e s' o) : fire c v s e = some (s', o) := by
  cases h <;> simp_all [fire, fire_r_16_1_call, fire_r_16_1_attempt, fire_r_19_2_1, fire_r_15_2, fire_r_13_3_call, fire_r_13_2_stop, fire_r_14_2_call, fire_r_15_7, fire_r_18_1_4, fire_r_18_2_6, fire_r_19_1_6, fire_r_16_2_2, fire_r_16_2_3_called, fire_r_16_2_3_occurs, fire_r_16_2_4_1_late, fire_r_16_2_4_2_late, fire_r_16_2_4_1_late_pull, fire_r_16_2_4_2_late_pull, fire_r_16_2_1, fire_r_16_2_4_1, fire_r_16_2_4_2, fire_r_16_2_4_1_pull, fire_r_16_2_4_2_pull, fire_r_16_2_4_1_playOn, fire_r_16_2_4_2_1, fire_r_19_1_6_end, fire_r_7_5_2_ground, fire_r_18_2_7, fire_q4_accept, fire_r_18_2_5, fire_r_17_6_1_3, fire_r_15_10, fire_r_18_1_2, fire_r_18_1_2_contactReading, fire_r_18_2_8, fire_r_13_3_contest, fire_r_13_4_2, fire_r_14_2_contest, fire_r_15_11, fire_r_14_2_retract, fire_r_16_3_1, fire_r_16_3_2, fire_r_15_9_1, fire_r_15_9_2, fire_r_1_12, fire_r_13_3_unresolved, fire_r_10_4, fire_r_10_5_warning, fire_r_10_5_discIn, fire_r_10_6_1_1, fire_r_10_6_1_2, fire_r_10_6_2, fire_r_4_5, fire_r_16_1_attempt_noCall]

theorem fire_core {c : Clause} {v : CallsView} {s : CallsSlice} {e : Event} {s' : CallsSlice}
    {o : CallOutcome} (h : fire c v s e = some (s', o)) : Core c v s e s' o := by
  cases c <;> simp only [fire, fire_r_16_1_call, fire_r_16_1_attempt, fire_r_19_2_1, fire_r_15_2, fire_r_13_3_call, fire_r_13_2_stop, fire_r_14_2_call, fire_r_15_7, fire_r_18_1_4, fire_r_18_2_6, fire_r_19_1_6, fire_r_16_2_2, fire_r_16_2_3_called, fire_r_16_2_3_occurs, fire_r_16_2_4_1_late, fire_r_16_2_4_2_late, fire_r_16_2_4_1_late_pull, fire_r_16_2_4_2_late_pull, fire_r_16_2_1, fire_r_16_2_4_1, fire_r_16_2_4_2, fire_r_16_2_4_1_pull, fire_r_16_2_4_2_pull, fire_r_16_2_4_1_playOn, fire_r_16_2_4_2_1, fire_r_19_1_6_end, fire_r_7_5_2_ground, fire_r_18_2_7, fire_q4_accept, fire_r_18_2_5, fire_r_17_6_1_3, fire_r_15_10, fire_r_18_1_2, fire_r_18_1_2_contactReading, fire_r_18_2_8, fire_r_13_3_contest, fire_r_13_4_2, fire_r_14_2_contest, fire_r_15_11, fire_r_14_2_retract, fire_r_16_3_1, fire_r_16_3_2, fire_r_15_9_1, fire_r_15_9_2, fire_r_1_12, fire_r_13_3_unresolved, fire_r_10_4, fire_r_10_5_warning, fire_r_10_5_discIn, fire_r_10_6_1_1, fire_r_10_6_1_2, fire_r_10_6_2, fire_r_4_5, fire_r_16_1_attempt_noCall] at h <;> (repeat' split at h) <;>
    (try simp only [reduceCtorEq] at h) <;>
    (first | (rw [Option.bind_eq_some_iff] at h; obtain ⟨p, hp, h⟩ := h) | skip) <;>
    (obtain ⟨hg, h⟩ := guardIf_eq_some.1 h) <;> cases h <;>
    (try simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none, bne_iff_ne, ne_eq,
      Bool.not_eq_true'] at hg) <;>
    constructor <;> (try exact hp) <;> simp_all

/-- Each Core constructor and its executable version agree exactly. -/
theorem core_iff {c : Clause} {v : CallsView} {s : CallsSlice} {e : Event} {s' : CallsSlice}
    {o : CallOutcome} : Core c v s e s' o ↔ fire c v s e = some (s', o) :=
  ⟨core_fire, fire_core⟩

/-! ## Alphabet (proposal §3.6; P2 §3.8) -/

/-- The Calls alphabet: every event that some Calls clause mentions. The StallCount events
added in P2 (`utter`, `markerLeaves`, `timeOut`, ...) and the Possession events added in P3
(`catchDisc`, `catchLost`, `discOut`, `intentionalDrop`, `handover`, `unknowingContinuation`, and
the 8.5.2 warnings `delayWarning retrieval / preStall`) are outside it (P3 touch T-C1). -/
def alphabet : Event → Bool
  | .call .. | .discuss | .respond _ | .claimAffected | .playOn
  | .limitExceeded .playOnWindow | .verify _ | .delayWarning .check _ | .check .. | .pass
  | .possessionEstablished _ _ _ | .pickUp _ | .discDown _ | .pointStarts
  | .timeOut _ | .equipmentFix _ => true
  | .limitExceeded .pullPrep | .signalReady _ | .pullReleased
  | .delayWarning .retrieval _ | .delayWarning .preStall _
  | .utter | .markerLeaves | .markerReturns | .markerSwitch | .substitute _ _ | .positioning _
  | .pivotEstablished _ | .claimFastCount | .timeOutEnds
  | .catchDisc _ | .catchLost | .discOut | .intentionalDrop _ | .handover
  | .unknowingContinuation
  | .discRolls _ | .discContact _ _ | .requestContactPoint _ | .pivotDispute | .signalBrick
  | .signalGoalLine | .fake | .stayOrMove _ | .turnoverLocationIn _
  | .limitExceeded (.wound _) | .playerChoice _ | .affectsPlay _ | .injuryDrop => false

/-- The P1 events (every constructor of `Event` up to `discDown`, with the P1 delay warning
`delayWarning check` only, P3 touch T-C1). -/
def isP1Event : Event → Bool
  | .call .. | .discuss | .respond _ | .claimAffected | .playOn | .limitExceeded .playOnWindow
  | .verify _
  | .delayWarning .check _ | .check .. | .pass | .possessionEstablished _ _ _ | .pickUp _
  | .discDown _ => true
  | _ => false

/-- The P5 event of the Calls alphabet. -/
def isPointStarts : Event → Bool
  | .pointStarts => true
  | _ => false

/-- The P6 events of the Calls alphabet (DEC-036 touch): non-call stop attempts. -/
def isAttemptEvent : Event → Bool
  | .timeOut _ | .equipmentFix _ => true
  | _ => false

/-- **`alphabet_iff`** (P2 §3.8; P5: plus `pointStarts`; P6 touch, DEC-036: plus `timeOut _`,
`equipmentFix _`): the Calls alphabet is exactly the P1 events, `pointStarts` (`r_4_5`) and the
non-call stop attempts (`r_16_1_attempt_noCall`). -/
theorem alphabet_iff (e : Event) :
    alphabet e = true ↔ (isP1Event e || isPointStarts e || isAttemptEvent e) = true := by
  cases e with
  | limitExceeded k => cases k <;> simp [alphabet, isP1Event, isPointStarts, isAttemptEvent]
  | delayWarning k _ => cases k <;> simp [alphabet, isP1Event, isPointStarts, isAttemptEvent]
  | _ => simp [alphabet, isP1Event, isPointStarts, isAttemptEvent]

/-- No Calls clause fires on an event outside the alphabet. -/
theorem fire_outside (c : Clause) (v : CallsView) (s : CallsSlice) {e : Event}
    (he : alphabet e = false) : fire c v s e = none := by
  cases e with
  | limitExceeded k =>
    cases k <;> first
    | (simp [alphabet] at he; done)
    | (cases c <;> simp [fire, fire_r_16_1_call, fire_r_16_1_attempt, fire_r_19_2_1, fire_r_15_2, fire_r_13_3_call, fire_r_13_2_stop, fire_r_14_2_call, fire_r_15_7, fire_r_18_1_4, fire_r_18_2_6, fire_r_19_1_6, fire_r_16_2_2, fire_r_16_2_3_called, fire_r_16_2_3_occurs, fire_r_16_2_4_1_late, fire_r_16_2_4_2_late, fire_r_16_2_4_1_late_pull, fire_r_16_2_4_2_late_pull, fire_r_16_2_1, fire_r_16_2_4_1, fire_r_16_2_4_2, fire_r_16_2_4_1_pull, fire_r_16_2_4_2_pull, fire_r_16_2_4_1_playOn, fire_r_16_2_4_2_1, fire_r_19_1_6_end, fire_r_7_5_2_ground, fire_r_18_2_7, fire_q4_accept, fire_r_18_2_5, fire_r_17_6_1_3, fire_r_15_10, fire_r_18_1_2, fire_r_18_1_2_contactReading, fire_r_18_2_8, fire_r_13_3_contest, fire_r_13_4_2, fire_r_14_2_contest, fire_r_15_11, fire_r_14_2_retract, fire_r_16_3_1, fire_r_16_3_2, fire_r_15_9_1, fire_r_15_9_2, fire_r_1_12, fire_r_13_3_unresolved, fire_r_10_4, fire_r_10_5_warning, fire_r_10_5_discIn, fire_r_10_6_1_1, fire_r_10_6_1_2, fire_r_10_6_2, fire_r_4_5, fire_r_16_1_attempt_noCall, attemptCaller, establishingTeam, incompletePass, Event.endsInjuryContinuation,
        guardIf])
  | delayWarning k _ =>
    cases k <;> first
    | (simp [alphabet] at he; done)
    | (cases c <;> simp [fire, fire_r_16_1_call, fire_r_16_1_attempt, fire_r_19_2_1, fire_r_15_2, fire_r_13_3_call, fire_r_13_2_stop, fire_r_14_2_call, fire_r_15_7, fire_r_18_1_4, fire_r_18_2_6, fire_r_19_1_6, fire_r_16_2_2, fire_r_16_2_3_called, fire_r_16_2_3_occurs, fire_r_16_2_4_1_late, fire_r_16_2_4_2_late, fire_r_16_2_4_1_late_pull, fire_r_16_2_4_2_late_pull, fire_r_16_2_1, fire_r_16_2_4_1, fire_r_16_2_4_2, fire_r_16_2_4_1_pull, fire_r_16_2_4_2_pull, fire_r_16_2_4_1_playOn, fire_r_16_2_4_2_1, fire_r_19_1_6_end, fire_r_7_5_2_ground, fire_r_18_2_7, fire_q4_accept, fire_r_18_2_5, fire_r_17_6_1_3, fire_r_15_10, fire_r_18_1_2, fire_r_18_1_2_contactReading, fire_r_18_2_8, fire_r_13_3_contest, fire_r_13_4_2, fire_r_14_2_contest, fire_r_15_11, fire_r_14_2_retract, fire_r_16_3_1, fire_r_16_3_2, fire_r_15_9_1, fire_r_15_9_2, fire_r_1_12, fire_r_13_3_unresolved, fire_r_10_4, fire_r_10_5_warning, fire_r_10_5_discIn, fire_r_10_6_1_1, fire_r_10_6_1_2, fire_r_10_6_2, fire_r_4_5, fire_r_16_1_attempt_noCall, attemptCaller, establishingTeam, incompletePass, Event.endsInjuryContinuation,
        guardIf])
  | _ =>
    first
    | (simp [alphabet] at he; done)
    | (cases c <;> simp [fire, fire_r_16_1_call, fire_r_16_1_attempt, fire_r_19_2_1, fire_r_15_2, fire_r_13_3_call, fire_r_13_2_stop, fire_r_14_2_call, fire_r_15_7, fire_r_18_1_4, fire_r_18_2_6, fire_r_19_1_6, fire_r_16_2_2, fire_r_16_2_3_called, fire_r_16_2_3_occurs, fire_r_16_2_4_1_late, fire_r_16_2_4_2_late, fire_r_16_2_4_1_late_pull, fire_r_16_2_4_2_late_pull, fire_r_16_2_1, fire_r_16_2_4_1, fire_r_16_2_4_2, fire_r_16_2_4_1_pull, fire_r_16_2_4_2_pull, fire_r_16_2_4_1_playOn, fire_r_16_2_4_2_1, fire_r_19_1_6_end, fire_r_7_5_2_ground, fire_r_18_2_7, fire_q4_accept, fire_r_18_2_5, fire_r_17_6_1_3, fire_r_15_10, fire_r_18_1_2, fire_r_18_1_2_contactReading, fire_r_18_2_8, fire_r_13_3_contest, fire_r_13_4_2, fire_r_14_2_contest, fire_r_15_11, fire_r_14_2_retract, fire_r_16_3_1, fire_r_16_3_2, fire_r_15_9_1, fire_r_15_9_2, fire_r_1_12, fire_r_13_3_unresolved, fire_r_10_4, fire_r_10_5_warning, fire_r_10_5_discIn, fire_r_10_6_1_1, fire_r_10_6_1_2, fire_r_10_6_2, fire_r_4_5, fire_r_16_1_attempt_noCall, attemptCaller, establishingTeam, incompletePass, Event.endsInjuryContinuation,
        guardIf])

theorem core_alphabet {c : Clause} {v : CallsView} {s : CallsSlice} {e : Event}
    {s' : CallsSlice} {o : CallOutcome} (h : Core c v s e s' o) : alphabet e = true := by
  cases he : alphabet e
  · rw [core_iff, fire_outside c v s he] at h; cases h
  · rfl

/-- `calls_ignores_newMarker` (P2 §3.8): the Calls step does not depend on the `newMarker`
flag of `possessionEstablished`. -/
theorem calls_ignores_newMarker (c : Clause) (v : CallsView) (s : CallsSlice) (b b' : Bool)
    (sp : Spot) (gc : Bool) :
    fire c v s (.possessionEstablished b sp gc) = fire c v s (.possessionEstablished b' sp gc) := by
  cases c <;> rfl

/-- **`calls_ignores_spot`** (P4 touch T-C1, E-P4-3): the Calls step does not depend on the
`spot` and `goalContacts` parameters of `possessionEstablished` (nor on `newMarker`). -/
theorem calls_ignores_spot (c : Clause) (v : CallsView) (s : CallsSlice) (b b' : Bool)
    (sp sp' : Spot) (gc gc' : Bool) :
    fire c v s (.possessionEstablished b sp gc) = fire c v s (.possessionEstablished b' sp' gc') := by
  cases c <;> rfl

/-- `calls_ignores_pickUpFlag` (P3 touch T-C1, E-P3-5): the Calls step does not depend on the
`designated` flag of `pickUp`. -/
theorem calls_ignores_pickUpFlag (c : Clause) (v : CallsView) (s : CallsSlice) (b b' : Bool) :
    fire c v s (.pickUp b) = fire c v s (.pickUp b') := by
  cases c <;> rfl

/-- The events added in P3 (proposal P3 §3.5, E-P3-6). -/
def p3NewEvents : List Event :=
  [.catchDisc .offence, .catchDisc .defence, .catchDisc .both, .catchLost, .discOut, .intentionalDrop false,
   .intentionalDrop true, .handover, .unknowingContinuation, .delayWarning .retrieval .offence,
   .delayWarning .retrieval .defence, .delayWarning .preStall .offence,
   .delayWarning .preStall .defence]

/-- `new_events_outside_calls` (P3 touch T-C1): every event added in P3 is outside the Calls
alphabet, so no Calls clause fires on it. -/
theorem new_events_outside_calls : ∀ e ∈ p3NewEvents, alphabet e = false := by decide

/-! ## Candidates -/

/-- All Core results, tagged with the clause that gives them. -/
def coreCandidates (v : CallsView) (s : CallsSlice) (e : Event) :
    List (Clause × CallsSlice × CallOutcome) :=
  Clause.all.filterMap fun c => (fire c v s e).map fun r => (c, r)

theorem mem_coreCandidates {v : CallsView} {s : CallsSlice} {e : Event} {c : Clause}
    {s' : CallsSlice} {o : CallOutcome} :
    (c, s', o) ∈ coreCandidates v s e ↔ Core c v s e s' o := by
  rw [core_iff]
  simp only [coreCandidates, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c', -, r, hr, h⟩
    cases h
    exact hr
  · intro h
    exact ⟨c, Clause.mem_all c, (s', o), h, rfl⟩

/-- No Core clause applies. -/
def NoCore (v : CallsView) (s : CallsSlice) (e : Event) : Prop :=
  ∀ c s' o, ¬ Core c v s e s' o

theorem noCore_iff {v : CallsView} {s : CallsSlice} {e : Event} :
    NoCore v s e ↔ coreCandidates v s e = [] := by
  constructor
  · intro h
    rcases hc : coreCandidates v s e with _ | ⟨⟨c, s', o⟩, rest⟩
    · rfl
    · exact absurd (mem_coreCandidates.1 (hc ▸ List.mem_cons_self)) (h c s' o)
  · intro h c s' o hc
    have := mem_coreCandidates.2 hc
    rw [h] at this
    exact List.not_mem_nil this

/-! ## Frames (mode `full`) -/

/-- The situational frame: "no clause applies, so nothing changes". -/
inductive Frame : CallsView → CallsSlice → Event → CallsSlice → CallOutcome → Prop
  | situational {v : CallsView} {s : CallsSlice} {e : Event} (h : NoCore v s e) :
      Frame v s e s .quiet

/-! ## The stage -/

/-- Calls as a pipeline stage. Its global state is (view, own slice); later phases precompose
with the view and slice projections of the real global state. Its input signal is `Unit`
(it is first in the pipeline). -/
def stage : Stage (CallsView × CallsSlice) Event Unit CallsSlice CallOutcome where
  core g e _ s' o := ∃ c, Core c g.1 g.2 e s' o
  frame g e _ s' o := Frame g.1 g.2 e s' o
  own g := g.2
  alphabet := alphabet

/-- `calls_alphabet_sound`: a Core clause only fires on alphabet events. -/
theorem calls_alphabet_sound : stage.AlphabetSound :=
  fun _ _ _ _ _ ⟨_, h⟩ => core_alphabet h

theorem noCore_outside {v : CallsView} {s : CallsSlice} {e : Event} (he : alphabet e = false) :
    NoCore v s e := fun _ _ _ h => by rw [core_alphabet h] at he; cases he

theorem coreCandidates_outside {v : CallsView} {s : CallsSlice} {e : Event}
    (he : alphabet e = false) : coreCandidates v s e = [] :=
  noCore_iff.1 (noCore_outside he)

/-- `calls_mono`: more frames never remove results. -/
theorem calls_mono : Mono stage.rel := stage.rel_mono

/-- The executable relation under each frame mode: the Core results (flag `true`), the
alphabet frame (flag `false`) and the situational frame (flag `false`). -/
def candidates (m : FrameMode) (g : CallsView × CallsSlice) (e : Event) :
    List (CallsSlice × CallOutcome × Bool) :=
  (coreCandidates g.1 g.2 e).map (fun x => (x.2.1, x.2.2, true)) ++
  (if m.alphabetOn && !alphabet e then [(g.2, .quiet, false)] else []) ++
  (if m.situationalOn && alphabet e && (coreCandidates g.1 g.2 e).isEmpty then
    [(g.2, .quiet, false)] else [])

/-- **`rules_iff`**: the stage relation and the executable candidates agree exactly, under
every frame mode. -/
theorem rules_iff {m : FrameMode} {g : CallsView × CallsSlice} {e : Event} {s : CallsSlice}
    {o : CallOutcome} {c : Bool} :
    stage.Step m g e () s o c ↔ (s, o, c) ∈ candidates m g e := by
  obtain ⟨v, sl⟩ := g
  constructor
  · intro h
    cases h with
    | core hc =>
      obtain ⟨cl, hcl⟩ := hc
      simp only [candidates, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨(cl, s, o), mem_coreCandidates.2 hcl, rfl⟩)
    | alphabet ha he =>
      simp only [stage] at he
      simp [candidates, ha, he, stage]
    | frame hs ha hf =>
      cases hf with
      | situational hn =>
        simp only [candidates, List.mem_append]
        refine Or.inr ?_
        simp only [stage] at ha
        rw [noCore_iff.1 hn]
        simp [hs, ha]
  · intro h
    simp only [candidates, List.mem_append, List.mem_map] at h
    rcases h with (⟨⟨cl, s', o'⟩, hm, he⟩ | h) | h
    · cases he
      exact .core ⟨cl, mem_coreCandidates.1 hm⟩
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .alphabet hc.1 hc.2
      · simp at h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact .frame hc.1.1 hc.1.2 (.situational (noCore_iff.2 hc.2))
      · simp at h

/-- On Calls-alphabet events (every P1 event) the `alphabet` mode equals `coreOnly`
(restricted in P2, §3.8). -/
theorem step_alphabet_iff_coreOnly {g : CallsView × CallsSlice} {e : Event} {s : CallsSlice}
    {o : CallOutcome} {c : Bool} (he : alphabet e = true) :
    stage.Step .alphabet g e () s o c ↔ stage.Step .coreOnly g e () s o c := by
  rw [rules_iff, rules_iff]
  simp [candidates, he, FrameMode.alphabetOn, FrameMode.situationalOn]

/-- Every frame step leaves the slice unchanged and fires no Core clause. -/
theorem step_frame_unchanged {m : FrameMode} {g : CallsView × CallsSlice} {e : Event}
    {s : CallsSlice} {o : CallOutcome} (h : stage.Step m g e () s o false) : s = g.2 ∧ o = .quiet := by
  cases h with
  | alphabet _ _ => exact ⟨rfl, rfl⟩
  | frame _ _ hf => cases hf; exact ⟨rfl, rfl⟩

/-- A step is either a Core step or a frame step. -/
theorem step_cases {m : FrameMode} {g : CallsView × CallsSlice} {e : Event} {s : CallsSlice}
    {o : CallOutcome} {c : Bool} (h : stage.Step m g e () s o c) :
    (c = true ∧ ∃ cl, Core cl g.1 g.2 e s o) ∨ (c = false ∧ s = g.2 ∧ o = .quiet ∧ NoCore g.1 g.2 e) := by
  cases h with
  | core hc => exact Or.inl ⟨rfl, hc⟩
  | alphabet _ he => exact Or.inr ⟨rfl, rfl, rfl, noCore_outside he⟩
  | frame _ _ hf => cases hf with
    | situational hn => exact Or.inr ⟨rfl, rfl, rfl, hn⟩

/-! ## `calls_call_factors` (proposal §3.4)

The Calls step on `call t r a tm` depends on `t` only through `t.toSlotKind` and
`t.hasGround` (16 classes). The search uses one representative per class. -/

theorem calls_call_factors (c : Clause) (v : CallsView) (s : CallsSlice) {t t' : CallType}
    (r : Role) (a : Bool) (tm : CallTiming) (hk : t.toSlotKind = t'.toSlotKind)
    (hg : t.hasGround = t'.hasGround) :
    fire c v s (.call t r a tm) = fire c v s (.call t' r a tm) := by
  cases c <;> simp [fire, fire_r_16_1_call, fire_r_16_1_attempt, fire_r_19_2_1, fire_r_15_2, fire_r_13_3_call, fire_r_13_2_stop, fire_r_14_2_call, fire_r_15_7, fire_r_18_1_4, fire_r_18_2_6, fire_r_19_1_6, fire_r_16_2_2, fire_r_16_2_3_called, fire_r_16_2_3_occurs, fire_r_16_2_4_1_late, fire_r_16_2_4_2_late, fire_r_16_2_4_1_late_pull, fire_r_16_2_4_2_late_pull, fire_r_16_2_1, fire_r_16_2_4_1, fire_r_16_2_4_2, fire_r_16_2_4_1_pull, fire_r_16_2_4_2_pull, fire_r_16_2_4_1_playOn, fire_r_16_2_4_2_1, fire_r_19_1_6_end, fire_r_7_5_2_ground, fire_r_18_2_7, fire_q4_accept, fire_r_18_2_5, fire_r_17_6_1_3, fire_r_15_10, fire_r_18_1_2, fire_r_18_1_2_contactReading, fire_r_18_2_8, fire_r_13_3_contest, fire_r_13_4_2, fire_r_14_2_contest, fire_r_15_11, fire_r_14_2_retract, fire_r_16_3_1, fire_r_16_3_2, fire_r_15_9_1, fire_r_15_9_2, fire_r_1_12, fire_r_13_3_unresolved, fire_r_10_4, fire_r_10_5_warning, fire_r_10_5_discIn, fire_r_10_6_1_1, fire_r_10_6_1_2, fire_r_10_6_2, fire_r_4_5, hk, hg, newCall, establishingTeam, incompletePass,
    Event.endsInjuryContinuation, attemptCaller, fire_r_16_1_attempt_noCall]

/-- The step on a call depends on the caller's role only through its side and whether it is
the thrower: the marker and any other defender call alike. The search uses three roles. -/
theorem calls_role_factors (c : Clause) (v : CallsView) (s : CallsSlice) (t : CallType)
    (a : Bool) (tm : CallTiming) :
    fire c v s (.call t .marker a tm) = fire c v s (.call t .otherDefender a tm) := by
  have h1 : (Role.marker == Role.thrower) = false := rfl
  have h2 : (Role.otherDefender == Role.thrower) = false := rfl
  cases c <;> simp [h1, h2, fire, fire_r_16_1_call, fire_r_16_1_attempt, fire_r_19_2_1, fire_r_15_2, fire_r_13_3_call, fire_r_13_2_stop, fire_r_14_2_call, fire_r_15_7, fire_r_18_1_4, fire_r_18_2_6, fire_r_19_1_6, fire_r_16_2_2, fire_r_16_2_3_called, fire_r_16_2_3_occurs, fire_r_16_2_4_1_late, fire_r_16_2_4_2_late, fire_r_16_2_4_1_late_pull, fire_r_16_2_4_2_late_pull, fire_r_16_2_1, fire_r_16_2_4_1, fire_r_16_2_4_2, fire_r_16_2_4_1_pull, fire_r_16_2_4_2_pull, fire_r_16_2_4_1_playOn, fire_r_16_2_4_2_1, fire_r_19_1_6_end, fire_r_7_5_2_ground, fire_r_18_2_7, fire_q4_accept, fire_r_18_2_5, fire_r_17_6_1_3, fire_r_15_10, fire_r_18_1_2, fire_r_18_1_2_contactReading, fire_r_18_2_8, fire_r_13_3_contest, fire_r_13_4_2, fire_r_14_2_contest, fire_r_15_11, fire_r_14_2_retract, fire_r_16_3_1, fire_r_16_3_2, fire_r_15_9_1, fire_r_15_9_2, fire_r_1_12, fire_r_13_3_unresolved, fire_r_10_4, fire_r_10_5_warning, fire_r_10_5_discIn, fire_r_10_6_1_1, fire_r_10_6_1_2, fire_r_10_6_2, fire_r_4_5, newCall, Role.side, beq_iff_eq, establishingTeam, incompletePass,
    Event.endsInjuryContinuation, attemptCaller, fire_r_16_1_attempt_noCall]

end UltimateLEAN.Play.Calls
