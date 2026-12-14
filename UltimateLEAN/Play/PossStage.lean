import UltimateLEAN.Play.Possession

/-!
# Possession as a pipeline stage: alphabet, frames, candidates, `rules_iff` (proposal P3 §3.6,
§5.4, §6.1)

* `core_iff`: `Core` and the executable `fire` agree exactly.
* `alphabet` (§3.6, listed in REPORT.md).
* `Frame`: the situational frame (mode `full`): an alphabet event in a situation where no Core
  clause applies leaves the slice unchanged and emits no turnover. A silent default, never part
  of `Core`.
* `candidates` and `rules_iff`: the executable relation under each frame mode.
* The output of every step is `out e s s'` (the turnover signal and its cause, DEC-011), for Core and frame steps alike
  (a frame step leaves the slice unchanged, so its output is quiet).
-/

namespace UltimateLEAN.Play.Possession

open Calls (guardIf guardIf_eq_some)

/-- Each Core constructor and its executable version agree exactly. -/
theorem core_iff {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice} :
    Core c v s e i s' ↔ fire c v s e i = some s' := by
  rw [fire, guardIf_eq_some]
  constructor
  · intro h
    cases h <;> (rename_i h; exact ⟨h, rfl⟩)
  · rintro ⟨h, rfl⟩
    cases c <;> constructor <;> exact h

theorem core_guard {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    (h : Core c v s e i s') : guard c v s e i = true ∧ eff c v s e i = s' :=
  guardIf_eq_some.1 (core_iff.1 h)

/-! ## Alphabet (proposal §3.6) -/

/-- The Possession alphabet: the events some Possession clause mentions. Outside:
`markerLeaves`, `markerReturns`, `markerSwitch`, `substitute _`, `positioning _`,
`claimFastCount`, `timeOut _`, `timeOutEnds`, `verify _`, `delayWarning check _`,
`limitExceeded _`. (`respond contest` is in it: `r_13_4_3_afterPass` fires on that event; the
proposal flagged this against DEC-005's wording, §3.6.) -/
def alphabet : Event → Bool
  | .pass | .intentionalDrop _ | .handover | .catchDisc _ | .catchLost
  | .possessionEstablished _ _ _ | .pickUp _ | .discDown _ | .discOut | .pivotEstablished _
  | .delayWarning .retrieval _ | .delayWarning .preStall _ | .call .. | .discuss | .respond _
  | .claimAffected | .playOn | .check .. | .unknowingContinuation | .utter
  | .pullReleased | .pointStarts | .affectsPlay _ | .injuryDrop => true
  | .signalReady _
  | .markerLeaves | .markerReturns | .markerSwitch | .substitute _ _ | .positioning _
  | .claimFastCount | .timeOut _ | .timeOutEnds | .verify _ | .delayWarning .check _
  | .limitExceeded _
  | .discRolls _ | .discContact _ _ | .requestContactPoint _ | .pivotDispute | .signalBrick
  | .signalGoalLine | .fake | .stayOrMove _ | .turnoverLocationIn _
  | .playerChoice _ | .equipmentFix _ => false

set_option maxHeartbeats 4000000 in
/-- Every guard names its events: a guard that holds implies the event is in the alphabet. -/
theorem guard_alphabet {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (h : guard c v s e i = true) : alphabet e = true := by
  cases ha : alphabet e
  case true => rfl
  exfalso
  cases e <;> (try cases ‹DelayKind›) <;> (try cases ‹LimitKind›) <;>
    (try simp [alphabet] at ha) <;> cases c <;>
    simp_all [guard, alphabet, g_def_throw, g_r_12_1, g_r_12_1_1, g_r_12_2, g_r_12_3,
      g_r_13_1_1, g_r_13_1_1_1, g_r_13_1_1_1_pull, g_r_13_1_2, g_r_13_1_3, g_r_13_1_4,
      g_r_8_1, noTransfer, g_r_13_2_1, g_r_13_2_2_atTen, g_r_13_2_k, call13_2Kind,
      g_r_13_2_deferred, any13_2Guard, g_r_13_2_accepted, g_fact_turnoverAccepted, g_fact_retracted,
      g_r_13_4_3_afterContest, contestPhys, g_r_13_4_3_afterPass, g_def_pickUp, g_r_13_5,
      g_r_13_6_drop, g_r_13_6_transfer, g_r_13_6_pass, g_r_13_12, g_r_13_12_uncalled,
      g_r_8_1_2_end, g_r_8_1_2_wrongLocation, g_r_8_1_3_checkIn, g_r_8_5_2_warning,
      g_r_8_5_2_preStall, g_fact_callMade, Stall.isCallEvent, g_r_1_12_disc,
      isReturnResponse, g_r_16_2_4_2_1_current, g_r_16_2_4_2_1_passer, returnsToThrower,
      g_r_16_2_4_1_stands, g_r_15_9_1_stands, g_r_16_3_stands, g_r_11_4,
      g_r_8_1_2_noCarry_pickUp, g_r_8_1_2_noCarry_catch, g_r_7_1, g_r_7_8,
      g_r_7_10_land, g_r_7_12_land, g_r_4_5, g_r_19_1_4, g_r_19_2_3, g_r_19_2_3_2, isThrowEvent, isPossEst,
      isDown, isPickUp, isPivot, isCheck, isDrop] <;>
    (try (split at h <;> simp at h))

/-- A Core clause only fires on alphabet events. -/
theorem core_alphabet {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    (h : Core c v s e i s') : alphabet e = true :=
  guard_alphabet (core_guard h).1

/-! ## Candidates -/

/-- All Core results, tagged with the clause that gives them. -/
def coreCandidates (v : View) (s : Slice) (e : Event) (i : Input) : List (Clause × Slice) :=
  Clause.all.filterMap fun c => (fire c v s e i).map fun r => (c, r)

theorem mem_coreCandidates {v : View} {s : Slice} {e : Event} {i : Input} {c : Clause}
    {s' : Slice} : (c, s') ∈ coreCandidates v s e i ↔ Core c v s e i s' := by
  rw [core_iff]
  simp only [coreCandidates, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c', -, r, hr, h⟩
    cases h
    exact hr
  · intro h
    exact ⟨c, Clause.mem_all c, s', h, rfl⟩

/-- No Core clause applies. -/
def NoCore (v : View) (s : Slice) (e : Event) (i : Input) : Prop :=
  ∀ c s', ¬ Core c v s e i s'

theorem noCore_iff {v : View} {s : Slice} {e : Event} {i : Input} :
    NoCore v s e i ↔ coreCandidates v s e i = [] := by
  constructor
  · intro h
    rcases hc : coreCandidates v s e i with _ | ⟨⟨c, s'⟩, rest⟩
    · rfl
    · exact absurd (mem_coreCandidates.1 (hc ▸ List.mem_cons_self)) (h c s')
  · intro h c s' hc
    have := mem_coreCandidates.2 hc
    rw [h] at this
    exact List.not_mem_nil this

theorem noCore_outside {v : View} {s : Slice} {e : Event} {i : Input} (he : alphabet e = false) :
    NoCore v s e i := fun _ _ h => by rw [core_alphabet h] at he; cases he

/-! ## Frames (mode `full`) -/

/-- The situational frame: "no clause applies, so nothing changes". Named classes (proposal
§5.4): QP3-pivot, QP3-transfer, QP3-res, QP3-report, QP3-stallOut, QP3-utter, QP3-contest.
Everything else that reaches it is a totality candidate. -/
inductive Frame : View → Slice → Event → Input → Slice → Prop
  | situational {v : View} {s : Slice} {e : Event} {i : Input} (h : NoCore v s e i) :
      Frame v s e i s

/-! ## The stage -/

/-- Possession as a pipeline stage, over (view, own slice), with Calls' outcome as input and the
turnover signal as output. -/
def stage : Stage (View × Slice) Event Input Slice PosOut where
  core g e i s' o := (∃ c, Core c g.1 g.2 e i s') ∧ o = out e g.2 s'
  frame g e i s' o := Frame g.1 g.2 e i s' ∧ o = quiet
  own g := g.2
  alphabet := alphabet

/-- `alphabet_sound`: a Core clause only fires on alphabet events. -/
theorem alphabet_sound : stage.AlphabetSound := fun _ _ _ _ _ ⟨⟨_, h⟩, _⟩ => core_alphabet h

/-- `mono`: more frames never remove results. -/
theorem mono : Mono stage.rel := stage.rel_mono

theorem out_self (e : Event) (s : Slice) : out e s s = quiet := by simp [out, causeOf]

/-- The executable relation under each frame mode. -/
def candidates (m : FrameMode) (g : View × Slice) (e : Event) (i : Input) :
    List (Slice × PosOut × Bool) :=
  (coreCandidates g.1 g.2 e i).map (fun x => (x.2, out e g.2 x.2, true)) ++
  (if m.alphabetOn && !alphabet e then [(g.2, quiet, false)] else []) ++
  (if m.situationalOn && alphabet e && (coreCandidates g.1 g.2 e i).isEmpty then
    [(g.2, quiet, false)] else [])

/-- **`rules_iff`**: the stage relation and the executable candidates agree exactly, under
every frame mode. -/
theorem rules_iff {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {o : PosOut} {c : Bool} :
    stage.Step m g e i s o c ↔ (s, o, c) ∈ candidates m g e i := by
  obtain ⟨v, sl⟩ := g
  constructor
  · intro h
    cases h with
    | core hc =>
      obtain ⟨⟨cl, hcl⟩, rfl⟩ := hc
      simp only [candidates, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨(cl, s), mem_coreCandidates.2 hcl, rfl⟩)
    | alphabet ha he =>
      simp only [stage] at he
      simp [candidates, ha, he, stage]
    | frame hs ha hf =>
      obtain ⟨hf, rfl⟩ := hf
      cases hf with
      | situational hn =>
        simp only [candidates, List.mem_append]
        refine Or.inr ?_
        simp only [stage] at ha
        rw [noCore_iff.1 hn]
        simp [hs, ha]
  · intro h
    simp only [candidates, List.mem_append, List.mem_map] at h
    rcases h with (⟨⟨cl, s'⟩, hm, he⟩ | h) | h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact .core ⟨⟨cl, mem_coreCandidates.1 hm⟩, rfl⟩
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
        exact .frame hc.1.1 hc.1.2 ⟨.situational (noCore_iff.2 hc.2), rfl⟩
      · simp at h

/-- A step is either a Core step or a frame step (alphabet or situational). -/
theorem step_cases {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {o : PosOut} {c : Bool} (h : stage.Step m g e i s o c) :
    (c = true ∧ o = out e g.2 s ∧ ∃ cl, Core cl g.1 g.2 e i s) ∨
      (c = false ∧ s = g.2 ∧ o = quiet ∧ NoCore g.1 g.2 e i) := by
  cases h with
  | core hc => exact Or.inl ⟨rfl, hc.2, hc.1⟩
  | alphabet _ he => exact Or.inr ⟨rfl, rfl, rfl, noCore_outside he⟩
  | frame _ _ hf =>
    obtain ⟨hf, rfl⟩ := hf
    cases hf with
    | situational hn => exact Or.inr ⟨rfl, rfl, rfl, hn⟩

/-- **`transfer_turnover`**: the turnover signal is set exactly when the team in possession
changes (Definitions, "Turnover": "Any event resulting in a change of the team in
possession"). -/
theorem transfer_turnover {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {o : PosOut} {c : Bool} (h : stage.Step m g e i s o c) :
    o.turnover = true ↔ s.offence ≠ g.2.offence := by
  rcases step_cases h with ⟨-, rfl, -⟩ | ⟨-, rfl, rfl, -⟩
  · simp [out]
  · simp

/-- **Total under `full`**, for every input: the alphabet frame covers events outside the
alphabet, and the situational frame covers the rest. -/
theorem total_full : TotalOn stage.rel .full (fun _ _ _ => True) := by
  intro g e i _
  cases ha : alphabet e
  · exact ⟨g.2, quiet, false, .alphabet rfl ha⟩
  rcases h : coreCandidates g.1 g.2 e i with _ | ⟨⟨c, s'⟩, _⟩
  · exact ⟨g.2, quiet, false, .frame rfl ha ⟨.situational (noCore_iff.2 h), rfl⟩⟩
  · exact ⟨s', out e g.2 s', true, .core ⟨⟨c, mem_coreCandidates.1 (h ▸ List.mem_cons_self)⟩, rfl⟩⟩

end UltimateLEAN.Play.Possession
