import UltimateLEAN.Play.Stall

/-!
# StallCount as a pipeline stage: alphabet, frames, candidates, `rules_iff` (proposal P2 §3.9, §5)

* `core_iff`: `Core` and the executable `fire` agree exactly.
* `alphabet` (§3.9, listed in REPORT.md): `utter`, `markerLeaves`, `markerReturns`,
  `markerSwitch`, `substitute _`, `positioning _`, `pivotEstablished _`,
  `possessionEstablished _ _ _`, `discDown _`, `call ..`, `discuss`, `respond r` (r ≠ contest),
  `claimFastCount`, `timeOut _`, `timeOutEnds`.
* `Frame`: the situational frame (mode `full`): an alphabet event in a situation where no Core
  clause applies leaves the slice unchanged. A silent default, never part of `Core`.
* `candidates` and `rules_iff`: the executable relation under each frame mode.
-/

namespace UltimateLEAN.Play.Stall

open UltimateLEAN (StallCount nextUtter? maxN? minusOne?)
open Calls (guardIf guardIf_eq_some)

theorem fireRes_eq_some {s : Slice} {e : Event} {i : Input}
    {f : Resolved → PendingSC → Option Slice} {s' : Slice} :
    fireRes s e i f = some s' ↔
      ∃ q p, resolvedOf e i = some q ∧ s.pending = some p ∧ f q p = some s' := by
  unfold fireRes
  simp only [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨q, hq, p, hp, h⟩; exact ⟨q, p, hq, hp, h⟩
  · rintro ⟨q, p, hq, hp, h⟩; exact ⟨q, hq, p, hp, h⟩

theorem core_fire {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    (h : Core c v s e i s') : fire c v s e i = some s' := by
  cases h <;>
    simp_all [fire, fire_r_9_1, fire_r_9_1_pivotAfterTurnover, fire_r_9_4_leave,
      fire_fact_markerReturns, fire_r_9_4_switch, fire_r_9_4_sub, fire_r_19_3_1,
      fire_fact_positioning, fire_r_9_4_completion, fire_r_9_4_turnover,
      fire_r_18_2_5_2_resume, fire_fact_callMade, fire_fact_claimFastCount, fire_fact_catchDisc, fire_r_9_5_1,
      fire_r_9_5_2, fire_r_9_5_3, fire_r_9_5_4, fire_r_9_5_5, fire_r_9_5_5_2,
      fire_r_19_1_2_timeOut, fire_r_13_4_1_defBreach, fire_r_13_4_1_contested,
      fire_r_15_9_3_def, fire_r_15_9_3_off, fire_r_15_11_def, fire_r_15_11_off,
      fire_r_17_6_1_3, fire_r_18_1_3, fire_r_18_2_5_2, fire_fact_timeOut, fire_r_20_3_6,
      fire_r_20_3_6_switch, fireRes, fire_r_4_5, fire_r_7_5_1, fire_r_7_5_1_check]

theorem fire_core {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    (h : fire c v s e i = some s') : Core c v s e i s' := by
  cases c
  case r_9_1 =>
    simp only [fire, fire_r_9_1] at h; split at h
    · obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h; exact .r_9_1 y hg hy
    · cases h
  case r_9_1_pivotAfterTurnover =>
    simp only [fire, fire_r_9_1_pivotAfterTurnover] at h; split at h
    · obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h; exact .r_9_1_pivotAfterTurnover y hg hy
    · cases h
  case r_9_4_leave =>
    simp only [fire, fire_r_9_4_leave] at h; split at h
    · cases h; exact .r_9_4_leave
    · cases h
  case fact_markerReturns =>
    simp only [fire, fire_fact_markerReturns] at h; split at h
    · cases h; exact .fact_markerReturns
    · cases h
  case fact_catchDisc =>
    simp only [fire, fire_fact_catchDisc] at h; split at h
    · cases h; exact .fact_catchDisc _
    · cases h
  case r_9_4_switch =>
    simp only [fire, fire_r_9_4_switch] at h; split at h
    · cases h; exact .r_9_4_switch
    · cases h
  case r_9_4_sub =>
    simp only [fire, fire_r_9_4_sub] at h; split at h
    · cases h; exact .r_9_4_sub _
    · cases h
  case r_19_3_1 =>
    simp only [fire, fire_r_19_3_1] at h; split at h
    · cases h; exact .r_19_3_1 _ _
    · cases h
  case fact_positioning =>
    simp only [fire, fire_fact_positioning] at h; split at h
    · cases h; exact .fact_positioning _
    · cases h
  case r_9_4_completion =>
    simp only [fire, fire_r_9_4_completion] at h; split at h
    · obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h; exact .r_9_4_completion hg
    · cases h
  case r_9_4_turnover =>
    simp only [fire, fire_r_9_4_turnover] at h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true] at hg
    exact .r_9_4_turnover hg.1 hg.2
  case r_18_2_5_2_resume =>
    simp only [fire, fire_r_18_2_5_2_resume] at h; split at h
    · obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h; exact .r_18_2_5_2_resume hg
    · cases h
  case fact_callMade =>
    simp only [fire, fire_fact_callMade] at h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true] at hg
    exact .fact_callMade hg.1.1 hg.1.2 hg.2
  case fact_claimFastCount =>
    simp only [fire, fire_fact_claimFastCount] at h; split at h
    · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      exact .fact_claimFastCount hp hg.1 hg.2
    · cases h
  case r_9_5_1 =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_9_5_1 hr hp hg.1.1 hg.1.2 hg.2
  case r_9_5_2 =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_9_5_2 n hr hp hg.1.1 hg.1.2 hg.2 hn
  case r_9_5_3 =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_9_5_3 hr hp hg.1.1 hg.1.2 hg.2
  case r_9_5_4 =>
    obtain ⟨q, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_9_5_4 hr hg.1 hg.2
  case r_9_5_5 =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true] at hg
    exact .r_9_5_5 n hr hp hg.1 hg.2 hn
  case r_9_5_5_2 =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_9_5_5_2 hr hp hg.1 hg.2
  case r_19_1_2_timeOut =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_19_1_2_timeOut n hr hp hg.1 hg.2 hn
  case r_13_4_1_defBreach =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_13_4_1_defBreach hr hp hg.1.1 hg.1.2 hg.2
  case r_13_4_1_contested =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_13_4_1_contested hr hp hg.1.1 hg.1.2 hg.2
  case r_15_9_3_def =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_15_9_3_def hr hp hg.1.1 hg.1.2 hg.2
  case r_15_9_3_off =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_15_9_3_off n hr hp hg.1.1 hg.1.2 hg.2 hn
  case r_15_11_def =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_15_11_def hr hp hg.1.1 hg.1.2 hg.2
  case r_15_11_off =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_15_11_off n hr hp hg.1.1 hg.1.2 hg.2 hn
  case r_17_6_1_3 =>
    obtain ⟨q, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hg
    exact .r_17_6_1_3 hr hg.1.1 hg.1.2 hg.2
  case r_18_1_3 =>
    obtain ⟨q, p, hr, hp, h⟩ := fireRes_eq_some.1 h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hg
    exact .r_18_1_3 n hr hp hg.1.1 hg.1.2 hg.2 hn
  case r_18_2_5_2 =>
    obtain ⟨q, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
    simp only [Bool.and_eq_true, beq_iff_eq] at hg
    exact .r_18_2_5_2 hr hg.1 hg.2
  case fact_timeOut =>
    simp only [fire, fire_fact_timeOut] at h; split at h
    · obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
      simp only [Bool.and_eq_true] at hg
      exact .fact_timeOut hg.1 hg.2
    · cases h
  case r_20_3_6 =>
    simp only [fire, fire_r_20_3_6] at h; split at h
    · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hg
      exact .r_20_3_6 n hp hg.1 hg.2 hn
    · cases h
  case r_20_3_6_switch =>
    simp only [fire, fire_r_20_3_6_switch] at h; split at h
    · obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h
      simp only [Bool.and_eq_true, beq_iff_eq] at hg
      exact .r_20_3_6_switch hp hg.1 hg.2
    · cases h

  case r_4_5 =>
    simp only [fire, fire_r_4_5] at h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h; exact .r_4_5 hg
  case r_7_5_1 =>
    simp only [fire, fire_r_7_5_1] at h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h; exact .r_7_5_1 hg
  case r_7_5_1_check =>
    simp only [fire, fire_r_7_5_1_check] at h
    obtain ⟨hg, rfl⟩ := guardIf_eq_some.1 h; exact .r_7_5_1_check hg

/-- Each Core constructor and its executable version agree exactly. -/
theorem core_iff {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice} :
    Core c v s e i s' ↔ fire c v s e i = some s' :=
  ⟨core_fire, fire_core⟩

/-! ## Alphabet (proposal §3.9) -/

/-- The StallCount alphabet: the events some StallCount clause mentions. Not in it: `pass`,
`pickUp`, `playOn`, `check`, `verify`, `delayWarning`, `limitExceeded`, and the P3 events
`catchLost`, `intentionalDrop`, `handover`, `unknowingContinuation`.
P3 touch T-S1: `discOut`, `claimAffected` and `respond contest` join it, because
`r_9_4_turnover` fires on them when Possession signals a turnover (13.1.3; 16.2.4.2.1 returns;
13.4.3 after a pass, reading (b)). DEC-008: `catchDisc` joins it (`fact_catchDisc`). P5 (T-S1):
`pointStarts` (`r_4_5`) and `check` (`r_7_5_1_check`, 7.5.1 reading R-proc) join it. -/
def alphabet : Event → Bool
  | .utter | .markerLeaves | .markerReturns | .markerSwitch | .substitute _ _ | .positioning _
  | .pivotEstablished _ | .possessionEstablished _ _ _ | .discDown _ | .call .. | .discuss
  | .claimFastCount | .timeOut _ | .timeOutEnds | .discOut | .claimAffected | .respond _
  | .catchDisc _ | .pointStarts | .check .. => true
  | .signalReady _ | .pullReleased
  | .pass | .pickUp _ | .playOn | .verify _ | .delayWarning .. | .limitExceeded _
  | .catchLost | .intentionalDrop _ | .handover | .unknowingContinuation
  | .discRolls _ | .discContact _ _ | .requestContactPoint _ | .pivotDispute | .signalBrick
  | .signalGoalLine | .fake | .stayOrMove _ | .turnoverLocationIn _
  | .playerChoice _ | .affectsPlay _ | .injuryDrop | .equipmentFix _ => false

theorem resolvedOf_alphabet {e : Event} {i : Input} {q : Resolved}
    (h : resolvedOf e i = some q) : alphabet e = true := by
  unfold resolvedOf at h
  split at h
  · rename_i he; cases e <;> simp_all [isResolveEvent, alphabet]
  · cases h

theorem fireRes_alphabet {s : Slice} {e : Event} {i : Input}
    {f : Resolved → PendingSC → Option Slice} {s' : Slice} (h : fireRes s e i f = some s') :
    alphabet e = true := by
  obtain ⟨q, -, hr, -⟩ := fireRes_eq_some.1 h
  exact resolvedOf_alphabet hr

/-- A Core clause only fires on alphabet events. -/
theorem core_alphabet {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    (h : Core c v s e i s') : alphabet e = true := by
  cases h <;> first
    | rfl
    | exact resolvedOf_alphabet ‹_›
    | (cases e <;> simp_all [alphabet, isCallEvent, turnoverEvent₃, g_r_4_5, g_r_7_5_1,
        g_r_7_5_1_check])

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
§5): `pivotEstablished` with no pause (the legacy `frame_pivot`); QP1-5 events never reach it
(they are outside the alphabet or handled). -/
inductive Frame : View → Slice → Event → Input → Slice → Prop
  | situational {v : View} {s : Slice} {e : Event} {i : Input} (h : NoCore v s e i) :
      Frame v s e i s

/-! ## The stage -/

/-- StallCount as a pipeline stage, over (view, own slice). Its output is `Unit` (it is last;
Possession reads the count from the pre-state for 13.2.2). -/
def stage : Stage (View × Slice) Event Input Slice Unit where
  core g e i s' _ := ∃ c, Core c g.1 g.2 e i s'
  frame g e i s' _ := Frame g.1 g.2 e i s'
  own g := g.2
  alphabet := alphabet

/-- `alphabet_sound`: a Core clause only fires on alphabet events. -/
theorem alphabet_sound : stage.AlphabetSound := fun _ _ _ _ _ ⟨_, h⟩ => core_alphabet h

/-- `mono`: more frames never remove results. -/
theorem mono : Mono stage.rel := stage.rel_mono

/-- The executable relation under each frame mode. -/
def candidates (m : FrameMode) (g : View × Slice) (e : Event) (i : Input) : List (Slice × Bool) :=
  (coreCandidates g.1 g.2 e i).map (fun x => (x.2, true)) ++
  (if m.alphabetOn && !alphabet e then [(g.2, false)] else []) ++
  (if m.situationalOn && alphabet e && (coreCandidates g.1 g.2 e i).isEmpty then
    [(g.2, false)] else [])

/-- **`rules_iff`**: the stage relation and the executable candidates agree exactly, under
every frame mode. -/
theorem rules_iff {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {o : Unit} {c : Bool} :
    stage.Step m g e i s o c ↔ (s, c) ∈ candidates m g e i := by
  obtain ⟨v, sl⟩ := g
  constructor
  · intro h
    cases h with
    | core hc =>
      obtain ⟨cl, hcl⟩ := hc
      simp only [candidates, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨(cl, s), mem_coreCandidates.2 hcl, rfl⟩)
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
    cases o
    simp only [candidates, List.mem_append, List.mem_map] at h
    rcases h with (⟨⟨cl, s'⟩, hm, he⟩ | h) | h
    · cases he
      exact .core ⟨cl, mem_coreCandidates.1 hm⟩
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .alphabet hc.1 hc.2
      · simp at h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact .frame hc.1.1 hc.1.2 (.situational (noCore_iff.2 hc.2))
      · simp at h

/-- A step is either a Core step or a frame step (alphabet or situational). -/
theorem step_cases {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {o : Unit} {c : Bool} (h : stage.Step m g e i s o c) :
    (c = true ∧ ∃ cl, Core cl g.1 g.2 e i s) ∨ (c = false ∧ s = g.2 ∧ NoCore g.1 g.2 e i) := by
  cases h with
  | core hc => exact Or.inl ⟨rfl, hc⟩
  | alphabet _ he => exact Or.inr ⟨rfl, rfl, noCore_outside he⟩
  | frame _ _ hf => cases hf with
    | situational hn => exact Or.inr ⟨rfl, rfl, hn⟩

/-- **Total under `full`**, for every input: the alphabet frame covers events outside the
alphabet, and the situational frame covers the rest. -/
theorem total_full : TotalOn stage.rel .full (fun _ _ _ => True) := by
  intro g e i _
  cases ha : alphabet e
  · exact ⟨g.2, (), false, .alphabet rfl ha⟩
  rcases h : coreCandidates g.1 g.2 e i with _ | ⟨⟨c, s'⟩, _⟩
  · exact ⟨g.2, (), false, .frame rfl ha (.situational (noCore_iff.2 h))⟩
  · exact ⟨s', (), true, .core ⟨c, mem_coreCandidates.1 (h ▸ List.mem_cons_self)⟩⟩

end UltimateLEAN.Play.Stall
