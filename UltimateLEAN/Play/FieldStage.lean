import UltimateLEAN.Play.FieldLoc

/-!
# Field as pipeline stages: alphabets, frames, candidates, `rules_iff` (proposal P4 §3.5, §4.5,
§5.1)

* FieldLoc (`Field.Loc.stage`) and Score (`Field.Score.stage`): `core_iff`, `alphabet`,
  `alphabet_sound`, `Frame` (the situational frame of mode `full`), `candidates`, `rules_iff`,
  `step_cases`, `total_full`.
* The Score Core (`r_14_1`) is here, with its quotation.
* Both outputs are quiet (`Unit`, GF-1).
-/

namespace UltimateLEAN.Play.Field

open Possession (DiscState PosOut)

namespace Loc

theorem core_iff {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice} :
    Core c v s e i s' ↔ s' ∈ fire c v s e i := by
  constructor
  · intro h
    cases h with
    | r_13_12_loc h hz =>
      simp only [fire, guard, results, h, if_true]
      exact List.mem_map.2 ⟨_, hz, rfl⟩
    | _ => rename_i h; simp [fire, guard, results, h]
  · intro h
    unfold fire at h
    split at h
    · rename_i hg
      cases c <;> simp only [guard] at hg <;> simp only [results, List.mem_singleton,
        List.mem_map] at h
      all_goals first
        | (subst h; constructor; exact hg)
        | (obtain ⟨z, hz, rfl⟩ := h; exact .r_13_12_loc hg hz)
    · simp at h

/-! ## Alphabet (proposal §3.5) -/

/-- The FieldLoc alphabet: the events some FieldLoc clause mentions (listed in REPORT.md). -/
def alphabet : Event → Bool
  | .discDown _ | .discRolls _ | .discContact _ _ | .discOut | .pickUp _
  | .possessionEstablished _ _ _ | .pass | .intentionalDrop false | .turnoverLocationIn _
  | .signalBrick | .signalGoalLine | .fake | .stayOrMove _ | .requestContactPoint _
  | .pivotDispute | .pivotEstablished _ | .unknowingContinuation | .call .. | .respond _
  | .claimAffected | .utter | .pointStarts => true
  | .signalReady _ | .pullReleased
  | .intentionalDrop true | .catchDisc _ | .catchLost | .handover | .discuss | .playOn
  | .check .. | .verify _ | .delayWarning .. | .limitExceeded _ | .markerLeaves
  | .markerReturns | .markerSwitch | .substitute _ _ | .positioning _ | .claimFastCount
  | .timeOut _ | .timeOutEnds
  | .playerChoice _ | .affectsPlay _ | .injuryDrop | .equipmentFix _ => false

set_option maxHeartbeats 4000000 in
/-- Every guard names its events. -/
theorem guard_alphabet {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (h : guard c v s e i = true) : alphabet e = true := by
  cases ha : alphabet e
  case true => rfl
  exfalso
  cases e <;> (try cases ‹DelayKind›) <;> (try cases ‹LimitKind›) <;>
    (try (rename_i b; cases b)) <;>
    (try simp [alphabet] at ha) <;> cases c <;>
    simp_all [guard, g_fact_location, g_fact_turnover, g_r_11_6, g_r_8_4, g_r_7_9, g_r_7_10,
      g_r_7_11, g_r_7_11_1, g_r_7_12_options, g_r_7_12_signal, g_r_7_12_pickUp,
      g_r_13_7_3_call, g_r_13_7_4_call, g_r_13_7_5_call, g_fact_tlZone, g_r_13_8, g_r_13_9,
      g_r_13_10, g_r_13_11, g_r_13_11_1_stay, g_r_13_11_1_fake, g_r_13_11_2, g_r_13_11_2_1,
      g_r_11_3_2_1, g_r_14_3, g_r_14_3_crossed, g_r_8_4_1, g_r_8_5_4, g_r_13_12_loc,
      g_r_7_5_2_brick, g_r_4_5,
      g_fact_snapCleared, ok13, trig13, isLocEvent, isOutContact, isPickUp, isPivot,
      isCall1373, isPlainLoc, pullLanding, Stall.turnoverEvent₃]

theorem core_alphabet {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    (h : Core c v s e i s') : alphabet e = true := by
  rw [core_iff] at h
  unfold fire at h
  split at h
  · rename_i hg; exact guard_alphabet hg
  · simp at h

/-! ## Candidates -/

def coreCandidates (v : View) (s : Slice) (e : Event) (i : Input) : List (Clause × Slice) :=
  Clause.all.flatMap fun c => (fire c v s e i).map fun r => (c, r)

theorem mem_coreCandidates {v : View} {s : Slice} {e : Event} {i : Input} {c : Clause}
    {s' : Slice} : (c, s') ∈ coreCandidates v s e i ↔ Core c v s e i s' := by
  rw [core_iff]
  simp only [coreCandidates, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨c', -, r, hr, rfl, rfl⟩; exact hr
  · intro h; exact ⟨c, Clause.mem_all c, s', h, rfl, rfl⟩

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

theorem noCore_outside {v : View} {s : Slice} {e : Event} {i : Input}
    (he : alphabet e = false) : NoCore v s e i := fun _ _ h => by
  rw [core_alphabet h] at he; cases he

/-- The situational frame (mode `full`): an alphabet event in a situation where no FieldLoc clause
applies leaves the slice unchanged. Named classes (proposal §4.5, REPORT.md): QP4-noTurnover,
QP4-lateSignal, QP4-act, and `Field.QP4_move` (8.1.5). -/
inductive Frame : View → Slice → Event → Input → Slice → Prop
  | situational {v : View} {s : Slice} {e : Event} {i : Input} (h : NoCore v s e i) :
      Frame v s e i s

/-- FieldLoc as a pipeline stage. -/
def stage : Stage (View × Slice) Event Input Slice Unit where
  core g e i s' _ := ∃ c, Core c g.1 g.2 e i s'
  frame g e i s' _ := Frame g.1 g.2 e i s'
  own g := g.2
  alphabet := alphabet

theorem alphabet_sound : stage.AlphabetSound := fun _ _ _ _ _ ⟨_, h⟩ => core_alphabet h

theorem mono : Mono stage.rel := stage.rel_mono

def candidates (m : FrameMode) (g : View × Slice) (e : Event) (i : Input) :
    List (Slice × Unit × Bool) :=
  (coreCandidates g.1 g.2 e i).map (fun x => (x.2, (), true)) ++
  (if m.alphabetOn && !alphabet e then [(g.2, (), false)] else []) ++
  (if m.situationalOn && alphabet e && (coreCandidates g.1 g.2 e i).isEmpty then
    [(g.2, (), false)] else [])

theorem rules_iff {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {o : Unit} {c : Bool} :
    stage.Step m g e i s o c ↔ (s, o, c) ∈ candidates m g e i := by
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
    simp only [candidates, List.mem_append, List.mem_map] at h
    rcases h with (⟨⟨cl, s'⟩, hm, he⟩ | h) | h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, rfl⟩ := he
      exact .core ⟨cl, mem_coreCandidates.1 hm⟩
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        exact .alphabet hc.1 hc.2
      · simp at h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        exact .frame hc.1.1 hc.1.2 (.situational (noCore_iff.2 hc.2))
      · simp at h

theorem step_cases {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {o : Unit} {c : Bool} (h : stage.Step m g e i s o c) :
    (c = true ∧ ∃ cl, Core cl g.1 g.2 e i s) ∨ (c = false ∧ s = g.2 ∧ NoCore g.1 g.2 e i) := by
  cases h with
  | core hc => exact Or.inl ⟨rfl, hc⟩
  | alphabet _ he => exact Or.inr ⟨rfl, rfl, noCore_outside he⟩
  | frame _ _ hf =>
    cases hf with
    | situational hn => exact Or.inr ⟨rfl, rfl, hn⟩

/-- **Total under `full`**, for every input. -/
theorem total_full : TotalOn stage.rel .full (fun _ _ _ => True) := by
  intro g e i _
  cases ha : alphabet e
  · exact ⟨g.2, (), false, .alphabet rfl ha⟩
  rcases h : coreCandidates g.1 g.2 e i with _ | ⟨⟨c, s'⟩, _⟩
  · exact ⟨g.2, (), false, .frame rfl ha (.situational (noCore_iff.2 h))⟩
  · exact ⟨s', (), true, .core ⟨c, mem_coreCandidates.1 (h ▸ List.mem_cons_self)⟩⟩

end Loc

/-! ## Score -/

namespace Score

inductive Clause
  | r_14_1
  | r_4_5
  deriving DecidableEq, Repr

/-- 4.5 (P5): the guard every `r_4_5` shares (`newPoint_sync`). -/
def g_r_4_5 (v : View) (e : Event) : Bool :=
  match e with
  | .pointStarts => v.newPointDue
  | _ => false

inductive Core : Clause → View → Slice → Event → Input → Slice → Prop
  /-- 14.1: "A goal is scored if an in-bounds player catches a legal pass and: 14.1.1. all their
  ground contacts are entirely within their attacking end zone, or for an airborne player, all of
  their first simultaneous points of ground contact after catching the disc are entirely within
  their attacking end zone, and 14.1.2. they subsequently establish possession of the disc, and
  maintain the catch throughout all ground contact related to the catch (note 12.1, 12.1.1)."
  14.4: "The time at which a goal is deemed to have been scored is when the player established
  possession." (`goalContacts` is 14.1.1's judgment; the event `possessionEstablished` is 14.1.2
  and fixes 14.4's time. "In-bounds": defenders always are (11.2); an offensive catcher whose
  first contact was out-of-bounds produced `discOut` instead (11.4.2). "A legal pass": not the
  pull. A defender's catch is judged against the end zone that defender attacks (the Callahan
  case, F23).) P5 (DEC-020): the scoring team is recorded (`View.scorer`), read by 4.5.3. GAP
  (candidate F12 / K1): nothing undoes the goal after a contested goal call that cannot be
  agreed. -/
  | r_14_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : goal_14_1 v.disc e = true) :
      Core .r_14_1 v s e i { s with goal := some v.scorer }
  /-- 4.5: "After a goal is scored, and the game has not been won or half time has not been
  reached: 4.5.1. the next point starts immediately; ..." (P5; DEC-012, DEC-014): the new point
  has no goal yet (4.1 "Each point ends with the scoring of a goal"). -/
  | r_4_5 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_4_5 v e = true) :
      Core .r_4_5 v s e i { s with goal := none }

def fire (v : View) (s : Slice) (e : Event) : List Slice :=
  (if goal_14_1 v.disc e then [{ s with goal := some v.scorer }] else []) ++
  (if g_r_4_5 v e then [{ s with goal := none }] else [])

theorem core_iff {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice} :
    Core c v s e i s' ↔ s' ∈ fire v s e ∧
      (c = .r_14_1 → goal_14_1 v.disc e = true ∧ s' = { s with goal := some v.scorer }) ∧
      (c = .r_4_5 → g_r_4_5 v e = true ∧ s' = { s with goal := none }) := by
  constructor
  · rintro (⟨h⟩ | ⟨h⟩) <;> simp_all [fire]
  · rintro ⟨-, h1, h2⟩
    cases c
    · obtain ⟨h, rfl⟩ := h1 rfl; exact .r_14_1 h
    · obtain ⟨h, rfl⟩ := h2 rfl; exact .r_4_5 h

theorem mem_fire {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice} :
    s' ∈ fire v s e ↔ ∃ c, Core c v s e i s' := by
  constructor
  · intro h
    simp only [fire, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp at h; subst h; exact ⟨.r_14_1, .r_14_1 (by assumption)⟩
      · simp at h
    · split at h
      · simp at h; subst h; exact ⟨.r_4_5, .r_4_5 (by assumption)⟩
      · simp at h
  · rintro ⟨c, h⟩; exact (core_iff.1 h).1

/-- The Score alphabet. -/
def alphabet : Event → Bool
  | .possessionEstablished _ _ _ | .pointStarts => true
  | _ => false

theorem core_alphabet {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    (h : Core c v s e i s') : alphabet e = true := by
  cases h with
  | r_14_1 h => unfold goal_14_1 at h; split at h <;> simp_all [alphabet]
  | r_4_5 h => unfold g_r_4_5 at h; split at h <;> simp_all [alphabet]

/-- The situational frame: QP4-noScore. -/
inductive Frame : View → Slice → Event → Input → Slice → Prop
  | situational {v : View} {s : Slice} {e : Event} {i : Input}
      (h : ∀ c s', ¬ Core c v s e i s') : Frame v s e i s

def stage : Stage (View × Slice) Event Input Slice Unit where
  core g e i s' _ := ∃ c, Core c g.1 g.2 e i s'
  frame g e i s' _ := Frame g.1 g.2 e i s'
  own g := g.2
  alphabet := alphabet

theorem alphabet_sound : stage.AlphabetSound := fun _ _ _ _ _ ⟨_, h⟩ => core_alphabet h

theorem mono : Mono stage.rel := stage.rel_mono

def candidates (m : FrameMode) (g : View × Slice) (e : Event) :
    List (Slice × Unit × Bool) :=
  (fire g.1 g.2 e).map (fun x => (x, (), true)) ++
  (if m.alphabetOn && !alphabet e then [(g.2, (), false)] else []) ++
  (if m.situationalOn && alphabet e && (fire g.1 g.2 e).isEmpty then [(g.2, (), false)] else [])

theorem rules_iff {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {o : Unit} {c : Bool} :
    stage.Step m g e i s o c ↔ (s, o, c) ∈ candidates m g e := by
  obtain ⟨v, sl⟩ := g
  constructor
  · intro h
    cases h with
    | core hc =>
      obtain ⟨cl, hcl⟩ := hc
      simp only [candidates, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨s, (core_iff.1 hcl).1, rfl⟩)
    | alphabet ha he =>
      simp only [stage] at he
      simp [candidates, ha, he, stage]
    | frame hs ha hf =>
      cases hf with
      | situational hn =>
        simp only [candidates, List.mem_append]
        refine Or.inr ?_
        simp only [stage] at ha
        have : fire v sl e = [] := by
          rcases hf : fire v sl e with _ | ⟨x, _⟩
          · rfl
          · obtain ⟨c, hc⟩ := (mem_fire (i := i)).1 (hf ▸ List.mem_cons_self)
            exact absurd hc (hn _ _)
        rw [this]
        simp [hs, ha]
  · intro h
    simp only [candidates, List.mem_append, List.mem_map] at h
    rcases h with (⟨x, hm, he⟩ | h) | h
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, rfl⟩ := he
      exact .core ((mem_fire (i := i)).1 hm)
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        exact .alphabet hc.1 hc.2
      · simp at h
    · split at h
      · rename_i hc
        simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
        simp only [List.mem_singleton, Prod.mk.injEq] at h
        obtain ⟨rfl, -, rfl⟩ := h
        refine .frame hc.1.1 hc.1.2 (.situational fun c s' hcs => ?_)
        have := (core_iff.1 hcs).1
        rw [hc.2] at this
        exact List.not_mem_nil this
      · simp at h

theorem total_full : TotalOn stage.rel .full (fun _ _ _ => True) := by
  intro g e i _
  cases ha : alphabet e
  · exact ⟨g.2, (), false, .alphabet rfl ha⟩
  rcases h : fire g.1 g.2 e with _ | ⟨s', _⟩
  · refine ⟨g.2, (), false, .frame rfl ha (.situational fun c s' hcs => ?_)⟩
    have := (core_iff.1 hcs).1; rw [h] at this; exact List.not_mem_nil this
  · exact ⟨s', (), true, .core ((mem_fire (i := i)).1 (h ▸ List.mem_cons_self))⟩

/-- Score is deterministic (P5: the two clauses fire on different events). -/
theorem core_det {c₁ c₂ : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s₁ s₂ : Slice}
    (h₁ : Core c₁ v s e i s₁) (h₂ : Core c₂ v s e i s₂) : s₁ = s₂ := by
  cases h₁ with
  | r_14_1 h =>
    cases h₂ with
    | r_14_1 => rfl
    | r_4_5 h' => unfold goal_14_1 at h; unfold g_r_4_5 at h'; split at h <;> simp_all
  | r_4_5 h =>
    cases h₂ with
    | r_4_5 => rfl
    | r_14_1 h' => unfold goal_14_1 at h'; unfold g_r_4_5 at h; split at h' <;> simp_all

end Score

end UltimateLEAN.Play.Field
