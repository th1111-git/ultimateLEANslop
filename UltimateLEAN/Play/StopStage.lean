import UltimateLEAN.Play.Stop

/-!
# Stoppages: the stage (phase P6; proposal §3.4, §4.3, §5.1)

* `alphabet` (§3.4): `call (.injury _) ..`, `call .technical ..`, `timeOut _`, `timeOutEnds`,
  `playerChoice _`, `substitute _ _`, `markerSwitch`, `unknowingContinuation`, `affectsPlay _`,
  `equipmentFix`, `limitExceeded (wound _)`, `check ..`, `possessionEstablished _ _ _`,
  `discDown _` (19.1.6's continuation end), `pointStarts`. Not `injuryDrop` (DEC-035 addendum:
  no Stoppages clause mentions it).
* `Frame`: the situational frame (mode `full`): an alphabet event in a situation where no Core
  clause applies leaves the slice unchanged and grants nothing. Named classes (REPORT.md):
  QP6-call, QP6-check, QP6-switch, QP6-cont, QP6-phys, QP6-fsTO; the candidates of §4.3 are
  no-results under `alphabet`.
* `stage`, `candidates`, `rules_iff`, `alphabet_sound`, `mono`, `total_full`, `step_cases`.
-/

namespace UltimateLEAN.Play.Stop

/-- The Stoppages alphabet (§3.4). -/
def alphabet : Event → Bool
  | .call (.injury _) _ _ _ | .call .technical _ _ _ | .timeOut _ | .timeOutEnds
  | .playerChoice _ | .substitute _ _ | .markerSwitch | .unknowingContinuation | .affectsPlay _
  | .equipmentFix _ | .limitExceeded (.wound _) | .check _ _ | .possessionEstablished _ _ _
  | .discDown _ | .pointStarts => true
  | _ => false

set_option maxHeartbeats 4000000 in
theorem guard_alphabet {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (h : guard c v s e i = true) : alphabet e = true := by
  cases ha : alphabet e
  case true => rfl
  exfalso
  cases c <;> cases e <;> (try (rename_i t _ _ _; cases t)) <;> (try cases ‹LimitKind›) <;>
    simp_all [guard, alphabet, g_r_19_1_1, g_r_19_1_2_sub, g_r_19_1_2_charge, g_r_19_1_3,
      g_r_19_1_6, g_fact_technical, g_r_19_2_1_2_limit, g_r_19_2_1_2_limit_any, g_r_19_2_1_2_sub, g_r_19_2_1_2_charge,
      g_r_19_2_3_cont, g_r_19_2_3, g_r_19_3, g_r_19_3_opp, g_r_19_3_wound, g_r_20_2,
      g_r_20_2_end, g_r_20_3, g_r_20_3_end, g_r_20_4, g_fact_markerSwitched, g_fact_checkedIn,
      g_r_10_3, g_r_4_5, Event.endsInjuryContinuation]

theorem core_alphabet {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    {o : Bool} (h : Core c v s e i s' o) : alphabet e = true :=
  guard_alphabet (core_guard h).1

/-! ## Candidates -/

def coreCandidates (v : View) (s : Slice) (e : Event) (i : Input) :
    List (Clause × (Slice × Bool)) :=
  Clause.all.filterMap fun c => (fire c v s e i).map fun r => (c, r)

theorem mem_coreCandidates {v : View} {s : Slice} {e : Event} {i : Input} {c : Clause}
    {s' : Slice} {o : Bool} : (c, (s', o)) ∈ coreCandidates v s e i ↔ Core c v s e i s' o := by
  rw [core_iff]
  simp only [coreCandidates, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨c', -, r, hr, h⟩
    cases h
    exact hr
  · intro h
    exact ⟨c, Clause.mem_all c, (s', o), h, rfl⟩

/-- The clauses that fire (for reports and witnesses). -/
def clauses (v : View) (s : Slice) (e : Event) (i : Input) : List Clause :=
  (coreCandidates v s e i).map Prod.fst

def NoCore (v : View) (s : Slice) (e : Event) (i : Input) : Prop :=
  ∀ c s' o, ¬ Core c v s e i s' o

theorem noCore_iff {v : View} {s : Slice} {e : Event} {i : Input} :
    NoCore v s e i ↔ coreCandidates v s e i = [] := by
  constructor
  · intro h
    rcases hc : coreCandidates v s e i with _ | ⟨⟨c, s', o⟩, rest⟩
    · rfl
    · exact absurd (mem_coreCandidates.1 (hc ▸ List.mem_cons_self)) (h c s' o)
  · intro h c s' o hc
    have := mem_coreCandidates.2 hc
    rw [h] at this
    exact List.not_mem_nil this

theorem noCore_outside {v : View} {s : Slice} {e : Event} {i : Input} (he : alphabet e = false) :
    NoCore v s e i := fun _ _ _ h => by rw [core_alphabet h] at he; cases he

/-! ## Frames (mode `full`) -/

/-- The situational frame (named classes QP6-*, candidates of §4.3): nothing changes, nothing is
granted. -/
inductive Frame : View → Slice → Event → Input → Slice → Bool → Prop
  | situational {v : View} {s : Slice} {e : Event} {i : Input} (h : NoCore v s e i) :
      Frame v s e i s false

/-! ## The stage -/

/-- Stoppages as a pipeline stage. Its output is `granted` (E-P6-4). -/
def stage : Stage (View × Slice) Event Input Slice Bool where
  core g e i s' o := ∃ c, Core c g.1 g.2 e i s' o
  frame g e i s' o := Frame g.1 g.2 e i s' o
  own g := g.2
  alphabet := alphabet

theorem alphabet_sound : stage.AlphabetSound := fun _ _ _ _ _ ⟨_, h⟩ => core_alphabet h

theorem mono : Mono stage.rel := stage.rel_mono

def candidates (m : FrameMode) (g : View × Slice) (e : Event) (i : Input) :
    List (Slice × Bool × Bool) :=
  (coreCandidates g.1 g.2 e i).map (fun x => (x.2.1, x.2.2, true)) ++
  (if m.alphabetOn && !alphabet e then [(g.2, false, false)] else []) ++
  (if m.situationalOn && alphabet e && (coreCandidates g.1 g.2 e i).isEmpty then
    [(g.2, false, false)] else [])

theorem rules_iff {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {o : Bool} {c : Bool} :
    stage.Step m g e i s o c ↔ (s, o, c) ∈ candidates m g e i := by
  obtain ⟨v, sl⟩ := g
  constructor
  · intro h
    cases h with
    | core hc =>
      obtain ⟨cl, hcl⟩ := hc
      simp only [candidates, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl ⟨(cl, (s, o)), mem_coreCandidates.2 hcl, rfl⟩)
    | alphabet ha he =>
      simp only [stage] at he
      simp [candidates, ha, he, stage, quiet]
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
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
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

theorem step_cases {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {o : Bool} {c : Bool} (h : stage.Step m g e i s o c) :
    (c = true ∧ ∃ cl, Core cl g.1 g.2 e i s o) ∨
      (c = false ∧ s = g.2 ∧ o = false ∧ NoCore g.1 g.2 e i) := by
  cases h with
  | core hc => exact Or.inl ⟨rfl, hc⟩
  | alphabet _ he => exact Or.inr ⟨rfl, rfl, rfl, noCore_outside he⟩
  | frame _ _ hf =>
    cases hf with
    | situational hn => exact Or.inr ⟨rfl, rfl, rfl, hn⟩

/-- **Total under `full`**, for every input. -/
theorem total_full : TotalOn stage.rel .full (fun _ _ _ => True) := by
  intro g e i _
  cases ha : alphabet e
  · exact ⟨g.2, false, false, .alphabet rfl ha⟩
  rcases h : coreCandidates g.1 g.2 e i with _ | ⟨⟨c, s', o⟩, _⟩
  · exact ⟨g.2, false, false, .frame rfl ha (.situational (noCore_iff.2 h))⟩
  · exact ⟨s', o, true, .core ⟨c, mem_coreCandidates.1 (h ▸ List.mem_cons_self)⟩⟩

/-- **GST-1** (§4.2): `granted = true` only on `timeOut thrower` with the disc held (StallCount's
precondition for `fact_timeOut`), and exactly when `r_20_3` fires. -/
theorem granted_only {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {c : Bool} (h : stage.Step m g e i s true c) :
    e = .timeOut .thrower ∧ g.1.disc.isHeld = true ∧ Core .r_20_3 g.1 g.2 e i s true := by
  rcases step_cases h with ⟨-, cl, hc⟩ | ⟨-, -, h1, -⟩
  · obtain ⟨hg, he, ho⟩ := core_guard hc
    have : cl = .r_20_3 := by cases cl <;> simp_all [out]
    subst this
    simp only [guard, g_r_20_3, Bool.and_eq_true, beq_iff_eq] at hg
    exact ⟨hg.1, hg.2, he ▸ .r_20_3 (by simp [g_r_20_3, hg.1, hg.2])⟩
  · cases h1

end UltimateLEAN.Play.Stop
