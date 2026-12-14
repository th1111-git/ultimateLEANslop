import UltimateLEAN.Play.Start

/-!
# StartOfPlay: the stage (phase P5; proposal §3.5, §4.3, §5.1)

* `alphabet` (§3.5): `pointStarts`, `signalReady _`, `pullReleased`, `substitute _`, `respond _`
  (7.5.1 resolution), `check _ _` (7.5.1 restart), `pivotEstablished _`, `catchDisc _`,
  `discContact _ _`, `pickUp _`, `possessionEstablished _ _ _`, `limitExceeded pullPrep` (7.1.1
  names the obligation; no clause states a consequence: K4).
* `Frame`: the situational frame; named classes QP5-ready, QP5-noFS, QP5-touch, QP5-sub
  (REPORT.md); candidates K3 (`pullReleased` without both signals), K6 (a) (`substitute` after the
  signal), K4 (`limitExceeded pullPrep`).
* `stage`, `candidates`, `rules_iff`, `alphabet_sound`, `mono`, `out_quiet`, `total_full`, and
  determinism in every mode (`det_core`).
-/

namespace UltimateLEAN.Play.Start

/-- The StartOfPlay alphabet (§3.5). -/
def alphabet : Event → Bool
  | .pointStarts | .signalReady _ | .pullReleased | .substitute _ _ | .respond _ | .check _ _
  | .pivotEstablished _ | .catchDisc _ | .discContact _ _ | .pickUp _
  | .possessionEstablished _ _ _ | .limitExceeded .pullPrep => true
  | _ => false

theorem guard_alphabet {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input}
    (h : guard c v s e i = true) : alphabet e = true := by
  cases c <;> cases e <;>
    simp_all [guard, alphabet, g_r_4_5, g_r_5_3, g_r_7_2_signal, g_r_7_2_pull,
      g_fact_offTouched, offTouch, g_r_7_5_1_res, g_r_7_5_1_pivot, g_r_7_5_1_restart]

theorem core_alphabet {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    (h : Core c v s e i s') : alphabet e = true := by
  rw [core_iff, fire, Calls.guardIf_eq_some] at h
  exact guard_alphabet h.1

/-! ## Candidates -/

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

/-- The situational frame (named classes QP5-ready, QP5-noFS, QP5-touch, QP5-sub; candidates K3,
K4, K6 (a)). -/
inductive Frame : View → Slice → Event → Input → Slice → Prop
  | situational {v : View} {s : Slice} {e : Event} {i : Input} (h : NoCore v s e i) :
      Frame v s e i s

/-! ## The stage -/

/-- StartOfPlay as a pipeline stage. Its output is always quiet (DEC-014). -/
def stage : Stage (View × Slice) Event Input Slice Unit where
  core g e i s' _ := ∃ c, Core c g.1 g.2 e i s'
  frame g e i s' _ := Frame g.1 g.2 e i s'
  own g := g.2
  alphabet := alphabet

theorem alphabet_sound : stage.AlphabetSound := fun _ _ _ _ _ ⟨_, h⟩ => core_alphabet h

theorem mono : Mono stage.rel := stage.rel_mono

/-- **`out_quiet`** (GSP-1, DEC-014): StartOfPlay's output carries nothing (`Unit`), so the edges
StartOfPlay → Env / Possession / Field / StallCount are trivial. -/
theorem out_quiet {m : FrameMode} {g : View × Slice} {e : Event} {i : Input} {s : Slice}
    {o : Unit} {c : Bool} (_ : stage.Step m g e i s o c) : o = quiet := rfl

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

/-- **StartOfPlay is deterministic in every mode, for every input** (§5.1): Core clauses never
compete (`core_det`), and the frames apply only when no Core clause does. -/
theorem det (m : FrameMode) : DetOn stage.rel m (fun _ _ _ => True) := by
  intro g e i s₁ o₁ c₁ s₂ o₂ c₂ _ h₁ h₂
  refine ⟨?_, rfl⟩
  rcases step_cases h₁ with ⟨-, cl₁, hc₁⟩ | ⟨-, rfl, hn₁⟩ <;>
    rcases step_cases h₂ with ⟨-, cl₂, hc₂⟩ | ⟨-, rfl, hn₂⟩
  · exact core_det hc₁ hc₂
  · exact absurd hc₁ (hn₂ _ _)
  · exact absurd hc₂ (hn₁ _ _)
  · rfl

end UltimateLEAN.Play.Start
