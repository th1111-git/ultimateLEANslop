import UltimateLEAN.Play.Transition

/-!
# Module framework for the full play model (PLAN.md §2, §4)

A **stage** (module) reads the pre-state, consumes an input signal from earlier stages,
produces its own new state slice and an output signal. Stages are composed by two
combinators:

* `seq A B`: B runs after A and receives A's output (tiers, and the tier-3 chain);
* `par A B`: siblings receiving the same input; their outputs are merged by `Merge`, which
  **never resolves a conflict** (decision D1). Two different non-quiet outputs give both
  outcomes as alternatives.

The global step packs the slices of the whole pipeline into the next global state, so a
module cannot write another module's fields.

Every relation carries a `Bool` recording whether some **Core** clause fired. It is used by
the coverage theorem (decision D2): every event must be handled by a Core clause in some
reachable state.

This file contains no rules.
-/

namespace UltimateLEAN.Play

/-! ## Frame modes (PLAN.md §4.5, decision Q14) -/

/-- * `coreOnly`: transcribed clauses only.
* `alphabet`: also, an event outside a module's declared alphabet leaves its slice
  unchanged (that module has no clause about the event at all).
* `full`: also the situational frames: an event inside the alphabet, in a situation where
  no clause applies.
"Frames off" in reports means `alphabet`; "frames on" means `full`. -/
inductive FrameMode
  | coreOnly
  | alphabet
  | full
  deriving DecidableEq, Repr

def FrameMode.alphabetOn : FrameMode → Bool
  | .coreOnly => false
  | _ => true

def FrameMode.situationalOn : FrameMode → Bool
  | .full => true
  | _ => false

def FrameMode.rank : FrameMode → Nat
  | .coreOnly => 0
  | .alphabet => 1
  | .full => 2

/-- `m ≤ m'`: `m'` allows every frame `m` allows. -/
def FrameMode.le (m m' : FrameMode) : Prop := m.rank ≤ m'.rank

theorem FrameMode.alphabetOn_mono {m m' : FrameMode} (h : m.le m') :
    m.alphabetOn = true → m'.alphabetOn = true := by
  cases m <;> cases m' <;> simp_all [FrameMode.le, FrameMode.rank, FrameMode.alphabetOn]

theorem FrameMode.situationalOn_mono {m m' : FrameMode} (h : m.le m') :
    m.situationalOn = true → m'.situationalOn = true := by
  cases m <;> cases m' <;> simp_all [FrameMode.le, FrameMode.rank, FrameMode.situationalOn]

/-! ## Signals -/

/-- The "nothing to report" value of a signal type (e.g. no remedy). -/
class Quiet (O : Type) where
  quiet : O

export Quiet (quiet)

instance : Quiet Unit := ⟨()⟩
instance {A B : Type} [Quiet A] [Quiet B] : Quiet (A × B) := ⟨(quiet, quiet)⟩

/-! ## Stages -/

/-- A module.
* `core`: the transcribed clauses (one constructor per clause in the concrete module);
* `frame`: the situational frame defaults;
* `own`: the module's current slice, read from the global pre-state;
* `alphabet`: the events the module's clauses mention.
A concrete module defines `core` through its own view of the pre-state, so what it reads is
visible in its definition. -/
structure Stage (G E I S O : Type) where
  core : G → E → I → S → O → Prop
  frame : G → E → I → S → O → Prop
  own : G → S
  alphabet : E → Bool

/-- The common shape of stages and composites: mode, pre-state, event, input, new slice,
output, and whether some Core clause fired. -/
abbrev Rel (G E I S O : Type) := FrameMode → G → E → I → S → O → Bool → Prop

/-- The relation of one stage under a frame mode. -/
inductive Stage.Step {G E I S O : Type} [Quiet O] (M : Stage G E I S O) (m : FrameMode) :
    G → E → I → S → O → Bool → Prop
  | core {g : G} {e : E} {i : I} {s : S} {o : O} :
      M.core g e i s o → Stage.Step M m g e i s o true
  | alphabet {g : G} {e : E} {i : I} :
      m.alphabetOn = true → M.alphabet e = false → Stage.Step M m g e i (M.own g) quiet false
  | frame {g : G} {e : E} {i : I} {s : S} {o : O} :
      m.situationalOn = true → M.alphabet e = true → M.frame g e i s o →
      Stage.Step M m g e i s o false

/-- The alphabet declaration is sound: a Core clause only fires on events in the alphabet. -/
def Stage.AlphabetSound {G E I S O : Type} (M : Stage G E I S O) : Prop :=
  ∀ g e i s o, M.core g e i s o → M.alphabet e = true

/-- **Non-interference outside the alphabet.** An event outside a module's alphabet leaves the
module's slice unchanged, emits the quiet signal, and fires no Core clause. -/
theorem Stage.outside_alphabet {G E I S O : Type} [Quiet O] {M : Stage G E I S O}
    (hM : M.AlphabetSound) {m : FrameMode} {g : G} {e : E} {i : I} {s : S} {o : O} {c : Bool}
    (h : M.Step m g e i s o c) (he : M.alphabet e = false) :
    s = M.own g ∧ o = quiet ∧ c = false := by
  cases h with
  | core hc => rw [hM _ _ _ _ _ hc] at he; contradiction
  | alphabet _ _ => exact ⟨rfl, rfl, rfl⟩
  | frame _ ha _ => rw [ha] at he; contradiction

theorem Stage.step_mono {G E I S O : Type} [Quiet O] {M : Stage G E I S O}
    {m m' : FrameMode} (hm : m.le m') {g : G} {e : E} {i : I} {s : S} {o : O} {c : Bool}
    (h : M.Step m g e i s o c) : M.Step m' g e i s o c := by
  cases h with
  | core hc => exact .core hc
  | alphabet ha he => exact .alphabet (FrameMode.alphabetOn_mono hm ha) he
  | frame hs ha hf => exact .frame (FrameMode.situationalOn_mono hm hs) ha hf

/-- A stage as a relation. -/
def Stage.rel {G E I S O : Type} [Quiet O] (M : Stage G E I S O) : Rel G E I S O :=
  fun m g e i s o c => M.Step m g e i s o c

/-! ## Sequential composition -/

/-- `B` runs after `A` and receives the original input together with `A`'s output. -/
def seq {G E I SA OA SB OB : Type} (A : Rel G E I SA OA) (B : Rel G E (I × OA) SB OB) :
    Rel G E I (SA × SB) (OA × OB) :=
  fun m g e i s o c => ∃ ca cb, A m g e i s.1 o.1 ca ∧ B m g e (i, o.1) s.2 o.2 cb ∧
    c = (ca || cb)

/-! ## Sibling merge (decision D1) -/

section Merge
variable {O : Type} [Quiet O]

/-- Merging two sibling outputs.
* both quiet: quiet;
* exactly one non-quiet: that one;
* both non-quiet: **either**, as two alternatives. It is never resolved by sibling order. -/
def Merge (oa ob o : O) : Prop :=
  (oa = quiet ∧ o = ob) ∨ (ob = quiet ∧ o = oa) ∨
  (oa ≠ quiet ∧ ob ≠ quiet ∧ (o = oa ∨ o = ob))

/-- A sibling conflict: two different non-quiet outputs for the same event. -/
def Conflict (oa ob : O) : Prop := oa ≠ quiet ∧ ob ≠ quiet ∧ oa ≠ ob

instance [DecidableEq O] (oa ob : O) : Decidable (Conflict oa ob) := by
  unfold Conflict; exact inferInstance

/-- The merge is symmetric: sibling order cannot change the outcome. -/
theorem Merge.comm {oa ob o : O} : Merge oa ob o ↔ Merge ob oa o := by
  unfold Merge
  constructor
  · rintro (h | h | ⟨h1, h2, h3 | h3⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inr h3⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inl h3⟩)
  · rintro (h | h | ⟨h1, h2, h3 | h3⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inr h3⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, Or.inl h3⟩)

/-- The merge always has a result. -/
theorem Merge.exists [DecidableEq O] (oa ob : O) : ∃ o, Merge oa ob o := by
  by_cases ha : oa = quiet
  · exact ⟨ob, Or.inl ⟨ha, rfl⟩⟩
  · by_cases hb : ob = quiet
    · exact ⟨oa, Or.inr (Or.inl ⟨hb, rfl⟩)⟩
    · exact ⟨oa, Or.inr (Or.inr ⟨ha, hb, Or.inl rfl⟩)⟩

/-- Without a conflict the merge is unique. -/
theorem Merge.unique [DecidableEq O] {oa ob o₁ o₂ : O} (hc : ¬ Conflict oa ob)
    (h₁ : Merge oa ob o₁) (h₂ : Merge oa ob o₂) : o₁ = o₂ := by
  have key : oa ≠ quiet → ob ≠ quiet → oa = ob := fun ha hb =>
    Decidable.byContradiction fun hne => hc ⟨ha, hb, hne⟩
  unfold Merge at h₁ h₂
  rcases h₁ with ⟨ha, rfl⟩ | ⟨hb, rfl⟩ | ⟨ha, hb, rfl | rfl⟩ <;>
  rcases h₂ with ⟨ha', rfl⟩ | ⟨hb', rfl⟩ | ⟨ha', hb', rfl | rfl⟩ <;>
  first
    | rfl
    | exact key ‹_› ‹_›
    | exact (key ‹_› ‹_›).symm
    | simp_all

/-- With a conflict, both outputs are possible results of the merge. -/
theorem Merge.both {oa ob : O} (hc : Conflict oa ob) : Merge oa ob oa ∧ Merge oa ob ob :=
  ⟨Or.inr (Or.inr ⟨hc.1, hc.2.1, Or.inl rfl⟩), Or.inr (Or.inr ⟨hc.1, hc.2.1, Or.inr rfl⟩)⟩

end Merge

/-- Siblings receive the same input; their slices are independent; their outputs are merged. -/
def par {G E I SA SB O : Type} [Quiet O] (A : Rel G E I SA O) (B : Rel G E I SB O) :
    Rel G E I (SA × SB) O :=
  fun m g e i s o c => ∃ oa ob ca cb, A m g e i s.1 oa ca ∧ B m g e i s.2 ob cb ∧
    Merge oa ob o ∧ c = (ca || cb)

/-! ## Properties of relations, under an assumption on the input -/

section Props
variable {G E I S O : Type}

/-- Total on the inputs satisfying `P`. -/
def TotalOn (R : Rel G E I S O) (m : FrameMode) (P : G → E → I → Prop) : Prop :=
  ∀ g e i, P g e i → ∃ s o c, R m g e i s o c

/-- Deterministic (in slice and output) on the inputs satisfying `P`. -/
def DetOn (R : Rel G E I S O) (m : FrameMode) (P : G → E → I → Prop) : Prop :=
  ∀ g e i s₁ o₁ c₁ s₂ o₂ c₂, P g e i → R m g e i s₁ o₁ c₁ → R m g e i s₂ o₂ c₂ →
    s₁ = s₂ ∧ o₁ = o₂

/-- Assume/guarantee: from inputs satisfying `P`, `R`'s output satisfies the next stage's
assumption `Q` (PLAN.md §4.2). -/
def Guarantees (R : Rel G E I S O) (m : FrameMode) (P : G → E → I → Prop)
    (Q : G → E → I × O → Prop) : Prop :=
  ∀ g e i s o c, P g e i → R m g e i s o c → Q g e (i, o)

/-- No result for this input. -/
def NoResult (R : Rel G E I S O) (m : FrameMode) (g : G) (e : E) (i : I) : Prop :=
  ∀ s o c, ¬ R m g e i s o c

/-- Two results that differ in slice or output. -/
def TwoResults (R : Rel G E I S O) (m : FrameMode) (g : G) (e : E) (i : I) : Prop :=
  ∃ s₁ o₁ c₁ s₂ o₂ c₂, R m g e i s₁ o₁ c₁ ∧ R m g e i s₂ o₂ c₂ ∧ (s₁, o₁) ≠ (s₂, o₂)

/-- Monotone in the frame mode. -/
def Mono (R : Rel G E I S O) : Prop :=
  ∀ m m' g e i s o c, m.le m' → R m g e i s o c → R m' g e i s o c

end Props

theorem Stage.rel_mono {G E I S O : Type} [Quiet O] (M : Stage G E I S O) : Mono M.rel :=
  fun _ _ _ _ _ _ _ _ hm h => Stage.step_mono hm h

/-! ## Composition theorems (PLAN.md §4.3) -/

section SeqThms
variable {G E I SA OA SB OB : Type} {A : Rel G E I SA OA} {B : Rel G E (I × OA) SB OB}
  {m : FrameMode}

theorem seq_total {P : G → E → I → Prop} {Q : G → E → I × OA → Prop}
    (hA : TotalOn A m P) (hG : Guarantees A m P Q) (hB : TotalOn B m Q) :
    TotalOn (seq A B) m P := by
  intro g e i hp
  obtain ⟨sa, oa, ca, ha⟩ := hA g e i hp
  obtain ⟨sb, ob, cb, hb⟩ := hB g e (i, oa) (hG g e i sa oa ca hp ha)
  exact ⟨(sa, sb), (oa, ob), ca || cb, ca, cb, ha, hb, rfl⟩

theorem seq_det {P : G → E → I → Prop} {Q : G → E → I × OA → Prop}
    (hA : DetOn A m P) (hG : Guarantees A m P Q) (hB : DetOn B m Q) :
    DetOn (seq A B) m P := by
  intro g e i s₁ o₁ c₁ s₂ o₂ c₂ hp h₁ h₂
  obtain ⟨ca₁, cb₁, ha₁, hb₁, -⟩ := h₁
  obtain ⟨ca₂, cb₂, ha₂, hb₂, -⟩ := h₂
  obtain ⟨hs, ho⟩ := hA g e i _ _ _ _ _ _ hp ha₁ ha₂
  rw [← ho] at hb₂
  obtain ⟨hs', ho'⟩ := hB g e (i, o₁.1) _ _ _ _ _ _ (hG g e i _ _ _ hp ha₁) hb₁ hb₂
  exact ⟨Prod.ext hs hs', Prod.ext ho ho'⟩

theorem seq_mono (hA : Mono A) (hB : Mono B) : Mono (seq A B) := by
  rintro m m' g e i s o c hm ⟨ca, cb, ha, hb, hc⟩
  exact ⟨ca, cb, hA _ _ _ _ _ _ _ _ hm ha, hB _ _ _ _ _ _ _ _ hm hb, hc⟩

/-- Failure lifting: if `A` has no result, neither has the composite. -/
theorem seq_noResult_left {g : G} {e : E} {i : I} (h : NoResult A m g e i) :
    NoResult (seq A B) m g e i := by
  rintro s o c ⟨ca, cb, ha, -, -⟩
  exact h _ _ _ ha

/-- Failure lifting: if every result of `A` leads to an input with no `B` result, the
composite has no result. -/
theorem seq_noResult_right {g : G} {e : E} {i : I}
    (h : ∀ sa oa ca, A m g e i sa oa ca → NoResult B m g e (i, oa)) :
    NoResult (seq A B) m g e i := by
  rintro s o c ⟨ca, cb, ha, hb, -⟩
  exact h _ _ _ ha _ _ _ hb

/-- Failure lifting: two different `A` results, each continued by `B`, give two different
composite results. -/
theorem seq_two_left {g : G} {e : E} {i : I} {sa₁ sa₂ : SA} {oa₁ oa₂ : OA} {ca₁ ca₂ : Bool}
    (h₁ : A m g e i sa₁ oa₁ ca₁) (h₂ : A m g e i sa₂ oa₂ ca₂) (hne : (sa₁, oa₁) ≠ (sa₂, oa₂))
    (hB₁ : ∃ sb ob cb, B m g e (i, oa₁) sb ob cb) (hB₂ : ∃ sb ob cb, B m g e (i, oa₂) sb ob cb) :
    TwoResults (seq A B) m g e i := by
  obtain ⟨sb₁, ob₁, cb₁, hb₁⟩ := hB₁
  obtain ⟨sb₂, ob₂, cb₂, hb₂⟩ := hB₂
  refine ⟨(sa₁, sb₁), (oa₁, ob₁), _, (sa₂, sb₂), (oa₂, ob₂), _,
    ⟨ca₁, cb₁, h₁, hb₁, rfl⟩, ⟨ca₂, cb₂, h₂, hb₂, rfl⟩, ?_⟩
  intro heq
  apply hne
  simp only [Prod.mk.injEq] at heq ⊢
  exact ⟨heq.1.1, heq.2.1⟩

/-- Failure lifting: two different `B` results after one `A` result. -/
theorem seq_two_right {g : G} {e : E} {i : I} {sa : SA} {oa : OA} {ca : Bool}
    (hA : A m g e i sa oa ca) (hB : TwoResults B m g e (i, oa)) :
    TwoResults (seq A B) m g e i := by
  obtain ⟨sb₁, ob₁, cb₁, sb₂, ob₂, cb₂, hb₁, hb₂, hne⟩ := hB
  refine ⟨(sa, sb₁), (oa, ob₁), _, (sa, sb₂), (oa, ob₂), _,
    ⟨ca, cb₁, hA, hb₁, rfl⟩, ⟨ca, cb₂, hA, hb₂, rfl⟩, ?_⟩
  intro heq
  apply hne
  simp only [Prod.mk.injEq] at heq ⊢
  exact ⟨heq.1.2, heq.2.2⟩

end SeqThms

section ParThms
variable {G E I SA SB O : Type} [Quiet O] {A : Rel G E I SA O} {B : Rel G E I SB O}
  {m : FrameMode}

/-- No sibling conflict on inputs satisfying `P`. -/
def NoConflictOn (A : Rel G E I SA O) (B : Rel G E I SB O) (m : FrameMode)
    (P : G → E → I → Prop) : Prop :=
  ∀ g e i sa oa ca sb ob cb, P g e i → A m g e i sa oa ca → B m g e i sb ob cb →
    ¬ Conflict oa ob

theorem par_total [DecidableEq O] {P : G → E → I → Prop}
    (hA : TotalOn A m P) (hB : TotalOn B m P) : TotalOn (par A B) m P := by
  intro g e i hp
  obtain ⟨sa, oa, ca, ha⟩ := hA g e i hp
  obtain ⟨sb, ob, cb, hb⟩ := hB g e i hp
  obtain ⟨o, ho⟩ := Merge.exists oa ob
  exact ⟨(sa, sb), o, ca || cb, oa, ob, ca, cb, ha, hb, ho, rfl⟩

theorem par_det [DecidableEq O] {P : G → E → I → Prop}
    (hA : DetOn A m P) (hB : DetOn B m P) (hnc : NoConflictOn A B m P) :
    DetOn (par A B) m P := by
  intro g e i s₁ o₁ c₁ s₂ o₂ c₂ hp h₁ h₂
  obtain ⟨oa₁, ob₁, ca₁, cb₁, ha₁, hb₁, hm₁, -⟩ := h₁
  obtain ⟨oa₂, ob₂, ca₂, cb₂, ha₂, hb₂, hm₂, -⟩ := h₂
  obtain ⟨hsa, hoa⟩ := hA g e i _ _ _ _ _ _ hp ha₁ ha₂
  obtain ⟨hsb, hob⟩ := hB g e i _ _ _ _ _ _ hp hb₁ hb₂
  subst hoa hob
  exact ⟨Prod.ext hsa hsb, Merge.unique (hnc g e i _ _ _ _ _ _ hp ha₁ hb₁) hm₁ hm₂⟩

/-- **A sibling conflict makes the composite visibly non-deterministic** (decision D1):
both outputs are results. -/
theorem par_conflict {g : G} {e : E} {i : I} {sa : SA} {sb : SB} {oa ob : O} {ca cb : Bool}
    (ha : A m g e i sa oa ca) (hb : B m g e i sb ob cb) (hc : Conflict oa ob) :
    par A B m g e i (sa, sb) oa (ca || cb) ∧ par A B m g e i (sa, sb) ob (ca || cb) ∧
      oa ≠ ob :=
  ⟨⟨oa, ob, ca, cb, ha, hb, (Merge.both hc).1, rfl⟩,
   ⟨oa, ob, ca, cb, ha, hb, (Merge.both hc).2, rfl⟩, hc.2.2⟩

theorem par_two_of_conflict {g : G} {e : E} {i : I} {sa : SA} {sb : SB} {oa ob : O}
    {ca cb : Bool} (ha : A m g e i sa oa ca) (hb : B m g e i sb ob cb)
    (hc : Conflict oa ob) : TwoResults (par A B) m g e i := by
  obtain ⟨h₁, h₂, hne⟩ := par_conflict ha hb hc
  exact ⟨_, _, _, _, _, _, h₁, h₂, fun h => hne (Prod.mk.inj h).2⟩

/-- **Order independence of siblings**: swapping two siblings gives the same relation, up to
the order of the slice pair. -/
theorem par_comm {g : G} {e : E} {i : I} {sa : SA} {sb : SB} {o : O} {c : Bool} :
    par A B m g e i (sa, sb) o c ↔ par B A m g e i (sb, sa) o c := by
  constructor
  · rintro ⟨oa, ob, ca, cb, ha, hb, hm, rfl⟩
    exact ⟨ob, oa, cb, ca, hb, ha, Merge.comm.1 hm, Bool.or_comm ca cb⟩
  · rintro ⟨ob, oa, cb, ca, hb, ha, hm, rfl⟩
    exact ⟨oa, ob, ca, cb, ha, hb, Merge.comm.1 hm, Bool.or_comm cb ca⟩

theorem par_mono (hA : Mono A) (hB : Mono B) : Mono (par A B) := by
  rintro m m' g e i s o c hm ⟨oa, ob, ca, cb, ha, hb, hmg, hc⟩
  exact ⟨oa, ob, ca, cb, hA _ _ _ _ _ _ _ _ hm ha, hB _ _ _ _ _ _ _ _ hm hb, hmg, hc⟩

end ParThms

/-! ## Order independence of sequential stages (decision D1) -/

section Swap
variable {G E I SA OA SB OB : Type}

/-- `B` does not read `A`'s output: its relation is the same for every value of it. -/
def Ignores (B : Rel G E (I × OA) SB OB) : Prop :=
  ∀ m g e i oa oa' s o c, B m g e (i, oa) s o c ↔ B m g e (i, oa') s o c

/-- `B` with `A`'s output slot filled by the quiet value. -/
def dropIn [Quiet OA] (B : Rel G E (I × OA) SB OB) : Rel G E I SB OB :=
  fun m g e i s o c => B m g e (i, quiet) s o c

/-- `A` given an extra (unread) input. -/
def padIn (A : Rel G E I SA OA) : Rel G E (I × OB) SA OA :=
  fun m g e io s o c => A m g e io.1 s o c

/-- **Order independence**: if `B` does not read `A`'s output, running `B` first gives the
same relation, up to the order of slices and outputs. -/
theorem seq_swap_of_ignores [Quiet OA] {A : Rel G E I SA OA} {B : Rel G E (I × OA) SB OB}
    (hB : Ignores B) {m : FrameMode} {g : G} {e : E} {i : I} {sa : SA} {sb : SB} {oa : OA}
    {ob : OB} {c : Bool} :
    seq A B m g e i (sa, sb) (oa, ob) c ↔ seq (dropIn B) (padIn A) m g e i (sb, sa) (ob, oa) c := by
  constructor
  · rintro ⟨ca, cb, ha, hb, rfl⟩
    exact ⟨cb, ca, (hB m g e i oa quiet sb ob cb).1 hb, ha, Bool.or_comm ca cb⟩
  · rintro ⟨cb, ca, hb, ha, rfl⟩
    exact ⟨ca, cb, ha, (hB m g e i quiet oa sb ob cb).1 hb, Bool.or_comm cb ca⟩

end Swap

/-! ## The global step -/

section Global
variable {G E T O : Type}

/-- One global step: the whole pipeline `P` (input `Unit`) produces the tuple of new slices
`t`, packed into the next global state. The `Bool` says whether some Core clause fired. -/
def StepC (P : Rel G E Unit T O) (pack : T → G) (m : FrameMode) (g : G) (e : E) (g' : G)
    (c : Bool) : Prop :=
  ∃ t o, P m g e () t o c ∧ pack t = g'

/-- The global rules under a frame mode. -/
def Step (P : Rel G E Unit T O) (pack : T → G) (m : FrameMode) (g : G) (e : E) (g' : G) :
    Prop :=
  ∃ c, StepC P pack m g e g' c

variable {P : Rel G E Unit T O} {pack : T → G} {m : FrameMode} {start : G}

/-- Global totality from pipeline totality on an assumption that holds on reachable states. -/
theorem total_of_pipeline {Pa : G → E → Unit → Prop}
    (hP : ∀ g, Reachable (Step P pack m) start g → ∀ e, Pa g e ())
    (ht : TotalOn P m Pa) : Total (Step P pack m) start := by
  intro g hr e
  obtain ⟨t, o, c, h⟩ := ht g e () (hP g hr e)
  exact ⟨pack t, c, t, o, h, rfl⟩

/-- Global determinism from pipeline determinism on an assumption that holds on reachable
states. -/
theorem det_of_pipeline {Pa : G → E → Unit → Prop}
    (hP : ∀ g, Reachable (Step P pack m) start g → ∀ e, Pa g e ())
    (hd : DetOn P m Pa) : Deterministic (Step P pack m) start := by
  rintro g hr e g₁ g₂ ⟨c₁, t₁, o₁, h₁, rfl⟩ ⟨c₂, t₂, o₂, h₂, rfl⟩
  rw [(hd g e () _ _ _ _ _ _ (hP g hr e) h₁ h₂).1]

/-- A pipeline with no result is a global state with no successor. -/
theorem noSuccessor_of_pipeline {g : G} {e : E} (h : NoResult P m g e ()) :
    NoSuccessor (Step P pack m) g e := by
  rintro g' ⟨c, t, o, ht, -⟩
  exact h _ _ _ ht

/-- Two pipeline results with different slice tuples are two global successors, provided
packing is injective. (Results that differ only in internal signals are not global
non-determinism; the search reports sibling conflicts separately, PLAN.md §2.2.) -/
theorem twoSuccessors_of_pipeline (hinj : ∀ t₁ t₂, pack t₁ = pack t₂ → t₁ = t₂) {g : G} {e : E}
    {t₁ t₂ : T} {o₁ o₂ : O} {c₁ c₂ : Bool} (h₁ : P m g e () t₁ o₁ c₁) (h₂ : P m g e () t₂ o₂ c₂)
    (hne : t₁ ≠ t₂) : TwoSuccessors (Step P pack m) g e :=
  ⟨pack t₁, pack t₂, ⟨c₁, t₁, o₁, h₁, rfl⟩, ⟨c₂, t₂, o₂, h₂, rfl⟩, fun h => hne (hinj _ _ h)⟩

/-- More frames never remove reachable states. -/
theorem reachable_mono (hP : Mono P) {m m' : FrameMode} (hm : m.le m') {g : G}
    (h : Reachable (Step P pack m) start g) : Reachable (Step P pack m') start g := by
  induction h with
  | start => exact .start
  | step _ hr ih =>
    obtain ⟨c, t, o, ht, rfl⟩ := hr
    exact .step ih ⟨c, t, o, hP _ _ _ _ _ _ _ _ hm ht, rfl⟩

/-! ## Coverage (decision D2) -/

/-- Event `e` is handled by some module's Core clause in some reachable state. -/
def Covered (P : Rel G E Unit T O) (pack : T → G) (m : FrameMode) (start : G) (e : E) : Prop :=
  ∃ g g', Reachable (Step P pack m) start g ∧ StepC P pack m g e g' true

/-- Every event is covered. An event without a witness is a finding. -/
def Coverage (P : Rel G E Unit T O) (pack : T → G) (m : FrameMode) (start : G) : Prop :=
  ∀ e, Covered P pack m start e

/-- A coverage witness: a path from `start`, then a step in which a Core clause fires. -/
theorem covered_of_steps {g g' : G} {es : List E} {e : E}
    (hpath : Steps (Step P pack m) start es g) (hcore : StepC P pack m g e g' true) :
    Covered P pack m start e :=
  ⟨g, g', reachable_of_steps .start hpath, hcore⟩

end Global

end UltimateLEAN.Play
