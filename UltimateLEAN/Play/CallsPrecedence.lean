import UltimateLEAN.Play.CallsProps

/-!
# Calls: local precedence layers (proposal §6)

"specific overrides general" (Introduction) as a switchable layer, local to Calls (merged into
the global clause order at P8). Never part of a Core guard.

* `textual`: the text itself ranks the two clauses. 16.1: "play stops immediately and no
  turnover is possible (unless in situations specified in 15.9, 16.2, and 16.3)". So the
  16.2 clauses override `r_16_1_call`.
* `specificText`: proved guard inclusion (`guard_inclusion`) plus a quotation showing the
  narrower scope:
  - `r_13_2_stop` over `r_13_3_call` **[encoding-induced]**: 13.2 covers only the turnovers
    that "result in a stoppage of play";
  - `r_18_1_2` over `r_15_10` **[encoding-induced]**: 18.1.2 "A marking infraction may be
    contested by the defence, in which case play stops" vs 15.10 "the foul, infraction or
    violation";
  - `r_18_2_8` over `r_15_10` **[encoding-induced]**: 18.2.8 "After a contested travel
    infraction where the thrower has not released a pass, play stops";
  - `r_19_1_6` over `r_16_1_attempt` (A19 a): 19.1.6 "If the disc was in the air when the
    injury stoppage was called, play continues" covers only injury calls with the disc in
    the air. This verdict **conflicts with the Textual reading** of 16.1, whose closed list
    of exceptions ("15.9, 16.2, and 16.3") omits 19. Textual gives no verdict for the pair
    (it is a residue there); SpecificText resolves it against 16.1's exception list.
* No layer: A26 (`r_18_1_2_contactReading` / `r_15_10`, two D1 readings) and A27
  (`r_18_1_4`, `r_18_2_6` vs the 16.2 clauses; neither guard contains the other).
-/

namespace UltimateLEAN.Play.Calls

inductive Layer
  | textual
  | specificText
  deriving DecidableEq, Repr

/-- `dominates L c1 c2`: under layer `L`, clause `c1` overrides clause `c2`. -/
def dominates : Layer → Clause → Clause → Bool
  | .textual, c1, c2 => contClauses.contains c1 && c2 == .r_16_1_call
  | .specificText, c1, c2 =>
      [(Clause.r_13_2_stop, Clause.r_13_3_call), (.r_18_1_2, .r_15_10), (.r_18_2_8, .r_15_10),
       (.r_19_1_6, .r_16_1_attempt)].contains (c1, c2)

def domIn (L : List Layer) (c1 c2 : Clause) : Bool := L.any fun l => dominates l c1 c2

/-- A rank that every dominance edge decreases. -/
def rank (c : Clause) : Nat :=
  if contClauses.contains c || [Clause.r_13_2_stop, .r_18_1_2, .r_18_2_8, .r_19_1_6].contains c
  then 1 else 0

/-- **Acyclicity** of every union of layers (here: the union of both, which contains every
edge of either). -/
theorem layers_acyclic :
    Clause.all.all (fun c1 => Clause.all.all fun c2 =>
      !domIn [.textual, .specificText] c1 c2 || decide (rank c2 < rank c1)) = true := by
  decide

/-- **Guard inclusion** (the SpecificText requirement, and true of the Textual edges too):
whenever the overriding clause fires, the overridden one fires as well. -/
theorem guard_inclusion {l : Layer} {c1 c2 : Clause} (hd : dominates l c1 c2 = true)
    {v : CallsView} {s : CallsSlice} {e : Event} {s1 : CallsSlice} {o1 : CallOutcome}
    (h : Core c1 v s e s1 o1) : ∃ s2 o2, Core c2 v s e s2 o2 := by
  cases l <;> cases h <;> simp [dominates, contClauses] at hd <;> subst hd
  all_goals first
    | exact ⟨_, _, .r_16_1_call (by assumption) (by assumption)⟩
    | exact ⟨_, _, .r_13_3_call (by simp_all [SlotKind.isTurnover]) (by assumption)⟩
    | exact ⟨_, _, .r_15_10 (by assumption) (by simp_all [SlotKind.isFIV]) (by assumption)⟩
    | exact ⟨_, _, .r_16_1_attempt (by simp_all [SlotKind.isAttempt]) (by assumption)⟩

/-- Clause `c` survives layers `L`: no clause that overrides it fires. -/
def Undominated (L : List Layer) (v : CallsView) (s : CallsSlice) (e : Event) (c : Clause) :
    Prop :=
  ∀ c', domIn L c' c = true → ∀ s' o', ¬ Core c' v s e s' o'

/-- An overlap the layers leave unresolved. -/
def residue (L : List Layer) (c1 c2 : Clause) : Bool :=
  overlapPair c1 c2 && !(domIn L c1 c2 || domIn L c2 c1)

/-- **Determinism under layers, up to the residue.** On every env-reachable slice, two
surviving clauses give the same result unless their pair is a residue of `L`. -/
theorem det_layers (L : List Layer) {c1 c2 : Clause} {v : CallsView} {s : CallsSlice}
    {e : Event} {s1 s2 : CallsSlice} {o1 o2 : CallOutcome} (hI : InvG s)
    (h1 : Core c1 v s e s1 o1) (u1 : Undominated L v s e c1)
    (h2 : Core c2 v s e s2 o2) (u2 : Undominated L v s e c2) :
    (s1, o1) = (s2, o2) ∨ residue L c1 c2 = true := by
  rcases core_overlap hI h1 h2 with h | h
  · exact Or.inl h
  · right
    simp only [residue, h, Bool.true_and, Bool.not_eq_true', Bool.or_eq_false_iff]
    refine ⟨?_, ?_⟩
    · cases hd : domIn L c1 c2
      · rfl
      · exact absurd h1 (u2 c1 hd s1 o1)
    · cases hd : domIn L c2 c1
      · rfl
      · exact absurd h2 (u1 c2 hd s2 o2)

/-- The residues, as unordered pairs. -/
def residueList (L : List Layer) : List (Clause × Clause) :=
  overlapList.filter fun (c1, c2) => residue L c1 c2

/-- Under no layer: all 26 overlaps. -/
theorem residue_none : residueList [] = overlapList := by decide

/-- Under `textual`: 19 residues. The seven 16.1 / 16.2 overlaps are resolved. -/
theorem residue_textual : residueList [.textual] =
    contClauses.map (·, .r_18_1_4) ++ contClauses.map (·, .r_18_2_6) ++
    [(.r_13_2_stop, .r_13_3_call), (.r_18_1_2, .r_15_10), (.r_18_2_8, .r_15_10),
     (.r_18_1_2_contactReading, .r_15_10), (.r_19_1_6, .r_16_1_attempt)] := by decide

/-- Under `specificText` alone: 22 residues. -/
theorem residue_specificText : residueList [.specificText] =
    contClauses.map (·, .r_16_1_call) ++ contClauses.map (·, .r_18_1_4) ++
    contClauses.map (·, .r_18_2_6) ++ [(.r_18_1_2_contactReading, .r_15_10)] := by decide

/-- Under `textual` + `specificText`: 15 residues, A27 (14 pairs) and A26 (1 pair). -/
theorem residue_both : residueList [.textual, .specificText] =
    contClauses.map (·, .r_18_1_4) ++ contClauses.map (·, .r_18_2_6) ++
    [(.r_18_1_2_contactReading, .r_15_10)] := by decide

/-- The pairs resolved only through an **[encoding-induced]** overlap (§4 convention: the
overridden clause copies the status because its text is silent on stopping). -/
def encodingInduced : List (Clause × Clause) :=
  [(.r_13_2_stop, .r_13_3_call), (.r_18_1_2, .r_15_10), (.r_18_2_8, .r_15_10)]

theorem encodingInduced_sub : encodingInduced.all (overlapList.contains ·) = true := by decide

end UltimateLEAN.Play.Calls
