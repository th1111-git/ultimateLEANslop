import UltimateLEAN.StallCount

/-!
# Precedence between clauses ("specific overrides general")

Introduction: "Many of these rules are general in nature and cover most situations, however
some rules cover specific situations and override the general case."

Each `Core` constructor becomes a `Clause` with an applicability guard `appl` (the situation
the clause describes) and a result `out` (which may be `none`, e.g. when 9.6.1's x does not
exist). Precedence is three separately switchable layers of `(higher, lower)` pairs:

* `textualPairs`  – the text itself ranks the clauses (with a quotation).
* `specTextPairs` – guard inclusion (proved) AND a quotation showing the narrower scope.
* `specEncPairs`  – guard inclusion (proved) that holds only because of how events are modelled.

A clause fires only if no applicable clause outranks it (`RulesP`). Scope words inside a
clause ("all other calls", the "However:" of 9.5.5.2) stay in the clause guards, as before:
they define a single clause's scope rather than rank two clauses.
-/

namespace UltimateLEAN

/-- One value per `Core` constructor. -/
inductive Clause
  | r_9_1 | r_13_2_2 | r_9_4_leave | fact_markerReturns | r_9_4_switch | r_19_3_1
  | fact_positioning | r_8_1_2 | r_18_2_5_2_resume | r_8_5_2
  | r_9_4_pass_newMarker | r_9_4_turnover
  | r_9_5_1 | r_9_5_2 | r_9_5_3 | r_9_5_4 | r_9_5_5 | r_9_5_5_2 | r_19_1_2_timeOut
  | r_13_4_1_defBreach | r_13_4_1_contested | r_15_9_3_def | r_15_9_3_off
  | r_15_11_def | r_15_11_off | r_17_6_1_3 | r_18_1_3 | r_18_2_5_2
  | r_10_1 | r_20_3_6 | r_20_3_6_switch
  deriving DecidableEq, Repr

open Clause in
/-- All clauses, in the order of `coreCandidates`. -/
def allClauses : List Clause :=
  [r_9_1, r_13_2_2, r_9_4_leave, fact_markerReturns, r_9_4_switch, r_19_3_1,
   fact_positioning, r_8_1_2, r_18_2_5_2_resume, r_8_5_2,
   r_9_4_pass_newMarker, r_9_4_turnover,
   r_9_5_1, r_9_5_2, r_9_5_3, r_9_5_4, r_9_5_5, r_9_5_5_2, r_19_1_2_timeOut,
   r_13_4_1_defBreach, r_13_4_1_contested, r_15_9_3_def, r_15_9_3_off,
   r_15_11_def, r_15_11_off, r_17_6_1_3, r_18_1_3, r_18_2_5_2,
   r_10_1, r_20_3_6, r_20_3_6_switch]

theorem mem_allClauses (c : Clause) : c ∈ allClauses := by
  cases c <;> simp [allClauses]

/-- The situation each clause describes (the guard of its `Core` constructor). -/
def appl (cl : Clause) (s : State) (e : Event) : Bool :=
  match cl, e with
  | .r_9_1, .utter => mayCount s
  | .r_13_2_2, .utter => mayCount s && reachesTen s.count
  | .r_9_4_leave, .markerLeaves => true
  | .fact_markerReturns, .markerReturns => true
  | .r_9_4_switch, .markerSwitch _ => true
  | .r_19_3_1, .markerSwitch b => b
  | .fact_positioning, .positioning _ => true
  | .r_8_1_2, .pivotEstablished => s.phase == .awaitingPivot
  | .r_18_2_5_2_resume, .pivotEstablished => s.phase == .live && s.paused
  | .r_8_5_2, .delayWarning => s.phase == .awaitingPivot
  | .r_9_4_pass_newMarker, .pass .completeNewMarker => true
  | .r_9_4_turnover, .pass .incomplete => true
  | .r_9_5_1, .call k r => g_9_5_1 k r
  | .r_9_5_2, .call k r => g_9_5_2 k r
  | .r_9_5_3, .call k r => g_9_5_3 k r
  | .r_9_5_4, .call _ r => g_9_5_4 r
  | .r_9_5_5, .call k r => g_9_5_5 k r
  | .r_9_5_5_2, .call k _ => k.isCheckViolation
  | .r_19_1_2_timeOut, .call k _ => k.isInjuryTimeOut
  | .r_13_4_1_defBreach, .call k _ => k == .stallOut true
  | .r_13_4_1_contested, .call k _ => k == .stallOut true
  | .r_15_9_3_def, .call k r => g_15_9_3 k r .defence
  | .r_15_9_3_off, .call k r => g_15_9_3 k r .offence
  | .r_15_11_def, .call k r => g_15_11 k r .defence
  | .r_15_11_off, .call k r => g_15_11 k r .offence
  | .r_17_6_1_3, .call k r => k == .contact && r == .accepted
  | .r_18_1_3, .call k r => k.isMarking && r == .accepted
  | .r_18_2_5_2, .call k r => k == .travel && r == .accepted
  | .r_10_1, .check => s.phase == .stopped
  | .r_20_3_6, .timeOut hr sw => hr && !sw
  | .r_20_3_6_switch, .timeOut hr sw => hr && sw
  | _, _ => false

/-- The resulting state, when the text defines one. -/
def out (cl : Clause) (s : State) (e : Event) : Option State :=
  match cl, e with
  | .r_9_1, .utter => (nextBelowTen? s.count).map fun y => { s with count := .uttered y }
  | .r_13_2_2, .utter => some { s with phase := .stopped, count := .uttered 10 }
  | .r_9_4_leave, .markerLeaves => some { s with markerInRange := false, count := .restartAt 1 }
  | .fact_markerReturns, .markerReturns => some { s with markerInRange := true }
  | .r_9_4_switch, .markerSwitch _ => some { s with count := .restartAt 1 }
  | .r_19_3_1, .markerSwitch _ => some s
  | .fact_positioning, .positioning b => some { s with defenceLegal := b }
  | .r_8_1_2, .pivotEstablished => some { s with phase := .live, delayWarned := false }
  | .r_18_2_5_2_resume, .pivotEstablished => some { s with paused := false }
  | .r_8_5_2, .delayWarning => some { s with delayWarned := true }
  | .r_9_4_pass_newMarker, .pass .completeNewMarker => some { s with count := .restartAt 1 }
  | .r_9_4_turnover, .pass .incomplete =>
      some { s with phase := .awaitingPivot, count := .restartAt 1, delayWarned := false }
  | .r_9_5_1, .call _ _ => some (stopAt s 1)
  | .r_9_5_2, .call _ _ => (maxN? 9 s.count).map (stopAt s)
  | .r_9_5_3, .call _ _ => some (stopAt s 8)
  | .r_9_5_4, .call _ _ => some (stopAt s 1)
  | .r_9_5_5, .call _ _ => (maxN? 6 s.count).map (stopAt s)
  | .r_9_5_5_2, .call _ _ => some { s with phase := .stopped }
  | .r_19_1_2_timeOut, .call _ _ => (maxN? 9 s.count).map (stopAt s)
  | .r_13_4_1_defBreach, .call _ _ => some (stopAt s 1)
  | .r_13_4_1_contested, .call _ _ => some (stopAt s 8)
  | .r_15_9_3_def, .call _ _ => some (stopAt s 1)
  | .r_15_9_3_off, .call _ _ => (maxN? 9 s.count).map (stopAt s)
  | .r_15_11_def, .call _ _ => some (stopAt s 1)
  | .r_15_11_off, .call _ _ => (maxN? 9 s.count).map (stopAt s)
  | .r_17_6_1_3, .call _ _ => some { s with count := .restartAt 1 }
  | .r_18_1_3, .call _ _ => (minusOne? s.count).map fun n => { s with count := .restartAt n }
  | .r_18_2_5_2, .call _ _ => some { s with paused := true }
  | .r_10_1, .check => some { s with phase := .live }
  | .r_20_3_6, .timeOut _ _ => (maxN? 9 s.count).map (stopAt s)
  | .r_20_3_6_switch, .timeOut _ _ => some (stopAt s 1)
  | _, _ => none

def clauseCands (cl : Clause) (s : State) (e : Event) : List State :=
  if appl cl s e then (out cl s e).toList else []

/-- Splitting by clause loses nothing: it is exactly `coreCandidates`. -/
theorem coreCandidates_eq (s : State) (e : Event) :
    coreCandidates s e = allClauses.flatMap (clauseCands · s e) := by
  cases e with
  | pass r =>
    cases r <;> simp [coreCandidates, allClauses, clauseCands, appl, out]
  | _ =>
    simp [coreCandidates, allClauses, clauseCands, appl, out, opt, optO, List.append_assoc] <;>
      rfl

theorem core_iff_clause (s s' : State) (e : Event) :
    Core s e s' ↔ ∃ cl, s' ∈ clauseCands cl s e := by
  rw [core_iff, coreCandidates_eq, List.mem_flatMap]
  exact ⟨fun ⟨cl, _, h⟩ => ⟨cl, h⟩, fun ⟨cl, h⟩ => ⟨cl, mem_allClauses cl, h⟩⟩

theorem appl_of_mem {cl : Clause} {s s' : State} {e : Event}
    (h : s' ∈ clauseCands cl s e) : appl cl s e = true := by
  unfold clauseCands at h
  split at h
  · assumption
  · exact absurd h List.not_mem_nil

/-! ## Precedence layers -/

/-- Clauses whose event is a call. -/
def Clause.isCallClause : Clause → Bool
  | .r_9_5_1 | .r_9_5_2 | .r_9_5_3 | .r_9_5_4 | .r_9_5_5 | .r_9_5_5_2 | .r_19_1_2_timeOut
  | .r_13_4_1_defBreach | .r_13_4_1_contested | .r_15_9_3_def | .r_15_9_3_off
  | .r_15_11_def | .r_15_11_off | .r_17_6_1_3 | .r_18_1_3 | .r_18_2_5_2 => true
  | _ => false

/-- **Textual.** 16.3 "Regardless of when any call is made, if the players involved from both
teams agree that the event or call did not affect the outcome, the play stands. This rule is not
superseded by any other rule."  9.5.4 is the stall-count part of 16.3.2 ("After continuation of
play in accordance with rule 16.3.2 ..."), so it outranks every other call clause.
(Caveat: "This rule" literally refers to 16.3; extending it to 9.5.4 is the one reading step.)
No other sentence in the book ranks two of the clauses modelled here. -/
def textualPairs : List (Clause × Clause) :=
  (allClauses.filter fun c => c.isCallClause && c != .r_9_5_4).map (.r_9_5_4, ·)

/-- **SpecificText.** Guard inclusion plus a quotation showing the narrower scope. Empty: the
search (scripts/Search.lean) finds exactly one strictly nested overlapping pair, and it is
encoding-only (below). -/
def specTextPairs : List (Clause × Clause) := []

/-- **SpecificEncoding.** 19.3.1's guard (`markerSwitch true`) is strictly inside 9.4's
(`markerSwitch _`) only because substitution is modelled as a flag on a marker change. In the
text, 19.3.1 covers every substituted player ("Substitute players take on the full state ..."),
and 9.4 covers every change of marker; neither scope contains the other
(`Robustness.lean`). -/
def specEncPairs : List (Clause × Clause) := [(.r_19_3_1, .r_9_4_switch)]

/-- Guard inclusion: wherever `hi` applies, `lo` applies too. -/
def Includes (hi lo : Clause) : Prop := ∀ s e, appl hi s e = true → appl lo s e = true
/-- ... and strictly: somewhere `lo` applies but `hi` does not. -/
def StrictlyInside (hi lo : Clause) : Prop :=
  Includes hi lo ∧ ∃ s e, appl lo s e = true ∧ appl hi s e = false

theorem r_19_3_1_inside_r_9_4 : StrictlyInside .r_19_3_1 .r_9_4_switch :=
  ⟨fun s e h => by cases e <;> simp_all [appl], start, .markerSwitch false, rfl, rfl⟩

theorem specEnc_sound : ∀ p ∈ specEncPairs, StrictlyInside p.1 p.2 := by
  intro p hp
  simp only [specEncPairs, List.mem_singleton] at hp
  subst hp
  exact r_19_3_1_inside_r_9_4

theorem specText_sound : ∀ p ∈ specTextPairs, StrictlyInside p.1 p.2 := by
  simp [specTextPairs]

/-! ## Acyclicity (a rank function that every pair strictly decreases) -/

def rank : Clause → Nat
  | .r_9_5_4 => 2
  | .r_19_3_1 => 1
  | _ => 0

def Acyclic (ps : List (Clause × Clause)) : Prop := ∀ p ∈ ps, rank p.2 < rank p.1

theorem acyclic_T : Acyclic textualPairs := by unfold Acyclic; decide
theorem acyclic_ST : Acyclic specTextPairs := by unfold Acyclic; decide
theorem acyclic_SE : Acyclic specEncPairs := by unfold Acyclic; decide
theorem acyclic_T_ST : Acyclic (textualPairs ++ specTextPairs) := by unfold Acyclic; decide
theorem acyclic_T_SE : Acyclic (textualPairs ++ specEncPairs) := by unfold Acyclic; decide
theorem acyclic_ST_SE : Acyclic (specTextPairs ++ specEncPairs) := by unfold Acyclic; decide
theorem acyclic_all : Acyclic (textualPairs ++ specTextPairs ++ specEncPairs) := by unfold Acyclic; decide

/-! ## Rules under precedence -/

structure Layers where
  textual : Bool
  specText : Bool
  specEnc : Bool
  deriving DecidableEq, Repr

def cNone : Layers := ⟨false, false, false⟩
def cT : Layers := ⟨true, false, false⟩
def cTS : Layers := ⟨true, true, false⟩
def cTSE : Layers := ⟨true, true, true⟩

def prec (L : Layers) (hi lo : Clause) : Bool :=
  (L.textual && textualPairs.contains (hi, lo)) ||
  (L.specText && specTextPairs.contains (hi, lo)) ||
  (L.specEnc && specEncPairs.contains (hi, lo))

/-- A clause fires only if no applicable clause outranks it. -/
def RulesP (L : Layers) (frames : Bool) (s : State) (e : Event) (s' : State) : Prop :=
  (∃ cl, s' ∈ clauseCands cl s e ∧ ∀ cl', prec L cl' cl = true → appl cl' s e = false) ∨
  (frames = true ∧ Frame s e s')

def blocked (L : Layers) (cl : Clause) (s : State) (e : Event) : Bool :=
  allClauses.any fun cl' => prec L cl' cl && appl cl' s e

def resolvedCands (L : Layers) (frames : Bool) (s : State) (e : Event) : List State :=
  allClauses.flatMap (fun cl => if blocked L cl s e then [] else clauseCands cl s e) ++
  (if frames then frameCandidates s e else [])

theorem rulesP_iff (L : Layers) (frames : Bool) (s s' : State) (e : Event) :
    RulesP L frames s e s' ↔ s' ∈ resolvedCands L frames s e := by
  unfold RulesP resolvedCands blocked
  rw [List.mem_append, List.mem_flatMap]
  apply or_congr _ (by cases frames <;> simp [frame_iff])
  constructor
  · rintro ⟨cl, hm, hb⟩
    refine ⟨cl, mem_allClauses cl, ?_⟩
    have : (allClauses.any fun cl' => prec L cl' cl && appl cl' s e) = false := by
      rw [List.any_eq_false]
      intro cl' _ h
      have := hb cl'
      cases hp : prec L cl' cl <;> simp_all
    simp [this, hm]
  · rintro ⟨cl, _, hm⟩
    split at hm
    · exact absurd hm List.not_mem_nil
    · rename_i hb
      refine ⟨cl, hm, fun cl' hp => ?_⟩
      simp only [Bool.not_eq_true, List.any_eq_false, Bool.and_eq_true, not_and] at hb
      cases ha : appl cl' s e
      · rfl
      · have h' := hb cl' (mem_allClauses cl') hp
        rw [ha] at h'
        contradiction

/-- Precedence only removes options. -/
theorem rulesP_sub {L : Layers} {frames : Bool} {s s' : State} {e : Event}
    (h : RulesP L frames s e s') : Rules frames s e s' := by
  rcases h with ⟨cl, hm, _⟩ | hf
  · exact Or.inl ((core_iff_clause s s' e).2 ⟨cl, hm⟩)
  · exact Or.inr hf

/-- With no layer switched on, nothing changes. -/
theorem rulesP_none (frames : Bool) (s s' : State) (e : Event) :
    RulesP cNone frames s e s' ↔ Rules frames s e s' := by
  refine ⟨rulesP_sub, fun h => ?_⟩
  rcases h with hc | hf
  · obtain ⟨cl, hm⟩ := (core_iff_clause s s' e).1 hc
    exact Or.inl ⟨cl, hm, fun cl' hp => by simp [prec, cNone] at hp⟩
  · exact Or.inr hf

/-! ## Reachability and the key theorem under precedence -/

inductive ReachableP (L : Layers) (frames : Bool) : State → Prop
  | start : ReachableP L frames start
  | step {s s' : State} {e : Event} :
      ReachableP L frames s → RulesP L frames s e s' → ReachableP L frames s'

def runPathP (L : Layers) (frames : Bool) : State → List Event → Option State
  | s, [] => some s
  | s, e :: es =>
    match resolvedCands L frames s e with
    | s' :: _ => runPathP L frames s' es
    | [] => none

theorem reachableP_of_run {L : Layers} {frames : Bool} {s t : State} {es : List Event}
    (hs : ReachableP L frames s) (h : runPathP L frames s es = some t) :
    ReachableP L frames t := by
  induction es generalizing s with
  | nil => simp only [runPathP, Option.some.injEq] at h; subst h; exact hs
  | cons e es ih =>
    simp only [runPathP] at h
    split at h
    · rename_i s' rest hc
      have hmem : s' ∈ resolvedCands L frames s e := by rw [hc]; exact List.mem_cons_self
      exact ih (.step hs ((rulesP_iff L frames s s' e).2 hmem)) h
    · exact absurd h (by simp)

theorem reachableP_path {L : Layers} {frames : Bool} {t : State} (es : List Event)
    (h : runPathP L frames start es = some t) : ReachableP L frames t :=
  reachableP_of_run .start h

def DeterministicP (L : Layers) (frames : Bool) : Prop :=
  ∀ s, ReachableP L frames s → ∀ e s₁ s₂,
    RulesP L frames s e s₁ → RulesP L frames s e s₂ → s₁ = s₂

/-! ## Verdicts on the gap witnesses, per precedence configuration

`cNone` = no precedence (equals `Rules`, `rulesP_none`), `cT` = Textual,
`cTS` = Textual + SpecificText, `cTSE` = all three. A gap "stands" under a configuration if
its witness still has two distinct successors there. `scripts/Search.lean` checks the same
at family level over all states reachable under each configuration. -/

/-- Two distinct results remain. -/
def Stands (L : Layers) (s : State) (e : Event) (a b : State) : Prop :=
  a ∈ resolvedCands L false s e ∧ b ∈ resolvedCands L false s e ∧ a ≠ b

instance (L : Layers) (s : State) (e : Event) (a b : State) : Decidable (Stands L s e a b) := by
  unfold Stands; infer_instance

-- GAP-006: stands under Textual and +SpecificText; resolved (for 19.3.1) only by
-- +SpecificEncoding.
theorem gap006_T : Stands cT sInjured (.markerSwitch true)
    { sInjured with count := .restartAt 1 } sInjured := by decide
theorem gap006_TS : Stands cTS sInjured (.markerSwitch true)
    { sInjured with count := .restartAt 1 } sInjured := by decide
theorem gap006_TSE : resolvedCands cTSE false sInjured (.markerSwitch true) = [sInjured] := by
  decide

-- GAP-007, GAP-010, GAP-011, GAP-012: their witnesses stand under all three layers.
theorem gap007_TSE : Stands cTSE sTen (.call (.stallOut true) .contested)
    (stopAt sTen 1) (stopAt sTen 8) := by decide
theorem gap010_TSE : Stands cTSE (sLive (.uttered 6)) (.call (.checkViolation .offence) .accepted)
    (stopAt (sLive (.uttered 6)) 7) { sLive (.uttered 6) with phase := .stopped } := by decide
theorem gap011_TSE : Stands cTSE (sLive (.uttered 5)) (.call .offsettingFouls .accepted)
    (stopAt (sLive (.uttered 5)) 1) (stopAt (sLive (.uttered 5)) 6) := by decide
theorem gap012_TSE : Stands cTSE (sLive (.uttered 7)) (.call (.injury .offence true) .accepted)
    (stopAt (sLive (.uttered 7)) 6) (stopAt (sLive (.uttered 7)) 8) := by decide
-- GAP-004 residual (retracted pick) also stands under all three.
theorem gap004_TSE : Stands cTSE (sLive (.uttered 7)) (.call (.pick .offence) .retracted)
    (stopAt (sLive (.uttered 7)) 1) (stopAt (sLive (.uttered 7)) 6) := by decide

-- What Textual (16.3 → 9.5.4) does resolve: the "agreed no effect" instances, e.g. a check
-- violation both teams agree had no effect: 9.5.4 ("one") vs 9.5.5.2 ("same count").
theorem textual_noEffect_none : Stands cNone (sLive (.uttered 6))
    (.call (.checkViolation .offence) .noEffect)
    (stopAt (sLive (.uttered 6)) 1) { sLive (.uttered 6) with phase := .stopped } := by decide
theorem textual_noEffect_T :
    resolvedCands cT false (sLive (.uttered 6)) (.call (.checkViolation .offence) .noEffect) =
      [stopAt (sLive (.uttered 6)) 1] := by decide

/-- The witness states are reachable under full precedence too. -/
theorem reachP_injured : ReachableP cTSE false sInjured :=
  reachableP_path (counted 5 ++ [.call (.injury .defence false) .accepted]) (by decide)
theorem reachP_ten : ReachableP cTSE false sTen := reachableP_path (counted 10) (by decide)
theorem reachP_s6 : ReachableP cTSE false (sLive (.uttered 6)) :=
  reachableP_path pathCheckViolation (by decide)
theorem reachP_s7 : ReachableP cTSE false (sLive (.uttered 7)) :=
  reachableP_path (counted 7) (by decide)

theorem reachP_s5 (L : Layers) (frames : Bool) : ReachableP L frames (sLive (.uttered 5)) := by
  obtain ⟨a, b, c⟩ := L
  cases a <;> cases b <;> cases c <;> cases frames <;>
    exact reachableP_path (counted 5) (by decide)

/-- Every configuration's precedence is contained in the full one. -/
theorem prec_mono {L : Layers} {hi lo : Clause} (h : prec L hi lo = true) :
    prec cTSE hi lo = true := by
  obtain ⟨a, b, c⟩ := L
  unfold prec at h ⊢
  cases a <;> cases b <;> cases c <;> simp_all [cTSE] <;> (rcases h with h | h <;> simp [h])

/-- So a result that survives full precedence survives under any configuration. -/
theorem rulesP_of_full {L : Layers} {frames : Bool} {s s' : State} {e : Event}
    (h : RulesP cTSE frames s e s') : RulesP L frames s e s' := by
  rcases h with ⟨cl, hm, hb⟩ | hf
  · exact Or.inl ⟨cl, hm, fun cl' hp => hb cl' (prec_mono hp)⟩
  · exact Or.inr hf

theorem full_mem {frames : Bool} {s s' : State} {e : Event}
    (h : s' ∈ resolvedCands cTSE false s e) : RulesP cTSE frames s e s' := by
  have : RulesP cTSE false s e s' := (rulesP_iff _ _ _ _ _).2 h
  rcases this with hc | ⟨hf, _⟩
  · exact Or.inl hc
  · cases hf

/-- Determinism still fails under every combination of layers and frames (GAP-011). -/
theorem not_deterministicP (L : Layers) (frames : Bool) : ¬ DeterministicP L frames := by
  intro h
  have w := gap011_TSE
  exact w.2.2 (h _ (reachP_s5 L frames) _ _ _ (rulesP_of_full (full_mem w.1))
    (rulesP_of_full (full_mem w.2.1)))

end UltimateLEAN
