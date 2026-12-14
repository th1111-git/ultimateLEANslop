import UltimateLEAN.Play.P4Harness
import UltimateLEAN.Play.StartEnv
import UltimateLEAN.Play.P5Defs

/-!
# The P5 harness: the global model and the global `start` (proposal P5 §4.4, §4.5, §4.6, §5.2)

Pipeline: `seq Calls (seq Start (seq Env5 (seq Possession (seq FieldLoc (seq Score Stall)))))`
over the composite state `G5` and the events `E5 := Event ⊕ Env4Evt`.

* `Env5` is P4's `Env4` stand-in plus a `pointStarts` row (→ `env₀`, when `newPointDue`).
* Views (§3.3): `newPointDue := score.goal.isSome && P5.gameGoesOn` (DEC-018: the only place the
  stub occurs); Calls' `checkPendingElsewhere` and StallCount's `otherStoppage` also include
  `sop.fs == restartAsTO` (7.5.1: "play restarts ... as if a time-out had been called");
  Possession's `scorer := score.goal` (DEC-020); StallCount's `fsAwaitPivot` / `fsRestart` from
  `sop.fs`.
* **The global start** `start₅ c` (§4.5): the beginning of the game after the initial choice
  `c : InitialChoice` (6.1, 6.2): nothing has happened, team `c.receiver` receives the pull.
* **Switchable layer `AfterGoal`** (DEC-019, extended): as P4's, plus `pointStarts` (4.5.1) and
  `substitute _` (5.3) are admitted after a goal.
-/

namespace UltimateLEAN.Play.P5

open Calls (CallsSlice CallsView CallOutcome PlayStatus)
open Possession (PosOut)
open P4 (Env4Slice Env4Evt env₀)

abbrev E5 := P4.E4

/-- The composite state (P4's plus StartOfPlay's slice). -/
structure G5 where
  env : Env4Slice
  calls : CallsSlice
  sop : Start.Slice
  pos : Possession.Slice
  loc : Field.Loc.Slice
  score : Field.Score.Slice
  stall : Stall.Slice
  deriving DecidableEq, Repr

/-- The projection onto the P4 harness (StartOfPlay's slice dropped). -/
def proj₄ (g : G5) : P4.G4 := ⟨g.env, g.calls, g.pos, g.loc, g.score, g.stall⟩

/-! ## Views -/

/-- 4.5's condition, projected (DEC-018). -/
def newPointDue (g : G5) : Bool := newPointDueOf g.score.goal

/-- 7.5.1's restart is pending ("as if a time-out had been called"). -/
def fsRestartPending (g : G5) : Bool := g.sop.fs == .restartAsTO

def cview (g : G5) : CallsView :=
  { P4.cview (proj₄ g) with
    checkPendingElsewhere := (P4.cview (proj₄ g)).checkPendingElsewhere || fsRestartPending g,
    newPointDue := newPointDue g }

def spview (g : G5) : Start.View :=
  { disc := g.pos.disc, offence := g.pos.offence, pivotReq := g.pos.pivotReq,
    goal := g.score.goal, newPointDue := newPointDue g }

def sview (g : G5) : Stall.View :=
  { P4.sview (proj₄ g) with
    otherStoppage := (P4.sview (proj₄ g)).otherStoppage || fsRestartPending g,
    newPointDue := newPointDue g, fsAwaitPivot := g.sop.fs == .awaitPivot,
    fsRestart := fsRestartPending g }

def pview (g : G5) : Possession.View :=
  { P4.pview (proj₄ g) with newPointDue := newPointDue g, scorer := g.score.goal }

def lview (g : G5) : Field.Loc.View := { P4.lview (proj₄ g) with newPointDue := newPointDue g }

def scview (g : G5) : Field.Score.View :=
  { disc := g.pos.disc, offence := g.pos.offence, newPointDue := newPointDue g }

/-! ## The stand-in contract (P4's rows plus `pointStarts`; no rules) -/

def envCands (g : G5) (e : E5) (oc : CallOutcome) : List (Env4Slice × Bool) :=
  match e with
  | .inl .pointStarts => if newPointDue g then [(env₀, false)] else [(g.env, false)]
  | _ => P4.envCands (proj₄ g) e oc

/-! ## The pipeline -/

abbrev IS0 := Unit × CallOutcome
abbrev IE := IS0 × Unit
abbrev IP := IE × Bool
abbrev IL := IP × PosOut
abbrev ISc := IL × Unit
abbrev IK := ISc × Unit

def callsRel : Rel G5 E5 Unit CallsSlice CallOutcome := fun m g e _ s o c =>
  match e with
  | .inl e => Calls.stage.Step m (cview g, g.calls) e () s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.calls ∧ o = .quiet ∧ c = false

def startRel : Rel G5 E5 IS0 Start.Slice Unit := fun m g e i s o c =>
  match e with
  | .inl e => Start.stage.Step m (spview g, g.sop) e i.2 s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.sop ∧ c = false

def envRel : Rel G5 E5 IE Env4Slice Bool := fun _ g e i s o c =>
  (s, o) ∈ envCands g e i.1.2 ∧ c = false

def posRel : Rel G5 E5 IP Possession.Slice PosOut := fun m g e i s o c =>
  match e with
  | .inl e => Possession.stage.Step m (pview g, g.pos) e i.1.1.2 s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.pos ∧ o = quiet ∧ c = false

def locIn (i : IL) : Field.Loc.Input := (i.1.1.1.2, i.2)

def locRel : Rel G5 E5 IL Field.Loc.Slice Unit := fun m g e i s o c =>
  match e with
  | .inl e => Field.Loc.stage.Step m (lview g, g.loc) e (locIn i) s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.loc ∧ c = false

def scoreRel : Rel G5 E5 ISc Field.Score.Slice Unit := fun m g e i s o c =>
  match e with
  | .inl e => Field.Score.stage.Step m (scview g, g.score) e (locIn i.1) s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.score ∧ c = false

def stallIn (i : IK) : Stall.Input :=
  (((), i.1.1.1.1.1.2), ⟨i.1.1.2.turnover, i.1.1.1.2⟩)

def stallRel : Rel G5 E5 IK Stall.Slice Unit := fun m g e i s o c =>
  match e with
  | .inl e => Stall.stage.Step m (sview g, g.stall) e (stallIn i) s o c
  | .inr _ => m.alphabetOn = true ∧ s = g.stall ∧ c = false

abbrev Slices :=
  CallsSlice × (Start.Slice × (Env4Slice × (Possession.Slice × (Field.Loc.Slice ×
    (Field.Score.Slice × Stall.Slice)))))
abbrev Outs := CallOutcome × (Unit × (Bool × (PosOut × (Unit × (Unit × Unit)))))

def pipeline : Rel G5 E5 Unit Slices Outs :=
  seq callsRel (seq startRel (seq envRel (seq posRel (seq locRel (seq scoreRel stallRel)))))

def pack (t : Slices) : G5 :=
  ⟨t.2.2.1, t.1, t.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩

/-! ## The `AfterGoal` layer (DEC-019, extended with 4.5.1 and 5.3) -/

def afterGoalAdmits (e : E5) : Bool :=
  P4.afterGoalAdmits e ||
  match e with
  | .inl .pointStarts | .inl (.substitute _ _) => true
  | _ => false

def Step5 (ag : Bool) (m : FrameMode) (g : G5) (e : E5) (g' : G5) : Prop :=
  (ag = true → g.score.goal.isSome = true → afterGoalAdmits e = true) ∧ Step pipeline pack m g e g'

theorem afterGoal_mono {m : FrameMode} {g g' : G5} {e : E5} (h : Step5 true m g e g') :
    Step5 false m g e g' := ⟨fun h1 _ => absurd h1 (by decide), h.2⟩

/-- **QP5-afterGoal** (§4.6; META, provisional DEC-019): a play event after a goal and before
`pointStarts`. Decidable; the masked P4 entries are triaged by it. -/
def qp5AfterGoal (g : G5) (e : E5) : Bool := g.score.goal.isSome && !afterGoalAdmits e

/-! ## The global start (§4.5) -/

/-- **`start₅ c`**: the start of the game, after the initial choice `c` (6.1, 6.2). 4.4 "The
first point of each half starts when the half starts." -/
def start₅ (c : InitialChoice) : G5 :=
  { env := env₀, calls := Calls.init, sop := Start.init,
    pos := Possession.posStart₅ c.receiver, loc := Field.Loc.empty, score := ⟨none⟩,
    stall := Stall.init }

/-- `P5.start` (the COVERAGE name for 4.4): the global start. -/
abbrev start (c : InitialChoice) : G5 := start₅ c

/-- The two starts that matter to the model (the end zone is only in the absolute shadow). -/
def startA : G5 := start₅ ⟨.A, .e1⟩
def startB : G5 := start₅ ⟨.B, .e1⟩

theorem start₅_eq (c : InitialChoice) : start₅ c = start₅ ⟨c.receiver, .e1⟩ := rfl

def Reach5 (ag : Bool) (m : FrameMode) (g : G5) : Prop :=
  ∃ c, Reachable (Step5 ag m) (start₅ c) g

/-! ## Executable relation -/

def callsC (m : FrameMode) (g : G5) : E5 → List (CallsSlice × CallOutcome × Bool)
  | .inl e => Calls.candidates m (cview g, g.calls) e
  | .inr _ => if m.alphabetOn then [(g.calls, .quiet, false)] else []

def startC (m : FrameMode) (g : G5) (e : E5) (oc : CallOutcome) :
    List (Start.Slice × Unit × Bool) :=
  match e with
  | .inl e => Start.candidates m (spview g, g.sop) e oc
  | .inr _ => if m.alphabetOn then [(g.sop, (), false)] else []

def posC (m : FrameMode) (g : G5) (e : E5) (oc : CallOutcome) :
    List (Possession.Slice × PosOut × Bool) :=
  match e with
  | .inl e => Possession.candidates m (pview g, g.pos) e oc
  | .inr _ => if m.alphabetOn then [(g.pos, quiet, false)] else []

def locC (m : FrameMode) (g : G5) (e : E5) (i : Field.Loc.Input) :
    List (Field.Loc.Slice × Unit × Bool) :=
  match e with
  | .inl e => Field.Loc.candidates m (lview g, g.loc) e i
  | .inr _ => if m.alphabetOn then [(g.loc, (), false)] else []

def scoreC (m : FrameMode) (g : G5) (e : E5) : List (Field.Score.Slice × Unit × Bool) :=
  match e with
  | .inl e => Field.Score.candidates m (scview g, g.score) e
  | .inr _ => if m.alphabetOn then [(g.score, (), false)] else []

def stallC (m : FrameMode) (g : G5) (e : E5) (i : Stall.Input) : List (Stall.Slice × Bool) :=
  match e with
  | .inl e => Stall.candidates m (sview g, g.stall) e i
  | .inr _ => if m.alphabetOn then [(g.stall, false)] else []

/-- All composite results (without the layer), with the flag "some Core clause fired". -/
def cands5C (m : FrameMode) (g : G5) (e : E5) : List (G5 × Bool) :=
  (callsC m g e).flatMap fun (cs, oc, c1) =>
    (startC m g e oc).flatMap fun (sp, _, c0) =>
      (envCands g e oc).flatMap fun (en, to) =>
        (posC m g e oc).flatMap fun (ps, po, c2) =>
          (locC m g e (oc, po)).flatMap fun (ls, _, c3) =>
            (scoreC m g e).flatMap fun (ss, _, c4) =>
              (stallC m g e (((), oc), ⟨po.turnover, to⟩)).map fun (st, c5) =>
                (⟨en, cs, sp, ps, ls, ss, st⟩, c1 || (c0 || (false || (c2 || (c3 || (c4 || c5))))))

def gate (ag : Bool) (g : G5) (e : E5) : Bool := !(ag && g.score.goal.isSome) || afterGoalAdmits e

def cands5 (ag : Bool) (m : FrameMode) (g : G5) (e : E5) : List G5 :=
  if gate ag g e then (cands5C m g e).map Prod.fst else []

theorem callsC_iff {m : FrameMode} {g : G5} {e : E5} {s : CallsSlice} {o : CallOutcome}
    {c : Bool} : callsRel m g e () s o c ↔ (s, o, c) ∈ callsC m g e := by
  cases e with
  | inl e => exact Calls.rules_iff
  | inr _ =>
    simp only [callsRel, callsC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem startC_iff {m : FrameMode} {g : G5} {e : E5} {i : IS0} {s : Start.Slice} {o : Unit}
    {c : Bool} : startRel m g e i s o c ↔ (s, o, c) ∈ startC m g e i.2 := by
  cases e with
  | inl e => exact Start.rules_iff
  | inr _ =>
    simp only [startRel, startC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem posC_iff {m : FrameMode} {g : G5} {e : E5} {i : IP} {s : Possession.Slice}
    {o : PosOut} {c : Bool} : posRel m g e i s o c ↔ (s, o, c) ∈ posC m g e i.1.1.2 := by
  cases e with
  | inl e => exact Possession.rules_iff
  | inr _ =>
    simp only [posRel, posC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem locC_iff {m : FrameMode} {g : G5} {e : E5} {i : IL} {s : Field.Loc.Slice} {o : Unit}
    {c : Bool} : locRel m g e i s o c ↔ (s, o, c) ∈ locC m g e (locIn i) := by
  cases e with
  | inl e => exact Field.Loc.rules_iff
  | inr _ =>
    simp only [locRel, locC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem scoreC_iff {m : FrameMode} {g : G5} {e : E5} {i : ISc} {s : Field.Score.Slice}
    {o : Unit} {c : Bool} : scoreRel m g e i s o c ↔ (s, o, c) ∈ scoreC m g e := by
  cases e with
  | inl e => exact Field.Score.rules_iff
  | inr _ =>
    simp only [scoreRel, scoreC]
    cases m <;> simp [FrameMode.alphabetOn]

theorem stallC_iff {m : FrameMode} {g : G5} {e : E5} {i : IK} {s : Stall.Slice} {o : Unit}
    {c : Bool} : stallRel m g e i s o c ↔ (s, c) ∈ stallC m g e (stallIn i) := by
  cases e with
  | inl e => exact Stall.rules_iff
  | inr _ =>
    simp only [stallRel, stallC]
    cases m <;> simp [FrameMode.alphabetOn]

set_option maxHeartbeats 4000000 in
/-- **`rules_iff` for the global model** (without the layer). -/
theorem step5C_iff {m : FrameMode} {g : G5} {e : E5} {g' : G5} {c : Bool} :
    StepC pipeline pack m g e g' c ↔ (g', c) ∈ cands5C m g e := by
  constructor
  · rintro ⟨⟨cs, sp, en, ps, ls, ss, st⟩, ⟨oc, u0, to, po, u1, u2, u3⟩, hp, hpk⟩
    obtain ⟨c1, c', h1, hrest, hc⟩ := hp
    obtain ⟨c0, c'', h0, hrest0, hc0⟩ := hrest
    obtain ⟨c2, c''', h2, hrest2, hc'⟩ := hrest0
    obtain ⟨c3, c'''', h3, hrest3, hc''⟩ := hrest2
    obtain ⟨c4, c''''', h4, hrest4, hc'''⟩ := hrest3
    obtain ⟨c5, c6, h5, h6, hc''''⟩ := hrest4
    obtain ⟨h2, hc2⟩ := h2
    have h1' := callsC_iff.1 h1
    have h0' := startC_iff.1 h0
    have h3' := posC_iff.1 h3
    have h4' := locC_iff.1 h4
    have h5' := scoreC_iff.1 h5
    have h6' := stallC_iff.1 h6
    simp only [cands5C, List.mem_flatMap, List.mem_map]
    refine ⟨(cs, oc, c1), h1', (sp, u0, c0), h0', (en, to), h2, (ps, po, c3), h3', (ls, u1, c4),
      h4', (ss, u2, c5), h5', (st, c6), h6', ?_⟩
    subst hpk hc hc0 hc' hc'' hc''' hc'''' hc2
    simp only [pack]
  · intro h
    simp only [cands5C, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨cs, oc, c1⟩, h1, ⟨sp, u0, c0⟩, h0, ⟨en, to⟩, h2, ⟨ps, po, c3⟩, h3, ⟨ls, u1, c4⟩, h4,
      ⟨ss, u2, c5⟩, h5, ⟨st, c6⟩, h6, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨(cs, sp, en, ps, ls, ss, st), (oc, u0, to, po, u1, u2, ()),
      ⟨c1, c0 || (false || (c3 || (c4 || (c5 || c6)))), ?_,
        ⟨c0, false || (c3 || (c4 || (c5 || c6))), ?_,
          ⟨false, c3 || (c4 || (c5 || c6)), ⟨h2, rfl⟩,
            ⟨c3, c4 || (c5 || c6), ?_, ⟨c4, c5 || c6, ?_, ⟨c5, c6, ?_, ?_, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
          rfl⟩, rfl⟩, rfl⟩
    · exact callsC_iff.2 h1
    · exact startC_iff.2 h0
    · exact posC_iff.2 h3
    · exact locC_iff.2 h4
    · exact scoreC_iff.2 h5
    · exact stallC_iff.2 h6

theorem step5_iff {ag : Bool} {m : FrameMode} {g : G5} {e : E5} {g' : G5} :
    Step5 ag m g e g' ↔ g' ∈ cands5 ag m g e := by
  unfold Step5 cands5 gate
  constructor
  · rintro ⟨hg, c, h⟩
    have : (!(ag && g.score.goal.isSome) || afterGoalAdmits e) = true := by
      cases ag <;> cases hgl : g.score.goal.isSome <;> simp_all
    rw [if_pos this]
    exact List.mem_map.2 ⟨(g', c), step5C_iff.1 h, rfl⟩
  · intro h
    split at h
    · obtain ⟨⟨g'', c⟩, hm, rfl⟩ := List.mem_map.1 h
      refine ⟨fun h1 h2 => ?_, c, step5C_iff.2 hm⟩
      simp_all
    · simp at h

/-! ## Explicit paths -/

def runPath5 (ag : Bool) (m : FrameMode) : G5 → List (E5 × Nat) → Option G5
  | g, [] => some g
  | g, (e, k) :: rest =>
    match (cands5 ag m g e)[k]? with
    | some g' => runPath5 ag m g' rest
    | none => none

theorem steps_of_run5 {ag : Bool} {m : FrameMode} {g t : G5} {path : List (E5 × Nat)}
    (h : runPath5 ag m g path = some t) : Steps (Step5 ag m) g (path.map Prod.fst) t := by
  induction path generalizing g with
  | nil => simp only [runPath5, Option.some.injEq] at h; subst h; exact .nil
  | cons x rest ih =>
    obtain ⟨e, k⟩ := x
    simp only [runPath5] at h
    split at h
    · rename_i g' hg'
      exact .cons (step5_iff.2 (List.mem_of_getElem? hg')) (ih h)
    · cases h

theorem reach_of_run5 {ag : Bool} {m : FrameMode} {t : G5} (c : InitialChoice)
    (path : List (E5 × Nat)) (h : runPath5 ag m (start₅ c) path = some t) : Reach5 ag m t :=
  ⟨c, reachable_of_steps .start (steps_of_run5 h)⟩

theorem reach5_mono {m : FrameMode} {g : G5} (h : Reach5 true m g) : Reach5 false m g := by
  obtain ⟨c, h⟩ := h
  refine ⟨c, ?_⟩
  induction h with
  | start => exact .start
  | step _ hs ih => exact .step ih (afterGoal_mono hs)

abbrev ev (e : Event) (k : Nat := 0) : E5 × Nat := (.inl e, k)

/-- A path run from the start with receiver `r`, layer on, mode `full`. -/
def witFrom (g₀ : G5) (p : List (E5 × Nat)) : G5 := (runPath5 true .full g₀ p).getD g₀

theorem reach_wit (c : InitialChoice) {p : List (E5 × Nat)}
    (h : (runPath5 true .full (start₅ c) p).isSome = true) :
    Reach5 true .full (witFrom (start₅ c) p) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  have : witFrom (start₅ c) p = t := by simp [witFrom, ht]
  rw [this]
  exact reach_of_run5 c p ht

/-! ## Totality under `full` (layer off) -/

theorem total5_full (g : G5) (e : E5) : ∃ g', Step5 false .full g e g' := by
  have hc : ∃ x, x ∈ callsC .full g e := by
    cases e with
    | inl e =>
      obtain ⟨s, o, c, h⟩ := Calls.total_full (cview g, g.calls) e () trivial
      exact ⟨_, Calls.rules_iff.1 h⟩
    | inr _ => exact ⟨_, List.mem_singleton_self _⟩
  obtain ⟨⟨cs, oc, c1⟩, h1⟩ := hc
  have h0 : ∃ x, x ∈ startC .full g e oc := by
    cases e with
    | inl e =>
      obtain ⟨s, o, c, h⟩ := Start.total_full (spview g, g.sop) e oc trivial
      exact ⟨_, Start.rules_iff.1 h⟩
    | inr _ => exact ⟨_, List.mem_singleton_self _⟩
  obtain ⟨⟨sp, u0, c0⟩, h0⟩ := h0
  have he : ∃ x, x ∈ envCands g e oc := by
    unfold envCands P4.envCands
    split <;> (try split) <;> (try split) <;> (try split) <;> exact ⟨_, List.mem_cons_self⟩
  obtain ⟨⟨en, to⟩, h2⟩ := he
  have hp : ∃ x, x ∈ posC .full g e oc := by
    cases e with
    | inl e =>
      obtain ⟨s, o, c, h⟩ := Possession.total_full (pview g, g.pos) e oc trivial
      exact ⟨_, Possession.rules_iff.1 h⟩
    | inr _ => exact ⟨_, List.mem_singleton_self _⟩
  obtain ⟨⟨ps, po, c3⟩, h3⟩ := hp
  have hl : ∃ x, x ∈ locC .full g e (oc, po) := by
    cases e with
    | inl e =>
      obtain ⟨s, o, c, h⟩ := Field.Loc.total_full (lview g, g.loc) e (oc, po) trivial
      exact ⟨_, Field.Loc.rules_iff.1 h⟩
    | inr _ => exact ⟨_, List.mem_singleton_self _⟩
  obtain ⟨⟨ls, u1, c4⟩, h4⟩ := hl
  have hs : ∃ x, x ∈ scoreC .full g e := by
    cases e with
    | inl e =>
      obtain ⟨s, o, c, h⟩ := Field.Score.total_full (scview g, g.score) e (oc, po) trivial
      exact ⟨_, Field.Score.rules_iff.1 h⟩
    | inr _ => exact ⟨_, List.mem_singleton_self _⟩
  obtain ⟨⟨ss, u2, c5⟩, h5⟩ := hs
  have hk : ∃ x, x ∈ stallC .full g e (((), oc), ⟨po.turnover, to⟩) := by
    cases e with
    | inl e =>
      obtain ⟨s, o, c, h⟩ := Stall.total_full (sview g, g.stall) e (((), oc), ⟨po.turnover, to⟩)
        trivial
      exact ⟨_, Stall.rules_iff.1 h⟩
    | inr _ => exact ⟨_, List.mem_singleton_self _⟩
  obtain ⟨⟨st, c6⟩, h6⟩ := hk
  refine ⟨⟨en, cs, sp, ps, ls, ss, st⟩, step5_iff.2 ?_⟩
  simp only [cands5, gate, Bool.false_and, Bool.not_false, Bool.true_or, if_true]
  refine List.mem_map.2 ⟨(_, c1 || (c0 || (false || (c3 || (c4 || (c5 || c6)))))), ?_, rfl⟩
  simp only [cands5C, List.mem_flatMap, List.mem_map]
  exact ⟨_, h1, _, h0, _, h2, _, h3, _, h4, _, h5, _, h6, rfl⟩


/-! ## `newPoint_sync` (GSP-2, DEC-014) -/

/-- **`newPoint_sync`**: on every pre-state and event, the six `r_4_5` guards (Calls,
StartOfPlay, Possession, FieldLoc, Score, StallCount) on the views projected from that state are
equal: either every module starts the new point or none does. -/
theorem newPoint_sync (g : G5) (e : Event) :
    (Calls.fire_r_4_5 (cview g) g.calls e).isSome = Start.g_r_4_5 (spview g) e ∧
    Start.g_r_4_5 (spview g) e = Possession.g_r_4_5 (pview g) e ∧
    Start.g_r_4_5 (spview g) e = Field.Loc.g_r_4_5 (lview g) e ∧
    Start.g_r_4_5 (spview g) e = Field.Score.g_r_4_5 (scview g) e ∧
    Start.g_r_4_5 (spview g) e = Stall.g_r_4_5 (sview g) e := by
  cases e <;>
    simp [Calls.fire_r_4_5, Calls.guardIf, Start.g_r_4_5, Possession.g_r_4_5, Field.Loc.g_r_4_5,
      Field.Score.g_r_4_5, Stall.g_r_4_5, cview, spview, pview, lview, scview, sview, newPointDue,
      newPointDueOf, gameGoesOn]
  split <;> simp_all

/-- **`newPoint_goal`** (`newPoint_sync`, the Score half): Score's `r_4_5` result on
`pointStarts` clears the recorded goal (`goal := none`), so a goal state is left only by the new
point. -/
theorem newPoint_goal {g : G5} {i : Field.Score.Input} {s' : Field.Score.Slice}
    (h : Field.Score.Core .r_4_5 (scview g) g.score .pointStarts i s') : s'.goal = none := by
  cases h; rfl

/-- Every module's `r_4_5` guard holds on `pointStarts` exactly when `newPointDue` holds. -/
theorem newPoint_iff (g : G5) : Start.g_r_4_5 (spview g) .pointStarts = newPointDue g := rfl


/-! ## `fs_sync` (GSP-3, DEC-014) -/

theorem pivotDone_agree (g : G5) : Stall.pivotDone (sview g) = Start.pivotDone (spview g) := by
  simp only [Stall.pivotDone, Start.pivotDone, sview, spview, P4.sview, proj₄]
  cases g.pos.disc with
  | caught c f => cases c <;> cases g.pos.pivotReq <;> rfl
  | _ => cases g.pos.pivotReq <;> rfl

/-- **`fs_sync` (a)**: StallCount's 7.5.1 snapshot (`SC.r_7_5_1`) fires exactly when StartOfPlay's
resolution clause fires with the pivot already established (`fs := restartAsTO`), or
StartOfPlay's pivot clause fires (`awaitPivot → restartAsTO`). Both read the same Calls outcome
(the StallCount input carries it) and views projected from the same pre-state. -/
theorem fs_sync_a (g : G5) (e : Event) (i : Stall.Input) :
    Stall.g_r_7_5_1 (sview g) e i =
      ((Start.g_r_7_5_1_res e i.1.2 && Start.pivotDone (spview g)) ||
        Start.g_r_7_5_1_pivot g.sop e) := by
  rw [← pivotDone_agree]
  cases e <;>
    simp [Stall.g_r_7_5_1, Start.g_r_7_5_1_res, Start.g_r_7_5_1_pivot, Stall.fsAccepted,
      Start.fsAccepted, sview]
  all_goals (try (rename_i r; cases r <;> simp [Stall.fsAccepted, Start.fsAccepted]))
  all_goals (try (split <;> simp_all))

/-- **`fs_sync` (b), one direction**: when StallCount's 7.5.1 restart (`SC.r_7_5_1_check`) fires,
StartOfPlay's restart clause fires on the same step. The converse fails: StallCount's guard also
needs 20.3.6's restart value (`res751 … isSome`), which is `none` when the snapshot's count has
no number (`restartAt _`, K9 = GAP-003's 7.5.1 instance); see `fs_sync_b_converse_fails`. -/
theorem fs_sync_b (g : G5) (e : Event) (i : Stall.Input)
    (h : Stall.g_r_7_5_1_check (sview g) g.stall e i = true) :
    Start.g_r_7_5_1_restart g.sop e i.1.2 = true := by
  cases e <;>
    simp_all [Stall.g_r_7_5_1_check, Start.g_r_7_5_1_restart, Stall.checkedInB, Start.checkedInB,
      sview, fsRestartPending]
  split at h <;> simp_all

/-! ## `meaningless_agree` (§4.1) -/

/-- The harness-level Meaningless test for `pointStarts`. -/
def meaninglessG (g : G5) (e : E5) : Bool :=
  match e with
  | .inl e => meaninglessPointStarts (newPointDue g) e
  | .inr _ => false

/-- **`meaningless_agree`**: the module Meaningless tests for `pointStarts` (Calls, StartOfPlay,
Possession, StallCount) and the harness test coincide on projected views. -/
theorem meaningless_agree (g : G5) :
    meaninglessG g (.inl .pointStarts) = Calls.meaninglessB (cview g) g.calls .pointStarts ∧
    meaninglessG g (.inl .pointStarts) = Start.meaninglessB (spview g) .pointStarts ∧
    meaninglessG g (.inl .pointStarts) =
      Possession.meaninglessB g.pos .pointStarts (pview g).newPointDue ∧
    meaninglessG g (.inl .pointStarts) = Field.Loc.meaninglessB (lview g) g.loc .pointStarts ∧
    ∀ i, meaninglessG g (.inl .pointStarts) = Stall.meaninglessB (sview g) g.stall .pointStarts i := by
  simp [meaninglessG, meaninglessPointStarts, Calls.meaninglessB, Start.meaninglessB,
    Possession.meaninglessB, Field.Loc.meaninglessB, Stall.meaninglessB, cview, spview, pview,
    lview, sview]

end UltimateLEAN.Play.P5
