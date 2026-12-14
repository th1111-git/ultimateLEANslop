import UltimateLEAN.Play.P5Prefix
import UltimateLEAN.Play.StopEnv

/-!
# The P6 harness: the global model with the real Stoppages module (proposal P6 §4.4, §5.2)

Pipeline: `seq Calls (seq Start (seq Stop (seq Possession (seq FieldLoc (seq Score Stall)))))`
over `G6` and the events `Event` (no stand-in, no `Env4Evt`).

* Views (§3.2): Calls' `checkPendingElsewhere := pos.checkRequired ∨ fs = restartAsTO ∨
  stop.phase ∈ {after, stopped20_4}` (10.1 "at the completion of a time-out"); Possession's
  `otherStoppage := stop.phase ∈ {running, after, stopped20_4}` (8.1.3 "any other stoppage") and
  `injuredHolder`, `techAfter`, `techPending`; StallCount's `otherStoppage` (also
  `checkRequired` and `fs = restartAsTO`), `injuryChargedTO := inj.status = charged`,
  `markerSwitchedInTO := stop.markerSwitched`, and its input `timeOutAvailable := granted`.
  `proj₅env : G6 → P5.G5` maps Stoppages' slice to the stand-in `Env4Slice`; the other views are
  P5's on that projection.
* **Switchable layer `TOAccounting`** (DEC-026, default on; never Core, never an Assume or
  Meaningless predicate): a post-stage transform of Stoppages' result. On a step where Stoppages'
  Core fires on `timeOut r` and the guard of `r_20_2` or `r_20_3` holds, the caller's team (20.2:
  `team(r)`; 20.3: the offence) loses one time-out **when it has one** (`toAcc`). At 0 it adds
  nothing. `toAccounting_mono`: only `toLeftA` / `toLeftB` differ.
* **`AfterGoal`** (DEC-019): P5's set unchanged; the new events are not admitted after a goal.
* `start₆ c n`: `start₅ c` with `Stop.init n` (both teams `n` time-outs, DEC-033).
-/

namespace UltimateLEAN.Play.P6

open Calls (CallsSlice CallsView CallOutcome PlayStatus)
open Possession (PosOut)
open P4 (Env4Slice)

/-- The composite state (P5's with Stoppages' slice instead of the stand-in). -/
structure G6 where
  calls : CallsSlice
  sop : Start.Slice
  stop : Stop.Slice
  pos : Possession.Slice
  loc : Field.Loc.Slice
  score : Field.Score.Slice
  stall : Stall.Slice
  deriving DecidableEq, Repr

/-! ## Views -/

/-- Stoppages' slice as the P2–P5 stand-in saw it (§3.2). -/
def envOf (s : Stop.Slice) : Env4Slice :=
  { otherStoppage := Stop.phaseStops s,
    injuryChargedTO := s.inj.any (·.status == .charged),
    markerSwitchedInTO := s.markerSwitched }

/-- The projection onto the P5 harness (`proj₅env`). -/
def proj₅env (g : G6) : P5.G5 := ⟨envOf g.stop, g.calls, g.sop, g.pos, g.loc, g.score, g.stall⟩

def newPointDue (g : G6) : Bool := P5.newPointDueOf g.score.goal
def fsRestartPending (g : G6) : Bool := g.sop.fs == .restartAsTO

def spview (g : G6) : Start.View := P5.spview (proj₅env g)

def sview (g : G6) : Stall.View := P5.sview (proj₅env g)

/-- Calls' view. P6 touch (DEC-036): `live` is the shared 8.2 `Play.live` on StallCount's view of
the **pre-state** (as Stoppages' `live`), so no module reads another's same-event output through it
(`seq_swap` and the sync lemmas are unaffected). -/
def cview (g : G6) : CallsView :=
  { P5.cview (proj₅env g) with
    checkPendingElsewhere := g.pos.checkRequired || fsRestartPending g ||
      (g.stop.phase == .after || g.stop.phase == .stopped20_4),
    live := live (sview g) }

/-- 19.1.4's "If the injured player had established possession of the disc": the record is an
injury of a player of the team in possession who held the disc at the call. -/
def injuredHolder (s : Stop.Slice) (off : Team) : Bool :=
  match s.inj with
  | some q => q.thrower && q.team == off &&
      match q.kind with
      | .injury _ => true
      | .wound => false
  | none => false

def stview (g : G6) : Stop.View :=
  { callsStatus := g.calls.status, slotKind := g.calls.slot.map (·.kind),
    disc := g.pos.disc.view, offence := g.pos.offence, checkRequired := g.pos.checkRequired,
    readyBoth := g.sop.readyO && g.sop.readyD, fsRestart := fsRestartPending g,
    goal := g.score.goal.isSome, live := live (sview g), newPointDue := newPointDue g }

def pview (g : G6) : Possession.View :=
  { P5.pview (proj₅env g) with
    injuredHolder := injuredHolder g.stop g.pos.offence, techAfter := g.stop.techAfter,
    techPending := Stop.techPending (stview g) }

def lview (g : G6) : Field.Loc.View := P5.lview (proj₅env g)
def scview (g : G6) : Field.Score.View := P5.scview (proj₅env g)

/-! ## The `TOAccounting` layer (DEC-026) -/

/-- The time-out call is one of 20.2 / 20.3 (their guards hold on the pre-state). -/
def accountable (v : Stop.View) (e : Event) : Bool := Stop.g_r_20_2 v e || Stop.g_r_20_3 v e

/-- The caller's team. -/
def callerTeam (v : Stop.View) : Event → Option Team
  | .timeOut r => some (v.teamOf r)
  | _ => none

/-- **`toAcc`**: with the layer on (`ta`), on a Core step (`c`) of an accountable time-out call,
the caller's team loses one time-out when it has one. -/
def toAcc (ta : Bool) (v : Stop.View) (e : Event) (c : Bool) (s : Stop.Slice) : Stop.Slice :=
  if ta && c && accountable v e then
    match callerTeam v e with
    | some t => (s.charge? t).getD s
    | none => s
  else s

/-! ## The pipeline -/

abbrev IS0 := Unit × CallOutcome
abbrev IST := IS0 × Unit
abbrev IP := IST × Bool
abbrev IL := IP × PosOut
abbrev ISc := IL × Unit
abbrev IK := ISc × Unit

def callsRel : Rel G6 Event Unit CallsSlice CallOutcome := fun m g e _ s o c =>
  Calls.stage.Step m (cview g, g.calls) e () s o c

def startRel : Rel G6 Event IS0 Start.Slice Unit := fun m g e i s o c =>
  Start.stage.Step m (spview g, g.sop) e i.2 s o c

/-- Stoppages, with the `TOAccounting` transform (`ta`). -/
def stopRel (ta : Bool) : Rel G6 Event IST Stop.Slice Bool := fun m g e i s o c =>
  ∃ s0, Stop.stage.Step m (stview g, g.stop) e i.1.2 s0 o c ∧ s = toAcc ta (stview g) e c s0

def posRel : Rel G6 Event IP Possession.Slice PosOut := fun m g e i s o c =>
  Possession.stage.Step m (pview g, g.pos) e i.1.1.2 s o c

def locIn (i : IL) : Field.Loc.Input := (i.1.1.1.2, i.2)

def locRel : Rel G6 Event IL Field.Loc.Slice Unit := fun m g e i s o c =>
  Field.Loc.stage.Step m (lview g, g.loc) e (locIn i) s o c

def scoreRel : Rel G6 Event ISc Field.Score.Slice Unit := fun m g e i s o c =>
  Field.Score.stage.Step m (scview g, g.score) e (locIn i.1) s o c

/-- StallCount's input: Calls' outcome, Possession's turnover signal and Stoppages' `granted`
(the stand-in's `timeOutAvailable`, name kept; meaning "a 20.3 time-out begins"). -/
def stallIn (i : IK) : Stall.Input :=
  (((), i.1.1.1.1.1.2), ⟨i.1.1.2.turnover, i.1.1.1.2⟩)

def stallRel : Rel G6 Event IK Stall.Slice Unit := fun m g e i s o c =>
  Stall.stage.Step m (sview g, g.stall) e (stallIn i) s o c

abbrev Slices :=
  CallsSlice × (Start.Slice × (Stop.Slice × (Possession.Slice × (Field.Loc.Slice ×
    (Field.Score.Slice × Stall.Slice)))))
abbrev Outs := CallOutcome × (Unit × (Bool × (PosOut × (Unit × (Unit × Unit)))))

def pipeline (ta : Bool) : Rel G6 Event Unit Slices Outs :=
  seq callsRel (seq startRel (seq (stopRel ta) (seq posRel (seq locRel (seq scoreRel stallRel)))))

def pack (t : Slices) : G6 :=
  ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2⟩

/-! ## `AfterGoal` (DEC-019) and the global step -/

/-- P5's set (P4's, `pointStarts`, `substitute _ _`); the P6 events are not admitted. -/
def afterGoalAdmits (e : Event) : Bool := P5.afterGoalAdmits (.inl e)

def Step6 (ag ta : Bool) (m : FrameMode) (g : G6) (e : Event) (g' : G6) : Prop :=
  (ag = true → g.score.goal.isSome = true → afterGoalAdmits e = true) ∧
    Step (pipeline ta) pack m g e g'

theorem afterGoal_mono {ta : Bool} {m : FrameMode} {g g' : G6} {e : Event}
    (h : Step6 true ta m g e g') : Step6 false ta m g e g' :=
  ⟨fun h1 _ => absurd h1 (by decide), h.2⟩

/-! ## The global start -/

/-- **`start₆ c n`**: the start of the game after the initial choice `c`, both teams with `n`
time-outs (Q1, DEC-033). -/
def start₆ (c : P5.InitialChoice) (n : Fin 3) : G6 :=
  { calls := Calls.init, sop := Start.init, stop := Stop.init n,
    pos := Possession.posStart₅ c.receiver, loc := Field.Loc.empty, score := ⟨none⟩,
    stall := Stall.init }

/-- `start₆` projects to `start₅` (the stand-in's facts are all false at the start). -/
theorem start₆_proj (c : P5.InitialChoice) (n : Fin 3) : proj₅env (start₆ c n) = P5.start₅ c := rfl

def Reach6 (ag ta : Bool) (m : FrameMode) (n : Fin 3) (g : G6) : Prop :=
  ∃ c, Reachable (Step6 ag ta m) (start₆ c n) g

/-! ## Executable relation -/

def callsC (m : FrameMode) (g : G6) (e : Event) : List (CallsSlice × CallOutcome × Bool) :=
  Calls.candidates m (cview g, g.calls) e

def startC (m : FrameMode) (g : G6) (e : Event) (oc : CallOutcome) :
    List (Start.Slice × Unit × Bool) :=
  Start.candidates m (spview g, g.sop) e oc

def stopC (ta : Bool) (m : FrameMode) (g : G6) (e : Event) (oc : CallOutcome) :
    List (Stop.Slice × Bool × Bool) :=
  (Stop.candidates m (stview g, g.stop) e oc).map fun (s, o, c) => (toAcc ta (stview g) e c s, o, c)

def posC (m : FrameMode) (g : G6) (e : Event) (oc : CallOutcome) :
    List (Possession.Slice × PosOut × Bool) :=
  Possession.candidates m (pview g, g.pos) e oc

def locC (m : FrameMode) (g : G6) (e : Event) (i : Field.Loc.Input) :
    List (Field.Loc.Slice × Unit × Bool) :=
  Field.Loc.candidates m (lview g, g.loc) e i

def scoreC (m : FrameMode) (g : G6) (e : Event) : List (Field.Score.Slice × Unit × Bool) :=
  Field.Score.candidates m (scview g, g.score) e

def stallC (m : FrameMode) (g : G6) (e : Event) (i : Stall.Input) : List (Stall.Slice × Bool) :=
  Stall.candidates m (sview g, g.stall) e i

/-- All composite results, with the flag "some Core clause fired". -/
def cands6C (ta : Bool) (m : FrameMode) (g : G6) (e : Event) : List (G6 × Bool) :=
  (callsC m g e).flatMap fun (cs, oc, c1) =>
    (startC m g e oc).flatMap fun (sp, _, c0) =>
      (stopC ta m g e oc).flatMap fun (st, gr, c2) =>
        (posC m g e oc).flatMap fun (ps, po, c3) =>
          (locC m g e (oc, po)).flatMap fun (ls, _, c4) =>
            (scoreC m g e).flatMap fun (ss, _, c5) =>
              (stallC m g e (((), oc), ⟨po.turnover, gr⟩)).map fun (sk, c6) =>
                (⟨cs, sp, st, ps, ls, ss, sk⟩, c1 || (c0 || (c2 || (c3 || (c4 || (c5 || c6))))))

def gate (ag : Bool) (g : G6) (e : Event) : Bool := !(ag && g.score.goal.isSome) || afterGoalAdmits e

def cands6 (ag ta : Bool) (m : FrameMode) (g : G6) (e : Event) : List G6 :=
  if gate ag g e then (cands6C ta m g e).map Prod.fst else []

theorem stopC_iff {ta : Bool} {m : FrameMode} {g : G6} {e : Event} {i : IST} {s : Stop.Slice}
    {o : Bool} {c : Bool} : stopRel ta m g e i s o c ↔ (s, o, c) ∈ stopC ta m g e i.1.2 := by
  simp only [stopRel, stopC, List.mem_map]
  constructor
  · rintro ⟨s0, h, rfl⟩
    exact ⟨(s0, o, c), Stop.rules_iff.1 h, rfl⟩
  · rintro ⟨⟨s0, o0, c0⟩, h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨s0, Stop.rules_iff.2 h, rfl⟩

set_option maxHeartbeats 4000000 in
/-- **`rules_iff` for the global model** (without the `AfterGoal` gate). -/
theorem step6C_iff {ta : Bool} {m : FrameMode} {g : G6} {e : Event} {g' : G6} {c : Bool} :
    StepC (pipeline ta) pack m g e g' c ↔ (g', c) ∈ cands6C ta m g e := by
  constructor
  · rintro ⟨⟨cs, sp, st, ps, ls, ss, sk⟩, ⟨oc, u0, gr, po, u1, u2, u3⟩, hp, hpk⟩
    obtain ⟨c1, c', h1, hrest, hc⟩ := hp
    obtain ⟨c0, c'', h0, hrest0, hc0⟩ := hrest
    obtain ⟨c2, c''', h2, hrest2, hc'⟩ := hrest0
    obtain ⟨c3, c'''', h3, hrest3, hc''⟩ := hrest2
    obtain ⟨c4, c''''', h4, hrest4, hc'''⟩ := hrest3
    obtain ⟨c5, c6, h5, h6, hc''''⟩ := hrest4
    have h1' : (cs, oc, c1) ∈ callsC m g e := Calls.rules_iff.1 h1
    have h0' : (sp, u0, c0) ∈ startC m g e oc := Start.rules_iff.1 h0
    have h2' := stopC_iff.1 h2
    have h3' : (ps, po, c3) ∈ posC m g e oc := Possession.rules_iff.1 h3
    have h4' : (ls, u1, c4) ∈ locC m g e (oc, po) := Field.Loc.rules_iff.1 h4
    have h5' : (ss, u2, c5) ∈ scoreC m g e := Field.Score.rules_iff.1 h5
    have h6' : (sk, c6) ∈ stallC m g e (((), oc), ⟨po.turnover, gr⟩) := Stall.rules_iff.1 h6
    simp only [cands6C, List.mem_flatMap, List.mem_map]
    refine ⟨(cs, oc, c1), h1', (sp, u0, c0), h0', (st, gr, c2), h2', (ps, po, c3), h3',
      (ls, u1, c4), h4', (ss, u2, c5), h5', (sk, c6), h6', ?_⟩
    subst hpk hc hc0 hc' hc'' hc''' hc''''
    simp only [pack]
  · intro h
    simp only [cands6C, List.mem_flatMap, List.mem_map] at h
    obtain ⟨⟨cs, oc, c1⟩, h1, ⟨sp, u0, c0⟩, h0, ⟨st, gr, c2⟩, h2, ⟨ps, po, c3⟩, h3,
      ⟨ls, u1, c4⟩, h4, ⟨ss, u2, c5⟩, h5, ⟨sk, c6⟩, h6, he⟩ := h
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨(cs, sp, st, ps, ls, ss, sk), (oc, u0, gr, po, u1, u2, ()),
      ⟨c1, c0 || (c2 || (c3 || (c4 || (c5 || c6)))), Calls.rules_iff.2 h1,
        ⟨c0, c2 || (c3 || (c4 || (c5 || c6))), Start.rules_iff.2 h0,
          ⟨c2, c3 || (c4 || (c5 || c6)), stopC_iff.2 h2,
            ⟨c3, c4 || (c5 || c6), Possession.rules_iff.2 h3,
              ⟨c4, c5 || c6, Field.Loc.rules_iff.2 h4,
                ⟨c5, c6, Field.Score.rules_iff.2 h5, Stall.rules_iff.2 h6, rfl⟩, rfl⟩, rfl⟩,
            rfl⟩, rfl⟩, rfl⟩, rfl⟩

theorem step6_iff {ag ta : Bool} {m : FrameMode} {g : G6} {e : Event} {g' : G6} :
    Step6 ag ta m g e g' ↔ g' ∈ cands6 ag ta m g e := by
  unfold Step6 cands6 gate
  constructor
  · rintro ⟨hg, c, h⟩
    have : (!(ag && g.score.goal.isSome) || afterGoalAdmits e) = true := by
      cases ag <;> cases hgl : g.score.goal.isSome <;> simp_all
    rw [if_pos this]
    exact List.mem_map.2 ⟨(g', c), step6C_iff.1 h, rfl⟩
  · intro h
    split at h
    · obtain ⟨⟨g'', c⟩, hm, rfl⟩ := List.mem_map.1 h
      refine ⟨fun h1 h2 => ?_, c, step6C_iff.2 hm⟩
      simp_all
    · simp at h

/-! ## Explicit paths -/

def runPath6 (ag ta : Bool) (m : FrameMode) : G6 → List (Event × Nat) → Option G6
  | g, [] => some g
  | g, (e, k) :: rest =>
    match (cands6 ag ta m g e)[k]? with
    | some g' => runPath6 ag ta m g' rest
    | none => none

theorem steps_of_run6 {ag ta : Bool} {m : FrameMode} {g t : G6} {path : List (Event × Nat)}
    (h : runPath6 ag ta m g path = some t) : Steps (Step6 ag ta m) g (path.map Prod.fst) t := by
  induction path generalizing g with
  | nil => simp only [runPath6, Option.some.injEq] at h; subst h; exact .nil
  | cons x rest ih =>
    obtain ⟨e, k⟩ := x
    simp only [runPath6] at h
    split at h
    · rename_i g' hg'
      exact .cons (step6_iff.2 (List.mem_of_getElem? hg')) (ih h)
    · cases h

theorem reach_of_run6 {ag ta : Bool} {m : FrameMode} {n : Fin 3} {t : G6} (c : P5.InitialChoice)
    (path : List (Event × Nat)) (h : runPath6 ag ta m (start₆ c n) path = some t) :
    Reach6 ag ta m n t :=
  ⟨c, reachable_of_steps .start (steps_of_run6 h)⟩

theorem reach6_mono {ta : Bool} {m : FrameMode} {n : Fin 3} {g : G6} (h : Reach6 true ta m n g) :
    Reach6 false ta m n g := by
  obtain ⟨c, h⟩ := h
  refine ⟨c, ?_⟩
  induction h with
  | start => exact .start
  | step _ hs ih => exact .step ih (afterGoal_mono hs)

/-- A path event with the index of the alternative taken. -/
abbrev ev (e : Event) (k : Nat := 0) : Event × Nat := (e, k)

/-- `wit6 ag ta n r p`: the state the path `p` reaches from `start₆ ⟨r, e1⟩ n` (mode `full`). -/
def wit6 (ag ta : Bool) (n : Fin 3) (r : Team) (p : List (Event × Nat)) : G6 :=
  (runPath6 ag ta .full (start₆ ⟨r, .e1⟩ n) p).getD (start₆ ⟨r, .e1⟩ n)

theorem reach_wit6 {ag ta : Bool} {n : Fin 3} (r : Team) {p : List (Event × Nat)}
    (h : (runPath6 ag ta .full (start₆ ⟨r, .e1⟩ n) p).isSome = true) :
    Reach6 ag ta .full n (wit6 ag ta n r p) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  have : wit6 ag ta n r p = t := by simp [wit6, ht]
  rw [this]
  exact reach_of_run6 _ p ht

/-! ## Totality under `full` (both layers off) -/

theorem total6_full (ta : Bool) (g : G6) (e : Event) : ∃ g', Step6 false ta .full g e g' := by
  obtain ⟨cs, oc, c1, h1⟩ := Calls.total_full (cview g, g.calls) e () trivial
  obtain ⟨sp, u0, c0, h0⟩ := Start.total_full (spview g, g.sop) e oc trivial
  obtain ⟨st, gr, c2, h2⟩ := Stop.total_full (stview g, g.stop) e oc trivial
  obtain ⟨ps, po, c3, h3⟩ := Possession.total_full (pview g, g.pos) e oc trivial
  obtain ⟨ls, u1, c4, h4⟩ := Field.Loc.total_full (lview g, g.loc) e (oc, po) trivial
  obtain ⟨ss, u2, c5, h5⟩ := Field.Score.total_full (scview g, g.score) e (oc, po) trivial
  obtain ⟨sk, u3, c6, h6⟩ :=
    Stall.total_full (sview g, g.stall) e (((), oc), ⟨po.turnover, gr⟩) trivial
  refine ⟨_, fun h => absurd h (by decide), _,
    ⟨(cs, sp, toAcc ta (stview g) e c2 st, ps, ls, ss, sk), (oc, u0, gr, po, u1, u2, u3),
      ⟨c1, _, h1, ⟨c0, _, h0, ⟨c2, _, ⟨st, h2, rfl⟩, ⟨c3, _, h3, ⟨c4, _, h4,
        ⟨c5, c6, h5, h6, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩⟩

end UltimateLEAN.Play.P6
