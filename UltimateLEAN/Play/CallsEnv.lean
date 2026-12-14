import UltimateLEAN.Play.CallsStage

/-!
# The Calls environment: Assume, Meaningless, env-reachable slices (proposal §5, §7.2)

In P1 the view is a free environment: any view satisfying `Assume_Calls` may accompany any
event. `ReachableEnv m s` says the slice `s` is reachable from `init` under frame mode `m`
with such views. This over-approximates the slices reachable in the full model, so every
failure found here is a **candidate** (D7), never a gap, until it has a global witness.
-/

namespace UltimateLEAN.Play.Calls

/-! ## Assume_Calls (proposal §5) -/

/-- **`Assume_Calls`**, the physical preconditions, each owned by a later module:
* A-pass: `pass` → disc held (P3);
* A-poss: `possessionEstablished` → disc caught (P3);
* A-pick: `pickUp` → disc on the ground (P3), or `awarded` (P3 touch T-C2, DEC-004: "picked
  up, or is given to them");
* A-down: `discDown _` → disc in the air or caught (P3);
* A-goal: a goal scored → the disc is not in the air (P4);
* A-wf: the `againstThrower` flag agrees with the call type (P7). -/
def assumeB (v : CallsView) (e : Event) : Bool :=
  (!v.goalScored || !v.disc.isInAir) &&
  match e with
  | .pass => v.disc.isHeld
  | .possessionEstablished _ _ _ => v.disc.isCaught
  | .pickUp _ => v.disc.isOnGround || v.disc.isAwarded
  | .discDown _ => v.disc.isInAir || v.disc.isCaught
  | .call t _ a _ => t.wfAgainst a
  | _ => true

/-! ## Meaningless_Calls (proposal §5) -/

/-- **`Meaningless_Calls`**: inputs that presuppose a situation that does not exist. Reported
as their own class, never a gap: a `respond` with no pending call; a second `contest` of the
same call; `playOn` outside `awaitPlayOn`; `claimAffected` without 16.2.4.2 having applied;
`verify` / `delayWarning check` / `check` when no check is due (P3 touch T-C1: restricted to
the 10.5 warning; the 8.5.2 warnings are outside the Calls alphabet). P5 (proposal P5 §4.1):
`pointStarts` without `newPointDue` (the shared predicate `P5.meaninglessPointStarts`). -/
def meaninglessB (v : CallsView) (s : CallsSlice) : Event → Bool
  | .respond r =>
      s.slot.isNone || (r == .contest && s.slot.any (·.wasContested))
  | .playOn => s.status != .awaitPlayOn
  | .claimAffected => !(s.slot.any (·.after16242))
  | .verify _ | .delayWarning .check _ | .check _ _ => !checkPhase v s
  | .pointStarts => !v.newPointDue
  | _ => false

/-! ## Env-reachable slices -/

/-- Slices reachable from `init` under mode `m`, with any view satisfying `Assume_Calls` at
each step. -/
inductive ReachableEnv (m : FrameMode) : CallsSlice → Prop
  | init : ReachableEnv m init
  | step {s : CallsSlice} {v : CallsView} {e : Event} {s' : CallsSlice} {o : CallOutcome}
      {c : Bool} :
      ReachableEnv m s → assumeB v e = true → stage.Step m (v, s) e () s' o c →
      ReachableEnv m s'

/-- Frames only add self-loops, so every frame mode reaches the same slices. -/
theorem reachableEnv_iff {m : FrameMode} {s : CallsSlice} :
    ReachableEnv m s ↔ ReachableEnv .coreOnly s := by
  constructor
  · intro h
    induction h with
    | init => exact .init
    | step _ ha hs ih =>
      rcases step_cases hs with ⟨rfl, cl, hc⟩ | ⟨rfl, rfl, -, -⟩
      · exact .step ih ha (.core ⟨cl, hc⟩)
      · exact ih
  · intro h
    induction h with
    | init => exact .init
    | step _ ha hs ih =>
      exact .step ih ha (Stage.step_mono (m := .coreOnly) (m' := m)
        (by cases m <;> simp [FrameMode.le, FrameMode.rank]) hs)

/-- The inputs of the module-level theorems: an env-reachable slice and a view satisfying
`Assume_Calls`. -/
def EnvP (m : FrameMode) (g : CallsView × CallsSlice) (e : Event) (_ : Unit) : Prop :=
  ReachableEnv m g.2 ∧ assumeB g.1 e = true

/-- The same, excluding `Meaningless_Calls`. -/
def EnvPM (m : FrameMode) (g : CallsView × CallsSlice) (e : Event) (u : Unit) : Prop :=
  EnvP m g e u ∧ meaninglessB g.1 g.2 e = false

/-! ## Explicit paths -/

/-- Run a path of (view, event, clause) steps from `s`, firing the named clause at each step
(after checking `Assume_Calls`). -/
def runEnv : CallsSlice → List (CallsView × Event × Clause) → Option CallsSlice
  | s, [] => some s
  | s, (v, e, c) :: rest =>
      if assumeB v e then
        match fire c v s e with
        | some (s', _) => runEnv s' rest
        | none => none
      else none

theorem reachableEnv_of_run {m : FrameMode} {s t : CallsSlice}
    {path : List (CallsView × Event × Clause)} (hs : ReachableEnv m s)
    (h : runEnv s path = some t) : ReachableEnv m t := by
  induction path generalizing s with
  | nil => simp only [runEnv, Option.some.injEq] at h; subst h; exact hs
  | cons x rest ih =>
    obtain ⟨v, e, c⟩ := x
    simp only [runEnv] at h
    split at h
    · rename_i ha
      split at h
      · rename_i s' o hf
        exact ih (.step hs ha (.core ⟨c, fire_core hf⟩)) h
      · cases h
    · cases h

theorem reachableEnv_path {m : FrameMode} {t : CallsSlice}
    (path : List (CallsView × Event × Clause)) (h : runEnv init path = some t) :
    ReachableEnv m t :=
  reachableEnv_of_run .init h

/-! ## Enumerations (for the search and finite checks) -/

def bools : List Bool := [false, true]
def teams : List Team := [.A, .B]
def sides : List Side := [.offence, .defence]
def roles : List Role := [.thrower, .marker, .receiver, .otherDefender]

def DiscView.all : List DiscView :=
  [.notInPlay, .held false, .held true, .inAir false, .inAir true, .caught .offence false, .caught .defence false,
   .caught .offence true, .caught .defence true, .onGround false, .onGround true, .awarded false,
   .awarded true]

/-- All 208 views (13 disc values × 2 × 2 × 2 × 2; P3 touch T-C2). -/
def CallsView.all : List CallsView :=
  DiscView.all.flatMap fun d => teams.flatMap fun o => bools.flatMap fun c =>
    bools.flatMap fun g => bools.map fun cp =>
      { disc := d, offence := o, checkPendingElsewhere := c, goalScored := g, completedPass := cp }

/-- One call type per class of `calls_call_factors` (slot kind, 18.1.4 ground given). -/
def CallType.reps : List CallType :=
  [.foul .receiving, .infraction .fastCount, .infraction .travel, .infraction .contact,
   .violation (.marking none), .violation (.marking (some .egregious)), .violation .travel,
   .violation .offside, .violation .pick, .turnover .down, .turnover .stallOut, .goal,
   .injury .notByOpponent, .technical, .spirit]

def ThrowerRef.all : List ThrowerRef := [.current, .previous]

def Response.all : List Response :=
  [.accept, .contest, .retract, .noEffect] ++ ThrowerRef.all.map .incorrect ++
  ThrowerRef.all.map .cannotAgree

def CheckAct.all : List CheckAct :=
  [.defenderTouch, .throwerGroundTouch, .groundDiscIn, .warnedDiscIn false, .warnedDiscIn true]

/-- The non-call events, with one `discDown` zone (Calls ignores the zone) and one `pickUp`
flag (`calls_ignores_pickUpFlag`). -/
def otherEvents : List Event :=
  [.discuss] ++ Response.all.map .respond ++ [.claimAffected, .playOn,
   .limitExceeded .playOnWindow] ++ sides.map .verify ++ sides.map (.delayWarning .check) ++
  (CheckAct.all.flatMap fun a => bools.map (.check a)) ++
  [.pass, .possessionEstablished false .rep false, .pickUp false, .discDown .central]

/-- Representative events: every non-call event (one zone), and the calls of the
representative types (`calls_call_factors`) by the thrower, a receiver and the marker
(`calls_role_factors`). -/
def repEvents : List Event :=
  (CallType.reps.flatMap fun t => [Role.thrower, .receiver, .marker].flatMap fun r => bools.flatMap fun a =>
    [CallTiming.plain, .duringThrow, .breachInAir].map (.call t r a)) ++ otherEvents

end UltimateLEAN.Play.Calls
