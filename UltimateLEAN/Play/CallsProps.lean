import UltimateLEAN.Play.CallsEnv

/-!
# Calls: structural properties (proposal §5, §7)

* `invG`: a pending goal call always has play stopped (inductive, all frame modes).
* `core_overlap`: **the exact list of Core overlaps.** Over every slice satisfying `InvG`
  (so over every env-reachable slice), two Core clauses that fire on the same event give the
  same result unless the pair is in `overlapList`. The proof is a case analysis over all
  pairs of constructors; no enumeration of states.
* `calls_guarantee` (G1–G6), `stopped_exits` (10.1), `restore10_2` (10.2, A16),
  `stoppage_lists` (A17), `entitled` (15.4–15.6, A22).
-/

namespace UltimateLEAN.Play.Calls

/-! ## An invariant: a pending goal call has play stopped -/

def InvG (s : CallsSlice) : Prop :=
  ∀ p, s.slot = some p → p.kind = .goal → s.status = .stopped

theorem invG_init : InvG init := by
  intro p h
  cases h

theorem invG_core {c : Clause} {v : CallsView} {s : CallsSlice} {e : Event} {s' : CallsSlice}
    {o : CallOutcome} (hI : InvG s) (h : Core c v s e s' o) : InvG s' := by
  intro q hq hk
  cases h <;> simp_all [InvG, withCall, newCall, PendingCall.new, setVerified, checkedIn,
    SlotKind.isFV, init]
  all_goals (try (cases hk2 : CallType.toSlotKind ‹CallType› <;> simp_all [SlotKind.isFV,
    SlotKind.isAttempt, SlotKind.isInfraction, SlotKind.isTurnover]))
  all_goals (try (subst hq; simp_all))
  all_goals (try (split at hq <;> simp_all))

theorem invG_step {m : FrameMode} {v : CallsView} {s : CallsSlice} {e : Event} {s' : CallsSlice}
    {o : CallOutcome} {c : Bool} (hI : InvG s) (h : stage.Step m (v, s) e () s' o c) :
    InvG s' := by
  rcases step_cases h with ⟨-, cl, hc⟩ | ⟨-, rfl, -, -⟩
  · exact invG_core hI hc
  · exact hI

theorem reachableEnv_invG {m : FrameMode} {s : CallsSlice} (h : ReachableEnv m s) : InvG s := by
  induction h with
  | init => exact invG_init
  | step _ _ hs ih => exact invG_step ih hs

/-! ## The exact list of Core overlaps (proposal §6) -/

/-- The clauses that let play continue (or settle it) after a foul or violation call: the
exceptions 16.1 names ("unless in situations specified in ... 16.2"). -/
def contClauses : List Clause :=
  [.r_16_2_2, .r_16_2_3_called, .r_16_2_3_occurs, .r_16_2_4_1_late, .r_16_2_4_2_late,
   .r_16_2_4_1_late_pull, .r_16_2_4_2_late_pull]

/-- Every pair of clauses that can fire on the same event with different results.
* `contClauses` × `r_16_1_call`: 16.1 vs 16.2 (Textual);
* `contClauses` × `r_18_1_4`, `r_18_2_6`: A27 (no layer);
* `r_13_2_stop` / `r_13_3_call` [encoding-induced] (SpecificText);
* `r_18_1_2`, `r_18_2_8` / `r_15_10` [encoding-induced] (SpecificText);
* `r_18_1_2_contactReading` / `r_15_10`: A26 (no layer; D1 readings);
* `r_19_1_6` / `r_16_1_attempt`: A19 (a) (conflicting layers). -/
def overlapList : List (Clause × Clause) :=
  contClauses.map (·, .r_16_1_call) ++ contClauses.map (·, .r_18_1_4) ++
  contClauses.map (·, .r_18_2_6) ++
  [(.r_13_2_stop, .r_13_3_call), (.r_18_1_2, .r_15_10), (.r_18_2_8, .r_15_10),
   (.r_18_1_2_contactReading, .r_15_10), (.r_19_1_6, .r_16_1_attempt)]

def overlapPair (c1 c2 : Clause) : Bool :=
  overlapList.contains (c1, c2) || overlapList.contains (c2, c1)

theorem overlapList_length : overlapList.length = 26 := by decide

set_option maxHeartbeats 4000000 in
/-- **Core overlaps, exactly.** On every slice satisfying `InvG`, two clauses firing on the
same event agree, unless they form one of the 26 pairs of `overlapList`. (Each pair is
realised on an env-reachable slice: `CallsWitness.lean`.) -/
theorem core_overlap {c1 c2 : Clause} {v : CallsView} {s : CallsSlice} {e : Event}
    {s1 s2 : CallsSlice} {o1 o2 : CallOutcome} (hI : InvG s)
    (h1 : Core c1 v s e s1 o1) (h2 : Core c2 v s e s2 o2) :
    (s1, o1) = (s2, o2) ∨ overlapPair c1 c2 = true := by
  cases h1 <;> cases h2 <;> simp_all [overlapPair, overlapList, contClauses, InvG, attemptCaller,
    establishingTeam, incompletePass, Event.endsInjuryContinuation, DiscView.isInAir,
    DiscView.isInAirCaughtGround, DiscView.throwNow, DiscView.throwOf, ThrowKind.ofPull,
    DiscView.isHeld]
  all_goals (try (cases hk : CallType.toSlotKind ‹CallType› <;>
    simp_all [SlotKind.isFV, SlotKind.isAttempt, SlotKind.isInfraction, SlotKind.isTurnover]))
  all_goals (try (cases hk : PendingCall.kind ‹PendingCall› <;>
    simp_all [SlotKind.isFV, SlotKind.isFIV, SlotKind.isTurnover]))
  all_goals (try (cases hd : CallsView.disc ‹CallsView› <;>
    simp_all [DiscView.isInAir, DiscView.isInAirCaughtGround, DiscView.throwNow,
      DiscView.throwOf, ThrowKind.ofPull, DiscView.isHeld]))

/-- Situational frames fire only when no Core clause does, so they never add a second
result: determinism under `full` is determinism of `Core`. -/
theorem step_overlap {m : FrameMode} {v : CallsView} {s : CallsSlice} {e : Event}
    {s1 s2 : CallsSlice} {o1 o2 : CallOutcome} {b1 b2 : Bool} (hI : InvG s)
    (h1 : stage.Step m (v, s) e () s1 o1 b1) (h2 : stage.Step m (v, s) e () s2 o2 b2) :
    (s1, o1) = (s2, o2) ∨ ∃ c1 c2, overlapPair c1 c2 = true ∧
      Core c1 v s e s1 o1 ∧ Core c2 v s e s2 o2 := by
  rcases step_cases h1 with ⟨-, c1, hc1⟩ | ⟨-, rfl, rfl, hn1⟩ <;>
  rcases step_cases h2 with ⟨-, c2, hc2⟩ | ⟨-, rfl, rfl, hn2⟩
  · rcases core_overlap hI hc1 hc2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨c1, c2, h, hc1, hc2⟩
  · exact absurd hc1 (hn2 c1 s1 o1)
  · exact absurd hc2 (hn1 c2 s2 o2)
  · exact Or.inl rfl

/-! ## Guarantee_Calls (proposal §5, G1–G6) -/

/-- **`Guarantee_Calls`** G1–G6 (G7, the candidate invariant `Inv_Calls`, fails; see the
Step B report). -/
def Guarantee (v : CallsView) (s : CallsSlice) (e : Event) (s' : CallsSlice) (o : CallOutcome) :
    Prop :=
  (o ≠ .quiet → alphabet e = true) ∧
  (∀ b, o = .checkedIn b → checkPhase v s = true ∧ s'.status = .clear) ∧
  (∀ k cs wc r d, o = .resolved k cs wc r d →
    ∃ p, s.slot = some p ∧ p.kind = k ∧ p.wasContested = wc ∧ s'.slot = none) ∧
  (∀ k cs, o = .contestOpened k cs →
    ∃ p, s.slot = some p ∧ p.kind = k ∧ p.wasContested = false ∧
      s'.slot = some { p with wasContested := true }) ∧
  (o = .continues → ∃ p, s'.slot = some p ∧ (p.kind.isFV = true ∨ p.kind = .injury)) ∧
  (∀ k cs wc r t, o = .resolved k cs wc r (.returnToLastNonDisputed t) →
    r = .incorrect ∨ r = .unresolved)

theorem core_guarantee {c : Clause} {v : CallsView} {s : CallsSlice} {e : Event}
    {s' : CallsSlice} {o : CallOutcome} (h : Core c v s e s' o) : Guarantee v s e s' o := by
  have ha := core_alphabet h
  cases h <;> simp_all [Guarantee, resolvedOut, withCall, newCall,
    PendingCall.new, checkedIn] <;>
    (try (cases hk : CallType.toSlotKind ‹CallType› <;> simp_all [SlotKind.isFV]))

theorem calls_guarantee {m : FrameMode} {v : CallsView} {s : CallsSlice} {e : Event}
    {s' : CallsSlice} {o : CallOutcome} {b : Bool} (h : stage.Step m (v, s) e () s' o b) :
    Guarantee v s e s' o := by
  rcases step_cases h with ⟨-, c, hc⟩ | ⟨-, rfl, rfl, -⟩
  · exact core_guarantee hc
  · simp [Guarantee]

/-! ## 10.1: how play leaves `stopped`

10.1: "Whenever play stops during a point for a foul, violation, contested turnover,
specified turnover, contested goal, stoppage, discussion, or at the completion of a time-out,
play must restart as quickly as possible with a check." -/

/-- The clauses that move the status out of `stopped`. Besides the four checks (10.5, 10.6),
they are: 7.5.2 ("no check is required", A19 b, the SpecificText exception); 16.2.1 (the pass
after a call against the thrower, QP1-4, A1); and the call-time 16.2 / 19.1.6 clauses when a
new call is made while play is stopped with no call pending (candidate A31). P5: 4.5.1's
`r_4_5` (the next point starts; a stopped point is discarded without a check, GAP-014, K1). -/
def stoppedExits : List Clause :=
  [.r_10_5_discIn, .r_10_6_1_1, .r_10_6_1_2, .r_10_6_2, .r_7_5_2_ground, .r_16_2_1,
   .r_19_1_6, .r_16_2_2, .r_16_2_3_called, .r_16_2_3_occurs, .r_16_2_4_1_late,
   .r_16_2_4_1_late_pull, .r_4_5]

theorem stopped_exits {c : Clause} {v : CallsView} {s : CallsSlice} {e : Event}
    {s' : CallsSlice} {o : CallOutcome} (h : Core c v s e s' o) (hs : s.status = .stopped)
    (hs' : s'.status ≠ .stopped) : c ∈ stoppedExits := by
  cases h <;> simp_all [stoppedExits, withCall, setVerified]
  all_goals (split at hs' <;> simp_all)

/-! ## 10.2: player positioning after a call (A16) -/

/-- The location players return to (labels, Q7). -/
inductive RestorePoint
  /-- 10.2.1: "the location they held when the call was made". -/
  | atCall
  /-- 10.2.2.1: "when the thrower released the pass, or the time of the call, whichever is
  earlier". -/
  | atReleaseOrCall
  /-- 10.2.2.2: "when either a player established possession, or the disc hit the ground". -/
  | atPossessionOrGround
  /-- 10.2.2.3: "when the breach occurred". -/
  | atBreach
  deriving DecidableEq, Repr

/-- 10.2: "Player positioning after a call (except in the case of a time-out, and unless
specified otherwise): 10.2.1. If play stops before a pass is thrown, all players must return
to the location they held when the call was made. 10.2.2. If play stops after a pass is
thrown, then: 10.2.2.1. if the disc is returned to the thrower, all players must return to
the location they held when the thrower released the pass, or the time of the call, whichever
is earlier. 10.2.2.2. if the result of the play stands all players must return to the location
they held when either a player established possession, or the disc hit the ground.
10.2.2.3. if a player other than the thrower gains possession as a result of an accepted
breach, all players must return to the location they held when the breach occurred."

Inputs: the throw the call is tied to (the slot's `throwInvolved`), the directive, and whether
a player other than the thrower gains possession as a result of an accepted breach (a P7
remedy). Every applicable row is returned, so overlaps and gaps are visible. "Returned to the
thrower" is matched by `returnToThrower` and by the last non-disputed thrower when that is the
current thrower; whether the *previous* thrower is "the thrower" is not said (A16).
For a call tied to the pull both readings of DEC-001 are returned: R1 (the pull is not "a
pass", so 10.2.1 applies) and R2 (the pull is "a throw", Definitions "Throw": "A pass is the
equivalent of a throw", so 10.2.2 applies). -/
def rows10_2_2 (d : Directive) (otherGainsByBreach : Bool) : List RestorePoint :=
  (if d == .returnToThrower || d == .returnToLastNonDisputed .current then
    [.atReleaseOrCall] else []) ++
  (if d == .playStands || d == .goalStands then [.atPossessionOrGround] else []) ++
  (if otherGainsByBreach then [.atBreach] else [])

def restore10_2 (ti : ThrowKind) (d : Directive) (otherGainsByBreach : Bool) :
    List RestorePoint :=
  match ti with
  | .none => [.atCall]
  | .pass => rows10_2_2 d otherGainsByBreach
  | .pull => [.atCall] ++ rows10_2_2 d otherGainsByBreach

/-- A16 (missing case): after a pass, the disc goes back to the *previous* thrower (1.12,
13.3, 15.9.2 with Q3): no 10.2 row applies. -/
theorem restore_A16_previous :
    restore10_2 .pass (.returnToLastNonDisputed .previous) false = [] := by decide

/-- A16 (overlap): the play stands and another player gains possession after an accepted
breach: 10.2.2.2 and 10.2.2.3 both apply, with different locations. -/
theorem restore_A16_overlap :
    restore10_2 .pass .playStands true = [.atPossessionOrGround, .atBreach] := by decide

/-- After a pass, an accepted call whose remedy is not yet known to Calls (directive `none`)
has no 10.2 row at the Calls level (the remedy is P7). -/
theorem restore_accepted_after_pass : restore10_2 .pass .none false = [] := by decide

/-- A5 / DEC-001 for 10.2: a call tied to the pull, play stands: reading R1 gives 10.2.1
(location at the call), reading R2 gives 10.2.2.2 (location at possession or ground). -/
theorem restore_pull_both_readings :
    restore10_2 .pull .playStands false = [.atCall, .atPossessionOrGround] := by decide

/-! ## A17: 10.1 vs Definitions "Stoppage of play" -/

inductive StopReason
  | foul
  | violation
  | contestedTurnover
  | specifiedTurnover
  | contestedGoal
  | stoppage
  | discussion
  | timeOutCompletion
  | contestedCall
  | injury
  | timeOut
  deriving DecidableEq, Repr

/-- 10.1: "Whenever play stops during a point for a foul, violation, contested turnover,
specified turnover, contested goal, stoppage, discussion, or at the completion of a time-out,
play must restart as quickly as possible with a check." -/
def checkReasons10_1 : List StopReason :=
  [.foul, .violation, .contestedTurnover, .specifiedTurnover, .contestedGoal, .stoppage,
   .discussion, .timeOutCompletion]

/-- Definitions, "Stoppage of play": "Any halting of play due to a foul, violation, discussion,
contested call, injury or time-out, that requires a check to restart play." -/
def stoppageOfPlayDef : List StopReason :=
  [.foul, .violation, .discussion, .contestedCall, .injury, .timeOut]

/-- A17 (observation): the two lists differ. "Specified turnover" is defined nowhere. -/
theorem stoppage_lists :
    checkReasons10_1.filter (fun r => !stoppageOfPlayDef.contains r) =
      [.contestedTurnover, .specifiedTurnover, .contestedGoal, .stoppage, .timeOutCompletion] ∧
    stoppageOfPlayDef.filter (fun r => !checkReasons10_1.contains r) =
      [.contestedCall, .injury, .timeOut] := by decide

/-! ## 15.4–15.6: who may call (A22) -/

inductive Entitlement
  | yes
  | no
  /-- Depends on a fact the event does not carry (who was fouled, who breached). -/
  | judgment
  deriving DecidableEq, Repr

/-- 15.4: "Only the player fouled may claim a foul, by calling “Foul”." 15.5: "In general only
the thrower may claim an infraction, by calling the specific name of the infraction."
15.5.1: "However any offensive player may call a double team, and any defensive player may
call a travel infraction." 15.6: "Any opposing player may claim a violation, by calling the
specific name of the violation or "Violation", unless specified otherwise by the particular
rule." Other call types are not regulated by section 15 (13.3 "a player", 14.2 "a player",
19.2.1 "Any player", 1.7.4 teams; injury: 19.1.1, P6).
P5 (P1 §8, proposal P5 §1.3 row 19): 7.5 "the opposing team may call the relevant violation. This
must be called before the offence touches the disc (7.8 still applies)." A false start (7.3, the
offence's breach) is the defence's call, offside (7.4, the defence's breach) the offence's;
both only while `offTouched` (StartOfPlay's `Start.Slice.offTouched`) is false (the last
argument; `false` reproduces the P1 behaviour of every other call type). "Opposing" is read
from the caller's side relative to the receiving team (K13, K16). A late call is in the A22
class: no consequence is stated. -/
def entitled : CallType → Role → Bool → Bool → Entitlement
  | .foul _, _, _, _ => .judgment
  | .infraction .doubleTeam, r, _, _ => if r.side == .offence then .yes else .no
  | .infraction .travel, r, _, _ => if r == .thrower || r.side == .defence then .yes else .no
  | .infraction _, r, _, _ => if r == .thrower then .yes else .no
  | .violation .falseStart, r, _, ot => if r.side == .defence && !ot then .yes else .no
  | .violation .offside, r, _, ot => if r.side == .offence && !ot then .yes else .no
  | .violation _, r, a, _ => if a then (if r.side == .defence then .yes else .no) else .judgment
  | .injury _, _, _, _ => .judgment
  | _, _, _, _ => .yes

end UltimateLEAN.Play.Calls
