import UltimateLEAN.Play.Framework
import UltimateLEAN.Play.Event

/-!
# Calls (phase P1; proposal `proposals/P1-stepA.md`, revision 3)

The first pipeline stage. It owns the play-stop status, the pending call slot (one slot,
decision Q5), the 10.4 verification flags and the 10.5 delay warning. It says *that* a call
was made, contested or resolved, and gives only the generic disc directive that sections 1,
15 and 16 themselves state. Kind-specific remedies belong to Infractions (P7) and Stoppages
(P6).

Conventions (proposal §4):
* Copying `status` is a claim of "no stop" only where the text says so (15.2, 17.6.1.3,
  18.2.5, 18.2.7). Elsewhere a copied status only means the clause is silent on stopping;
  overlaps this creates with a stopping clause are tagged **[encoding-induced]**.
* Unmentioned fields are copied. A clause changes `status` only if its own text speaks of
  stopping or continuing.
* `slot = none` on every call constructor is decision Q5 (artefact A21), not a rule.

`Core` has one constructor per clause (52 since P3: `r_13_4_2`, DEC-005), indexed by `Clause`. `fire` is the executable
version of each constructor, `coreCandidates` / `candidates` the executable relation, and
`rules_iff` proves they agree exactly with the framework's `Stage.Step` under every frame
mode.
-/

namespace UltimateLEAN.Play.Calls

/-! ## State slice (proposal §3.2) -/

/-- The play-stop status. `continuing`: play continues under 16.2 or 19.1.6;
`awaitPlayOn`: 16.2.4.1 applied, a "Play on" call may follow (QP1-2). -/
inductive PlayStatus
  | clear
  | continuing
  | awaitPlayOn
  | stopped
  deriving DecidableEq, Repr

inductive InfCat
  | marking
  | travel
  | contact
  deriving DecidableEq, Repr

inductive VioCat
  | marking
  | travel
  | offside
  | other
  /-- P5 (Step B deviation, D4; see the P5 Step B report): 7.5.1 "If the defence chooses to
  call a false start" is read at the resolution, so the resolved kind must name it. No Calls
  clause tests it (every Calls guard reads `.violation _`, `.marking`, `.travel` or
  `.offside`), so Calls' behaviour is unchanged. -/
  | falseStart
  deriving DecidableEq, Repr

/-- The stop-relevant projection of a call type (15 values). It keeps exactly the
distinctions some Calls clause tests (D4(b), least state). `turnover true` = a 13.2 kind. -/
inductive SlotKind
  | foul
  | infraction (c : InfCat)
  | violation (c : VioCat)
  | turnover (stoppage : Bool)
  | goal
  | injury
  | technical
  | spirit
  | discussion
  /-- P6 touch (DEC-036): a stop attempt that is not a call (a time-out attempt, "equipment"):
  16.1 "or a player attempts to stop play in any way". Not a `CallType` (a time-out is not a
  "Call", Definitions); one value for both sources (15.9 does not distinguish sources). -/
  | attempt
  deriving DecidableEq, Repr

/-- "foul/violation": the scope of 16.1 (first half) and 16.2. -/
def SlotKind.isFV : SlotKind → Bool
  | .foul | .violation _ => true
  | _ => false

/-- "foul, infraction or violation": the scope of 15.10. -/
def SlotKind.isFIV : SlotKind → Bool
  | .foul | .infraction _ | .violation _ => true
  | _ => false

def SlotKind.isInfraction : SlotKind → Bool
  | .infraction _ => true
  | _ => false

def SlotKind.isTurnover : SlotKind → Bool
  | .turnover _ => true
  | _ => false

/-- "a player attempts to stop play in any way" (16.1, second half): the call types that are
neither foul nor violation but stop play: injury, technical, Spirit Stoppage. -/
def SlotKind.isAttempt : SlotKind → Bool
  | .injury | .technical | .spirit | .attempt => true
  | _ => false

def _root_.UltimateLEAN.Play.InfractionKind.cat : InfractionKind → InfCat
  | .travel => .travel
  | .contact => .contact
  | _ => .marking

def _root_.UltimateLEAN.Play.ViolationKind.cat : ViolationKind → VioCat
  | .marking _ => .marking
  | .travel => .travel
  | .offside => .offside
  | .falseStart => .falseStart
  | _ => .other

/-- The projection of a call type onto `SlotKind`. -/
def _root_.UltimateLEAN.Play.CallType.toSlotKind : CallType → SlotKind
  | .foul _ => .foul
  | .infraction k => .infraction k.cat
  | .violation k => .violation k.cat
  | .turnover k => .turnover k.is13_2
  | .goal => .goal
  | .injury _ => .injury
  | .technical => .technical
  | .spirit => .spirit

/-- Which throw, if any, a pending call is tied to (DEC-001, D1 then D3). `pull`: 7.1 "play
commences with a throw by the defence, called a “pull”"; `pass`: any other throw. Kept
three-valued because "a pass" / "the pass" (10.2.1, 10.2.2, 16.2.4) has two readings for the
pull: R1, the pull is not a pass (Definitions "Pull": "The pull is not considered a legal
pass"); R2, it is (Definitions "Throw": "A pass is the equivalent of a throw"). A Bool cannot
keep "pull" apart from "nothing thrown". -/
inductive ThrowKind
  | none
  | pull
  | pass
  deriving DecidableEq, Repr

def ThrowKind.ofPull (pull : Bool) : ThrowKind := if pull then .pull else .pass

/-- A pending call. `callerTeam` is absolute, so a pending call survives an interception
during 16.2; it is `none` only for a 15.7 discussion. `wasContested`: QP1-1.
`throwInvolved`: 10.2.1 vs 10.2.2 ("before / after a pass is thrown") and the "the pass" of
16.2.4, with the pull kept apart (DEC-001). `after16242`: 16.2.4.2 applied (gate for
16.2.4.2.1). -/
structure PendingCall where
  kind : SlotKind
  callerTeam : Option Team
  againstThrower : Bool
  wasContested : Bool
  throwInvolved : ThrowKind
  after16242 : Bool
  deriving DecidableEq, Repr

/-- The Calls slice (raw size 34,608). -/
structure CallsSlice where
  status : PlayStatus
  slot : Option PendingCall
  verifiedO : Bool
  verifiedD : Bool
  warnedBy : Option Team
  deriving DecidableEq, Repr

/-- `clear`, no pending call, no verification, no warning. -/
def init : CallsSlice :=
  { status := .clear, slot := none, verifiedO := false, verifiedD := false, warnedBy := none }

/-! ## View (proposal §3.3): read-only facts owned by later modules (free in P1) -/

/-- Disc status as Calls sees it (P3 owns it). `inAir pull`: in flight, `pull = true` for the
pull; `held pull`: a player holds the disc, `pull = true` when the last throw was the pull
(DEC-001, arbiter's follow-up); `caught by pull`: caught, possession not yet established (Q10); `onGround pull`: on
the ground. In `caught` and `onGround`, `pull = true` when the throw that just ended was the
pull (DEC-001).
`awarded pull` (P3 touch T-C2, DEC-004): after a turnover transfer of a held disc, possession
has passed to the team but no player of it has yet picked up the disc or been given it
(Definitions, "Possession of the disc": "picked up, or is given to them"). It is not `held`
(`isHeld` is false on it), and `pickUp` may follow it (A-pick). -/
inductive DiscView
  | notInPlay
  | held (pull : Bool)
  | inAir (pull : Bool)
  | caught (by_ : Side) (pull : Bool)
  | onGround (pull : Bool)
  | awarded (pull : Bool)
  deriving DecidableEq, Repr

/-- The view (208 values since P3). `checkPendingElsewhere`: a check is required for a reason
owned by another module (time-out, start of point, ...); `goalScored`: owned by Field (P4).
`completedPass` (P3 touch T-C2, DEC-005): 13.4.2 "the thrower made a completed pass", a
read-only bit derived from Possession's slice (`Possession.completedPass`): the pending call
is a stall-out call (Possession's snapshot; Calls' `SlotKind` merges the 13.2 kinds), the last
pass was released after "ten" started, and it was caught by the stalled thrower's team. -/
structure CallsView where
  disc : DiscView
  offence : Team
  checkPendingElsewhere : Bool
  goalScored : Bool
  completedPass : Bool
  /-- P5 (proposal P5 §3.3, §4.1; DEC-014, DEC-018): 4.5's condition "After a goal is scored,
  and the game has not been won or half time has not been reached", projected by the harness from
  Score's goal and the Game stub (`false` in the P1–P4 harnesses). Step B: a Calls view field
  (the proposal read `goalScored`), so that every `r_4_5` guard reads the same bit. -/
  newPointDue : Bool := false
  /-- P6 touch (DEC-036): play is live (8.2), read from the **pre-state** and projected by the
  harness (the shared `Play.live` on StallCount's projected view): Calls' view has no 8.1.2 fact.
  `false` in the P1–P5 harnesses (the new clause never fires there). -/
  live : Bool := false
  deriving DecidableEq, Repr

def DiscView.isInAir : DiscView → Bool
  | .inAir _ => true
  | _ => false

def DiscView.isCaught : DiscView → Bool
  | .caught _ _ => true
  | _ => false

def DiscView.isHeld : DiscView → Bool
  | .held _ => true
  | _ => false

def DiscView.isOnGround : DiscView → Bool
  | .onGround _ => true
  | _ => false

def DiscView.isAwarded : DiscView → Bool
  | .awarded _ => true
  | _ => false

/-- "disc ∈ {inAir, caught, onGround}": a breach in the air may be called after the disc has
come down (16.2.3 "or occurs"). -/
def DiscView.isInAirCaughtGround : DiscView → Bool
  | .inAir _ | .caught _ _ | .onGround _ => true
  | _ => false

/-- The throw in progress or just caught (`throwInvolved` at a stopping call); `none` when no
throw is in progress (DEC-001). -/
def DiscView.throwNow : DiscView → ThrowKind
  | .inAir pull => .ofPull pull
  | .caught _ pull => .ofPull pull
  | _ => .none

/-- `throwInvolved` for a call that lets play continue with the disc in the air or come down:
the throw that is in the air or has just ended (DEC-001). -/
def DiscView.throwOf : DiscView → ThrowKind
  | .inAir pull => .ofPull pull
  | .caught _ pull => .ofPull pull
  | .onGround pull => .ofPull pull
  | _ => .none

def CallsView.teamOf (v : CallsView) : Side → Team
  | .offence => v.offence
  | .defence => v.offence.other

def CallsView.sideOf (v : CallsView) (t : Team) : Side :=
  if t = v.offence then .offence else .defence

/-- The team that establishes possession on this event (16.2.4): the catcher's team for
`possessionEstablished`; for `pickUp`, the current offence ("A player can also establish
possession when a disc that has already hit the ground is picked up", Definitions
"Possession of the disc"). -/
def establishingTeam (v : CallsView) : Event → Option Team
  | .possessionEstablished _ _ _ =>
      match v.disc with
      | .caught b _ => some (v.teamOf b)
      | _ => none
  | .pickUp _ => some v.offence
  | _ => none

/-- The events that end a 19.1.6 continuation: "until either a player establishes possession,
or the disc hits the ground". -/
def _root_.UltimateLEAN.Play.Event.endsInjuryContinuation : Event → Bool
  | .possessionEstablished _ _ _ | .discDown _ => true
  | _ => false

/-- 18.2.7 "the thrower throws an incomplete pass": the disc comes down, or the defence
establishes possession. -/
def incompletePass (v : CallsView) : Event → Bool
  | .discDown _ => true
  | .possessionEstablished _ _ _ =>
      match v.disc with
      | .caught .defence _ => true
      | _ => false
  | _ => false

/-- The 10.1 situation in which a check is due: play is stopped, or another module requires a
check. -/
def checkPhase (v : CallsView) (s : CallsSlice) : Bool :=
  s.status == .stopped || v.checkPendingElsewhere

/-! ## Output signal (proposal §3.5) -/

inductive Directive
  | none
  | playStands
  | goalStands
  | returnToThrower
  | returnToLastNonDisputed (t : ThrowerRef)
  deriving DecidableEq, Repr

inductive Resolution
  | accepted
  | retracted
  | noEffect
  | incorrect
  | unresolved
  | playedOn
  deriving DecidableEq, Repr

/-- `callerSide` is relative to the pre-state offence. Downstream modules read the fine call
type from the event itself. -/
inductive CallOutcome
  | quiet
  | made (k : SlotKind) (callerSide : Option Side) (stops : Bool)
  | continues
  | possessionResult (stands : Bool)
  | contestOpened (k : SlotKind) (callerSide : Option Side)
  | resolved (k : SlotKind) (callerSide : Option Side) (wasContested : Bool) (res : Resolution)
      (d : Directive)
  | directive (d : Directive)
  | continuationEnded (k : SlotKind) (stops : Bool)
  | checkedIn (verifiedBoth : Bool)
  deriving DecidableEq, Repr

instance : Quiet CallOutcome := ⟨.quiet⟩

@[simp] theorem quiet_eq : (quiet : CallOutcome) = .quiet := rfl

/-! ## Result builders (shared by `Core` and `fire`) -/

def PendingCall.new (k : SlotKind) (ct : Option Team) (a : Bool) (ti : ThrowKind) :
    PendingCall :=
  { kind := k, callerTeam := ct, againstThrower := a, wasContested := false,
    throwInvolved := ti, after16242 := false }

/-- The call opened by `call t r a _`. -/
def newCall (v : CallsView) (t : CallType) (r : Role) (a : Bool) (ti : ThrowKind) : PendingCall :=
  PendingCall.new t.toSlotKind (some (v.teamOf r.side)) a ti

def withCall (s : CallsSlice) (st : PlayStatus) (p : PendingCall) : CallsSlice :=
  { s with status := st, slot := some p }

def sideOfSlot (v : CallsView) (p : PendingCall) : Option Side :=
  p.callerTeam.map v.sideOf

def setVerified (s : CallsSlice) : Side → CallsSlice
  | .offence => { s with verifiedO := true }
  | .defence => { s with verifiedD := true }

/-- After a check: play is live, verification and warning are spent. -/
def checkedIn (s : CallsSlice) : CallsSlice :=
  { s with status := .clear, slot := none, verifiedO := false, verifiedD := false, warnedBy := none }

/-- A check may restart play: no call pending, or only a non-call stop attempt (DEC-036 touch;
10.1: "Whenever play stops during a point for a ... stoppage, ... or at the completion of a
time-out, play must restart as quickly as possible with a check": the check ends the attempt's
stoppage and closes its slot). -/
def checkSlotOk (s : CallsSlice) : Bool :=
  match s.slot with
  | none => true
  | some p => p.kind == .attempt

/-- The caller of a non-call stop attempt (DEC-036 and its addendum): `timeOut r`,
`equipmentFix r`. -/
def attemptCaller : Event → Option Role
  | .timeOut r | .equipmentFix r => some r
  | _ => none

def resolvedOut (v : CallsView) (p : PendingCall) (r : Resolution) (d : Directive) :
    CallOutcome :=
  .resolved p.kind (sideOfSlot v p) p.wasContested r d

/-! ## Clauses -/

/-- One tag per Core constructor (53; `r_13_4_2` added in P3, DEC-005; `r_4_5` in P5). -/
inductive Clause
  | r_16_1_call | r_16_1_attempt | r_19_2_1 | r_15_2 | r_13_3_call | r_13_2_stop | r_14_2_call
  | r_15_7 | r_18_1_4 | r_18_2_6 | r_19_1_6 | r_16_2_2 | r_16_2_3_called | r_16_2_3_occurs
  | r_16_2_4_1_late | r_16_2_4_2_late | r_16_2_4_1_late_pull | r_16_2_4_2_late_pull
  | r_16_2_1 | r_16_2_4_1 | r_16_2_4_2 | r_16_2_4_1_pull | r_16_2_4_2_pull | r_16_2_4_1_playOn | r_16_2_4_2_1 | r_19_1_6_end
  | r_7_5_2_ground | r_18_2_7
  | q4_accept | r_18_2_5 | r_17_6_1_3 | r_15_10 | r_18_1_2 | r_18_1_2_contactReading
  | r_18_2_8 | r_13_3_contest | r_13_4_2 | r_14_2_contest | r_15_11 | r_14_2_retract | r_16_3_1 | r_16_3_2
  | r_15_9_1 | r_15_9_2 | r_1_12 | r_13_3_unresolved
  | r_10_4 | r_10_5_warning | r_10_5_discIn | r_10_6_1_1 | r_10_6_1_2 | r_10_6_2
  | r_4_5 | r_16_1_attempt_noCall
  deriving DecidableEq, Repr

def Clause.all : List Clause :=
  [.r_16_1_call, .r_16_1_attempt, .r_19_2_1, .r_15_2, .r_13_3_call, .r_13_2_stop, .r_14_2_call,
   .r_15_7, .r_18_1_4, .r_18_2_6, .r_19_1_6, .r_16_2_2, .r_16_2_3_called, .r_16_2_3_occurs,
   .r_16_2_4_1_late, .r_16_2_4_2_late, .r_16_2_4_1_late_pull, .r_16_2_4_2_late_pull,
   .r_16_2_1, .r_16_2_4_1, .r_16_2_4_2, .r_16_2_4_1_pull, .r_16_2_4_2_pull, .r_16_2_4_1_playOn, .r_16_2_4_2_1, .r_19_1_6_end,
   .r_7_5_2_ground, .r_18_2_7,
   .q4_accept, .r_18_2_5, .r_17_6_1_3, .r_15_10, .r_18_1_2, .r_18_1_2_contactReading,
   .r_18_2_8, .r_13_3_contest, .r_13_4_2, .r_14_2_contest, .r_15_11, .r_14_2_retract, .r_16_3_1, .r_16_3_2,
   .r_15_9_1, .r_15_9_2, .r_1_12, .r_13_3_unresolved,
   .r_10_4, .r_10_5_warning, .r_10_5_discIn, .r_10_6_1_1, .r_10_6_1_2, .r_10_6_2, .r_4_5, .r_16_1_attempt_noCall]

theorem Clause.mem_all (c : Clause) : c ∈ Clause.all := by cases c <;> decide

theorem Clause.all_length : Clause.all.length = 54 := by decide

/-! ## Core: the transcribed clauses (proposal §4)

`Core c v s e s' o`: clause `c` fires on event `e` in slice `s` with view `v`, giving the new
slice `s'` and output `o`. -/

inductive Core : Clause → CallsView → CallsSlice → Event → CallsSlice → CallOutcome → Prop
  /-- 16.1: "Whenever a foul or violation call is made, or a player attempts to stop play in
  any way, play stops immediately and no turnover is possible (unless in situations specified
  in 15.9, 16.2, and 16.3)." (foul / violation part). The stop of 15.7, first sentence ("When
  a foul or violation call is made that stops play, players must stop play"), is the same. -/
  | r_16_1_call {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind.isFV = true) (hs : s.slot = none) :
      Core .r_16_1_call v s (.call t r a tm)
        (withCall s .stopped (newCall v t r a v.disc.throwNow)) (.made t.toSlotKind (some r.side) true)
  /-- 16.1: "... or a player attempts to stop play in any way, play stops immediately ..."
  (call types injury, technical, spirit). -/
  | r_16_1_attempt {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind.isAttempt = true) (hs : s.slot = none) :
      Core .r_16_1_attempt v s (.call t r a tm)
        (withCall s .stopped (newCall v t r a v.disc.throwNow)) (.made t.toSlotKind (some r.side) true)
  /-- 19.2.1: "Any player who recognises a condition that endangers players, including if a
  player has an open or bleeding wound, should call a technical stoppage by calling
  “technical” or “stop”. Play must stop immediately." (stop part) -/
  | r_19_2_1 {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind = .technical) (hs : s.slot = none) :
      Core .r_19_2_1 v s (.call t r a tm)
        (withCall s .stopped (newCall v t r a v.disc.throwNow)) (.made t.toSlotKind (some r.side) true)
  /-- 15.2: "A breach of the rules regarding a Marking or Travel breach is an infraction.
  Infractions do not stop play." -/
  | r_15_2 {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind.isInfraction = true) (hs : s.slot = none) :
      Core .r_15_2 v s (.call t r a tm)
        (withCall s s.status (newCall v t r a v.disc.throwNow)) (.made t.toSlotKind (some r.side) false)
  /-- 13.3: "If a player determines a turnover has occurred they must make the appropriate
  call immediately." (No stop is stated; the status is copied, §4 convention.) -/
  | r_13_3_call {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind.isTurnover = true) (hs : s.slot = none) :
      Core .r_13_3_call v s (.call t r a tm)
        (withCall s s.status (newCall v t r a v.disc.throwNow)) (.made t.toSlotKind (some r.side) false)
  /-- 13.2: "A turnover that transfers possession of the disc from one team to the other, and
  results in a stoppage of play, occurs when: ..." (stop part; the turnover itself is P3). -/
  | r_13_2_stop {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind = .turnover true) (hs : s.slot = none) :
      Core .r_13_2_stop v s (.call t r a tm)
        (withCall s .stopped (newCall v t r a v.disc.throwNow)) (.made t.toSlotKind (some r.side) true)
  /-- 14.2: "If a player believes a goal has been scored, they may call “goal” and play
  stops." -/
  | r_14_2_call {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind = .goal) (hs : s.slot = none) :
      Core .r_14_2_call v s (.call t r a tm)
        (withCall s .stopped (newCall v t r a v.disc.throwNow)) (.made t.toSlotKind (some r.side) true)
  /-- 15.7: "If play has stopped for a discussion without any call having been made, a call is
  deemed to have been made when the discussion started." (The discussion has no caller.) -/
  | r_15_7 {v : CallsView} {s : CallsSlice} (hs : s.slot = none) :
      Core .r_15_7 v s .discuss
        (withCall s .stopped (PendingCall.new .discussion none false v.disc.throwNow))
        (.made .discussion none true)
  /-- 18.1.4: "Instead of calling a marking infraction, the relevant player may call a marking
  violation and stop play if; 18.1.4.1. the stall count is not corrected, 18.1.4.2. there is
  no stall count, 18.1.4.3. there is an egregious marking infraction, or 18.1.4.4. there is a
  pattern of repeated marking infractions." (Fires only when a ground is given; no "only
  if", D1.) -/
  | r_18_1_4 {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind = .violation .marking) (hg : t.hasGround = true)
      (hs : s.slot = none) :
      Core .r_18_1_4 v s (.call t r a tm)
        (withCall s .stopped (newCall v t r a v.disc.throwNow)) (.made t.toSlotKind (some r.side) true)
  /-- 18.2.6: "If, after a travel infraction but before correcting the pivot point, the
  thrower throws a completed pass, the defensive team may call a travel violation. Play stops
  and the disc is returned to the thrower. ..." (stop part; the remedy is P7). -/
  | r_18_2_6 {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind = .violation .travel) (hs : s.slot = none) :
      Core .r_18_2_6 v s (.call t r a tm)
        (withCall s .stopped (newCall v t r a v.disc.throwNow)) (.made t.toSlotKind (some r.side) true)
  /-- 19.1.6: "If the disc was in the air when the injury stoppage was called, play continues
  until either a player establishes possession, or the disc hits the ground." -/
  | r_19_1_6 {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind = .injury) (hs : s.slot = none)
      (hd : v.disc.isInAir = true) :
      Core .r_19_1_6 v s (.call t r a tm)
        (withCall s .continuing (newCall v t r a v.disc.throwOf)) .continues
  /-- 16.2: "If a foul or violation: ... 16.2.2. is called by the thrower during the act of
  throwing, ... then play continues until possession has been established." -/
  | r_16_2_2 {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind.isFV = true) (hr : r = .thrower)
      (htm : tm = .duringThrow) (hs : s.slot = none) (hd : v.disc.isHeld = true) :
      Core .r_16_2_2 v s (.call t r a tm)
        (withCall s .continuing (newCall v t r a .pass)) .continues
  /-- 16.2: "If a foul or violation: ... 16.2.3. is called ... when the disc is in the air,
  then play continues until possession has been established." -/
  | r_16_2_3_called {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind.isFV = true) (hs : s.slot = none)
      (hd : v.disc.isInAir = true) :
      Core .r_16_2_3_called v s (.call t r a tm)
        (withCall s .continuing (newCall v t r a v.disc.throwOf)) .continues
  /-- 16.2: "If a foul or violation: ... 16.2.3. ... occurs when the disc is in the air, then
  play continues until possession has been established." (Breach in the air, called while
  the disc is still in the air or after it has come down.) -/
  | r_16_2_3_occurs {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind.isFV = true) (htm : tm = .breachInAir)
      (hs : s.slot = none) (hd : v.disc.isInAirCaughtGround = true) :
      Core .r_16_2_3_occurs v s (.call t r a tm)
        (withCall s .continuing (newCall v t r a v.disc.throwOf)) .continues
  /-- 16.2.4.1: "If the team that called the foul or violation gains or retains possession as
  a result of the pass, the play stands." (A 16.2.3 breach in the air, called only after
  possession has been established by the calling team.) -/
  | r_16_2_4_1_late {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind.isFV = true) (htm : tm = .breachInAir)
      (hs : s.slot = none) (hd : v.disc = .held false) (hside : r.side = .offence) :
      Core .r_16_2_4_1_late v s (.call t r a tm)
        (withCall s .awaitPlayOn (newCall v t r a .pass)) (.possessionResult true)
  /-- 16.2.4.1: "If the team that called the foul or violation gains or retains possession as
  a result of the pass, the play stands." (A 16.2.3 breach in the air, called only after
  possession has been established by the calling team.)
  Reading R2 of DEC-001 for a breach during the pull (`held true`: the last throw was the
  pull): 7.1 "play commences with a throw by the defence, called a “pull”"; Definitions
  "Throw": "A pass is the equivalent of a throw"; 16.2.4 says "the pass", not "a legal pass".
  Reading R1 (Definitions "Pull": "The pull is not considered a legal pass") has no clause
  (A5). Provisional (DEC-001). -/
  | r_16_2_4_1_late_pull {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind.isFV = true) (htm : tm = .breachInAir)
      (hs : s.slot = none) (hd : v.disc = .held true) (hside : r.side = .offence) :
      Core .r_16_2_4_1_late_pull v s (.call t r a tm)
        (withCall s .awaitPlayOn (newCall v t r a .pull)) (.possessionResult true)
  /-- 16.2.4.2: "If the team that called the foul or violation does not gain or retain
  possession as a result of the pass, play must be stopped." (A 16.2.3 breach in the air,
  called only after possession has been established by the other team.) -/
  | r_16_2_4_2_late {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind.isFV = true) (htm : tm = .breachInAir)
      (hs : s.slot = none) (hd : v.disc = .held false) (hside : r.side = .defence) :
      Core .r_16_2_4_2_late v s (.call t r a tm)
        (withCall s .stopped { newCall v t r a .pass with after16242 := true })
        (.possessionResult false)
  /-- 16.2.4.2: "If the team that called the foul or violation does not gain or retain
  possession as a result of the pass, play must be stopped." (A 16.2.3 breach in the air,
  called only after possession has been established by the other team.)
  Reading R2 of DEC-001 for a breach during the pull (`held true`: the last throw was the
  pull): 7.1 "play commences with a throw by the defence, called a “pull”"; Definitions
  "Throw": "A pass is the equivalent of a throw"; 16.2.4 says "the pass", not "a legal pass".
  Reading R1 (Definitions "Pull": "The pull is not considered a legal pass") has no clause
  (A5). Provisional (DEC-001). -/
  | r_16_2_4_2_late_pull {v : CallsView} {s : CallsSlice} {t : CallType} {r : Role} {a : Bool}
      {tm : CallTiming} (hk : t.toSlotKind.isFV = true) (htm : tm = .breachInAir)
      (hs : s.slot = none) (hd : v.disc = .held true) (hside : r.side = .defence) :
      Core .r_16_2_4_2_late_pull v s (.call t r a tm)
        (withCall s .stopped { newCall v t r a .pull with after16242 := true })
        (.possessionResult false)
  /-- 16.2: "If a foul or violation: 16.2.1. is called against the thrower and the thrower
  attempts a pass, ... then play continues until possession has been established."
  (QP1-4, literal: 16.1 stopped play at the call; this fires on the later pass.) -/
  | r_16_2_1 {v : CallsView} {s : CallsSlice} {p : PendingCall} (hst : s.status = .stopped)
      (hp : s.slot = some p) (hk : p.kind.isFV = true) (ha : p.againstThrower = true)
      (hd : v.disc.isHeld = true) :
      Core .r_16_2_1 v s .pass (withCall s .continuing { p with throwInvolved := .pass }) .continues
  /-- 16.2.4: "Once possession has been established: 16.2.4.1. If the team that called the
  foul or violation gains or retains possession as a result of the pass, the play stands."
  (QP1-2: the slot is kept until "Play on".) Tied to a pass other than the pull
  (`throwInvolved = .pass`; DEC-001). -/
  | r_16_2_4_1 {v : CallsView} {s : CallsSlice} {e : Event} {p : PendingCall}
      (hst : s.status = .continuing) (hp : s.slot = some p) (hk : p.kind.isFV = true)
      (hest : (establishingTeam v e).isSome = true) (hct : p.callerTeam = establishingTeam v e)
      (hpi : p.throwInvolved = .pass) :
      Core .r_16_2_4_1 v s e { s with status := .awaitPlayOn } (.possessionResult true)
  /-- 16.2.4: "Once possession has been established: ... 16.2.4.2. If the team that called the
  foul or violation does not gain or retain possession as a result of the pass, play must be
  stopped." Tied to a pass other than the pull (DEC-001). -/
  | r_16_2_4_2 {v : CallsView} {s : CallsSlice} {e : Event} {p : PendingCall}
      (hst : s.status = .continuing) (hp : s.slot = some p) (hk : p.kind.isFV = true)
      (hest : (establishingTeam v e).isSome = true) (hct : p.callerTeam ≠ establishingTeam v e)
      (hpi : p.throwInvolved = .pass) :
      Core .r_16_2_4_2 v s e (withCall s .stopped { p with after16242 := true })
        (.possessionResult false)
  /-- 16.2.4: "Once possession has been established: 16.2.4.1. If the team that called the
  foul or violation gains or retains possession as a result of the pass, the play stands."
  Reading R2 of DEC-001 for a call tied to the pull: 7.1 "play commences with a throw by the
  defence, called a “pull”"; Definitions "Throw": "A pass is the equivalent of a throw".
  Reading R1 (Definitions "Pull": "The pull is not considered a legal pass") has no clause
  (A5). Provisional (DEC-001). -/
  | r_16_2_4_1_pull {v : CallsView} {s : CallsSlice} {e : Event} {p : PendingCall}
      (hst : s.status = .continuing) (hp : s.slot = some p) (hk : p.kind.isFV = true)
      (hest : (establishingTeam v e).isSome = true) (hct : p.callerTeam = establishingTeam v e)
      (hpi : p.throwInvolved = .pull) :
      Core .r_16_2_4_1_pull v s e { s with status := .awaitPlayOn } (.possessionResult true)
  /-- 16.2.4: "Once possession has been established: ... 16.2.4.2. If the team that called the
  foul or violation does not gain or retain possession as a result of the pass, play must be
  stopped." Reading R2 of DEC-001 for a call tied to the pull (7.1 "a throw by the defence,
  called a “pull”"; Definitions "Throw": "A pass is the equivalent of a throw"). Reading R1
  has no clause (A5). Provisional (DEC-001). -/
  | r_16_2_4_2_pull {v : CallsView} {s : CallsSlice} {e : Event} {p : PendingCall}
      (hst : s.status = .continuing) (hp : s.slot = some p) (hk : p.kind.isFV = true)
      (hest : (establishingTeam v e).isSome = true) (hct : p.callerTeam ≠ establishingTeam v e)
      (hpi : p.throwInvolved = .pull) :
      Core .r_16_2_4_2_pull v s e (withCall s .stopped { p with after16242 := true })
        (.possessionResult false)
  /-- 16.2.4.1: "Play can continue without a stoppage if the player who made the foul or
  violation call makes a “Play on” call as soon as possible." (Closes the call, QP1-2.) -/
  | r_16_2_4_1_playOn {v : CallsView} {s : CallsSlice} {p : PendingCall}
      (hst : s.status = .awaitPlayOn) (hp : s.slot = some p) :
      Core .r_16_2_4_1_playOn v s .playOn { s with status := .clear, slot := none }
        (resolvedOut v p .playedOn .playStands)
  /-- 16.2.4.2.1: "If the team that called the foul or violation believes that possession has
  been affected by the foul or violation, the disc will be returned to the thrower for a check
  (unless the specific rule says otherwise)." -/
  | r_16_2_4_2_1 {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (ha : p.after16242 = true) :
      Core .r_16_2_4_2_1 v s .claimAffected s (.directive .returnToThrower)
  /-- 19.1.6: "... play continues until either a player establishes possession, or the disc
  hits the ground. ... play restarts there after the stoppage." (The stop at the end of the
  continuation is read from "until", A30.) -/
  | r_19_1_6_end {v : CallsView} {s : CallsSlice} {e : Event} {p : PendingCall}
      (he : e.endsInjuryContinuation = true) (hst : s.status = .continuing)
      (hp : s.slot = some p) (hk : p.kind = .injury) :
      Core .r_19_1_6_end v s e { s with status := .stopped } (.continuationEnded .injury true)
  /-- 7.5.2: "If the offence chooses to call offside, they must let the disc hit the ground
  untouched and then resume play as if a brick has been called (no check is required)."
  (Status `clear`; the brick restart is P5.) -/
  | r_7_5_2_ground {v : CallsView} {s : CallsSlice} {z : Zone} {p : PendingCall}
      (hp : s.slot = some p) (hk : p.kind = .violation .offside) :
      Core .r_7_5_2_ground v s (.discDown z) { s with status := .clear }
        (.continuationEnded (.violation .offside) false)
  /-- 18.2.7: "If, after a travel infraction, the thrower throws an incomplete pass, play
  continues." -/
  | r_18_2_7 {v : CallsView} {s : CallsSlice} {e : Event} {p : PendingCall}
      (he : incompletePass v e = true) (hp : s.slot = some p) (hk : p.kind = .infraction .travel) :
      Core .r_18_2_7 v s e s (.continuationEnded (.infraction .travel) false)
  /-- Decision Q4: acceptance is an explicit response. (9.5.1, 9.5.2, 13.2.1, 13.12, 17.2.2,
  17.3.2, 17.8.2, 17.9.1, 18.2.5 use "accepted" without defining the act.) -/
  | q4_accept {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hk : p.kind ≠ .attempt) :
      Core .q4_accept v s (.respond .accept) { s with slot := none }
        (resolvedOut v p .accepted .none)
  /-- 18.2.5: "After an accepted travel infraction is called (“travel”), play does not
  stop." -/
  | r_18_2_5 {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hk : p.kind = .infraction .travel) :
      Core .r_18_2_5 v s (.respond .accept) { s with slot := none }
        (resolvedOut v p .accepted .none)
  /-- 17.6.1.3: "... the thrower may choose to call a contact infraction, by calling
  “Contact”. After a contact infraction that is not contested, play does not stop and the
  marker must resume the stall count at one (1)." (Stall part: P2.) -/
  | r_17_6_1_3 {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hk : p.kind = .infraction .contact) (hwc : p.wasContested = false) :
      Core .r_17_6_1_3 v s (.respond .accept) { s with slot := none }
        (resolvedOut v p .accepted .none)
  /-- 15.10: "If the player against whom the foul, infraction or violation has been called
  disagrees that it occurred, or does not think it is a correct call, they may call
  “Contest”." (QP1-1: opens discussion; status copied, §4.) -/
  | r_15_10 {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hk : p.kind.isFIV = true) (hwc : p.wasContested = false) :
      Core .r_15_10 v s (.respond .contest) { s with slot := some { p with wasContested := true } }
        (.contestOpened p.kind (sideOfSlot v p))
  /-- 18.1.2: "A marking infraction may be contested by the defence, in which case play
  stops." -/
  | r_18_1_2 {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hk : p.kind = .infraction .marking) (hwc : p.wasContested = false) :
      Core .r_18_1_2 v s (.respond .contest)
        (withCall s .stopped { p with wasContested := true }) (.contestOpened p.kind (sideOfSlot v p))
  /-- 18.1.2, second reading (A26, D1): the contact infraction (17.6.1.3) counted among the
  marking infractions ("Marking infractions include the following", 18.1.1). -/
  | r_18_1_2_contactReading {v : CallsView} {s : CallsSlice} {p : PendingCall}
      (hp : s.slot = some p) (hk : p.kind = .infraction .contact) (hwc : p.wasContested = false) :
      Core .r_18_1_2_contactReading v s (.respond .contest)
        (withCall s .stopped { p with wasContested := true }) (.contestOpened p.kind (sideOfSlot v p))
  /-- 18.2.8: "After a contested travel infraction where the thrower has not released a pass,
  play stops." -/
  | r_18_2_8 {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hk : p.kind = .infraction .travel) (hwc : p.wasContested = false) (hd : v.disc.isHeld = true) :
      Core .r_18_2_8 v s (.respond .contest)
        (withCall s .stopped { p with wasContested := true }) (.contestOpened p.kind (sideOfSlot v p))
  /-- 13.3: "If the opposition disagrees they may call "contest" and play must stop." -/
  | r_13_3_contest {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hk : p.kind.isTurnover = true) (hwc : p.wasContested = false) :
      Core .r_13_3_contest v s (.respond .contest)
        (withCall s .stopped { p with wasContested := true }) (.contestOpened p.kind (sideOfSlot v p))
  /-- 13.4: "After a “stall-out” call:" 13.4.2: "If the thrower made a completed pass, the
  thrower can contest if they believe it was not a “stall-out”, or there was a fast count
  immediately prior to the “stall-out”." (P3 touch T-C2, DEC-005: owned by Calls; the effect is
  that of `r_13_3_contest`. The belief is the judgment carried by the `respond contest` input.
  "A stall-out call": the slot is a 13.2 turnover call (`turnover true`) and the view bit
  `completedPass`, which Possession derives only while its snapshot records a stall-out call.
  A contest that has already been made cannot be made again: `wasContested = false`, as in
  `r_13_3_contest`.) -/
  | r_13_4_2 {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hk : p.kind = .turnover true) (hc : v.completedPass = true) (hwc : p.wasContested = false) :
      Core .r_13_4_2 v s (.respond .contest)
        (withCall s .stopped { p with wasContested := true }) (.contestOpened p.kind (sideOfSlot v p))
  /-- 14.2: "After a contested or retracted goal call play must restart with a check and the
  call is deemed to have been made when the player established possession." (contested) -/
  | r_14_2_contest {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hk : p.kind = .goal) (hwc : p.wasContested = false) :
      Core .r_14_2_contest v s (.respond .contest)
        (withCall s .stopped { p with wasContested := true }) (.contestOpened p.kind (sideOfSlot v p))
  /-- 15.11: "If a player making any call subsequently determines that their call was
  incorrect, they can retract the call, by calling "Retracted". Play resumes as if an
  accepted breach has been caused by that player." (Count part: P2.) -/
  | r_15_11 {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hc : p.callerTeam.isSome = true) (hk : p.kind ≠ .attempt) :
      Core .r_15_11 v s (.respond .retract) { s with slot := none }
        (resolvedOut v p .retracted .none)
  /-- 14.2: "After a contested or retracted goal call play must restart with a check ..."
  (retracted) -/
  | r_14_2_retract {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hk : p.kind = .goal) :
      Core .r_14_2_retract v s (.respond .retract) { s with status := .stopped, slot := none }
        (resolvedOut v p .retracted .none)
  /-- 16.3: "Regardless of when any call is made, if the players involved from both teams agree
  that the event or call did not affect the outcome, the play stands. This rule is not
  superseded by any other rule. 16.3.1. If the play resulted in a goal, the goal stands." -/
  | r_16_3_1 {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hg : v.goalScored = true) :
      Core .r_16_3_1 v s (.respond .noEffect) { s with slot := none }
        (resolvedOut v p .noEffect .goalStands)
  /-- 16.3.2: "If the play did not result in a goal the affected players may make up any
  positional disadvantage caused by the event or call and restart play with a check." -/
  | r_16_3_2 {v : CallsView} {s : CallsSlice} {p : PendingCall} (hp : s.slot = some p)
      (hg : v.goalScored = false) :
      Core .r_16_3_2 v s (.respond .noEffect) { s with status := .stopped, slot := none }
        (resolvedOut v p .noEffect .playStands)
  /-- 15.9: "After a player initiates a stoppage incorrectly, including after mishearing a
  call, not knowing the rules, or not making the call immediately: 15.9.1. if the opposition
  gains or retains possession, any subsequent play stands." ("The opposition gains or
  retains possession" is read as: the current offence is not the caller's team.) -/
  | r_15_9_1 {v : CallsView} {s : CallsSlice} {p : PendingCall} {t : ThrowerRef}
      (hp : s.slot = some p) (hc : p.callerTeam.isSome = true)
      (ho : p.callerTeam ≠ some v.offence) :
      Core .r_15_9_1 v s (.respond (.incorrect t)) { s with slot := none }
        (resolvedOut v p .incorrect .playStands)
  /-- 15.9.2: "if the opposition does not gain or retain possession, the disc must be returned
  to the last non-disputed thrower, unless 16.3 applies." -/
  | r_15_9_2 {v : CallsView} {s : CallsSlice} {p : PendingCall} {t : ThrowerRef}
      (hp : s.slot = some p) (ho : p.callerTeam = some v.offence) :
      Core .r_15_9_2 v s (.respond (.incorrect t)) { s with slot := none }
        (resolvedOut v p .incorrect (.returnToLastNonDisputed t))
  /-- 1.12: "If after discussion players cannot agree, or it is not clear and obvious:
  1.12.1. what occurred in a play, or 1.12.2. what would most likely have occurred in a play,
  the disc must be returned to the last non-disputed thrower." -/
  | r_1_12 {v : CallsView} {s : CallsSlice} {p : PendingCall} {t : ThrowerRef}
      (hp : s.slot = some p) :
      Core .r_1_12 v s (.respond (.cannotAgree t)) { s with slot := none }
        (resolvedOut v p .unresolved (.returnToLastNonDisputed t))
  /-- 13.3: "If, after discussion, players cannot agree or it is unclear what occurred in the
  play, the disc must be returned to the last non-disputed thrower." -/
  | r_13_3_unresolved {v : CallsView} {s : CallsSlice} {p : PendingCall} {t : ThrowerRef}
      (hp : s.slot = some p) (hk : p.kind.isTurnover = true) (hwc : p.wasContested = true) :
      Core .r_13_3_unresolved v s (.respond (.cannotAgree t)) { s with slot := none }
        (resolvedOut v p .unresolved (.returnToLastNonDisputed t))
  /-- 10.4: "Prior to the check the person checking the disc in, and the nearest opposition
  player, must verify that their own team-mates are ready, and positioned as per 10.2." -/
  | r_10_4 {v : CallsView} {s : CallsSlice} {side : Side} (hc : checkPhase v s = true) :
      Core .r_10_4 v s (.verify side) (setVerified s side) .quiet
  /-- 10.5: "If there is an unnecessary delay in checking the disc in, the opposition may give
  a warning (“Delay of Game”)." -/
  | r_10_5_warning {v : CallsView} {s : CallsSlice} {giver : Side} (hc : checkPhase v s = true) :
      Core .r_10_5_warning v s (.delayWarning .check giver)
        { s with warnedBy := some (v.teamOf giver) } .quiet
  /-- 10.5: "If the delay continues, the team that gave the warning may check the disc in by
  calling “Disc In”, without verification from the opposition, but only if the team checking
  the disc in are all stationary, and positioned as per 10.2." (`check` has no actor: "the
  team that gave the warning" is read as "a warning was given", A12.) -/
  | r_10_5_discIn {v : CallsView} {s : CallsSlice} {w : Bool} (hc : checkPhase v s = true)
      (hs : checkSlotOk s = true) (hw : s.warnedBy.isSome = true) :
      Core .r_10_5_discIn v s (.check (.warnedDiscIn true) w) (checkedIn s)
        (.checkedIn (s.verifiedO && s.verifiedD))
  /-- 10.6: "To restart play with a check: 10.6.1. when the thrower has the disc: 10.6.1.1. if
  there is a defender within reach, the defender must touch the disc." -/
  | r_10_6_1_1 {v : CallsView} {s : CallsSlice} (hc : checkPhase v s = true)
      (hs : checkSlotOk s = true) (hd : v.disc.isHeld = true) :
      Core .r_10_6_1_1 v s (.check .defenderTouch true) (checkedIn s)
        (.checkedIn (s.verifiedO && s.verifiedD))
  /-- 10.6.1.2: "if there is not a defender within reach, the thrower must touch the disc to
  the ground and may call “Disc In”." -/
  | r_10_6_1_2 {v : CallsView} {s : CallsSlice} (hc : checkPhase v s = true)
      (hs : checkSlotOk s = true) (hd : v.disc.isHeld = true) :
      Core .r_10_6_1_2 v s (.check .throwerGroundTouch false) (checkedIn s)
        (.checkedIn (s.verifiedO && s.verifiedD))
  /-- 10.6.2: "when the disc is on the ground, the defender nearest to the disc must call
  “Disc In”." -/
  | r_10_6_2 {v : CallsView} {s : CallsSlice} {w : Bool} (hc : checkPhase v s = true)
      (hs : checkSlotOk s = true) (hd : v.disc.isOnGround = true) :
      Core .r_10_6_2 v s (.check .groundDiscIn w) (checkedIn s)
        (.checkedIn (s.verifiedO && s.verifiedD))
  /-- 4.5: "After a goal is scored, and the game has not been won or half time has not been
  reached: 4.5.1. the next point starts immediately; ..." (P5; DEC-012: the start of the point
  is the input event `pointStarts`; DEC-014: every module resets its own slice through its own
  `r_4_5`, all reading `newPointDue`, `newPoint_sync`). Calls' slice returns to `init` (P1 §8:
  "P5 must reset Calls' slice at the start of a point"). GAP-014 (K1): a contested or
  retracted goal call still pending (14.2 "play must restart with a check") is discarded. -/
  | r_4_5 {v : CallsView} {s : CallsSlice} (h : v.newPointDue = true) :
      Core .r_4_5 v s .pointStarts init .quiet
  /-- 16.1: "Whenever a foul or violation call is made, or a player attempts to stop play in any
  way, play stops immediately and no turnover is possible (unless in situations specified in 15.9,
  16.2, and 16.3)." (P6 touch, DEC-036: a non-call stop attempt, `timeOut r` or `equipmentFix r`.
  The guard is only what 16.1 says: play is live and the slot is free; nothing about whether the
  time-out is permitted. Whether the stoppage was incorrect is the 15.9 input `respond (incorrect
  t)`.) -/
  | r_16_1_attempt_noCall {v : CallsView} {s : CallsSlice} {e : Event} {r : Role}
      (he : attemptCaller e = some r) (hl : v.live = true) (hs : s.slot = none) :
      Core .r_16_1_attempt_noCall v s e
        (withCall s .stopped (PendingCall.new .attempt (some (v.teamOf r.side)) false v.disc.throwNow))
        (.made .attempt (some r.side) true)

/-! ## Executable clauses -/

/-- `if b then some x else none`. -/
def guardIf {α : Type} (b : Bool) (x : α) : Option α := if b then some x else none

@[simp] theorem guardIf_eq_some {α : Type} {b : Bool} {x y : α} :
    guardIf b x = some y ↔ b = true ∧ x = y := by
  cases b <;> simp [guardIf]

/-! One executable function per constructor (same guard, same result). -/

def fire_r_16_1_call (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a _ =>
    guardIf (t.toSlotKind.isFV && s.slot.isNone)
      (withCall s .stopped (newCall v t r a v.disc.throwNow), .made t.toSlotKind (some r.side) true)
  | _ => none

def fire_r_16_1_attempt (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a _ =>
    guardIf (t.toSlotKind.isAttempt && s.slot.isNone)
      (withCall s .stopped (newCall v t r a v.disc.throwNow), .made t.toSlotKind (some r.side) true)
  | _ => none

def fire_r_19_2_1 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a _ =>
    guardIf (t.toSlotKind == .technical && s.slot.isNone)
      (withCall s .stopped (newCall v t r a v.disc.throwNow), .made t.toSlotKind (some r.side) true)
  | _ => none

def fire_r_15_2 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a _ =>
    guardIf (t.toSlotKind.isInfraction && s.slot.isNone)
      (withCall s s.status (newCall v t r a v.disc.throwNow), .made t.toSlotKind (some r.side) false)
  | _ => none

def fire_r_13_3_call (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a _ =>
    guardIf (t.toSlotKind.isTurnover && s.slot.isNone)
      (withCall s s.status (newCall v t r a v.disc.throwNow), .made t.toSlotKind (some r.side) false)
  | _ => none

def fire_r_13_2_stop (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a _ =>
    guardIf (t.toSlotKind == .turnover true && s.slot.isNone)
      (withCall s .stopped (newCall v t r a v.disc.throwNow), .made t.toSlotKind (some r.side) true)
  | _ => none

def fire_r_14_2_call (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a _ =>
    guardIf (t.toSlotKind == .goal && s.slot.isNone)
      (withCall s .stopped (newCall v t r a v.disc.throwNow), .made t.toSlotKind (some r.side) true)
  | _ => none

def fire_r_15_7 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .discuss =>
    guardIf s.slot.isNone
      (withCall s .stopped (PendingCall.new .discussion none false v.disc.throwNow),
       .made .discussion none true)
  | _ => none

def fire_r_18_1_4 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a _ =>
    guardIf (t.toSlotKind == .violation .marking && t.hasGround && s.slot.isNone)
      (withCall s .stopped (newCall v t r a v.disc.throwNow), .made t.toSlotKind (some r.side) true)
  | _ => none

def fire_r_18_2_6 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a _ =>
    guardIf (t.toSlotKind == .violation .travel && s.slot.isNone)
      (withCall s .stopped (newCall v t r a v.disc.throwNow), .made t.toSlotKind (some r.side) true)
  | _ => none

def fire_r_19_1_6 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a _ =>
    guardIf (t.toSlotKind == .injury && s.slot.isNone && v.disc.isInAir)
      (withCall s .continuing (newCall v t r a v.disc.throwOf), .continues)
  | _ => none

def fire_r_16_2_2 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a tm =>
    guardIf (t.toSlotKind.isFV && r == .thrower && tm == .duringThrow && s.slot.isNone &&
        v.disc.isHeld)
      (withCall s .continuing (newCall v t r a .pass), .continues)
  | _ => none

def fire_r_16_2_3_called (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a _ =>
    guardIf (t.toSlotKind.isFV && s.slot.isNone && v.disc.isInAir)
      (withCall s .continuing (newCall v t r a v.disc.throwOf), .continues)
  | _ => none

def fire_r_16_2_3_occurs (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a tm =>
    guardIf (t.toSlotKind.isFV && tm == .breachInAir && s.slot.isNone &&
        v.disc.isInAirCaughtGround)
      (withCall s .continuing (newCall v t r a v.disc.throwOf), .continues)
  | _ => none

def fire_r_16_2_4_1_late (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a tm =>
    guardIf (t.toSlotKind.isFV && tm == .breachInAir && s.slot.isNone && v.disc == .held false &&
        r.side == .offence)
      (withCall s .awaitPlayOn (newCall v t r a .pass), .possessionResult true)
  | _ => none

def fire_r_16_2_4_1_late_pull (v : CallsView) (s : CallsSlice) :
    Event → Option (CallsSlice × CallOutcome)
  | .call t r a tm =>
    guardIf (t.toSlotKind.isFV && tm == .breachInAir && s.slot.isNone && v.disc == .held true &&
        r.side == .offence)
      (withCall s .awaitPlayOn (newCall v t r a .pull), .possessionResult true)
  | _ => none

def fire_r_16_2_4_2_late (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .call t r a tm =>
    guardIf (t.toSlotKind.isFV && tm == .breachInAir && s.slot.isNone && v.disc == .held false &&
        r.side == .defence)
      (withCall s .stopped { newCall v t r a .pass with after16242 := true },
       .possessionResult false)
  | _ => none

def fire_r_16_2_4_2_late_pull (v : CallsView) (s : CallsSlice) :
    Event → Option (CallsSlice × CallOutcome)
  | .call t r a tm =>
    guardIf (t.toSlotKind.isFV && tm == .breachInAir && s.slot.isNone && v.disc == .held true &&
        r.side == .defence)
      (withCall s .stopped { newCall v t r a .pull with after16242 := true },
       .possessionResult false)
  | _ => none

def fire_r_16_2_1 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .pass =>
    s.slot.bind fun p =>
      guardIf (s.status == .stopped && p.kind.isFV && p.againstThrower && v.disc.isHeld)
        (withCall s .continuing { p with throwInvolved := .pass }, .continues)
  | _ => none

def fire_r_16_2_4_1 (v : CallsView) (s : CallsSlice) (e : Event) :
    Option (CallsSlice × CallOutcome) :=
  s.slot.bind fun p =>
    guardIf (s.status == .continuing && p.kind.isFV && (establishingTeam v e).isSome &&
        p.callerTeam == establishingTeam v e && p.throwInvolved == .pass)
      ({ s with status := .awaitPlayOn }, .possessionResult true)

def fire_r_16_2_4_1_pull (v : CallsView) (s : CallsSlice) (e : Event) :
    Option (CallsSlice × CallOutcome) :=
  s.slot.bind fun p =>
    guardIf (s.status == .continuing && p.kind.isFV && (establishingTeam v e).isSome &&
        p.callerTeam == establishingTeam v e && p.throwInvolved == .pull)
      ({ s with status := .awaitPlayOn }, .possessionResult true)

def fire_r_16_2_4_2 (v : CallsView) (s : CallsSlice) (e : Event) :
    Option (CallsSlice × CallOutcome) :=
  s.slot.bind fun p =>
    guardIf (s.status == .continuing && p.kind.isFV && (establishingTeam v e).isSome &&
        p.callerTeam != establishingTeam v e && p.throwInvolved == .pass)
      (withCall s .stopped { p with after16242 := true }, .possessionResult false)

def fire_r_16_2_4_2_pull (v : CallsView) (s : CallsSlice) (e : Event) :
    Option (CallsSlice × CallOutcome) :=
  s.slot.bind fun p =>
    guardIf (s.status == .continuing && p.kind.isFV && (establishingTeam v e).isSome &&
        p.callerTeam != establishingTeam v e && p.throwInvolved == .pull)
      (withCall s .stopped { p with after16242 := true }, .possessionResult false)

def fire_r_16_2_4_1_playOn (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .playOn =>
    s.slot.bind fun p =>
      guardIf (s.status == .awaitPlayOn)
        ({ s with status := .clear, slot := none }, resolvedOut v p .playedOn .playStands)
  | _ => none

def fire_r_16_2_4_2_1 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .claimAffected =>
    s.slot.bind fun p => guardIf p.after16242 (s, .directive .returnToThrower)
  | _ => none

def fire_r_19_1_6_end (v : CallsView) (s : CallsSlice) (e : Event) :
    Option (CallsSlice × CallOutcome) :=
  s.slot.bind fun p =>
    guardIf (e.endsInjuryContinuation && s.status == .continuing && p.kind == .injury)
      ({ s with status := .stopped }, .continuationEnded .injury true)

def fire_r_7_5_2_ground (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .discDown _ =>
    s.slot.bind fun p =>
      guardIf (p.kind == .violation .offside)
        ({ s with status := .clear }, .continuationEnded (.violation .offside) false)
  | _ => none

def fire_r_18_2_7 (v : CallsView) (s : CallsSlice) (e : Event) :
    Option (CallsSlice × CallOutcome) :=
  s.slot.bind fun p =>
    guardIf (incompletePass v e && p.kind == .infraction .travel)
      (s, .continuationEnded (.infraction .travel) false)

def fire_q4_accept (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .accept =>
    s.slot.bind fun p =>
      guardIf (p.kind != .attempt) ({ s with slot := none }, resolvedOut v p .accepted .none)
  | _ => none

def fire_r_18_2_5 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .accept =>
    s.slot.bind fun p =>
      guardIf (p.kind == .infraction .travel)
        ({ s with slot := none }, resolvedOut v p .accepted .none)
  | _ => none

def fire_r_17_6_1_3 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .accept =>
    s.slot.bind fun p =>
      guardIf (p.kind == .infraction .contact && !p.wasContested)
        ({ s with slot := none }, resolvedOut v p .accepted .none)
  | _ => none

def fire_r_15_10 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .contest =>
    s.slot.bind fun p =>
      guardIf (p.kind.isFIV && !p.wasContested)
        ({ s with slot := some { p with wasContested := true } },
         .contestOpened p.kind (sideOfSlot v p))
  | _ => none

def fire_r_18_1_2 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .contest =>
    s.slot.bind fun p =>
      guardIf (p.kind == .infraction .marking && !p.wasContested)
        (withCall s .stopped { p with wasContested := true },
         .contestOpened p.kind (sideOfSlot v p))
  | _ => none

def fire_r_18_1_2_contactReading (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .contest =>
    s.slot.bind fun p =>
      guardIf (p.kind == .infraction .contact && !p.wasContested)
        (withCall s .stopped { p with wasContested := true },
         .contestOpened p.kind (sideOfSlot v p))
  | _ => none

def fire_r_18_2_8 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .contest =>
    s.slot.bind fun p =>
      guardIf (p.kind == .infraction .travel && !p.wasContested && v.disc.isHeld)
        (withCall s .stopped { p with wasContested := true },
         .contestOpened p.kind (sideOfSlot v p))
  | _ => none

def fire_r_13_3_contest (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .contest =>
    s.slot.bind fun p =>
      guardIf (p.kind.isTurnover && !p.wasContested)
        (withCall s .stopped { p with wasContested := true },
         .contestOpened p.kind (sideOfSlot v p))
  | _ => none

def fire_r_13_4_2 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .contest =>
    s.slot.bind fun p =>
      guardIf (p.kind == .turnover true && v.completedPass && !p.wasContested)
        (withCall s .stopped { p with wasContested := true },
         .contestOpened p.kind (sideOfSlot v p))
  | _ => none

def fire_r_14_2_contest (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .contest =>
    s.slot.bind fun p =>
      guardIf (p.kind == .goal && !p.wasContested)
        (withCall s .stopped { p with wasContested := true },
         .contestOpened p.kind (sideOfSlot v p))
  | _ => none

def fire_r_15_11 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .retract =>
    s.slot.bind fun p =>
      guardIf (p.callerTeam.isSome && p.kind != .attempt)
        ({ s with slot := none }, resolvedOut v p .retracted .none)
  | _ => none

def fire_r_14_2_retract (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .retract =>
    s.slot.bind fun p =>
      guardIf (p.kind == .goal)
        ({ s with status := .stopped, slot := none }, resolvedOut v p .retracted .none)
  | _ => none

def fire_r_16_3_1 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .noEffect =>
    s.slot.bind fun p =>
      guardIf v.goalScored ({ s with slot := none }, resolvedOut v p .noEffect .goalStands)
  | _ => none

def fire_r_16_3_2 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond .noEffect =>
    s.slot.bind fun p =>
      guardIf (!v.goalScored)
        ({ s with status := .stopped, slot := none }, resolvedOut v p .noEffect .playStands)
  | _ => none

def fire_r_15_9_1 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond (.incorrect _) =>
    s.slot.bind fun p =>
      guardIf (p.callerTeam.isSome && p.callerTeam != some v.offence)
        ({ s with slot := none }, resolvedOut v p .incorrect .playStands)
  | _ => none

def fire_r_15_9_2 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond (.incorrect t) =>
    s.slot.bind fun p =>
      guardIf (p.callerTeam == some v.offence)
        ({ s with slot := none }, resolvedOut v p .incorrect (.returnToLastNonDisputed t))
  | _ => none

def fire_r_1_12 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond (.cannotAgree t) =>
    s.slot.bind fun p =>
      guardIf true ({ s with slot := none }, resolvedOut v p .unresolved (.returnToLastNonDisputed t))
  | _ => none

def fire_r_13_3_unresolved (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .respond (.cannotAgree t) =>
    s.slot.bind fun p =>
      guardIf (p.kind.isTurnover && p.wasContested)
        ({ s with slot := none }, resolvedOut v p .unresolved (.returnToLastNonDisputed t))
  | _ => none

def fire_r_10_4 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .verify side =>
    guardIf (checkPhase v s) (setVerified s side, .quiet)
  | _ => none

def fire_r_10_5_warning (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .delayWarning .check giver =>
    guardIf (checkPhase v s) ({ s with warnedBy := some (v.teamOf giver) }, .quiet)
  | _ => none

def fire_r_10_5_discIn (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .check (.warnedDiscIn true) _ =>
    guardIf (checkPhase v s && checkSlotOk s && s.warnedBy.isSome)
      (checkedIn s, .checkedIn (s.verifiedO && s.verifiedD))
  | _ => none

def fire_r_10_6_1_1 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .check .defenderTouch true =>
    guardIf (checkPhase v s && checkSlotOk s && v.disc.isHeld)
      (checkedIn s, .checkedIn (s.verifiedO && s.verifiedD))
  | _ => none

def fire_r_10_6_1_2 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .check .throwerGroundTouch false =>
    guardIf (checkPhase v s && checkSlotOk s && v.disc.isHeld)
      (checkedIn s, .checkedIn (s.verifiedO && s.verifiedD))
  | _ => none

def fire_r_10_6_2 (v : CallsView) (s : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .check .groundDiscIn _ =>
    guardIf (checkPhase v s && checkSlotOk s && v.disc.isOnGround)
      (checkedIn s, .checkedIn (s.verifiedO && s.verifiedD))
  | _ => none

def fire_r_16_1_attempt_noCall (v : CallsView) (s : CallsSlice) (e : Event) :
    Option (CallsSlice × CallOutcome) :=
  (attemptCaller e).bind fun r =>
    guardIf (v.live && s.slot.isNone)
      (withCall s .stopped (PendingCall.new .attempt (some (v.teamOf r.side)) false v.disc.throwNow),
       .made .attempt (some r.side) true)

def fire_r_4_5 (v : CallsView) (_ : CallsSlice) : Event → Option (CallsSlice × CallOutcome)
  | .pointStarts => guardIf v.newPointDue (init, .quiet)
  | _ => none

/-- The executable version of each constructor: `fire c v s e = some (s', o)` iff
`Core c v s e s' o` (`core_iff`). -/
def fire : Clause → CallsView → CallsSlice → Event → Option (CallsSlice × CallOutcome)
  | .r_16_1_call => fire_r_16_1_call
  | .r_16_1_attempt => fire_r_16_1_attempt
  | .r_19_2_1 => fire_r_19_2_1
  | .r_15_2 => fire_r_15_2
  | .r_13_3_call => fire_r_13_3_call
  | .r_13_2_stop => fire_r_13_2_stop
  | .r_14_2_call => fire_r_14_2_call
  | .r_15_7 => fire_r_15_7
  | .r_18_1_4 => fire_r_18_1_4
  | .r_18_2_6 => fire_r_18_2_6
  | .r_19_1_6 => fire_r_19_1_6
  | .r_16_2_2 => fire_r_16_2_2
  | .r_16_2_3_called => fire_r_16_2_3_called
  | .r_16_2_3_occurs => fire_r_16_2_3_occurs
  | .r_16_2_4_1_late => fire_r_16_2_4_1_late
  | .r_16_2_4_2_late => fire_r_16_2_4_2_late
  | .r_16_2_4_1_late_pull => fire_r_16_2_4_1_late_pull
  | .r_16_2_4_2_late_pull => fire_r_16_2_4_2_late_pull
  | .r_16_2_1 => fire_r_16_2_1
  | .r_16_2_4_1 => fire_r_16_2_4_1
  | .r_16_2_4_2 => fire_r_16_2_4_2
  | .r_16_2_4_1_pull => fire_r_16_2_4_1_pull
  | .r_16_2_4_2_pull => fire_r_16_2_4_2_pull
  | .r_16_2_4_1_playOn => fire_r_16_2_4_1_playOn
  | .r_16_2_4_2_1 => fire_r_16_2_4_2_1
  | .r_19_1_6_end => fire_r_19_1_6_end
  | .r_7_5_2_ground => fire_r_7_5_2_ground
  | .r_18_2_7 => fire_r_18_2_7
  | .q4_accept => fire_q4_accept
  | .r_18_2_5 => fire_r_18_2_5
  | .r_17_6_1_3 => fire_r_17_6_1_3
  | .r_15_10 => fire_r_15_10
  | .r_18_1_2 => fire_r_18_1_2
  | .r_18_1_2_contactReading => fire_r_18_1_2_contactReading
  | .r_18_2_8 => fire_r_18_2_8
  | .r_13_3_contest => fire_r_13_3_contest
  | .r_13_4_2 => fire_r_13_4_2
  | .r_14_2_contest => fire_r_14_2_contest
  | .r_15_11 => fire_r_15_11
  | .r_14_2_retract => fire_r_14_2_retract
  | .r_16_3_1 => fire_r_16_3_1
  | .r_16_3_2 => fire_r_16_3_2
  | .r_15_9_1 => fire_r_15_9_1
  | .r_15_9_2 => fire_r_15_9_2
  | .r_1_12 => fire_r_1_12
  | .r_13_3_unresolved => fire_r_13_3_unresolved
  | .r_10_4 => fire_r_10_4
  | .r_10_5_warning => fire_r_10_5_warning
  | .r_10_5_discIn => fire_r_10_5_discIn
  | .r_10_6_1_1 => fire_r_10_6_1_1
  | .r_10_6_1_2 => fire_r_10_6_1_2
  | .r_10_6_2 => fire_r_10_6_2
  | .r_4_5 => fire_r_4_5
  | .r_16_1_attempt_noCall => fire_r_16_1_attempt_noCall

end UltimateLEAN.Play.Calls
