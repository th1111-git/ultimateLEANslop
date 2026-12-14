import UltimateLEAN.Play.Stall

/-!
# Possession: slice, view, signals and helpers (phase P3; proposal `proposals/P3-stepA.md` §3)

Possession is the first tier-3 stage (PLAN.md §2.2). It owns the team in possession, the disc
state (E-P3-1), the last two throwers' teams (Q3), the 8.1.2 pivot requirement, the 8.5.2
warning, the 13.5 / 13.6 / 13.12 facts and its own call snapshot `pcall` (E-P3-2, E-P3-7,
DEC-005). It reads Calls' outcome on the same event (tier 1; the tier-2 `Remedy` is quiet
until P5–P7 and is not an input yet) and the pre-state of Calls and StallCount through its
`View`. Its output is the turnover signal (Definitions, "Turnover").

This file contains no rules (types and definitions only).
-/

namespace UltimateLEAN.Play.Possession

open Calls (DiscView CallOutcome PlayStatus)

/-! ## The disc (§3.1) -/

/-- A throw in flight: a pass, or the pull. `touchedByOffence`: 13.1.4 "the offence touches the
disc before it hits the ground" (E-P3-1: Possession owns this fact). -/
inductive Flight
  | pass
  | pull (touchedByOffence : Bool)
  deriving DecidableEq, Repr

def Flight.isPull : Flight → Bool
  | .pass => false
  | .pull _ => true

/-- A catch touches the pull: if the offence (or both) catch it, the offence has touched it. -/
def Flight.touch (c : Catcher) : Flight → Flight
  | .pass => .pass
  | .pull t => .pull (t || c != .defence)

/-- The other side of a catch when the team in possession changes (roles are relative, Q13);
a simultaneous catch stays simultaneous. -/
def _root_.UltimateLEAN.Play.Catcher.flip : Catcher → Catcher
  | .offence => .defence
  | .defence => .offence
  | .both => .both

/-- The disc state (19 values):
* `notInPlay`: 8.1.1 (driven by P5; owned here, E-P3-1);
* `held pull`: a player of the team in possession holds the disc; `pull`: the last throw was
  the pull (DEC-001);
* `inAir f`: a throw is in flight (Definitions "Throw");
* `caught by f`: caught, possession not yet established (Q10; 12.1);
* `onGround pull`: on the ground (8.1.4);
* `awarded pull`: DEC-004: possession has passed to the team, but no player of it has yet picked
  up the disc or been given it (Definitions, "Possession of the disc": "picked up, or is given
  to them"). Only `pickUp` leaves it. -/
inductive DiscState
  | notInPlay
  | held (pull : Bool)
  | inAir (f : Flight)
  | caught (by_ : Catcher) (f : Flight)
  | onGround (pull : Bool)
  | awarded (pull : Bool)
  deriving DecidableEq, Repr

namespace DiscState

/-- The DEC-001 pull flag: the last throw was the pull. -/
def pullFlag : DiscState → Bool
  | .notInPlay => false
  | .held p => p
  | .inAir f => f.isPull
  | .caught _ f => f.isPull
  | .onGround p => p
  | .awarded p => p

def isHeld : DiscState → Bool
  | .held _ => true
  | _ => false

def isCaught : DiscState → Bool
  | .caught _ _ => true
  | _ => false

def isOnGround : DiscState → Bool
  | .onGround _ => true
  | _ => false

def isInAir : DiscState → Bool
  | .inAir _ => true
  | _ => false

/-- The disc may be picked up, or given (Definitions "Possession of the disc"; DEC-004). -/
def isLoose : DiscState → Bool
  | .onGround _ | .awarded _ => true
  | _ => false

/-- 13.1.1: the disc can come down: it is in the air or caught (B19: not from `held`). -/
def downable : DiscState → Bool
  | .inAir _ | .caught _ _ => true
  | _ => false

/-- 13.1.3: the disc can become out-of-bounds: in the air or on the ground (a caught disc
going out is P4, 11.x). -/
def outable : DiscState → Bool
  | .inAir _ | .onGround _ => true
  | _ => false

/-- DEC-004: a transfer turns a held disc into `awarded`; every other disc state stays
physical. A caught disc stays with the player who traps it; that player's side is relative to
the offence (roles are relative, Q13), so when the team in possession changes the side flips
(`Catcher.flip`; a simultaneous catch stays simultaneous). -/
def award : DiscState → DiscState
  | .held p => .awarded p
  | .caught c f => .caught c.flip f
  | d => d

/-- The disc comes down (13.1.1). In the air: it is on the ground. Caught: the catching player
still traps it (if the team in possession changes, `award` flips the catcher's side). -/
def downDisc : DiscState → DiscState
  | .inAir f => .onGround f.isPull
  | d => d

/-- The disc goes out (13.1.3): it is (out-of-bounds) on the ground. -/
def outDisc : DiscState → DiscState
  | .inAir f => .onGround f.isPull
  | .onGround p => .onGround p
  | d => d

/-- The disc as Calls and StallCount see it (`Calls.DiscView`). A simultaneous catch is seen as
a catch by the offence (12.3; Calls uses the catcher only at `possessionEstablished`). -/
def view : DiscState → DiscView
  | .notInPlay => .notInPlay
  | .held p => .held p
  | .inAir f => .inAir f.isPull
  | .caught .defence f => .caught .defence f.isPull
  | .caught _ f => .caught .offence f.isPull
  | .onGround p => .onGround p
  | .awarded p => .awarded p

end DiscState

/-! ## Pivot requirement and the call snapshot -/

/-- 8.1.2: "When the disc must be carried to the pivot location after the pull or a turnover,
until a pivot point is established". -/
inductive PivotReq
  | none
  | afterPull
  | afterTurnover
  deriving DecidableEq, Repr

/-- Possession's call snapshot (E-P3-2, E-P3-7, DEC-005; 10 values):
* `none`;
* `receiving`: an offensive receiving foul call is pending (13.2.1);
* `atTen`: reading (a0) of 13.2.2 has transferred possession at the "ten" `utter`;
* `called13_2 stallOut effected`: a 13.2 turnover call was made; `effected`: reading (a) or (a0)
  has transferred possession;
* `stallOutIncomplete effected`: the stalled thrower's pass after the stall-out call was
  incomplete (13.4.3);
* `stallOutStands`: 13.4.3 has applied ("the turnover stands"). Never a guard that blocks a
  return (DEC-005). -/
inductive PCall
  | none
  | receiving
  | atTen
  | called13_2 (stallOut : Bool) (effected : Bool)
  | stallOutIncomplete (effected : Bool)
  | stallOutStands
  deriving DecidableEq, Repr

/-- `N` (proposal §4): on an incomplete-pass event, a pending stall-out call records that the
stalled thrower's pass was incomplete (13.4.3, DEC-005). -/
def PCall.notePass : PCall → PCall
  | .called13_2 true e => .stallOutIncomplete e
  | p => p

/-- A stall-out call is recorded. -/
def PCall.isStallOutCall : PCall → Bool
  | .called13_2 true _ => true
  | _ => false

/-! ## The slice (§3.1) -/

/-- The Possession slice (raw size 5,253,120, DEC-006). -/
structure Slice where
  /-- The team in possession (Definitions "Possession of the disc", last paragraph). -/
  offence : Team
  disc : DiscState
  /-- The team of the last thrower (Definitions "Thrower"; Q3). -/
  lastThrower : Option Team
  /-- The team of the thrower before that (Q3: "last non-disputed thrower" ∈ {current,
  previous}). -/
  prevThrower : Option Team
  /-- 13.2.2: the last pass was released after the marker started to say "ten". -/
  lastThrowLate : Bool
  /-- 13.6: the holder is "the player in possession after a turnover, or after a pull that has
  already hit the ground". -/
  firstPossessor : Bool
  /-- 8.1.2. -/
  pivotReq : PivotReq
  /-- 9.3.1, second disjunct ("once a pivot point is established after a turnover"); read by
  StallCount. -/
  pivotAfterTurnover : Bool
  /-- 8.5.2 / 8.5.2.1: a delay warning has been given; read by StallCount. -/
  retrievalWarned : Bool
  /-- 13.5.1, 13.5.2, 13.6: a specific player must establish possession. -/
  designated : Bool
  /-- 13.6, 13.12, 13.4.3: "restart (play) with a check". -/
  checkRequired : Bool
  /-- 13.12, reading R-acc: an accepted turnover. -/
  acceptedTurnover : Bool
  /-- 13.12, reading R-unc: a 13.1 turnover that has not been called. -/
  uncalledTurnover : Bool
  pcall : PCall
  /-- 13.4.2 "the thrower made a completed pass" (DEC-006): the offence's last pass was caught
  by the offence, and the marker had started "ten" in the count on its thrower before the
  catch. (The contract's third part, "no new count on the receiver has reached ten since", is
  tested at the read, `completedPass`.) -/
  stalledPassCompleted : Bool
  deriving DecidableEq, Repr

/-! ## The view (§3.2) -/

/-- StallCount's count, as 13.2.2 needs it: "nine" has been said (the next `utter` starts
"ten"), "ten" has been started, or anything else. -/
inductive CountAt
  | other
  | nine
  | ten
  deriving DecidableEq, Repr

/-- The read-only view of the pre-state (288 values). Owners: `callsStatus`,
`stallOutContested` Calls (`stallOutContested`: the pending call is a 13.2 turnover call and
has been contested, DEC-005); `countAt`, `offenceAtCall` StallCount (DEC-002); `otherStoppage`
P6 (stand-in); `fastClaimPending` StallCount (DEC-007). -/
structure View where
  callsStatus : PlayStatus
  otherStoppage : Bool
  countAt : CountAt
  offenceAtCall : Option Team
  stallOutContested : Bool
  /-- StallCount's pending call carries a 13.4.1 fast-count claim (`PendingSC.fastClaim`, owner
  StallCount; DEC-007). A `respond accept` then accepts the claim (13.4.1: "the play is treated
  as either an accepted defensive breach (9.5.1) or a contested stall-out (9.5.3)"), not a 13.2
  turnover. -/
  fastClaimPending : Bool
  /-- P4 touch T-P2 (B6 reading I2): the pivot location is where the disc lies (owner FieldLoc,
  `Field.discAtPivot`; `false` in the P2 / P3 harnesses, which have no Field). -/
  discAtPivot : Bool := false
  /-- P5 (DEC-014, DEC-018): 4.5's condition, projected by the harness (`false` in P2–P4). -/
  newPointDue : Bool := false
  /-- P5 (DEC-020): the team that scored, recorded by Score at the goal (`none` in P2–P4). -/
  scorer : Option Team := none
  /-- P6 (proposal P6 §3.2, E-P6-4): Stoppages' record is an injury (19.1) of a player of the
  team in possession who held the disc at the call (19.1.4 "If the injured player had
  established possession of the disc"; `false` in P2–P5). -/
  injuredHolder : Bool := false
  /-- P6: Stoppages' `techAfter`, a 19.2.3 judgment is pending ("After a technical stoppage
  called while the disc is in the air, or if play has continued unknowingly"; `false` in P2–P5). -/
  techAfter : Bool := false
  /-- P6: a technical call is pending in Calls (`false` in P2–P5). -/
  techPending : Bool := false
  deriving DecidableEq, Repr

/-- The input: Calls' outcome on the same event (tier 1). The tier-2 `Remedy` is quiet in P3. -/
abbrev Input := CallOutcome

/-- **`freshPoint r`** (P5, proposal §1.1 row 6, §4.5): the Possession slice at the start of a
point in which team `r` receives the pull: the disc is not in play (8.1.1), no thrower yet, and
no after-turnover, call or pivot fact. Used by `Pos.Core.r_4_5` and `posStart₅`. -/
def freshPoint (r : Team) : Slice :=
  { offence := r, disc := .notInPlay, lastThrower := none, prevThrower := none,
    lastThrowLate := false, firstPossessor := false, pivotReq := .none,
    pivotAfterTurnover := false, retrievalWarned := false, designated := false,
    checkRequired := false, acceptedTurnover := false, uncalledTurnover := false,
    pcall := .none, stalledPassCompleted := false }

/-- The turnover cause (P4 touch T-P1, DEC-011), the 13.7 case a turnover falls under:
* `stop`: 13.1.1 down, 13.1.3 out, 13.1.4 dropped pull, 11.4 out-of-bounds turnover (13.7.1);
* `intercept`: 13.1.2 (13.7.2);
* `call13_2 stallOut`: a 13.2.2–13.2.7 turnover (13.7.3 / 13.7.4; which of the two is read from
  FieldLoc's call snapshot);
* `receivingFoul`: 13.2.1 (13.7.5);
* `stands13_4_3`: 13.4.3 "the turnover stands", on the reading-(b) path (DEC-005; 13.7.3);
* `returned`: a return of the disc to a thrower of the other team (1.12, 13.3, 15.9.2,
  16.2.4.2.1; Definitions "Turnover"). No 13.7 case names it (F2). (The proposal's name
  `return` is a Lean keyword.) -/
inductive TCause
  | stop
  | intercept
  | call13_2 (stallOut : Bool)
  | receivingFoul
  | stands13_4_3
  | returned
  deriving DecidableEq, Repr

/-- The output (Definitions, "Turnover": "Any event resulting in a change of the team in
possession"), and its cause (DEC-011). -/
structure PosOut where
  turnover : Bool
  cause : Option TCause := none
  deriving DecidableEq, Repr

instance : Quiet PosOut := ⟨⟨false, none⟩⟩

@[simp] theorem quiet_eq : (quiet : PosOut) = ⟨false, none⟩ := rfl

/-- **`causeOf`** (DEC-011): the turnover cause, a function of the event and the pre- and
post-slice (like the signal), so two clauses with the same post-slice never differ in output.
`causeOf_clause` (`PossCause.lean`) proves that it returns each Core clause's own cause. -/
def causeOf (e : Event) (s s' : Slice) : Option TCause :=
  if s'.offence == s.offence then none
  else if s'.pcall == .stallOutStands && s.pcall != .stallOutStands then some .stands13_4_3
  else
    match e with
    | .discDown _ | .discOut => some .stop
    | .possessionEstablished _ _ _ => some .intercept
    | .utter => some (.call13_2 true)
    | .affectsPlay false =>
      match s.disc with
      | .caught .defence _ => some .intercept
      | _ => some .stop
    | .call (.turnover k) _ _ _ => some (.call13_2 (k == .stallOut))
    | .respond .accept =>
      match s.pcall with
      | .receiving => some .receivingFoul
      | .called13_2 so _ => some (.call13_2 so)
      | .stallOutIncomplete _ => some (.call13_2 true)
      | _ => some .returned
    | _ => some .returned

/-- The output of every step, computed from the event and the pre- and post-slice by one
function, so two clauses with the same post-slice never differ in output. -/
def out (e : Event) (s s' : Slice) : PosOut := ⟨s'.offence != s.offence, causeOf e s s'⟩

/-! ## Helpers (§3.4; definitions, no rules) -/

/-- `N`: apply `PCall.notePass`. -/
def Slice.noteN (s : Slice) : Slice := { s with pcall := s.pcall.notePass }

/-- The entry into the after-turnover state (8.1.2 reading I1, a new 8.5 window, 13.5 head).
`pivotAfterTurnover := false` (P3 Step B round 1, G3 #1): 9.3.1 "once a pivot point is
established after a turnover" refers to the new turnover, whose pivot is not yet established. -/
def entry (s : Slice) : Slice :=
  { s with pivotReq := .afterTurnover, retrievalWarned := false, designated := false,
           firstPossessor := false, pivotAfterTurnover := false }

/-- **`transfer`** (13.1 / 13.2 head "transfers possession of the disc from one team to the
other"): the other team is in possession; a held disc becomes `awarded` (DEC-004); the last
thrower becomes the previous one, and there is no current thrower while the disc is loose;
the after-turnover entry; `c13_1`: the caller is a 13.1 clause (13.12 reading R-unc, B17). -/
def transfer (s : Slice) (c13_1 : Bool) : Slice :=
  entry { s with offence := s.offence.other, disc := s.disc.award, prevThrower := s.lastThrower,
                 lastThrower := none, uncalledTurnover := c13_1 || s.uncalledTurnover }

/-- Definitions, "Thrower": "The offensive player in possession of the disc, or the player who
has just thrown the disc prior to when the result of the throw has been determined." The team
of the current / previous thrower (Q3). On the ground or awarded there is no current thrower
(B9; DEC-004). -/
def throwerTeam (s : Slice) : ThrowerRef → Option Team
  | .current =>
    match s.disc with
    | .held _ => some s.offence
    | .inAir _ | .caught _ _ => s.lastThrower
    | _ => none
  | .previous =>
    match s.disc with
    | .held _ | .onGround _ | .awarded _ => s.lastThrower
    | .inAir _ | .caught _ _ => s.prevThrower
    | .notInPlay => none

/-- 13.4.2 "the thrower made a completed pass" (DEC-005, DEC-006): a stall-out call is pending
(`stallOutPending`, StallCount's snapshot with class `stallOut`: Calls' slot kind merges the
13.2 kinds), the stalled thrower's pass was completed (`stalledPassCompleted`), and the disc is
with the stalled team's receiver: held by the offence with `lastThrower = offence` (no transfer
yet), or awarded to the other team with `prevThrower` = the stalled team (the call transferred
it after the catch). The DEC-006 "no new count reached ten" part is `noNewCountTen` in the
harness (`P3.cview`). -/
def completedPass (s : Slice) (stallOutPending : Bool) : Bool :=
  stallOutPending && s.stalledPassCompleted &&
    ((s.disc == .held false && s.lastThrower == some s.offence) ||
     (s.disc == .awarded false && s.prevThrower == some s.offence.other))

/-- DEC-006 / DEC-008, the read-time part of `stalledPassCompleted`'s contract: "no new count on
the receiver has reached ten since" the catch. False only when the count is at "ten" and has
been restarted since the catch (`restarted`, StallCount's `restartedSinceCatch`), i.e. a new
count reached ten. In the same-marker case (GAP-002) the count stays at "ten" without a restart,
so the test is true and both 13.4.1 and 13.4.2 are enabled (DEC-008: GAP-002's two readings
overlap; provisional). -/
def noNewCountTen (now : CountAt) (restarted : Bool) : Bool := now != .ten || !restarted

/-- 8.1's facts from Possession's view and slice (P3 touch T-L1). -/
def deadFacts (v : View) (s : Slice) : DeadFacts :=
  { notInPlay := s.disc == .notInPlay, pivotRequired := s.pivotReq != .none,
    callStopped := v.callsStatus == .stopped, otherStoppage := v.otherStoppage || s.checkRequired,
    onGround := s.disc.isOnGround }

/-- 8.1: dead play, for Possession (the shared definition, T-L1). -/
def dead (v : View) (s : Slice) : Bool := (deadFacts v s).dead

/-- The event is a throw (Definitions "Throw": "including ... an intentionally dropped
disc"). -/
def isThrowEvent : Event → Bool
  | .pass | .intentionalDrop false => true
  | _ => false

/-- The team of a call's caller side, relative to the current offence. -/
def teamOf (s : Slice) : Side → Team
  | .offence => s.offence
  | .defence => s.offence.other

end UltimateLEAN.Play.Possession

namespace UltimateLEAN.Play.Field

/-- **`catchAtPivot`** (P4, B6 reading I2; a pure function of the event's spot and the kind of
catch, imported by Possession): the catcher stops where the pivot must be established, so no
carrying is needed. After the pull (7.9: "the location on the playing field nearest to where
possession is established"), any spot on the playing field. After an interception
(`intercept`), the zone of the spot seen from the interceptor's team (the zone swaps, Q6) is the
central zone (13.9: "at that location") or their defending end zone (13.11.1's option "at the
turnover location, by staying there"). A spot outside the playing field is never the pivot
location (11.3.2.1, 13.8). -/
def catchAtPivot (sp : Spot) (intercept : Bool) : Bool :=
  match sp with
  | .field z => !intercept || z.swap == .central || z.swap == .defendEZ
  | .outside _ => false

end UltimateLEAN.Play.Field
