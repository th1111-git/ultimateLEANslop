import UltimateLEAN.Play.PossCause

/-!
# Field: constants, slices, views, signals and helpers (phase P4; proposal
`proposals/P4-stepA.md` revision 2, §1.1, §3)

Field is two pipeline stages (E-P4-5), both between Possession and StallCount:
* `Field.Loc` (FieldLoc): where the disc is, the 13.7 turnover location, the pivot location
  (7.9–7.12, 8.4, 8.4.1, 8.5.4, 11.3.2.1, 11.6, 13.7–13.12, 14.3);
* `Field.Score` (Score): the goal (14.1, 14.4).

Both read Calls' outcome and Possession's output signal `PosOut` (turnover and cause, DEC-011)
on the same event, and Possession's pre-state through their views. Their output is quiet
(`Unit`). Every stored zone is relative to the **current** offence (Q6); a zone parameter of an
event is relative to the offence before the event; on a turnover `base` swaps every stored zone
once (`base_swaps`).

This file contains no rules (types, constants and definitions only). Section 2 is types and
constants (S4).
-/

namespace UltimateLEAN.Play.Field

open Possession (DiscState PivotReq PCall PosOut TCause)

/-! ## Section 2: the playing field (S4) -/

/-- 2.1: "The playing field is a rectangular area with dimensions as shown in Figure 1". The
dimensions are part of the figure (an image): read from the rendered page 3 of the PDF
(proposal header). Length 100 m. -/
def fieldLength : Nat := 100
/-- 2.1, Figure 1: width 37 m. -/
def fieldWidth : Nat := 37
/-- 2.1, Figure 1: each end zone is 18 m deep. -/
def endZoneDepth : Nat := 18
/-- 2.1, Figure 1: the central zone is 64 m long. -/
def centralLength : Nat := 64

theorem dims_consistent : centralLength + 2 * endZoneDepth = fieldLength := by decide

/-- 2.2: "The perimeter lines surround the playing field and consist of two sidelines along the
length of the field, and two endlines along the width of the field." -/
inductive PerimeterLine
  | sideline
  | endline
  deriving DecidableEq, Repr

/-- 2.2: two sidelines and two endlines. -/
def perimeterLineCount : Nat := 4

/-- 2.5: "The brick marks are the intersection of two crossed lines, each one (1) metre in
length, within the central zone that are located at the distance of an end zone length from
each goal line, and midway between the sidelines." -/
def brickDistance : Nat := endZoneDepth
def brickLineLength : Nat := 1

/-- 2.6: "Eight brightly coloured, flexible objects (such as plastic cones) mark the corners of
the central zone and the end zones." -/
def coneCount : Nat := 8

/-- 11.9: "If the disc is out-of-bounds and more than three (3) metres from the pivot
location, non-players may retrieve the disc." -/
def retrievalRadius : Nat := 3

/-- 11.9 (as above; "the thrower must carry the disc the last three (3) metres to the playing
field"): non-players may retrieve the disc. `far` is the judgment "more than three (3) metres
from the pivot location". No consequence of either sentence is stated (F16). -/
def nonPlayerMayRetrieve (discOutOfBounds far : Bool) : Bool := discOutOfBounds && far

/-- 11.5: "A disc is in-bounds once play is live, or when play starts or restarts." (`restart`
is the event giver's knowledge that play starts or restarts; F14: a restart with the disc lying
out-of-bounds.) -/
def discInBounds (live restart : Bool) : Bool := live || restart

/-! ## Labels (Q7) -/

/-- 13.7: which case the last turnover falls under: 13.7.1 (`stop`) … 13.7.5 (`foul`). -/
inductive TLKind
  | stop
  | intercept
  | thrower
  | offPlayer
  | foul
  deriving DecidableEq, Repr

/-- Definitions, "Pivot Location": "The point on the playing field where the thrower is required
to establish a pivot point after a turnover, after the pull, after a time-out, after leaving the
central zone, or where a pivot point has already been established." Locations are labels (Q7;
14 values):
* `atTL` the turnover location (13.9, 13.11.1); `goalLine` the nearest location on the goal line
  (13.10, 13.11.2, 14.3); `centralNearestOB` the location on the central zone nearest to where the
  disc went out-of-bounds (11.8, 13.8, 7.12); `brick` the brick mark nearest their defending end
  zone (7.12, 2.5); `crossing` where the disc / player crossed the perimeter line (7.11, 7.11.1,
  11.3.2.1); `centralNearestCrossing` the nearest central-zone location to that crossing (7.11);
  `discStop` where the disc stops (7.10); `possessionPoint` the playing-field location nearest to
  where possession is established (7.9); `contactPoint` where the disc was contacted (8.4.1);
  `midpoint` the relevant midpoint between two proposed locations (8.5.4); `choice13_11`,
  `choice7_12` the thrower's options are open (13.11, 7.12); `established` a pivot point has been
  established. -/
inductive PivotLoc
  | none
  | atTL
  | goalLine
  | centralNearestOB
  | brick
  | crossing
  | centralNearestCrossing
  | discStop
  | possessionPoint
  | contactPoint
  | midpoint
  | choice13_11
  | choice7_12
  | established
  deriving DecidableEq, Repr

/-- 7.10–7.12: what the pull has done since it came down: `field` first contacted the playing
field (7.10); `fieldThenOut` then became out-of-bounds (7.11, 7.11.1); `outFirst` contacted the
out-of-bounds area without first touching the playing field or an offensive player (7.12). -/
inductive PullHist
  | none
  | field
  | fieldThenOut
  | outFirst
  deriving DecidableEq, Repr

/-- The 13.7.3–13.7.5 snapshot at the call: the thrower's zone at the time of the call
(13.7.3), an offensive player's location (13.7.4, zone unknown), the receiving foul's location
(13.7.5, zone unknown). -/
inductive CallSnap
  | none
  | thrower (z : Option Zone)
  | offPlayer
  | foul
  deriving DecidableEq, Repr

def CallSnap.swap : CallSnap → CallSnap
  | .thrower z => .thrower (z.map Zone.swap)
  | c => c

/-! ## The slices (§3.1) -/

namespace Loc

/-- The FieldLoc slice (raw size 5 · 6 · 5 · 2 · 14 · 2 · 4 · 2 · 3 · 8 = 1,612,800). -/
structure Slice where
  /-- Where the disc (or its holder) is; `none` in flight or unknown. -/
  discZone : Option Zone
  /-- 13.7: which case the last turnover falls under. -/
  tlKind : Option TLKind
  /-- The zone of the 13.7.2–13.7.5 location once known; for `tlKind = stop`, the zone where the
  disc came to a stop or was picked up (13.7.1; Step B, see the report). -/
  tlZone : Option Zone
  /-- 13.8: the disc touched the out-of-bounds area after the turnover. -/
  touchedOB : Bool
  pivotLoc : PivotLoc
  /-- 13.11.3 "cannot be reversed", 7.12 "binding", 8.4.1 (binding reading). -/
  determined : Bool
  pull : PullHist
  /-- 7.11.1: the disc contacted an offensive player after the pull landed. -/
  offContact : Bool
  /-- 8.4.1: a player of this side significantly altered the disc's position. -/
  altered : Option Side
  callSnap : CallSnap
  deriving DecidableEq, Repr

/-- The empty FieldLoc slice. -/
def empty : Slice :=
  { discZone := none, tlKind := none, tlZone := none, touchedOB := false, pivotLoc := .none,
    determined := false, pull := .none, offContact := false, altered := none,
    callSnap := .none }

/-- FieldLoc's read-only view of Possession's pre-state (§3.2). -/
structure View where
  disc : DiscState
  pivotReq : PivotReq
  pcall : PCall
  acceptedTurnover : Bool
  uncalledTurnover : Bool
  /-- P5 (DEC-014, DEC-018): 4.5's condition, projected by the harness (`false` in P4). -/
  newPointDue : Bool := false
  deriving DecidableEq, Repr

/-- The view projected from Possession's slice. -/
def View.ofPos (p : Possession.Slice) : View :=
  { disc := p.disc, pivotReq := p.pivotReq, pcall := p.pcall,
    acceptedTurnover := p.acceptedTurnover, uncalledTurnover := p.uncalledTurnover }

/-- The input: Calls' outcome and Possession's signal on the same event (the tier-2 `Remedy` is
quiet until P5–P7). -/
abbrev Input := Calls.CallOutcome × PosOut

end Loc

namespace Score

/-- The Score slice: 14.1 / 14.4. P5 (DEC-020): `goal` records the team that scored ("the team
that scored", 4.5.3), `none` while no goal has been scored in the point (3 values; P4 had a
`Bool`, now `goal.isSome`). -/
structure Slice where
  goal : Option Team
  deriving DecidableEq, Repr

/-- Score's view of Possession's pre-state. `offence` (P5, DEC-020): the team in possession, to
record the scoring team at the goal. `newPointDue` (P5, DEC-014 / DEC-018): the harness's
projection of 4.5's condition (`false` in the P4 harness). -/
structure View where
  disc : DiscState
  offence : Team := .A
  newPointDue : Bool := false
  deriving DecidableEq, Repr

/-- DEC-020: the team whose player established possession on the goal: the catcher's team (an
offensive or simultaneous catch: the offence, 12.3; a defender's catch, the Callahan case F23:
the other team). -/
def View.scorer (v : View) : Team :=
  match v.disc with
  | .caught .defence _ => v.offence.other
  | _ => v.offence

abbrev Input := Calls.CallOutcome × PosOut

end Score

/-! ## 13.7 as a set-valued definition (E-P4-7) -/

open Loc in
/-- 13.7.1 "the disc has come to a stop or is picked up by an offensive player". Two readings
(F1, D1): K (case-restricted: only for a down / out, `tlKind = stop`) and L (literal: for every
turnover once the disc has stopped or is picked up, `stopped`). For `stop` both give the
recorded zone (`tlZone` tracks where the disc stops); for another kind only reading L gives one,
the disc's current zone. -/
def tl_13_7_1 (s : Slice) (stopped : Bool) : Option Zone :=
  match s.tlKind with
  | some .stop => s.tlZone
  | some _ => if stopped then s.discZone else none
  | none => none

open Loc in
/-- 13.7.2 "the intercepting player stops". -/
def tl_13_7_2 (s : Slice) : Option Zone := if s.tlKind == some .intercept then s.tlZone else none
open Loc in
/-- 13.7.3 "the thrower was located at the time of the call, in the case of 13.2.2, 13.2.3,
13.2.4 and 13.2.5". -/
def tl_13_7_3 (s : Slice) : Option Zone := if s.tlKind == some .thrower then s.tlZone else none
open Loc in
/-- 13.7.4 "the offensive player was located, in the case of 13.2.6 and 13.2.7". -/
def tl_13_7_4 (s : Slice) : Option Zone := if s.tlKind == some .offPlayer then s.tlZone else none
open Loc in
/-- 13.7.5 "the accepted offensive receiving foul occurred". -/
def tl_13_7_5 (s : Slice) : Option Zone := if s.tlKind == some .foul then s.tlZone else none

open Loc in
/-- 13.7: "After a turnover, the turnover location is where:" one disjunct per sub-clause; under
F1's readings the list can hold two zones. -/
def tlCandidates (s : Slice) (stopped : Bool) : List Zone :=
  ([tl_13_7_1 s stopped, tl_13_7_2 s, tl_13_7_3 s, tl_13_7_4 s, tl_13_7_5 s].filterMap id).eraseDups

open Loc in
/-- The zone of a label, where the text fixes it (Q7): the goal line, the central-zone
locations and the brick mark are in the central zone (2.4, 2.5); the turnover location has the
turnover-location zone; where the disc stops / possession is established is where the disc is. -/
def pivotZone (p : PivotLoc) (s : Slice) : Option Zone :=
  match p with
  | .goalLine | .centralNearestOB | .centralNearestCrossing | .brick => some .central
  | .atTL => s.tlZone
  | .discStop | .possessionPoint => s.discZone
  | _ => none

open Loc in
/-- **`discAtPivot`** (GF-3, B6 reading I2): the pivot location is where the disc lies: where the
disc stops (7.10), or the turnover location (13.9, or 13.11's stay option) when that location is
where the disc came to a stop (13.7.1). -/
def discAtPivot (s : Slice) : Bool :=
  s.pivotLoc == .discStop ||
    ((s.pivotLoc == .atTL || s.pivotLoc == .choice13_11) && s.tlKind == some .stop)

/-- 14.1 (shared by `Score.r_14_1` and the "without scoring" guard of `r_14_3`): an in-bounds
player catches a legal pass (not the pull, Definitions "Pull": "The pull is not considered a
legal pass"; DEC-001) and the 14.1.1 judgment holds. -/
def goal_14_1 (d : DiscState) (e : Event) : Bool :=
  match e, d with
  | .possessionEstablished _ _ true, .caught _ .pass => true
  | _, _ => false

/-- 14.3 as a predicate (for P7's 17.2.2 "If, after the check, 14.3 applies"): the player in
possession is in the end zone they attack (`zoneAfter`, relative to their team) and did not
score per 14.1. -/
def applies_14_3 (zoneAfter : Option Zone) (scored : Bool) : Bool :=
  zoneAfter == some .attackEZ && !scored

open Loc in
/-- F3: 13.8 refers to "where the disc went out-of-bounds (11.8)", but the disc did not become
out-of-bounds since the turnover (the out-of-bounds turnover location comes from a player). -/
def ref_11_8_undefined (s : Slice) : Bool := s.tlKind != some .stop && !s.touchedOB

end UltimateLEAN.Play.Field
