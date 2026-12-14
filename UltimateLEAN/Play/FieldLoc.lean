import UltimateLEAN.Play.FieldTypes

/-!
# FieldLoc (phase P4; proposal `proposals/P4-stepA.md` revision 2, §1, §3.6)

Conventions (E-P4-6):
* Every step first applies the shared location update `base v s e i` (no rule: where the disc
  is, the swap on a turnover, the 13.7 kind and zone of a new turnover, the 13.7.3–13.7.5
  call snapshot, the 11.6 / 13.8 "touched out-of-bounds" fact, the pull history, the 8.4
  contact facts). `base` is deterministic, like P3's `transfer`.
* A **label clause** sets a pivot location (or another fact) on top of `base`; it fires on the
  events that make its condition newly true or change its inputs. The 13.8–13.11 clauses fire
  for every candidate zone of `tlCandidates` (E-P4-7), so under F1's two readings two of them
  can fire visibly.
* A **base clause** (`fact_location`, `fact_turnover`, `r_11_6`, `r_8_4`, `r_13_7_*_call`,
  `fact_tlZone`, `fact_snapCleared`) has effect `base`; its guard is "its event, and no label
  clause fires" (the P3 `fact_callMade` pattern), so it never competes with a label.
* Readings are overlapping clauses (D1): F1 (13.7.1 K / L, inside `tlCandidates`), F5
  (`r_14_3_crossed`), F7 (`r_7_12_open` / `r_7_12_closed`), F8 (`r_8_4_1` /
  `r_8_4_1_unstated`).
* 13.8.1's ranking of 13.8 over 13.9–13.11 is the Textual precedence layer
  (`FieldPrecedence.lean`), never a Core guard.

`Core` has one constructor per clause (35 since P5), indexed by `Clause`; `fire` is the executable
version (a list: `r_13_12_loc` gives one result per candidate), `core_iff` proves they agree.
-/

namespace UltimateLEAN.Play.Field.Loc

open Possession (DiscState PivotReq PCall PosOut TCause)

/-! ## Event tests (definitions) -/

/-- The location events (E-P4-6). -/
def isLocEvent : Event → Bool
  | .discDown _ | .discRolls _ | .discContact _ _ | .discOut | .pickUp _
  | .possessionEstablished _ _ _ => true
  | _ => false

/-- The disc contacts the out-of-bounds area (11.6): `discOut`, or a landing out-of-bounds. -/
def isOutContact : Event → Bool
  | .discOut | .discDown .out => true
  | _ => false

def isPickUp : Event → Bool
  | .pickUp _ => true
  | _ => false

def isPivot : Event → Bool
  | .pivotEstablished _ => true
  | _ => false

/-- The 13.7.3 kinds: "in the case of 13.2.2, 13.2.3, 13.2.4, 13.2.5". -/
def is1373 : TurnoverKind → Bool
  | .stallOut | .handover | .deflection | .selfCatch => true
  | _ => false

/-- The 13.7.4 kinds: "in the case of 13.2.6 and 13.2.7". -/
def is1374 : TurnoverKind → Bool
  | .assist | .objectAssist => true
  | _ => false

/-- A 13.2.2–13.2.5 call (13.7.3). -/
def isCall1373 : Event → Bool
  | .call (.turnover k) _ _ _ => is1373 k
  | _ => false

def isResolved : Calls.CallOutcome → Bool
  | .resolved .. => true
  | _ => false

/-! ## The shared location update `base` (definitions, no rules) -/

/-- The disc's zone after the event, relative to the offence **before** the event (Q6). -/
def evZone (s : Slice) : Event → Option Zone
  | .discDown z => some z
  | .discRolls z => some z.toZone
  | .discOut => some .out
  | .possessionEstablished _ sp _ => some sp.zone
  | .pass | .intentionalDrop false => none
  | _ => s.discZone

/-- The 13.7.3–13.7.5 call snapshot after the event (before the swap): written by an opened
13.2.2–13.2.7 or receiving-foul call (under reading (a0) of 13.2.2 the turnover has already
happened, so the call fills the location instead, `tlZoneAfter`); cleared by a resolution
without a turnover. -/
def newSnap (v : View) (s : Slice) (e : Event) (i : Input) : CallSnap :=
  match e with
  | .call (.turnover k) _ _ _ =>
    if Stall.opensCall i.1 then
      if is1373 k then (if v.pcall == .atTen then s.callSnap else .thrower s.discZone)
      else if is1374 k then .offPlayer
      else s.callSnap
    else s.callSnap
  | .call (.foul .receiving) _ _ _ => if Stall.opensCall i.1 then .foul else s.callSnap
  | .respond _ => if isResolved i.1 && !i.2.turnover then .none else s.callSnap
  | _ => s.callSnap

/-- The 13.7 kind and zone of a new turnover (in the new offence's frame), from Possession's
cause (DEC-011) and the snapshot. A return names no 13.7 case (F2). -/
def newTL (cause : Option TCause) (snap : CallSnap) (dz : Option Zone) :
    Option TLKind × Option Zone :=
  match cause with
  | some .stop => (some .stop, dz)
  | some .intercept => (some .intercept, dz)
  | some (.call13_2 so) =>
    match snap with
    | .thrower z => (some .thrower, z)
    | .offPlayer => (some .offPlayer, none)
    | _ => (if so then some .thrower else none, none)
  | some .receivingFoul => (some .foul, none)
  | some .stands13_4_3 =>
    match snap with
    | .thrower z => (some .thrower, z)
    | _ => (some .thrower, none)
  | some .returned | none => (none, none)

/-- A 13.7 zone is pending: the kind needs a zone the model does not have (13.7.3 for a thrower
whose zone is unknown, 13.7.4, 13.7.5). -/
def pendingTL (s : Slice) : Bool :=
  (s.tlKind == some .offPlayer || s.tlKind == some .foul || s.tlKind == some .thrower) &&
    s.tlZone.isNone

/-- The turnover-location zone after an event without a turnover: for `stop` it follows the
disc until it is picked up (13.7.1 "the disc has come to a stop or is picked up"); a
`turnoverLocationIn z` fills a pending zone; under reading (a0) the 13.2.2 call fills the
thrower's zone at the call (13.7.3, F18). -/
def tlZoneAfter (v : View) (s : Slice) (e : Event) (i : Input) (dz : Option Zone) : Option Zone :=
  match e with
  | .discDown _ | .discRolls _ | .discOut => if s.tlKind == some .stop then dz else s.tlZone
  | .turnoverLocationIn z => if pendingTL s then some z else s.tlZone
  | .call (.turnover k) _ _ _ =>
    if is1373 k && Stall.opensCall i.1 && v.pcall == .atTen && s.tlKind == some .thrower &&
        s.tlZone.isNone then s.discZone
    else s.tlZone
  | _ => s.tlZone

/-- The pull history after the event (7.10–7.12). On a turnover the old history ends, unless
this event continues it (B4: the landing of the untouched pull is itself a 13.1.1 turnover). -/
def pullAfter (v : View) (s : Slice) (e : Event) (to : Bool) : PullHist :=
  match v.disc, e with
  | .inAir (.pull t), .discDown z => if z == .out then (if t then .none else .outFirst) else .field
  | .inAir (.pull t), .discOut => if t then .none else .outFirst
  | _, .pass | _, .intentionalDrop false | _, .pivotEstablished _ => .none
  | _, .discOut => if s.pull == .field then .fieldThenOut else (if to then .none else s.pull)
  | _, _ => if to then .none else s.pull

/-- **`base`**: the shared location update of every step. On a turnover (Possession's signal)
every stored zone and the event's zone are swapped once (Q6), and the new turnover's facts
replace the old ones (`touchedOB`, `pivotLoc`, `determined`, `altered`, `offContact`, the pull
history); the call snapshot is consumed (except on the reading-(a0) `utter`, whose location is
fixed by the later call, F18). -/
def base (v : View) (s : Slice) (e : Event) (i : Input) : Slice :=
  let to := i.2.turnover
  let sw : Option Zone → Option Zone := fun z => if to then z.map Zone.swap else z
  let dz := sw (evZone s e)
  let snap0 := newSnap v s e i
  let snap := if to then snap0.swap else snap0
  if to then
    let tl := newTL i.2.cause snap dz
    { discZone := dz, tlKind := tl.1, tlZone := tl.2, touchedOB := false, pivotLoc := .none,
      determined := false, pull := pullAfter v s e true, offContact := false, altered := none,
      callSnap := if e == .utter then snap else .none }
  else
    { s with
        discZone := dz,
        tlZone := tlZoneAfter v s e i dz,
        touchedOB := s.touchedOB || (isOutContact e && s.tlKind.isSome),
        pull := pullAfter v s e false,
        offContact := s.offContact ||
          (match e with
           | .discContact .offence _ => true
           | _ => false),
        altered :=
          (match e with
           | .discContact sd true => some sd
           | _ => s.altered),
        callSnap := snap }

/-! ## Shared guard pieces -/

/-- 13.7.1 "has come to a stop or is picked up": after the event the disc lies on the ground,
or the event is the pick-up. -/
def stoppedAfter (v : View) (e : Event) : Bool :=
  match e with
  | .pickUp _ => true
  | .discDown _ => v.disc.isInAir
  | .discOut => v.disc.isInAir || v.disc.isOnGround
  | .discRolls _ | .discContact _ _ => true
  | _ => v.disc.isOnGround

/-- The events on which the 13.8–13.11 clauses recompute (E-P4-6): a turnover, a location
event, `turnoverLocationIn`, and the reading-(a0) 13.2.2 call (which fills the location). -/
def trig13 (v : View) (e : Event) (i : Input) : Bool :=
  (i.2.turnover && Stall.turnoverEvent₃ e) || isLocEvent e ||
    (match e with
     | .turnoverLocationIn _ => true
     | _ => false) ||
    (isCall1373 e && v.pcall == .atTen)

/-- "After a turnover": Possession requires a pivot after a turnover, or this event is one. -/
def afterTO (v : View) (i : Input) : Bool := v.pivotReq == .afterTurnover || i.2.turnover

/-- The turnover-location candidates after `base` (E-P4-7). -/
def cands (v : View) (s : Slice) (e : Event) (i : Input) : List Zone :=
  tlCandidates (base v s e i) (stoppedAfter v e)

def ok13 (v : View) (s : Slice) (e : Event) (i : Input) : Bool :=
  trig13 v e i && afterTO v i && (base v s e i).tlKind.isSome

/-- The untouched pull lands on the playing field. -/
def pullLanding (v : View) (e : Event) : Bool :=
  match v.disc, e with
  | .inAir (.pull _), .discDown z => z != .out
  | _, _ => false

/-! ## Clauses -/

/-- One tag per Core constructor (33). -/
inductive Clause
  | fact_location | fact_turnover | r_11_6 | r_8_4
  | r_7_9 | r_7_10 | r_7_11 | r_7_11_1 | r_7_12_options | r_7_12_signal | r_7_12_open
  | r_7_12_closed
  | r_13_7_3_call | r_13_7_4_call | r_13_7_5_call | fact_tlZone
  | r_13_8 | r_13_9 | r_13_10 | r_13_11 | r_13_11_1_stay | r_13_11_1_fake | r_13_11_2
  | r_13_11_2_1
  | r_11_3_2_1 | r_14_3 | r_14_3_crossed | r_8_4_1 | r_8_4_1_unstated | r_8_5_4 | r_13_12_loc
  | def_pivotLoc_established | fact_snapCleared
  | r_7_5_2_brick | r_4_5
  deriving DecidableEq, Repr

def Clause.all : List Clause :=
  [.fact_location, .fact_turnover, .r_11_6, .r_8_4,
   .r_7_9, .r_7_10, .r_7_11, .r_7_11_1, .r_7_12_options, .r_7_12_signal, .r_7_12_open,
   .r_7_12_closed,
   .r_13_7_3_call, .r_13_7_4_call, .r_13_7_5_call, .fact_tlZone,
   .r_13_8, .r_13_9, .r_13_10, .r_13_11, .r_13_11_1_stay, .r_13_11_1_fake, .r_13_11_2,
   .r_13_11_2_1,
   .r_11_3_2_1, .r_14_3, .r_14_3_crossed, .r_8_4_1, .r_8_4_1_unstated, .r_8_5_4, .r_13_12_loc,
   .def_pivotLoc_established, .fact_snapCleared, .r_7_5_2_brick, .r_4_5]

theorem Clause.mem_all (c : Clause) : c ∈ Clause.all := by cases c <;> decide

theorem Clause.all_length : Clause.all.length = 35 := by decide

/-! ## Guards and label effects -/

section GuardsEffects
variable (v : View) (s : Slice) (e : Event) (i : Input)

/-- `B ⊕ L`: `base`, then the pivot location `L` (and `determined` if the act is binding). -/
def withLoc (p : PivotLoc) (det : Bool) : Slice :=
  let b := base v s e i
  { b with pivotLoc := p, determined := b.determined || det }

def g_r_7_9 : Bool :=
  (match e, v.disc with
   | .possessionEstablished _ _ _, .caught .offence (.pull _) => true
   | .possessionEstablished _ _ _, .caught .both (.pull _) => true
   | _, _ => false) && !(base v s e i).determined

def g_r_7_10 : Bool :=
  (pullLanding v e ||
    ((match e with
      | .discRolls _ | .discContact _ _ => true
      | _ => false) && s.pull == .field)) && !(base v s e i).determined

def g_r_7_11 : Bool :=
  e == .discOut && s.pull == .field && !(base v s e i).offContact &&
    !(base v s e i).determined
/-- 7.11's label: the crossing, or the nearest central-zone location if the crossing (where the
disc lay, rolling) is in the thrower's defending end zone (seen from the team after the event). -/
def l_r_7_11 : PivotLoc :=
  if (if i.2.turnover then s.discZone.map Zone.swap else s.discZone) == some .defendEZ then
    .centralNearestCrossing
  else .crossing

def g_r_7_11_1 : Bool :=
  e == .discOut && s.pull == .field && (base v s e i).offContact && !(base v s e i).determined

def g_r_7_12_options : Bool :=
  isOutContact e && v.disc == .inAir (.pull false) && !(base v s e i).determined

def g_r_7_12_signal : Bool := e == .signalBrick && s.pull == .outFirst && v.disc.isLoose

def g_r_7_12_pickUp : Bool := isPickUp e && s.pivotLoc == .choice7_12

def g_r_13_8 : Bool :=
  ok13 v s e i && ((cands v s e i).contains .out || (base v s e i).touchedOB)
def g_r_13_9 : Bool :=
  ok13 v s e i && (cands v s e i).contains .central && !(base v s e i).determined
def g_r_13_10 : Bool :=
  ok13 v s e i && (cands v s e i).contains .attackEZ && !(base v s e i).determined
def g_r_13_11 : Bool :=
  ok13 v s e i && (cands v s e i).contains .defendEZ && !(base v s e i).determined

def g_r_13_11_1_stay : Bool := e == .stayOrMove false && s.pivotLoc == .choice13_11
def g_r_13_11_1_fake : Bool := e == .fake && s.pivotLoc == .choice13_11
def g_r_13_11_2 : Bool := e == .stayOrMove true && s.pivotLoc == .choice13_11
def g_r_13_11_2_1 : Bool := e == .signalGoalLine && s.pivotLoc == .choice13_11 && v.disc.isLoose

def g_r_11_3_2_1 : Bool :=
  match e with
  | .possessionEstablished _ (.outside _) _ => true
  | _ => false

def g_r_14_3 : Bool :=
  (match e with
   | .possessionEstablished _ (.field _) _ | .pickUp _ => true
   | _ => false) &&
    applies_14_3 (base v s e i).discZone (goal_14_1 v.disc e)

def g_r_14_3_crossed : Bool :=
  (match e with
   | .possessionEstablished _ (.outside via) _ =>
     (if i.2.turnover then via.swap else via) == .attackEZ
   | _ => false) && !goal_14_1 v.disc e

def g_r_8_4_1 : Bool :=
  match e with
  | .requestContactPoint g => s.altered == some g.other
  | _ => false

def g_r_8_5_4 : Bool :=
  e == .pivotDispute && s.pivotLoc != .none && s.pivotLoc != .established

def g_r_13_12_loc : Bool :=
  e == .unknowingContinuation && (v.acceptedTurnover || v.uncalledTurnover)

/-- The 13.12 candidates: the turnover location as recorded (13.7.2–13.7.5, and 13.7.1's
recorded stop; the disc has since moved, so reading L's "current" zone is not used). -/
def c_r_13_12_loc : List Zone := tlCandidates (base v s e i) false

def e_def_pivotLoc_established : Slice :=
  let b := base v s e i
  { b with pivotLoc := .established, determined := false,
           discZone :=
             match e with
             | .pivotEstablished true => pivotZone s.pivotLoc s
             | _ => none }

/-- 7.5.2 (`r_7_5_2_brick`, P5): the pull lands after the offence called offside (Calls'
`continuationEnded (violation offside) false`, `r_7_5_2_ground`). -/
def g_r_7_5_2_brick : Bool :=
  (match e with
   | .discDown _ => true
   | _ => false) && i.1 == .continuationEnded (.violation .offside) false

/-- 4.5 (`r_4_5`, P5): the next point starts (DEC-012, DEC-014). -/
def g_r_4_5 : Bool :=
  match e with
  | .pointStarts => v.newPointDue
  | _ => false

/-- Some label clause fires. -/
def anyLabel : Bool :=
  g_r_7_9 v s e i || g_r_7_10 v s e i || g_r_7_11 v s e i || g_r_7_11_1 v s e i ||
  g_r_7_12_options v s e i || g_r_7_12_signal v s e || g_r_7_12_pickUp s e ||
  g_r_13_8 v s e i || g_r_13_9 v s e i || g_r_13_10 v s e i || g_r_13_11 v s e i ||
  g_r_13_11_1_stay s e || g_r_13_11_1_fake s e || g_r_13_11_2 s e || g_r_13_11_2_1 v s e ||
  g_r_11_3_2_1 e || g_r_14_3 v s e i || g_r_14_3_crossed v e i || g_r_8_4_1 s e ||
  g_r_8_5_4 s e || g_r_13_12_loc v e || isPivot e || g_r_7_5_2_brick e i

/-- The plain location events (`fact_location`). -/
def isPlainLoc : Event → Bool
  | .discRolls _ | .pickUp _ | .possessionEstablished _ _ _ | .pass | .intentionalDrop false =>
    true
  | .discDown z => z != .out
  | _ => false

def g_fact_location : Bool := isPlainLoc e && !anyLabel v s e i
def g_fact_turnover : Bool :=
  i.2.turnover && Stall.turnoverEvent₃ e && !isLocEvent e && !anyLabel v s e i
def g_r_11_6 : Bool := isOutContact e && !anyLabel v s e i
def g_r_8_4 : Bool :=
  (match e with
   | .discContact _ _ => true
   | _ => false) && !anyLabel v s e i
def g_r_13_7_3_call : Bool := isCall1373 e && Stall.opensCall i.1 && !anyLabel v s e i
def g_r_13_7_4_call : Bool :=
  (match e with
   | .call (.turnover k) _ _ _ => is1374 k
   | _ => false) && Stall.opensCall i.1 && !anyLabel v s e i
def g_r_13_7_5_call : Bool :=
  (match e with
   | .call (.foul .receiving) _ _ _ => true
   | _ => false) && Stall.opensCall i.1 && !anyLabel v s e i
def g_fact_tlZone : Bool :=
  (match e with
   | .turnoverLocationIn _ => true
   | _ => false) && pendingTL s && !anyLabel v s e i
def g_fact_snapCleared : Bool :=
  (match e with
   | .respond _ => true
   | _ => false) && isResolved i.1 && !i.2.turnover && s.callSnap != .none && !anyLabel v s e i

end GuardsEffects

/-! ## Core: the transcribed clauses (proposal §1, §3.6) -/

inductive Core : Clause → View → Slice → Event → Input → Slice → Prop
  /-- Not a rule clause (QP1-5, proposal §3.6): a location event on which no pivot clause fires
  records where the disc is (`base`). -/
  | fact_location {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_fact_location v s e i = true) :
      Core .fact_location v s e i (base v s e i)
  /-- Not a rule clause: a turnover (Possession's signal) on a non-location event on which no
  other Field clause fires: `base` only (the swap and the 13.7 kind). -/
  | fact_turnover {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_fact_turnover v s e i = true) :
      Core .fact_turnover v s e i (base v s e i)
  /-- 11.6: "A disc becomes out-of-bounds when it first contacts the out-of-bounds area or
  contacts an out-of-bounds offensive player. A disc that has been caught by an offensive player
  has the same in/out-of-bounds status as that player. If the disc is simultaneously caught by
  more than one offensive player, one of them being out-of-bounds, the disc is out-of-bounds."
  (The status is the judgment carried by `discOut` / `discDown out`; `base` records the disc
  out-of-bounds, 13.8's "touched an out-of-bounds area after the turnover occurred", and the
  pull history.) -/
  | r_11_6 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_11_6 v s e i = true) :
      Core .r_11_6 v s e i (base v s e i)
  /-- 8.4: "Any player may attempt to stop a disc from rolling or sliding after it has hit the
  ground." Definitions, "Where the disc stops": "... or where the disc is stopped from rolling or
  sliding." (`base` records the contact: 8.4.1's "significantly alters" and 7.11.1's offensive
  contact.) -/
  | r_8_4 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_8_4 v s e i = true) :
      Core .r_8_4 v s e i (base v s e i)
  /-- 7.9: "If an offensive player catches the pull and subsequently establishes possession, they
  must establish a pivot point at the location on the playing field nearest to where possession
  is established, even if that pivot point is in their defending end zone."
  GAP (candidate F6): with the catcher stopping outside the field (11.3.2.1) or in their
  attacking end zone (14.3), two labels. -/
  | r_7_9 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_7_9 v s e i = true) :
      Core .r_7_9 v s e i (withLoc v s e i .possessionPoint false)
  /-- 7.10: "If the disc initially contacts the playing field and never becomes out-of-bounds, the
  thrower must establish a pivot point where the disc stops, even if that pivot point is in their
  defending end zone." ("Never becomes out-of-bounds" is honoured by replacement: 7.11 / 7.11.1
  overwrite the label if the disc later goes out.) GAP (candidates F6, F10). -/
  | r_7_10 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_7_10 v s e i = true) :
      Core .r_7_10 v s e i (withLoc v s e i .discStop false)
  /-- 7.11: "If the disc initially contacts the playing field and then becomes out-of-bounds
  without contacting an offensive player, the thrower must establish a pivot point where the disc
  first crossed the perimeter line, or the nearest location in the central zone if that pivot
  point would be in their defending end zone." GAP (candidate F10). -/
  | r_7_11 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_7_11 v s e i = true) :
      Core .r_7_11 v s e i (withLoc v s e i (l_r_7_11 s i) false)
  /-- 7.11.1: "If the disc does contact an offensive player before it becomes out-of-bounds the
  thrower must establish a pivot point where the disc first crossed the perimeter line, even if
  that pivot point is in their defending end zone." -/
  | r_7_11_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_7_11_1 v s e i = true) :
      Core .r_7_11_1 v s e i (withLoc v s e i .crossing false)
  /-- 7.12: "If the disc contacts the out-of-bounds area without first touching the playing field
  or an offensive player, the thrower may establish a pivot point either at the brick mark closest
  to their defending end zone, or at the location on the central zone closest to where the disc
  went out-of-bounds (Section 11.8)." (Both options open.) -/
  | r_7_12_options {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_7_12_options v s e i = true) :
      Core .r_7_12_options v s e i (withLoc v s e i .choice7_12 false)
  /-- 7.12 (as above): "The binding brick option must be signalled before the disc is picked up.
  It must be signalled by any offensive player fully extending one arm overhead, and they should
  call “brick”." ("Should call" states no consequence.) -/
  | r_7_12_signal {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_7_12_signal v s e = true) :
      Core .r_7_12_signal v s e i (withLoc v s e i .brick true)
  /-- 7.12 (as above), at the pick-up with no signal, reading "open" (F7): both options remain;
  Definitions "Pivot": "If a thrower has multiple options for a pivot point, the pivot point is
  not determined until they pivot." -/
  | r_7_12_open {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_7_12_pickUp s e = true) :
      Core .r_7_12_open v s e i (withLoc v s e i .choice7_12 false)
  /-- 7.12 (as above), reading "closed" (F7): "The binding brick option must be signalled before
  the disc is picked up", so without the signal only the central-zone location closest to where
  the disc went out-of-bounds remains. -/
  | r_7_12_closed {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_7_12_pickUp s e = true) :
      Core .r_7_12_closed v s e i (withLoc v s e i .centralNearestOB false)
  /-- 13.7.3: "the thrower was located at the time of the call, in the case of 13.2.2, 13.2.3,
  13.2.4, 13.2.5;" (`base` snapshots the thrower's zone at the call; under reading (a0) of
  13.2.2 it fills the location of the turnover that has already happened, F18.) -/
  | r_13_7_3_call {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_7_3_call v s e i = true) :
      Core .r_13_7_3_call v s e i (base v s e i)
  /-- 13.7.4: "the offensive player was located, in the case of 13.2.6 and 13.2.7;" (snapshot;
  the zone is the judgment of `turnoverLocationIn`, F20). -/
  | r_13_7_4_call {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_7_4_call v s e i = true) :
      Core .r_13_7_4_call v s e i (base v s e i)
  /-- 13.7.5: "the accepted offensive receiving foul occurred." (snapshot at the foul call; the
  zone is the judgment of `turnoverLocationIn`.) -/
  | r_13_7_5_call {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_7_5_call v s e i = true) :
      Core .r_13_7_5_call v s e i (base v s e i)
  /-- Not a rule clause (proposal §3.6): the players' judgment of the zone of a pending 13.7.3 /
  13.7.4 / 13.7.5 location (`turnoverLocationIn z`), recorded by `base`. -/
  | fact_tlZone {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_fact_tlZone v s e i = true) :
      Core .fact_tlZone v s e i (base v s e i)
  /-- 13.8: "If the turnover location is out-of-bounds, or the disc touched an out-of-bounds area
  after the turnover occurred, the thrower must establish a pivot point at the location on the
  central zone nearest to where the disc went out-of-bounds (Section 11.8)." (Not guarded by
  `determined`: 13.11.3's "cannot be reversed" is not in 13.8, F24.) GAP (candidates F3, F4,
  F24). -/
  | r_13_8 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_8 v s e i = true) :
      Core .r_13_8 v s e i (withLoc v s e i .centralNearestOB false)
  /-- 13.9: "If the turnover location is in the central zone, the thrower must establish a pivot
  point at that location." -/
  | r_13_9 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_9 v s e i = true) :
      Core .r_13_9 v s e i (withLoc v s e i .atTL false)
  /-- 13.10: "If the turnover location is in the offence’s attacking end zone, the thrower must
  establish a pivot point at the nearest location on the goal line." -/
  | r_13_10 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_10 v s e i = true) :
      Core .r_13_10 v s e i (withLoc v s e i .goalLine false)
  /-- 13.11: "If the turnover location is in the offence’s defending end zone, the thrower may
  choose where to establish a pivot point:" -/
  | r_13_11 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_11 v s e i = true) :
      Core .r_13_11 v s e i (withLoc v s e i .choice13_11 false)
  /-- 13.11.1: "at the turnover location, by staying at the turnover location or faking a pass;
  or" (staying). 13.11.3: "... staying at the turnover location ... determines where to establish
  a pivot point and cannot be reversed." -/
  | r_13_11_1_stay {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_11_1_stay s e = true) :
      Core .r_13_11_1_stay v s e i (withLoc v s e i .atTL true)
  /-- 13.11.1 (as above), faking a pass; 13.11.3 "... faking a pass ... cannot be reversed." -/
  | r_13_11_1_fake {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_11_1_fake s e = true) :
      Core .r_13_11_1_fake v s e i (withLoc v s e i .atTL true)
  /-- 13.11.2: "at the nearest location on the goal line to the turnover location, by moving from
  the turnover location." 13.11.3: "Immediate movement ... cannot be reversed." -/
  | r_13_11_2 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_11_2 s e = true) :
      Core .r_13_11_2 v s e i (withLoc v s e i .goalLine true)
  /-- 13.11.2.1: "The intended thrower, before picking up the disc, may signal the goal line
  option by fully extending one arm above their head." 13.11.3: "... or signaling the goal line
  option, determines where to establish a pivot point and cannot be reversed." -/
  | r_13_11_2_1 {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_11_2_1 v s e = true) :
      Core .r_13_11_2_1 v s e i (withLoc v s e i .goalLine true)
  /-- 11.3.2.1: "If they leave the playing field, they must establish a pivot point at the
  location on the playing field where they crossed the perimeter line (unless 14.3 is in
  effect)." (11.3.2: "A player who has caught the disc, who contacts the playing field and then
  contacts an out-of-bounds area, is still considered in-bounds, as long as they maintain the
  catch until they establish possession." "Unless 14.3": Textual layer over `r_14_3`, and the
  reading `r_14_3_crossed`, F5.) GAP (candidates F4, F6). -/
  | r_11_3_2_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_11_3_2_1 e = true) :
      Core .r_11_3_2_1 v s e i (withLoc v s e i .crossing false)
  /-- 14.3: "If a player in possession of the disc ends up in the end zone they are attacking
  without scoring a goal according to 14.1, the player must establish a pivot point at the nearest
  location on the goal line." (`applies_14_3`; on a catch or a pick-up.) -/
  | r_14_3 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_14_3 v s e i = true) :
      Core .r_14_3 v s e i (withLoc v s e i .goalLine false)
  /-- 14.3 (as above), reading R2 of 11.3.2.1's "unless 14.3 is in effect" (F5): a catcher who
  leaves the field across the attacking end zone's perimeter puts 14.3 in effect. -/
  | r_14_3_crossed {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_14_3_crossed v e i = true) :
      Core .r_14_3_crossed v s e i (withLoc v s e i .goalLine false)
  /-- 8.4.1: "If, in attempting to stop such a disc, a player significantly alters the disc’s
  position, the opposition may request that the pivot point be established at the location where
  the disc was contacted." Reading "binding" (F8): the pivot moves there. -/
  | r_8_4_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_8_4_1 s e = true) :
      Core .r_8_4_1 v s e i (withLoc v s e i .contactPoint true)
  /-- 8.4.1 (as above), reading "unstated" (F8): the text states no effect of the request, and no
  response to it (contrast Q4); nothing changes. -/
  | r_8_4_1_unstated {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_8_4_1 s e = true) :
      Core .r_8_4_1_unstated v s e i (base v s e i)
  /-- 8.5.4: "If players cannot agree on the correct pivot location, the relevant midpoint between
  the two proposed pivot locations must be used." (Not guarded by `determined`, F9.) -/
  | r_8_5_4 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_8_5_4 s e = true) :
      Core .r_8_5_4 v s e i (withLoc v s e i .midpoint false)
  /-- 13.12: "If, after an accepted turnover, play has continued unknowingly, play stops and the
  disc is returned to the turnover location, players resume their positions at the time the
  turnover occurred and play restarts with a check." (The location half; P3 owns the possession
  half; positions are not state, 8.1.5. One result per turnover-location candidate.)
  GAP (candidate F19): no candidate after a return (F2), two under F1. -/
  | r_13_12_loc {v : View} {s : Slice} {e : Event} {i : Input} {z : Zone}
      (h : g_r_13_12_loc v e = true) (hz : z ∈ c_r_13_12_loc v s e i) :
      Core .r_13_12_loc v s e i { base v s e i with discZone := some z }
  /-- Definitions, "Pivot Location": "The point on the playing field where the thrower is required
  to establish a pivot point after a turnover, after the pull, after a time-out, after leaving the
  central zone, or where a pivot point has already been established." (`pivotEstablished c`: the
  label becomes `established`; the disc is in the zone of the old label when `c` and that zone
  is known. "After a time-out": P6.) -/
  | def_pivotLoc_established {v : View} {s : Slice} {e : Event} {i : Input}
      (h : isPivot e = true) :
      Core .def_pivotLoc_established v s e i (e_def_pivotLoc_established v s e i)
  /-- Not a rule clause (Step B, proposal §3.1 `base`): a resolution without a turnover closes the
  snapshotted call, and `base` clears the snapshot. -/
  | fact_snapCleared {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_fact_snapCleared v s e i = true) :
      Core .fact_snapCleared v s e i (base v s e i)
  /-- 7.5.2: "If the offence chooses to call offside, they must let the disc hit the ground
  untouched and then resume play as if a brick has been called (no check is required)." (P5;
  the "no check" half is Calls' `r_7_5_2_ground`.) 7.12: "The binding brick option" (the brick
  mark, binding). GAP (K11, precedence only, not in GAPS.md): beside `r_7_10` / `r_7_12_options` on the same landing
  (SpecificText row, `P5Precedence`). GAP-019 (K10): the offence catches the pull anyway. -/
  | r_7_5_2_brick {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_7_5_2_brick e i = true) :
      Core .r_7_5_2_brick v s e i (withLoc v s e i .brick true)
  /-- 4.5: "After a goal is scored, and the game has not been won or half time has not been
  reached: 4.5.1. the next point starts immediately; 4.5.2. the teams switch the end zone that they
  are defending; ..." (P5; DEC-012, DEC-014). The new point has no location facts; 4.5.2 changes no
  relative zone (Q6, `P5.zones_4_5_2`). -/
  | r_4_5 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_4_5 v e = true) :
      Core .r_4_5 v s e i empty

/-! ## The executable version -/

/-- The guard of each clause. -/
def guard : Clause → View → Slice → Event → Input → Bool
  | .fact_location, v, s, e, i => g_fact_location v s e i
  | .fact_turnover, v, s, e, i => g_fact_turnover v s e i
  | .r_11_6, v, s, e, i => g_r_11_6 v s e i
  | .r_8_4, v, s, e, i => g_r_8_4 v s e i
  | .r_7_9, v, s, e, i => g_r_7_9 v s e i
  | .r_7_10, v, s, e, i => g_r_7_10 v s e i
  | .r_7_11, v, s, e, i => g_r_7_11 v s e i
  | .r_7_11_1, v, s, e, i => g_r_7_11_1 v s e i
  | .r_7_12_options, v, s, e, i => g_r_7_12_options v s e i
  | .r_7_12_signal, v, s, e, _ => g_r_7_12_signal v s e
  | .r_7_12_open, _, s, e, _ => g_r_7_12_pickUp s e
  | .r_7_12_closed, _, s, e, _ => g_r_7_12_pickUp s e
  | .r_13_7_3_call, v, s, e, i => g_r_13_7_3_call v s e i
  | .r_13_7_4_call, v, s, e, i => g_r_13_7_4_call v s e i
  | .r_13_7_5_call, v, s, e, i => g_r_13_7_5_call v s e i
  | .fact_tlZone, v, s, e, i => g_fact_tlZone v s e i
  | .r_13_8, v, s, e, i => g_r_13_8 v s e i
  | .r_13_9, v, s, e, i => g_r_13_9 v s e i
  | .r_13_10, v, s, e, i => g_r_13_10 v s e i
  | .r_13_11, v, s, e, i => g_r_13_11 v s e i
  | .r_13_11_1_stay, _, s, e, _ => g_r_13_11_1_stay s e
  | .r_13_11_1_fake, _, s, e, _ => g_r_13_11_1_fake s e
  | .r_13_11_2, _, s, e, _ => g_r_13_11_2 s e
  | .r_13_11_2_1, v, s, e, _ => g_r_13_11_2_1 v s e
  | .r_11_3_2_1, _, _, e, _ => g_r_11_3_2_1 e
  | .r_14_3, v, s, e, i => g_r_14_3 v s e i
  | .r_14_3_crossed, v, _, e, i => g_r_14_3_crossed v e i
  | .r_8_4_1, _, s, e, _ => g_r_8_4_1 s e
  | .r_8_4_1_unstated, _, s, e, _ => g_r_8_4_1 s e
  | .r_8_5_4, _, s, e, _ => g_r_8_5_4 s e
  | .r_13_12_loc, v, _, e, _ => g_r_13_12_loc v e
  | .def_pivotLoc_established, _, _, e, _ => isPivot e
  | .fact_snapCleared, v, s, e, i => g_fact_snapCleared v s e i
  | .r_7_5_2_brick, _, _, e, i => g_r_7_5_2_brick e i
  | .r_4_5, v, _, e, _ => g_r_4_5 v e

/-- The results of each clause (one per candidate for `r_13_12_loc`). -/
def results : Clause → View → Slice → Event → Input → List Slice
  | .fact_location, v, s, e, i | .fact_turnover, v, s, e, i | .r_11_6, v, s, e, i
  | .r_8_4, v, s, e, i | .r_13_7_3_call, v, s, e, i | .r_13_7_4_call, v, s, e, i
  | .r_13_7_5_call, v, s, e, i | .fact_tlZone, v, s, e, i | .r_8_4_1_unstated, v, s, e, i
  | .fact_snapCleared, v, s, e, i => [base v s e i]
  | .r_7_9, v, s, e, i => [withLoc v s e i .possessionPoint false]
  | .r_7_10, v, s, e, i => [withLoc v s e i .discStop false]
  | .r_7_5_2_brick, v, s, e, i => [withLoc v s e i .brick true]
  | .r_4_5, _, _, _, _ => [empty]
  | .r_7_11, v, s, e, i => [withLoc v s e i (l_r_7_11 s i) false]
  | .r_7_11_1, v, s, e, i => [withLoc v s e i .crossing false]
  | .r_7_12_options, v, s, e, i => [withLoc v s e i .choice7_12 false]
  | .r_7_12_signal, v, s, e, i => [withLoc v s e i .brick true]
  | .r_7_12_open, v, s, e, i => [withLoc v s e i .choice7_12 false]
  | .r_7_12_closed, v, s, e, i => [withLoc v s e i .centralNearestOB false]
  | .r_13_8, v, s, e, i => [withLoc v s e i .centralNearestOB false]
  | .r_13_9, v, s, e, i => [withLoc v s e i .atTL false]
  | .r_13_10, v, s, e, i => [withLoc v s e i .goalLine false]
  | .r_13_11, v, s, e, i => [withLoc v s e i .choice13_11 false]
  | .r_13_11_1_stay, v, s, e, i | .r_13_11_1_fake, v, s, e, i => [withLoc v s e i .atTL true]
  | .r_13_11_2, v, s, e, i | .r_13_11_2_1, v, s, e, i => [withLoc v s e i .goalLine true]
  | .r_11_3_2_1, v, s, e, i => [withLoc v s e i .crossing false]
  | .r_14_3, v, s, e, i | .r_14_3_crossed, v, s, e, i => [withLoc v s e i .goalLine false]
  | .r_8_4_1, v, s, e, i => [withLoc v s e i .contactPoint true]
  | .r_8_5_4, v, s, e, i => [withLoc v s e i .midpoint false]
  | .r_13_12_loc, v, s, e, i =>
    (c_r_13_12_loc v s e i).map fun z => { base v s e i with discZone := some z }
  | .def_pivotLoc_established, v, s, e, i => [e_def_pivotLoc_established v s e i]

/-- The executable version of each constructor: `s' ∈ fire c v s e i` iff `Core c v s e i s'`
(`core_iff`). -/
def fire (c : Clause) (v : View) (s : Slice) (e : Event) (i : Input) : List Slice :=
  if guard c v s e i then results c v s e i else []

end UltimateLEAN.Play.Field.Loc
