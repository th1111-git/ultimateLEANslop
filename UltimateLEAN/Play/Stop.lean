import UltimateLEAN.Play.StopTypes

/-!
# Stoppages: the transcribed clauses (phase P6; proposal `proposals/P6-stepA.md` rev. 4, §1)

Conventions (as StartOfPlay, P5): each clause has a guard `g_<name> : Bool` and an effect
`e_<name> : Slice`; the constructor is `Core .<name> v s e i (e_<name> …) (out .<name>)` under
`g_<name> … = true`. Every guard names the event it fires on. Unmentioned fields are copied.
The only output is `granted` (E-P6-4, DEC-030): `true` exactly for `r_20_3`.

`Core` has one constructor per clause (29), indexed by `Clause`. `fire` is the executable
version; `core_iff` proves they agree.

**No allotment decrement on a time-out call in Core** (DEC-026, L31): `r_20_2` and `r_20_3` have
no allotment guard and change no counter; the switchable layer `TOAccounting` (harness,
`P6Harness.lean`, default on) supplies the presupposed decrement. The 19.1.2 / 19.2.1.2
"charge their own team with a time-out" decrements are Core (the text's own word).

What is not here (other owners): 19.1.6's first sentence and 19.2.1's stop (Calls); 19.1.4 and the
Possession halves of 19.2.3.1 / 19.2.3.2 (Possession); 19.3.1's count and 20.3.6 (StallCount);
20.3.2 (FieldLoc's alphabet frame, META `restartAtPivot_20_3_2`); 20.4's "+2" and stall-out
(not transcribed: GAP-009, D2).
-/

namespace UltimateLEAN.Play.Stop

open Calls (CallOutcome PlayStatus SlotKind DiscView)

/-- One tag per Core constructor (29; `r_19_2_1_2_limit_any` added in review round 1). -/
inductive Clause
  | r_19_1_1 | r_19_1_2_sub | r_19_1_2_charge | r_19_1_2_chargeTO | r_19_1_3_stay | r_19_1_3_sub
  | r_19_1_6 | fact_technical | r_19_2_1_2_limit | r_19_2_1_2_limit_any | r_19_2_1_2_sub | r_19_2_1_2_charge
  | r_19_2_1_2_chargeTO | r_19_2_3_cont | r_19_2_3_1 | r_19_2_3_2 | r_19_3 | r_19_3_opp
  | r_19_3_wound | r_19_2_1_2_subbed | r_20_2 | r_20_2_end | r_20_3 | r_20_3_end | r_20_4
  | fact_markerSwitched | fact_checkedIn | r_10_3 | r_4_5
  deriving DecidableEq, Repr

def Clause.all : List Clause :=
  [.r_19_1_1, .r_19_1_2_sub, .r_19_1_2_charge, .r_19_1_2_chargeTO, .r_19_1_3_stay, .r_19_1_3_sub,
   .r_19_1_6, .fact_technical, .r_19_2_1_2_limit, .r_19_2_1_2_limit_any, .r_19_2_1_2_sub, .r_19_2_1_2_charge,
   .r_19_2_1_2_chargeTO, .r_19_2_3_cont, .r_19_2_3_1, .r_19_2_3_2, .r_19_3, .r_19_3_opp,
   .r_19_3_wound, .r_19_2_1_2_subbed, .r_20_2, .r_20_2_end, .r_20_3, .r_20_3_end, .r_20_4,
   .fact_markerSwitched, .fact_checkedIn, .r_10_3, .r_4_5]

theorem Clause.mem_all (c : Clause) : c ∈ Clause.all := by cases c <;> decide

theorem Clause.all_length : Clause.all.length = 29 := by decide

/-- The output of each clause: `granted` (a 20.3 time-out begins) for `r_20_3` only. -/
def out (c : Clause) : Bool := c == .r_20_3

/-! ## Shared pieces (definitions) -/

/-- Calls opened the injury call on this event (16.1's stop, or 19.1.6's continuation). -/
def injuryOpened (i : Input) : Bool :=
  match i with
  | .made .injury _ true | .continues => true
  | _ => false

/-- Calls opened the technical call on this event (19.2.1's stop). -/
def technicalOpened (i : Input) : Bool :=
  match i with
  | .made .technical _ true => true
  | _ => false

/-- Calls checked the disc in. -/
def checkedInB (i : Input) : Bool :=
  match i with
  | .checkedIn _ => true
  | _ => false

/-- Calls ended a 19.1.6 continuation on this event. -/
def injuryContinuationEnded (i : Input) : Bool :=
  match i with
  | .continuationEnded .injury _ => true
  | _ => false

/-- The record's choice is open, for a record whose kind satisfies `k`. -/
def choiceFor (s : Slice) (k : InjKind → Bool) : Bool :=
  match s.inj with
  | some q => q.status == .choice && k q.kind
  | none => false

def isNotByOpp (k : InjKind) : Bool := k == .injury .notByOpponent

def isByOpp (k : InjKind) : Bool :=
  match k with
  | .injury c => c.byOpp
  | .wound => false

def isWound (k : InjKind) : Bool := k == .wound

/-- The record with a new status. -/
def setStatus (s : Slice) (st : InjStatus) : Slice :=
  { s with inj := s.inj.map fun q => { q with status := st } }

/-- The record's team has a time-out left to charge. -/
def canCharge (s : Slice) : Bool :=
  match s.inj with
  | some q => (s.charge? q.team).isSome
  | none => false

/-- "charge their own team with a time-out": one time-out less, status `charged`; with `full`
(reading R-full, a 20.3 time-out) the 75 s run. -/
def chargeEff (s : Slice) (full : Bool) : Slice :=
  match s.inj with
  | some q =>
    let s1 := (s.charge? q.team).getD s
    { s1 with inj := some { q with status := .charged },
              phase := if full then .running else s1.phase }
  | none => s

/-- 20.3.6's "if the marker has been switched": a substitution of the marker in the time-out
window sets the bit (as `fact_markerSwitched`). -/
def markerUpd (v : View) (s : Slice) (r : Role) : Bool :=
  s.markerSwitched || (r == .marker && toWindow v s)

/-! ## Guards and effects -/

section GuardsEffects
variable (v : View) (s : Slice) (e : Event) (i : Input)

/-- 19.1.1 (`r_19_1_1`): an injury call that Calls opened, with no record open (R3, L33). -/
def g_r_19_1_1 : Bool :=
  match e with
  | .call (.injury _) _ _ _ => injuryOpened i && s.inj.isNone
  | _ => false
def e_r_19_1_1 : Slice :=
  match e with
  | .call (.injury c) r _ _ =>
    { s with inj := some { team := v.teamOf r, kind := .injury c,
                           thrower := r == .thrower && v.disc.isHeld,
                           status := if i == .continues then .continuing else .choice } }
  | _ => s

/-- 19.1.2 (`r_19_1_2_sub`): the choice to be substituted, injury not caused by an opponent,
Calls not continuing. -/
def g_r_19_1_2_sub : Bool :=
  e == .playerChoice .sub && choiceFor s isNotByOpp && v.callsStatus != .continuing
/-- 19.1.2 (`r_19_1_2_charge`, `r_19_1_2_chargeTO`): the choice to charge a time-out; defined only
with a time-out left (GAP-013). -/
def g_r_19_1_2_charge : Bool :=
  e == .playerChoice .chargeTO && choiceFor s isNotByOpp && v.callsStatus != .continuing &&
    canCharge s

/-- 19.1.3 (`r_19_1_3_stay`, `r_19_1_3_sub`): caused by an opponent. -/
def g_r_19_1_3 (c : PlayerChoice) : Bool := e == .playerChoice c && choiceFor s isByOpp

/-- 19.1.6, second sentence (`r_19_1_6`): Calls ends the continuation; the injury is not the
result of a foul by an opponent. -/
def g_r_19_1_6 : Bool :=
  e.endsInjuryContinuation && injuryContinuationEnded i &&
    match s.inj with
    | some q =>
      q.status == .continuing &&
        match q.kind with
        | .injury c => c != .byOpponentFoul
        | .wound => false
    | none => false

/-- 19.2.3's first condition (`fact_technical`): the technical call Calls opened. -/
def g_fact_technical : Bool :=
  match e with
  | .call .technical _ _ _ => technicalOpened i
  | _ => false
def e_fact_technical : Slice := { s with techAfter := v.disc.isInAir }

/-- 19.2.1.2 (`r_19_2_1_2_limit`): the 70 s have passed, a technical call pending, no record. -/
def g_r_19_2_1_2_limit : Bool :=
  match e with
  | .limitExceeded (.wound _) => techPending v && s.inj.isNone
  | _ => false
def e_r_19_2_1_2_limit : Slice :=
  match e with
  | .limitExceeded (.wound r) =>
    { s with inj := some { team := v.teamOf r, kind := .wound,
                           thrower := r == .thrower && v.disc.isHeld, status := .choice } }
  | _ => s

/-- 19.2.1.2, second reading (`r_19_2_1_2_limit_any`, review round 1, D1): the 70 s have passed
during any stoppage (`stoppage813`), no record. 19.2.1.2 sits under 19.2.1 (a technical stoppage),
but its own text names no stoppage; the technical-only guard of `r_19_2_1_2_limit` would read its
"if" as "only if". The two readings are not ranked (L12). -/
def g_r_19_2_1_2_limit_any : Bool :=
  match e with
  | .limitExceeded (.wound _) => stoppage813 v s && s.inj.isNone
  | _ => false

/-- 19.2.1.2 (`r_19_2_1_2_sub`, `_charge`, `_chargeTO`). -/
def g_r_19_2_1_2_sub : Bool := e == .playerChoice .sub && choiceFor s isWound
def g_r_19_2_1_2_charge : Bool :=
  e == .playerChoice .chargeTO && choiceFor s isWound && canCharge s

/-- 19.2.3 (`r_19_2_3_cont`): play has continued unknowingly, a technical call pending. -/
def g_r_19_2_3_cont : Bool := e == .unknowingContinuation && techPending v
/-- 19.2.3.1 / 19.2.3.2 (`r_19_2_3_1`, `r_19_2_3_2`): the judgment after a 19.2.3 stoppage
(`techAfter`: "a technical stoppage called while the disc is in the air, or if play has continued
unknowingly"). Review round 1 (Step B): no "technical call still pending in Calls" condition; 19.2.3
states none (the earlier guard made L40, an artefact). -/
def g_r_19_2_3 (b : Bool) : Bool := e == .affectsPlay b && s.techAfter

/-- 19.3 (`r_19_3`): the substitution after an injury (the record of the substituted player's
team, choice open or made for a substitution), or due to equipment (`eq`). -/
def g_r_19_3 : Bool :=
  match e with
  | .substitute r eq => subOfRecord v s r false || eq
  | _ => false
def e_r_19_3 : Slice :=
  match e with
  | .substitute r _ =>
    let s1 := if subOfRecord v s r false then { s with inj := none } else s
    { s1 with oppMay := some (v.teamOf r).other, markerSwitched := markerUpd v s r }
  | _ => s

/-- 19.3 (`r_19_3_opp`): the opposing team's substitution, the right open. -/
def g_r_19_3_opp : Bool :=
  match e with
  | .substitute r _ => s.oppMay == some (v.teamOf r)
  | _ => false
def e_r_19_3_opp : Slice :=
  match e with
  | .substitute r _ => { s with oppMay := none, markerSwitched := markerUpd v s r }
  | _ => s

/-- 19.3 for a wound (`r_19_3_wound`, reading "a wound is an injury") and 19.2.1.2's substitution
(`r_19_2_1_2_subbed`, reading "it is not"; L11). -/
def g_r_19_3_wound : Bool :=
  match e with
  | .substitute r _ => subOfRecord v s r true
  | _ => false
def e_r_19_3_wound : Slice :=
  match e with
  | .substitute r _ =>
    { s with inj := none, oppMay := some (v.teamOf r).other, markerSwitched := markerUpd v s r }
  | _ => s
def e_r_19_2_1_2_subbed : Slice :=
  match e with
  | .substitute r _ => { s with inj := none, markerSwitched := markerUpd v s r }
  | _ => s

/-- 20.2 (`r_20_2`): any player, after the start of a point (the disc not in play, no goal), before
both teams have signalled readiness. No allotment guard (DEC-026). -/
def g_r_20_2 : Bool :=
  match e with
  | .timeOut _ => v.disc == .notInPlay && !v.goal && !v.readyBoth
  | _ => false
def g_r_20_2_end : Bool := e == .timeOutEnds && s.phase == .pre

/-- 20.3 (`r_20_3`): the thrower with possession (`held`). No allotment guard and no "live"
condition (the text has none; DEC-026). -/
def g_r_20_3 : Bool := e == .timeOut .thrower && v.disc.isHeld
def g_r_20_3_end : Bool := e == .timeOutEnds && s.phase == .running

/-- 20.4 (`r_20_4`): the thrower, play live, no time-outs left. No disc guard (R5: Definitions
"Thrower" includes "the player who has just thrown the disc"). -/
def g_r_20_4 : Bool := e == .timeOut .thrower && v.live && s.toLeft v.offence == 0

/-- 20.3.6's fact (`fact_markerSwitched`). -/
def g_fact_markerSwitched : Bool := e == .markerSwitch && toWindow v s

/-- 10.1 / 8.1.3's fact (`fact_checkedIn`). -/
def g_fact_checkedIn : Bool :=
  (match e with
   | .check _ _ => true
   | _ => false) && checkedInB i && !choiceOrSubPending s && !s.techAfter &&
    (s.phase == .none || s.phase == .after || s.phase == .stopped20_4)
def e_fact_checkedIn : Slice := { s with phase := .none, markerSwitched := false, inj := none }

/-- 10.3 (`r_10_3`): "equipment" during a stoppage. -/
def g_r_10_3 : Bool :=
  match e with
  | .equipmentFix _ => stoppage813 v s
  | _ => false

/-- 4.5.1 (`r_4_5`): the next point, no choice pending (R4 (b), L34 (a)). -/
def g_r_4_5 : Bool := e == .pointStarts && v.newPointDue && !choicePending s
def e_r_4_5 : Slice := { init 0 with toLeftA := s.toLeftA, toLeftB := s.toLeftB }

end GuardsEffects

/-! ## Core: the transcribed clauses -/

inductive Core : Clause → View → Slice → Event → Input → Slice → Bool → Prop
  /-- 19.1.1: "An injury stoppage, “Injury”, may be called by the injured player, or by any player
  on the injured player’s team." (E-P6-2, DEC-028: the caller is the injured player. With a
  record open there is no clause: L33, a limitation of the single record.) -/
  | r_19_1_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_19_1_1 s e i = true) :
      Core .r_19_1_1 v s e i (e_r_19_1_1 v s e i) false
  /-- 19.1.2: "If the injury was not caused by an opponent, the player must choose either to be
  substituted, or to charge their own team with a time-out." (The choice to be substituted.) -/
  | r_19_1_2_sub {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_1_2_sub v s e = true) :
      Core .r_19_1_2_sub v s e i (setStatus s .subChosen) false
  /-- 19.1.2 (as above), "charge their own team with a time-out", reading R-charge (only the
  allotment). GAP-012 (two readings, D1); GAP-013 (L6): no time-out left, no clause. -/
  | r_19_1_2_charge {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_1_2_charge v s e = true) :
      Core .r_19_1_2_charge v s e i (chargeEff s false) false
  /-- 19.1.2 (as above), reading R-full (a 20.3 time-out: the 75 s run). GAP-012; L5, L30. -/
  | r_19_1_2_chargeTO {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_1_2_charge v s e = true) :
      Core .r_19_1_2_chargeTO v s e i (chargeEff s true) false
  /-- 19.1.3: "If the injury was caused by an opponent, the player may choose to stay or to be
  substituted." (To stay. L29: a charge has no clause.) -/
  | r_19_1_3_stay {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_1_3 s e .stay = true) :
      Core .r_19_1_3_stay v s e i (setStatus s .stayed) false
  /-- 19.1.3 (as above): to be substituted. -/
  | r_19_1_3_sub {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_1_3 s e .sub = true) :
      Core .r_19_1_3_sub v s e i (setStatus s .subChosen) false
  /-- 19.1.6: "If the disc was in the air when the injury stoppage was called, play continues until
  either a player establishes possession, or the disc hits the ground. If the injury is not the
  result of a foul by an opponent, the completion or turnover stands, and play restarts there
  after the stoppage." (Second sentence: the choice becomes due; "stands": Possession has applied
  the result, `stands_19_1_6`. L8: a foul by an opponent, no clause.) -/
  | r_19_1_6 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_19_1_6 s e i = true) :
      Core .r_19_1_6 v s e i (setStatus s .choice) false
  /-- 19.2.3: "After a technical stoppage called while the disc is in the air, or if play has
  continued unknowingly:" (the first condition, recorded at the call, E-P6-8, DEC-034: "in the
  air" is `isInAir`). A `fact_` constructor. -/
  | fact_technical {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_fact_technical e i = true) :
      Core .fact_technical v s e i (e_fact_technical v s) false
  /-- 19.2.1.2: "A player who has an issue regarding an open or bleeding wound has seventy (70)
  seconds to effectively address the issue. If they need additional time to address the issue,
  they must choose either to be substituted, or to charge their own team with a time-out." (The
  70 s have passed, Q8. L12: no technical call pending, no clause; L33.) -/
  | r_19_2_1_2_limit {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_2_1_2_limit v s e = true) :
      Core .r_19_2_1_2_limit v s e i (e_r_19_2_1_2_limit v s e) false
  /-- 19.2.1.2 (as above), second reading: the wound issue during any stoppage of play (D1; the
  technical-only reading is `r_19_2_1_2_limit`; L12, not ranked). -/
  | r_19_2_1_2_limit_any {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_2_1_2_limit_any v s e = true) :
      Core .r_19_2_1_2_limit_any v s e i (e_r_19_2_1_2_limit v s e) false
  /-- 19.2.1.2 (as above): to be substituted. -/
  | r_19_2_1_2_sub {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_2_1_2_sub s e = true) :
      Core .r_19_2_1_2_sub v s e i (setStatus s .subChosen) false
  /-- 19.2.1.2 (as above): to charge a time-out, reading R-charge (GAP-012 (c)). -/
  | r_19_2_1_2_charge {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_2_1_2_charge s e = true) :
      Core .r_19_2_1_2_charge v s e i (chargeEff s false) false
  /-- 19.2.1.2 (as above): reading R-full (GAP-012 (c)). -/
  | r_19_2_1_2_chargeTO {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_2_1_2_charge s e = true) :
      Core .r_19_2_1_2_chargeTO v s e i (chargeEff s true) false
  /-- 19.2.3 (as above): "or if play has continued unknowingly" (Q17 (a)). -/
  | r_19_2_3_cont {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_2_3_cont v e = true) :
      Core .r_19_2_3_cont v s e i { s with techAfter := true } false
  /-- 19.2.3.1: "If the call or issue did not affect play, the completion or turnover stands, and
  play restarts there;" (the judgment is the event `affectsPlay false`, DEC-032; Possession's
  `r_19_2_3_1` applies the result, `tech_sync`). -/
  | r_19_2_3_1 {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_2_3 s e false = true) :
      Core .r_19_2_3_1 v s e i { s with techAfter := false } false
  /-- 19.2.3.2: "If the call or issue did affect the play, the disc goes back to the thrower."
  (Possession's `r_19_2_3_2` returns the disc.) -/
  | r_19_2_3_2 {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_2_3 s e true = true) :
      Core .r_19_2_3_2 v s e i { s with techAfter := false } false
  /-- 19.3: "If a player is substituted after an injury, or due to illegal or faulty equipment, the
  opposing team may also choose to substitute one player." (The substitution after the injury, or
  `eq`, E-P6-3, DEC-029: the right goes to the other team. L32: beside `r_19_3_opp`.) -/
  | r_19_3 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_19_3 v s e = true) :
      Core .r_19_3 v s e i (e_r_19_3 v s e) false
  /-- 19.3 (as above): "the opposing team may also choose to substitute one player" (the right is
  used). -/
  | r_19_3_opp {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_19_3_opp v s e = true) :
      Core .r_19_3_opp v s e i (e_r_19_3_opp v s e) false
  /-- 19.3 (as above), reading "a 19.2.1.2 wound is an injury" (L11). -/
  | r_19_3_wound {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_3_wound v s e = true) :
      Core .r_19_3_wound v s e i (e_r_19_3_wound v s e) false
  /-- 19.2.1.2: "they must choose either to be substituted, or to charge their own team with a
  time-out." (The chosen substitution is carried out; reading "a wound is not an injury" of
  19.3, L11.) -/
  | r_19_2_1_2_subbed {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_19_3_wound v s e = true) :
      Core .r_19_2_1_2_subbed v s e i (e_r_19_2_1_2_subbed v s e) false
  /-- 20.2: "After the start of a point and before both teams have signalled readiness, a player
  from either team may call a time-out. The time-out extends the time between the start of the
  point and subsequent pull by seventy-five (75) seconds." (No decrement in Core, DEC-026, L31;
  L3: at 0 the time-out is granted.) -/
  | r_20_2 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_20_2 v e = true) :
      Core .r_20_2 v s e i { s with phase := .pre } false
  /-- 20.2 (as above): the 75 s have passed (Q8). -/
  | r_20_2_end {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_20_2_end s e = true) :
      Core .r_20_2_end v s e i { s with phase := .none } false
  /-- 20.3: "After the pull only a thrower with possession of the disc may call a time-out. The
  time-out starts when the “T” is formed, and lasts seventy-five (75) seconds. After such a
  time-out:" (No allotment guard and no decrement in Core, DEC-026. L36: at 0 in live play beside
  `r_20_4`; L24: at 0 in dead play alone.) -/
  | r_20_3 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_20_3 v e = true) :
      Core .r_20_3 v s e i { s with phase := .running, markerSwitched := false } true
  /-- 20.3 (as above): the 75 s have passed (Q8): "After such a time-out:" 20.3.1–20.3.6 apply. -/
  | r_20_3_end {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_20_3_end s e = true) :
      Core .r_20_3_end v s e i { s with phase := .after } false
  /-- 20.4: "If the thrower attempts to call a time-out while play is live and when their team has
  no remaining time-outs, play is stopped. The marker must add two (2) seconds to the stall count
  they would have restarted play on before restarting play with a check. If this results in a
  stall count of ten (10) or above, this is a "stall-out" turnover." (First sentence only: the
  second and third have no defined base, GAP-009, D2. L36, L37.) -/
  | r_20_4 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_20_4 v s e = true) :
      Core .r_20_4 v s e i { s with phase := .stopped20_4 } false
  /-- Not a rule clause: the fact 20.3.6 refers to, "However if the marker has been switched, the
  stall count restarts at “Stalling one (1)”." (In a 20.3 time-out's window, or 7.5.1's "as if a
  time-out", DEC-017.) A `fact_` constructor. -/
  | fact_markerSwitched {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_fact_markerSwitched v s e = true) :
      Core .fact_markerSwitched v s e i { s with markerSwitched := true } false
  /-- Not a rule clause: the fact 10.1 and 8.1.3 refer to. 10.1: "… or at the completion of a
  time-out, play must restart as quickly as possible with a check." 8.1.3: "After a call which
  stops the play or any other stoppage, until the disc is checked in". (No clause with a choice
  pending or a chosen substitution not made, L27 (a); with a 19.2.3 judgment pending, L27 (b);
  during a 20.2 time-out or the 75 s, L35.) A `fact_` constructor. -/
  | fact_checkedIn {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_fact_checkedIn s e i = true) :
      Core .fact_checkedIn v s e i (e_fact_checkedIn s) false
  /-- 10.3: "Any player may briefly extend a stoppage of play to fix faulty equipment
  (“equipment”), but active play may not be stopped for this purpose." (The permission; nothing
  changes, as `Start.Core.r_7_2_pull`. L17: in live play no clause; L38: dead play without a
  stoppage, no clause.) -/
  | r_10_3 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_10_3 v s e = true) :
      Core .r_10_3 v s e i s false
  /-- 4.5: "After a goal is scored, and the game has not been won or half time has not been
  reached: 4.5.1. the next point starts immediately; ..." (The counters stay: nothing says the
  allotment is per point, D2, L1. L34 (a): a choice pending, no clause. The resets of
  `phase = running` and `techAfter = true` are listed with L34.) -/
  | r_4_5 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_4_5 v s e = true) :
      Core .r_4_5 v s e i (e_r_4_5 s) false

/-! ## The executable version -/

def guard : Clause → View → Slice → Event → Input → Bool
  | .r_19_1_1, _, s, e, i => g_r_19_1_1 s e i
  | .r_19_1_2_sub, v, s, e, _ => g_r_19_1_2_sub v s e
  | .r_19_1_2_charge, v, s, e, _ => g_r_19_1_2_charge v s e
  | .r_19_1_2_chargeTO, v, s, e, _ => g_r_19_1_2_charge v s e
  | .r_19_1_3_stay, _, s, e, _ => g_r_19_1_3 s e .stay
  | .r_19_1_3_sub, _, s, e, _ => g_r_19_1_3 s e .sub
  | .r_19_1_6, _, s, e, i => g_r_19_1_6 s e i
  | .fact_technical, _, _, e, i => g_fact_technical e i
  | .r_19_2_1_2_limit, v, s, e, _ => g_r_19_2_1_2_limit v s e
  | .r_19_2_1_2_limit_any, v, s, e, _ => g_r_19_2_1_2_limit_any v s e
  | .r_19_2_1_2_sub, _, s, e, _ => g_r_19_2_1_2_sub s e
  | .r_19_2_1_2_charge, _, s, e, _ => g_r_19_2_1_2_charge s e
  | .r_19_2_1_2_chargeTO, _, s, e, _ => g_r_19_2_1_2_charge s e
  | .r_19_2_3_cont, v, _, e, _ => g_r_19_2_3_cont v e
  | .r_19_2_3_1, _, s, e, _ => g_r_19_2_3 s e false
  | .r_19_2_3_2, _, s, e, _ => g_r_19_2_3 s e true
  | .r_19_3, v, s, e, _ => g_r_19_3 v s e
  | .r_19_3_opp, v, s, e, _ => g_r_19_3_opp v s e
  | .r_19_3_wound, v, s, e, _ => g_r_19_3_wound v s e
  | .r_19_2_1_2_subbed, v, s, e, _ => g_r_19_3_wound v s e
  | .r_20_2, v, _, e, _ => g_r_20_2 v e
  | .r_20_2_end, _, s, e, _ => g_r_20_2_end s e
  | .r_20_3, v, _, e, _ => g_r_20_3 v e
  | .r_20_3_end, _, s, e, _ => g_r_20_3_end s e
  | .r_20_4, v, s, e, _ => g_r_20_4 v s e
  | .fact_markerSwitched, v, s, e, _ => g_fact_markerSwitched v s e
  | .fact_checkedIn, _, s, e, i => g_fact_checkedIn s e i
  | .r_10_3, v, s, e, _ => g_r_10_3 v s e
  | .r_4_5, v, s, e, _ => g_r_4_5 v s e

def eff : Clause → View → Slice → Event → Input → Slice
  | .r_19_1_1, v, s, e, i => e_r_19_1_1 v s e i
  | .r_19_1_2_sub, _, s, _, _ => setStatus s .subChosen
  | .r_19_1_2_charge, _, s, _, _ => chargeEff s false
  | .r_19_1_2_chargeTO, _, s, _, _ => chargeEff s true
  | .r_19_1_3_stay, _, s, _, _ => setStatus s .stayed
  | .r_19_1_3_sub, _, s, _, _ => setStatus s .subChosen
  | .r_19_1_6, _, s, _, _ => setStatus s .choice
  | .fact_technical, v, s, _, _ => e_fact_technical v s
  | .r_19_2_1_2_limit, v, s, e, _ => e_r_19_2_1_2_limit v s e
  | .r_19_2_1_2_limit_any, v, s, e, _ => e_r_19_2_1_2_limit v s e
  | .r_19_2_1_2_sub, _, s, _, _ => setStatus s .subChosen
  | .r_19_2_1_2_charge, _, s, _, _ => chargeEff s false
  | .r_19_2_1_2_chargeTO, _, s, _, _ => chargeEff s true
  | .r_19_2_3_cont, _, s, _, _ => { s with techAfter := true }
  | .r_19_2_3_1, _, s, _, _ => { s with techAfter := false }
  | .r_19_2_3_2, _, s, _, _ => { s with techAfter := false }
  | .r_19_3, v, s, e, _ => e_r_19_3 v s e
  | .r_19_3_opp, v, s, e, _ => e_r_19_3_opp v s e
  | .r_19_3_wound, v, s, e, _ => e_r_19_3_wound v s e
  | .r_19_2_1_2_subbed, v, s, e, _ => e_r_19_2_1_2_subbed v s e
  | .r_20_2, _, s, _, _ => { s with phase := .pre }
  | .r_20_2_end, _, s, _, _ => { s with phase := .none }
  | .r_20_3, _, s, _, _ => { s with phase := .running, markerSwitched := false }
  | .r_20_3_end, _, s, _, _ => { s with phase := .after }
  | .r_20_4, _, s, _, _ => { s with phase := .stopped20_4 }
  | .fact_markerSwitched, _, s, _, _ => { s with markerSwitched := true }
  | .fact_checkedIn, _, s, _, _ => e_fact_checkedIn s
  | .r_10_3, _, s, _, _ => s
  | .r_4_5, _, s, _, _ => e_r_4_5 s

def fire (c : Clause) (v : View) (s : Slice) (e : Event) (i : Input) : Option (Slice × Bool) :=
  Calls.guardIf (guard c v s e i) (eff c v s e i, out c)

theorem core_iff {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    {o : Bool} : Core c v s e i s' o ↔ fire c v s e i = some (s', o) := by
  rw [fire, Calls.guardIf_eq_some]
  constructor
  · intro h
    cases h <;> (rename_i h; exact ⟨h, rfl⟩)
  · rintro ⟨h, he⟩
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    cases c <;> constructor <;> exact h

theorem core_guard {c : Clause} {v : View} {s : Slice} {e : Event} {i : Input} {s' : Slice}
    {o : Bool} (h : Core c v s e i s' o) :
    guard c v s e i = true ∧ eff c v s e i = s' ∧ out c = o := by
  have := Calls.guardIf_eq_some.1 (core_iff.1 h)
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1, this.2.1, this.2.2⟩

end UltimateLEAN.Play.Stop
