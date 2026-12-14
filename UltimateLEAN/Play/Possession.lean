import UltimateLEAN.Play.PossTypes

/-!
# Possession (phase P3; proposal `proposals/P3-stepA.md`, revision 2 with round-3 fixes)

Conventions (proposal §4):
* Each clause has a guard `g_<name> v s e i : Bool` and an effect `e_<name> v s e i : Slice`,
  defined right above its constructor; the constructor is `Core .<name> v s e i (e_<name> …)`
  under `g_<name> … = true`. The guard always names the event it fires on.
* Unmentioned fields are copied. `T` = `transfer` (§3.4), `N` = `Slice.noteN`.
* The output (turnover signal) is computed from the pre- and post-slice by `out`, for every
  constructor.
* Readings are overlapping clauses (D1): E-P3-2 (a0) / (a) / (b) for 13.2; DEC-001 R1 / R2
  for 13.1.1.1; R-acc / R-unc for 13.12 (B17); (i) / (ii) for 8.1.2 (B20); current / passer
  for 16.2.4.2.1 (B8); T1 for 13.6 (B10).
* 8.1 "no turnover is possible" is its own clause `r_8_1` (E-P3-3); no 13.1 guard mentions
  `live`.

`Core` has one constructor per clause (50 since P4), indexed by `Clause`. `fire` is the executable
version; `core_iff` (`PossStage.lean`) proves they agree.
-/

namespace UltimateLEAN.Play.Possession

open Calls (DiscView CallOutcome PlayStatus guardIf)

/-! ## Event and input tests (definitions) -/

def isPossEst : Event → Bool
  | .possessionEstablished _ _ _ => true
  | _ => false

def isDown : Event → Bool
  | .discDown _ => true
  | _ => false

def isPickUp : Event → Bool
  | .pickUp _ => true
  | _ => false

def isPivot : Event → Bool
  | .pivotEstablished _ => true
  | _ => false

def isCheck : Event → Bool
  | .check _ _ => true
  | _ => false

def isDrop : Event → Bool
  | .intentionalDrop _ => true
  | _ => false

/-- `respond (cannotAgree t)` or `respond (incorrect t)`: the responses on which Calls gives the
directive "returned to the last non-disputed thrower" (1.12, 13.3, 15.9.2). -/
def isReturnResponse : Event → Bool
  | .respond (.cannotAgree _) | .respond (.incorrect _) => true
  | _ => false

/-- The 13.2 turnover kind of a call event, if any. -/
def call13_2Kind : Event → Option TurnoverKind
  | .call (.turnover k) _ _ _ => if k.is13_2 then some k else none
  | _ => none

/-- A 13.1-kind turnover call (a report of a turnover that has happened, E-P3-3). -/
def is13_1Call : Event → Bool
  | .call (.turnover k) _ _ _ => !k.is13_2
  | _ => false

/-- An accepted resolution of a turnover-kind call. -/
def acceptedTurnoverCall : CallOutcome → Bool
  | .resolved (.turnover _) _ _ .accepted _ => true
  | _ => false

/-! ## Shared guard and effect pieces -/

/-- 13.2.2 at the call: the marker has started to say "ten" while the thrower holds the disc, or
the last pass was released after "ten" started; and reading (a0) has not already transferred
(`pcall ≠ atTen`). -/
def stallOutGuard (v : View) (s : Slice) : Bool :=
  ((v.countAt == .ten && s.disc.isHeld) || s.lastThrowLate) && s.pcall != .atTen

/-- The guard of the reading-(a) clause for the 13.2 call kind `k`: a call that Calls opens
(Calls' `made` / `continues` / `possessionResult`), for stall-out also `stallOutGuard`. -/
def call13_2Guard (v : View) (s : Slice) (k : TurnoverKind) (i : Input) : Bool :=
  Stall.opensCall i && (k != .stallOut || stallOutGuard v s)

/-- Some 13.2 clause fires on this call event. -/
def any13_2Guard (v : View) (s : Slice) (e : Event) (i : Input) : Bool :=
  match call13_2Kind e with
  | some k => call13_2Guard v s k i
  | none => false

/-- The effect of the reading-(a) clauses: `T`, and the snapshot records the effected call. -/
def eff13_2 (s : Slice) (so : Bool) : Slice := { transfer s false with pcall := .called13_2 so true }

/-- 13.2.1: "an accepted offensive receiving foul". The foul's breaching side is the caller's
opponents (15.4: "Only the player fouled may claim a foul"). "Offensive" under both readings of
DEC-002: R2, the offence now (the caller is on defence now); R1, the offence at the call
(StallCount's snapshot `offenceAtCall`). -/
def receivingByOffence (v : View) (s : Slice) : Option Side → Bool
  | none => false
  | some c => c == .defence || v.offenceAtCall == some (teamOf s c).other

/-- The physical effect of a throw (Definitions "Throw"), and the facts it ends. -/
def throwEff (v : View) (s : Slice) : Slice :=
  { s with disc := .inAir .pass, lastThrowLate := v.countAt == .ten,
           prevThrower := s.lastThrower, lastThrower := some s.offence, firstPossessor := false,
           pivotAfterTurnover := false, designated := false, uncalledTurnover := false,
           stalledPassCompleted := false }

/-- The pick-up (Definitions "Possession of the disc"): the picker holds the disc (the last
thrower stays the previous one); 13.6 applies to the holder after a turnover or a grounded
pull (or to the designated player of 13.5.1 / 13.5.2 / 13.6). -/
def pickUpEff (s : Slice) : Slice :=
  { s with disc := .held s.disc.pullFlag,
           firstPossessor := s.pivotReq == .afterTurnover || s.disc.pullFlag || s.designated,
           designated := false }

/-- A return of the disc to a thrower of team `x` (1.12, 13.3, 15.9.2, 16.2.4.2.1): the thrower
holds it (pull flag kept); if the team changes, that is a turnover (Definitions "Turnover") and
the after-turnover entry follows. -/
def returnEff (s : Slice) (x : Team) : Slice :=
  let s1 := { s with offence := x, disc := .held s.disc.pullFlag, prevThrower := none,
                     pcall := .none }
  if x != s.offence then entry s1 else s1

/-- The team "the last non-disputed thrower" (Calls' directive) belongs to. -/
def returnTarget (s : Slice) : Input → Option Team
  | .resolved _ _ _ _ (.returnToLastNonDisputed t) => throwerTeam s t
  | _ => none

/-- On reading (b) the stall-out turnover has not yet happened; the team stalled is still in
possession unless a 13.1 turnover on the incomplete pass (e.g. the interception) has already
given the disc to the other team. The team at the call is StallCount's snapshot
(`offenceAtCall`; with no snapshot, the current offence). -/
def stalledStill (v : View) (s : Slice) : Bool := v.offenceAtCall.all (· == s.offence)

/-- 13.4.3's effect: on reading (a) / (a0) paths (`effected`) the turnover has happened and
stands; on reading (b) it takes effect (B22), unless the other team already has the disc. Play
restarts with a check. `d`: the disc after the step. -/
def standsEff (v : View) (s : Slice) (effected : Bool) (d : DiscState) : Slice :=
  { (if !effected && stalledStill v s then transfer s false else s) with
      disc := d, checkRequired := true, pcall := .stallOutStands }

/-- 13.4.3 after a contest: the physical disc effect of the incomplete-pass event (relative to
the team in possession after the step), or nothing if the event is not one. On reading (a) paths the interception (a defender holds the
disc, offence unchanged) is not expressible (B1, B22a), so only the reading-(b) path has it. -/
def contestPhys (v : View) (s : Slice) (effected : Bool) : Event → Option DiscState
  | .discDown _ =>
    if s.disc.downable then
      some (if !effected && stalledStill v s then s.disc.downDisc.award else s.disc.downDisc)
    else none
  | .discOut => if s.disc.outable then some s.disc.outDisc else none
  | .possessionEstablished _ _ _ =>
    if s.disc == .caught .defence .pass && !effected then some (.held false) else none
  | _ => none

/-- The effected flag of a pending stall-out call. -/
def stallOutCallEffected : PCall → Option Bool
  | .called13_2 true e => some e
  | _ => none

/-- The effected flag of an incomplete stall-out pass. -/
def stallOutIncompleteEffected : PCall → Option Bool
  | .stallOutIncomplete e => some e
  | _ => none

/-! ## Clauses -/

/-- One tag per Core constructor (55; P4 touch T-P2 adds `r_11_4`, `r_8_1_2_noCarry_pickUp`,
`r_8_1_2_noCarry_catch`; P5 touch T-P1 adds `r_7_1`, `r_7_8`, `r_7_10_land`, `r_7_12_land`,
`r_4_5`; DEC-025 removed 7.8's reading R-b, `r_7_8_oob`). -/
inductive Clause
  | def_throw | r_12_1 | r_12_1_1 | def_catch_end | r_12_2 | r_12_3
  | r_13_1_1 | r_13_1_1_1 | r_13_1_1_1_pull | r_13_1_2 | r_13_1_3 | r_13_1_4 | r_8_1
  | r_13_2_1 | r_13_2_2_atTen | r_13_2_2_notAtUtter | r_13_2_2 | r_13_2_3 | r_13_2_4
  | r_13_2_5 | r_13_2_6 | r_13_2_7 | r_13_2_deferred | r_13_2_accepted
  | r_13_4_3_afterContest | r_13_4_3_afterPass
  | def_pickUp | r_13_5
  | r_13_6_drop | r_13_6_transfer | r_13_6_pass | r_13_12 | r_13_12_uncalled
  | r_8_1_2_end | r_8_1_2_wrongLocation | r_8_1_3_checkIn | r_8_5_2_warning | r_8_5_2_preStall
  | fact_callMade | fact_turnoverAccepted | fact_retracted
  | r_1_12_disc | r_16_2_4_2_1_current | r_16_2_4_2_1_passer | r_16_2_4_1_stands
  | r_15_9_1_stands | r_16_3_stands
  | r_11_4 | r_8_1_2_noCarry_pickUp | r_8_1_2_noCarry_catch
  | r_7_1 | r_7_8 | r_7_10_land | r_7_12_land | r_4_5
  | r_19_1_4 | r_19_2_3_1 | r_19_2_3_2 | r_19_2_3_2_passer
  deriving DecidableEq, Repr

def Clause.all : List Clause :=
  [.def_throw, .r_12_1, .r_12_1_1, .def_catch_end, .r_12_2, .r_12_3,
   .r_13_1_1, .r_13_1_1_1, .r_13_1_1_1_pull, .r_13_1_2, .r_13_1_3, .r_13_1_4, .r_8_1,
   .r_13_2_1, .r_13_2_2_atTen, .r_13_2_2_notAtUtter, .r_13_2_2, .r_13_2_3, .r_13_2_4,
   .r_13_2_5, .r_13_2_6, .r_13_2_7, .r_13_2_deferred, .r_13_2_accepted,
   .r_13_4_3_afterContest, .r_13_4_3_afterPass,
   .def_pickUp, .r_13_5,
   .r_13_6_drop, .r_13_6_transfer, .r_13_6_pass, .r_13_12, .r_13_12_uncalled,
   .r_8_1_2_end, .r_8_1_2_wrongLocation, .r_8_1_3_checkIn, .r_8_5_2_warning, .r_8_5_2_preStall,
   .fact_callMade, .fact_turnoverAccepted, .fact_retracted,
   .r_1_12_disc, .r_16_2_4_2_1_current, .r_16_2_4_2_1_passer, .r_16_2_4_1_stands,
   .r_15_9_1_stands, .r_16_3_stands,
   .r_11_4, .r_8_1_2_noCarry_pickUp, .r_8_1_2_noCarry_catch,
   .r_7_1, .r_7_8, .r_7_10_land, .r_7_12_land, .r_4_5,
   .r_19_1_4, .r_19_2_3_1, .r_19_2_3_2, .r_19_2_3_2_passer]

theorem Clause.mem_all (c : Clause) : c ∈ Clause.all := by cases c <;> decide

theorem Clause.all_length : Clause.all.length = 59 := by decide

/-! ## Guards and effects, one pair per clause -/

section GuardsEffects
variable (v : View) (s : Slice) (e : Event) (i : Input)

def g_def_throw : Bool := isThrowEvent e && s.disc.isHeld
def e_def_throw : Slice := throwEff v s

def g_r_12_1 : Bool :=
  match e, s.disc with
  | .catchDisc _, .inAir _ => true
  | _, _ => false
def e_r_12_1 : Slice :=
  match e, s.disc with
  | .catchDisc c, .inAir f => { s with disc := .caught c (f.touch c) }
  | _, _ => s

def g_r_12_1_1 : Bool := e == .catchLost && s.disc.isCaught
def e_r_12_1_1 : Slice :=
  match s.disc with
  | .caught _ f => { s with disc := .inAir f }
  | _ => s

def g_r_12_2 : Bool :=
  isPossEst e &&
    match s.disc with
    | .caught .offence _ => true
    | _ => false
def g_r_12_3 : Bool :=
  isPossEst e &&
    match s.disc with
    | .caught .both _ => true
    | _ => false
/-- The catcher's team establishes possession; after the pull, the disc must be carried to the
pivot location (8.1.2 "after the pull"). DEC-006: a completed pass records whether the marker
had started "ten" in its thrower's count. -/
def e_r_12_2 : Slice :=
  match s.disc with
  | .caught _ f =>
    { s with disc := .held f.isPull,
             pivotReq := if f.isPull then .afterPull else s.pivotReq,
             stalledPassCompleted := !f.isPull && v.countAt == .ten }
  | _ => s

def g_r_13_1_1 : Bool := isDown e && s.disc.downable
def e_r_13_1_1 : Slice := transfer { s.noteN with disc := s.disc.downDisc } true

def g_r_13_1_1_1 : Bool :=
  isDown e &&
    match s.disc with
    | .caught .offence .pass | .caught .both .pass => true
    | _ => false
def g_r_13_1_1_1_pull : Bool :=
  isDown e &&
    match s.disc with
    | .caught .offence (.pull _) | .caught .both (.pull _) => true
    | _ => false

def g_r_13_1_2 : Bool := isPossEst e && s.disc == .caught .defence .pass
def e_r_13_1_2 : Slice :=
  { transfer s.noteN true with
      disc := .held false, designated := true, firstPossessor := true,
      lastThrower := s.lastThrower }

def g_r_13_1_3 : Bool := e == .discOut && s.disc.outable
def e_r_13_1_3 : Slice := transfer { s.noteN with disc := s.disc.outDisc } true

def g_r_13_1_4 : Bool := isDown e && s.disc == .inAir (.pull true)

/-- 13.2.1 (`r_13_2_1`). -/
def g_r_13_2_1 : Bool :=
  e == .respond .accept &&
    match i with
    | .resolved _ cs _ .accepted _ => s.pcall == .receiving && receivingByOffence v s cs
    | _ => false
def e_r_13_2_1 : Slice :=
  { transfer s false with
      designated := true, pcall := .none, acceptedTurnover := true }

def g_r_13_2_2_atTen : Bool :=
  e == .utter && v.countAt == .nine && s.disc.isHeld && s.pcall == .none
def e_r_13_2_2_atTen : Slice := { transfer s false with pcall := .atTen }

def g_r_13_2_k (k : TurnoverKind) : Bool := call13_2Kind e == some k && call13_2Guard v s k i

def g_r_13_2_deferred : Bool := any13_2Guard v s e i
def e_r_13_2_deferred : Slice :=
  { s with pcall := .called13_2 (call13_2Kind e == some .stallOut) false }

def g_r_13_2_accepted : Bool :=
  e == .respond .accept && acceptedTurnoverCall i && !v.fastClaimPending &&
    match s.pcall with
    | .called13_2 _ false | .stallOutIncomplete false => true
    | _ => false
def e_r_13_2_accepted : Slice :=
  { transfer s false with pcall := .none, acceptedTurnover := true, uncalledTurnover := false }

def g_fact_turnoverAccepted : Bool :=
  e == .respond .accept && acceptedTurnoverCall i && !v.fastClaimPending &&
    !g_r_13_2_accepted v s e i
/-- `fact_retracted` (P3 Step B round 1, Inv-P #5): a call whose snapshot `pcall` records is
retracted (15.11), so Calls closes it; the snapshot is cleared. Only snapshots with no transfer
made on the call (`effected = false`, or a receiving foul): after a reading-(a) transfer, 15.11
"Play resumes as if an accepted breach has been caused by that player" may or may not undo it;
the text does not settle it, so no clause (candidate, `P3.w_retract_effected_noResult`). -/
def g_fact_retracted : Bool :=
  e == .respond .retract &&
    (match i with
     | .resolved _ _ _ .retracted _ => true
     | _ => false) &&
    match s.pcall with
    | .receiving | .called13_2 _ false | .stallOutIncomplete false => true
    | _ => false
def e_fact_retracted : Slice := { s with pcall := .none }

def e_fact_turnoverAccepted : Slice :=
  { s with acceptedTurnover := true, uncalledTurnover := false,
           pcall := if s.pcall == .stallOutStands then .stallOutStands else .none }

def g_r_13_4_3_afterContest : Bool :=
  v.stallOutContested &&
    match stallOutCallEffected s.pcall with
    | some eff => (contestPhys v s eff e).isSome
    | none => false
def e_r_13_4_3_afterContest : Slice :=
  match stallOutCallEffected s.pcall with
  | some eff => standsEff v s eff ((contestPhys v s eff e).getD s.disc)
  | none => s

def g_r_13_4_3_afterPass : Bool :=
  e == .respond .contest &&
    (match i with
     | .contestOpened (.turnover true) _ => true
     | _ => false) &&
    (stallOutIncompleteEffected s.pcall).isSome
def e_r_13_4_3_afterPass : Slice :=
  match stallOutIncompleteEffected s.pcall with
  | some eff => standsEff v s eff (if !eff && stalledStill v s then s.disc.award else s.disc)
  | none => s

def g_def_pickUp : Bool := isPickUp e && s.disc.isLoose
def g_r_13_5 : Bool := isPickUp e && s.disc.isLoose && s.pivotReq == .afterTurnover

def g_r_13_6_drop : Bool := isDrop e && s.firstPossessor && s.disc.isHeld
def e_r_13_6_drop : Slice :=
  { s with disc := .onGround s.disc.pullFlag, checkRequired := true, designated := true }

def g_r_13_6_transfer : Bool := e == .handover && s.firstPossessor
def e_r_13_6_transfer : Slice := { s with checkRequired := true, designated := true }

def g_r_13_6_pass : Bool := e == .pass && s.firstPossessor && s.disc.isHeld
def e_r_13_6_pass : Slice := { throwEff v s with checkRequired := true }

def g_r_13_12 : Bool := e == .unknowingContinuation && s.acceptedTurnover
def g_r_13_12_uncalled : Bool := e == .unknowingContinuation && s.uncalledTurnover
def e_r_13_12 : Slice :=
  { s with checkRequired := true, acceptedTurnover := false, uncalledTurnover := false }

def g_r_8_1_2_end : Bool := isPivot e && s.pivotReq != .none
def e_r_8_1_2_end : Slice :=
  { s with pivotReq := .none, pivotAfterTurnover := s.pivotReq == .afterTurnover,
           retrievalWarned := false }
def g_r_8_1_2_wrongLocation : Bool := e == .pivotEstablished false && s.pivotReq != .none

def g_r_8_1_3_checkIn : Bool :=
  isCheck e &&
    match i with
    | .checkedIn _ => true
    | _ => false
def e_r_8_1_3_checkIn : Slice :=
  { s with checkRequired := false, acceptedTurnover := false, uncalledTurnover := false }

def g_r_8_5_2_warning : Bool := e == .delayWarning .retrieval .defence && s.pivotReq != .none
def g_r_8_5_2_preStall : Bool :=
  e == .delayWarning .preStall .defence && s.pivotReq == .afterTurnover
def e_r_8_5_2_warning : Slice := { s with retrievalWarned := true }

def g_fact_callMade : Bool :=
  Stall.isCallEvent e && Stall.opensCall i && !any13_2Guard v s e i
def e_fact_callMade : Slice :=
  { s with
      pcall :=
        match e with
        | .call (.foul .receiving) _ _ _ => .receiving
        | .call (.turnover .stallOut) _ _ _ =>
          if s.pcall == .atTen then .called13_2 true true else .none
        | _ => .none,
      uncalledTurnover := if is13_1Call e then false else s.uncalledTurnover }

def g_r_1_12_disc : Bool := isReturnResponse e && (returnTarget s i).isSome
def e_r_1_12_disc : Slice :=
  match returnTarget s i with
  | some x => returnEff s x
  | none => s

def returnsToThrower : Bool :=
  e == .claimAffected &&
    match i with
    | .directive .returnToThrower => true
    | _ => false
def g_r_16_2_4_2_1_current : Bool :=
  returnsToThrower e i && (throwerTeam s .current).isSome
def e_r_16_2_4_2_1_current : Slice :=
  match throwerTeam s .current with
  | some x => returnEff s x
  | none => s
def g_r_16_2_4_2_1_passer : Bool := returnsToThrower e i && s.lastThrower.isSome
def e_r_16_2_4_2_1_passer : Slice :=
  match s.lastThrower with
  | some x => returnEff s x
  | none => s

def g_r_16_2_4_1_stands : Bool :=
  e == .playOn &&
    match i with
    | .resolved _ _ _ .playedOn .playStands => true
    | _ => false
def g_r_15_9_1_stands : Bool :=
  (match e with
   | .respond (.incorrect _) => true
   | _ => false) &&
    match i with
    | .resolved _ _ _ .incorrect .playStands => true
    | _ => false
def g_r_16_3_stands : Bool :=
  e == .respond .noEffect &&
    match i with
    | .resolved _ _ _ .noEffect .playStands | .resolved _ _ _ .noEffect .goalStands => true
    | _ => false
def e_stands : Slice := { s with pcall := .none }

/-- 8.1 "no turnover is possible" (`r_8_1`): the effect of the transferring clause that fires
on this event, **without** `T` (still with `N`; an "effected" snapshot becomes not effected).
There is no case for an interception: the types have no state "a defender holds the disc and
the team in possession is unchanged" (B1). -/
def noTransfer : Option Slice :=
  match e with
  | .discDown _ =>
    if s.disc.downable then some { s.noteN with disc := s.disc.downDisc } else none
  | .discOut => if s.disc.outable then some { s.noteN with disc := s.disc.outDisc } else none
  | .call .. => if any13_2Guard v s e i then some (e_r_13_2_deferred s e) else none
  | .utter => if g_r_13_2_2_atTen v s e then some s else none
  | .respond .accept =>
    if g_r_13_2_1 v s e i then
      some { s with designated := true, pcall := .none, acceptedTurnover := true }
    else if g_r_13_2_accepted v s e i then
      some { s with pcall := .none, acceptedTurnover := true, uncalledTurnover := false }
    else none
  | .respond .contest =>
    if g_r_13_4_3_afterPass s e i && s.pcall == .stallOutIncomplete false then
      some (standsEff v s true s.disc)
    else none
  | .respond (.cannotAgree _) | .respond (.incorrect _) =>
    match returnTarget s i with
    | some x =>
      if x != s.offence then
        some { s with disc := .held s.disc.pullFlag, prevThrower := none, pcall := .none }
      else none
    | none => none
  | .claimAffected =>
    if returnsToThrower e i &&
        ((throwerTeam s .current).any (· != s.offence) || s.lastThrower.any (· != s.offence))
    then some { s with disc := .held s.disc.pullFlag, prevThrower := none, pcall := .none }
    else none
  | _ => none

def g_r_8_1 : Bool := dead v s && (noTransfer v s e i).isSome
def e_r_8_1 : Slice := (noTransfer v s e i).getD s

/-- 11.4 (P4 touch T-P2, DEC-009): an offensive receiver's catch, or a simultaneous catch, whose
disc becomes out-of-bounds (11.4.1, 11.4.2). The pull is admitted: 11.4 and 11.4.1 say "an
offensive receiver" and "the disc", not "a pass" (F25). -/
def g_r_11_4 : Bool :=
  e == .discOut &&
    match s.disc with
    | .caught .offence _ | .caught .both _ => true
    | _ => false
/-- `T` (13.1.3's out, with `N`), and the disc is `awarded` (DEC-010: "no catch is deemed to
have occurred"; possession has passed to the team, no player of it has the disc). -/
def e_r_11_4 : Slice :=
  match s.disc with
  | .caught _ f => { transfer s.noteN true with disc := .awarded f.isPull }
  | _ => s

/-- 8.1.2, reading I2 (B6, P4 touch T-P2): the pick-up of a disc that already lies at the pivot
location (FieldLoc's `discAtPivot`, through the view). -/
def g_r_8_1_2_noCarry_pickUp : Bool := isPickUp e && s.disc.isLoose && v.discAtPivot
def e_r_8_1_2_noCarry_pickUp : Slice := { pickUpEff s with pivotReq := .none }

/-- 8.1.2, reading I2 (B6): a catch after which the catcher already stands at the pivot location
(`Field.catchAtPivot`): the pull caught by the offence (7.9) or an interception (13.9,
13.11.1). -/
def g_r_8_1_2_noCarry_catch : Bool :=
  match e, s.disc with
  | .possessionEstablished _ sp _, .caught .offence (.pull _) => Field.catchAtPivot sp false
  | .possessionEstablished _ sp _, .caught .both (.pull _) => Field.catchAtPivot sp false
  | .possessionEstablished _ sp _, .caught .defence .pass => Field.catchAtPivot sp true
  | _, _ => false
def e_r_8_1_2_noCarry_catch : Slice :=
  match s.disc with
  | .caught .defence .pass => { e_r_13_1_2 s with pivotReq := .none }
  | _ => { e_r_12_2 v s with pivotReq := .none }

/-! ### P5 (proposal P5 §1.1, §1.3, §1.4; touch T-P1) -/

/-- 7.1 (`r_7_1`): the pull is released from a disc not in play. -/
def g_r_7_1 : Bool :=
  match e, s.disc with
  | .pullReleased, .notInPlay => true
  | _, _ => false
/-- The pull is in the air, untouched; the puller (the team that is not the receiving offence,
K13) is the last thrower (Definitions "Thrower": "the player who has just thrown the disc"). -/
def e_r_7_1 : Slice :=
  { s with disc := .inAir (.pull false), lastThrower := some s.offence.other, prevThrower := none }

/-- 7.8 reading R-a (`r_7_8`, DEC-016): the pull touched by the offence comes down or goes out. -/
def g_r_7_8 : Bool := (isDown e || e == .discOut) && s.disc == .inAir (.pull true)

/-- 7.10, possession half (`r_7_10_land`, DEC-015 reading R): the untouched pull lands on the
playing field. -/
def g_r_7_10_land : Bool :=
  match e, s.disc with
  | .discDown z, .inAir (.pull false) => z != .out
  | _, _ => false

/-- 7.12, possession half (`r_7_12_land`, DEC-015 reading R): the untouched pull lands
out-of-bounds. -/
def g_r_7_12_land : Bool :=
  match e, s.disc with
  | .discOut, .inAir (.pull false) => true
  | .discDown .out, .inAir (.pull false) => true
  | _, _ => false

/-- The receiving team keeps the disc, which lies on the ground; it must be carried to the pivot
location (8.1.2 "after the pull"). -/
def e_r_7_land : Slice := { s with disc := .onGround true, pivotReq := .afterPull }

/-- 4.5 (`r_4_5`): the next point starts (DEC-012), from a goal state (DEC-014: `newPointDue`),
with the scoring team recorded (DEC-020). -/
def g_r_4_5 : Bool :=
  match e with
  | .pointStarts => v.newPointDue && v.scorer.isSome
  | _ => false
def e_r_4_5 : Slice :=
  match v.scorer with
  | some sc => freshPoint sc.other
  | none => s

/-! ### P6 (proposal P6 §1.1 row 5, §1.2 rows 14–15; touch T-P1) -/

/-- 19.1.4 (`r_19_1_4`): the injured player, who had established possession (Stoppages' record,
through the view `injuredHolder`), drops the disc due to the injury (E-P6-9, `injuryDrop`). -/
def g_r_19_1_4 : Bool :=
  match e with
  | .injuryDrop => v.injuredHolder && s.disc.isHeld
  | _ => false

/-- 19.2.3 (`r_19_2_3_1`, `r_19_2_3_2`, `r_19_2_3_2_passer`): the judgment `affectsPlay b` (DEC-032)
after a technical stoppage of the 19.2.3 kind (Stoppages' `techAfter`; E-P6-4: the same pre-state
bit as `Stop.r_19_2_3_1` / `Stop.r_19_2_3_2`, `tech_sync`). Review round 1: no "technical call
pending" condition (19.2.3 states none). -/
def g_r_19_2_3 (b : Bool) : Bool :=
  match e with
  | .affectsPlay b' => b' == b && v.techAfter
  | _ => false

/-- 19.2.3.1 "the completion or turnover stands": the result of the play that went on during the
stoppage. A pass that came down during the stopped play (the 13.1.1 / 13.1.3 transfer withheld
by `r_8_1`, so the thrower's team still has the disc on the ground: `lastThrower = offence`) is
the 13.1 turnover (`T`, cause `stop`); a pass caught by the defence before possession is
established is the 13.1.2 transfer; anything else (a completion, or a turnover already made)
stands as it is. -/
def e_r_19_2_3_1 : Slice :=
  match s.disc with
  | .onGround _ => if s.lastThrower == some s.offence then transfer s true else s
  | .caught .defence .pass => e_r_13_1_2 s
  | _ => s

/-- 19.2.3.2 "the disc goes back to the thrower" (Q3: the current thrower, as Calls'
`returnToThrower` for 16.2.4.2.1). Definitions "Thrower" ("or the player who has just thrown the
disc prior to when the result of the throw has been determined"): with the disc on the ground or
awarded there is no current thrower (B9), and the clause does not apply (L39). -/
def g_r_19_2_3_2 : Bool := g_r_19_2_3 v e true && (throwerTeam s .current).isSome
def e_r_19_2_3_2 : Slice :=
  match throwerTeam s .current with
  | some x => returnEff s x
  | none => s
/-- 19.2.3.2, second reading of "the thrower" (`r_19_2_3_2_passer`, review round 1; Q3, as
`r_16_2_4_2_1_passer`): the player who threw the last pass (`lastThrower`). -/
def e_r_19_2_3_2_passer : Slice :=
  match s.lastThrower with
  | some x => returnEff s x
  | none => s

end GuardsEffects

/-! ## Core: the transcribed clauses (proposal §1, §4)

`Core c v s e i s'`: clause `c` fires on event `e` with Calls' outcome `i`, in slice `s` with
view `v`, giving the new slice `s'`. -/

inductive Core : Clause → View → Slice → Event → Input → Slice → Prop
  /-- Definitions, "Throw": "A disc in flight following any throwing motion, including after a
  fake attempt and an intentionally dropped disc, that results in loss of contact between the
  thrower and the disc. A pass is the equivalent of a throw." (On `pass` and
  `intentionalDrop false`. Definitions, "Thrower": the thrower is "the player who has just
  thrown the disc prior to when the result of the throw has been determined": `lastThrower`.
  13.2.2: `lastThrowLate` records a release after the marker started to say "ten".) -/
  | def_throw {v : View} {s : Slice} {e : Event} {i : Input} (h : g_def_throw s e = true) :
      Core .def_throw v s e i (e_def_throw v s)
  /-- 12.1: "A “catch” occurs when a player has a non-spinning disc trapped between at least two
  body parts. A catch can enable a player to establish possession of the disc." ("Trapped" is
  the judgment carried by the event; a catch of the pull by the offence records 13.1.4's
  "the offence touches the disc".) -/
  | r_12_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_12_1 s e = true) :
      Core .r_12_1 v s e i (e_r_12_1 s e)
  /-- 12.1.1: "If the player fails to maintain the catch due to subsequent ground contact
  related to the catch, or contact related to the catch with a team-mate or a legitimately
  positioned opposition player, possession is deemed to have not occurred." (The cause is a
  judgment; P7 needs it for 17.3.) -/
  | r_12_1_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_12_1_1 s e = true) :
      Core .r_12_1_1 v s e i (e_r_12_1_1 s)
  /-- Definitions, "Catch": "If a player initially catches a pass and then, prior to
  establishing possession, they do not maintain the catch (‘maintain the catch’ means to
  continue to have a non-spinning disc trapped between at least two body parts), that initial
  catch is deemed to have ended." -/
  | def_catch_end {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_12_1_1 s e = true) :
      Core .def_catch_end v s e i (e_r_12_1_1 s)
  /-- 12.2: "After establishing possession, that player becomes the thrower." With Definitions,
  "Possession of the disc": "A player establishes possession of a pass when: they catch a pass
  and then they maintain that catch for more than one noticeable instant, and they maintain the
  catch throughout all ground contact related to the catch, or until they throw the disc" (the
  event is that judgment). After the pull, 8.1.2: "When the disc must be carried to the pivot
  location after the pull". -/
  | r_12_2 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_12_2 s e = true) :
      Core .r_12_2 v s e i (e_r_12_2 v s)
  /-- 12.3: "If offensive and defensive players catch the disc simultaneously, the offence
  retains possession." -/
  | r_12_3 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_12_3 s e = true) :
      Core .r_12_3 v s e i (e_r_12_2 v s)
  /-- 13.1: "A turnover that transfers possession of the disc from one team to the other occurs
  when: 13.1.1. the disc contacts the ground while it is not in the possession of an offensive
  player (a “down”);" (`T`; a caught disc stays with the catcher, whose side flips with the
  team in possession. In dead play `r_8_1` also fires, B1.) -/
  | r_13_1_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_1_1 s e = true) :
      Core .r_13_1_1 v s e i (e_r_13_1_1 s)
  /-- 13.1.1.1: "however it is not “down” if a receiver catches a pass before the disc contacts
  the ground, and maintains the catch while the disc is in contact with the ground."
  (Reading R1 of DEC-001: a pass, not the pull. Textual over `r_13_1_1`: "however".) -/
  | r_13_1_1_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_1_1_1 s e = true) :
      Core .r_13_1_1_1 v s e i s
  /-- 13.1.1.1 (as above), reading R2 of DEC-001: the pull counts as "a pass" (7.1 "a throw by
  the defence"; Definitions "Throw": "A pass is the equivalent of a throw"). Provisional
  (DEC-001; B5). -/
  | r_13_1_1_1_pull {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_1_1_1_pull s e = true) :
      Core .r_13_1_1_1_pull v s e i s
  /-- 13.1.2: "a defensive player establishes possession of a pass (an “interception”);"
  Definitions, "Interception": "When a player on the defensive team establishes possession of a
  throw by a player on the offensive team." (`T`; the interceptor holds the disc, 12.2; 13.5.1
  "the player who made the interception must maintain possession": `designated`; the passer is
  the last thrower.) -/
  | r_13_1_2 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_1_2 s e = true) :
      Core .r_13_1_2 v s e i (e_r_13_1_2 s)
  /-- 13.1.3: "the disc becomes out-of-bounds (an “out-of-bounds” or “out”);" (11.6 "becomes
  out-of-bounds" is the judgment carried by `discOut`, P4.) -/
  | r_13_1_3 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_1_3 s e = true) :
      Core .r_13_1_3 v s e i (e_r_13_1_3 s)
  /-- 13.1.4: "during the pull, the offence touches the disc before it hits the ground, and
  subsequently fails to establish possession of the disc (a “dropped pull”)." -/
  | r_13_1_4 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_1_4 s e = true) :
      Core .r_13_1_4 v s e i (e_r_13_1_1 s)
  /-- 8.1: "Play is “dead”, and no turnover is possible:" (8.1.1–8.1.4, `dead`). In dead play,
  the effect of the transferring clause that fires on the event, without the transfer
  (`noTransfer`; E-P3-3). Overlaps every transferring clause in dead play (B1, B2).
  GAP (candidate B1): no case for an interception in dead play (not expressible). -/
  | r_8_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_8_1 v s e i = true) :
      Core .r_8_1 v s e i (e_r_8_1 v s e i)
  /-- 13.2: "A turnover that transfers possession of the disc from one team to the other, and
  results in a stoppage of play, occurs when: 13.2.1. there is an accepted offensive receiving
  foul;" 13.5.2: "after an accepted receiving foul caused by the offence, in which case the
  fouled player must establish possession." ("Offensive" under both readings of DEC-002.
  Provisional until P7.) -/
  | r_13_2_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_2_1 v s e i = true) :
      Core .r_13_2_1 v s e i (e_r_13_2_1 s)
  /-- 13.2.2: "the thrower has not released the pass before the marker first starts to say the
  word “ten” in the stall count (a “stall-out”);" Reading (a0) (E-P3-2): the turnover occurs
  at the act, the `utter` that starts "ten" while the disc is held. -/
  | r_13_2_2_atTen {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_2_2_atTen v s e = true) :
      Core .r_13_2_2_atTen v s e i (e_r_13_2_2_atTen s)
  /-- 13.2.2 (as above), readings (a) and (b) on the same `utter`: no transfer yet. -/
  | r_13_2_2_notAtUtter {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_2_2_atTen v s e = true) :
      Core .r_13_2_2_notAtUtter v s e i s
  /-- 13.2.2 (as above), reading (a): the turnover takes effect at the stall-out call (13.3
  "must make the appropriate call immediately"). -/
  | r_13_2_2 {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_2_k v s e i .stallOut = true) :
      Core .r_13_2_2 v s e i (eff13_2 s true)
  /-- 13.2.3: "the disc is intentionally transferred from one offensive player to another
  without ever being completely untouched by both players (a “handover”);" (Reading (a);
  "intentionally" is the judgment carried by the call type.) -/
  | r_13_2_3 {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_2_k v s e i .handover = true) :
      Core .r_13_2_3 v s e i (eff13_2 s false)
  /-- 13.2.4: "the thrower intentionally deflects a pass to themselves off another player (a
  “deflection”);" (Reading (a).) -/
  | r_13_2_4 {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_2_k v s e i .deflection = true) :
      Core .r_13_2_4 v s e i (eff13_2 s false)
  /-- 13.2.5: "in attempting a pass, the thrower catches the disc after release prior to the
  disc being contacted by another player (a “self-catch”);" (Reading (a).) -/
  | r_13_2_5 {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_2_k v s e i .selfCatch = true) :
      Core .r_13_2_5 v s e i (eff13_2 s false)
  /-- 13.2.6: "an offensive player intentionally assists a team-mate’s movement to catch a
  pass; or" (Reading (a).) -/
  | r_13_2_6 {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_2_k v s e i .assist = true) :
      Core .r_13_2_6 v s e i (eff13_2 s false)
  /-- 13.2.7: "an offensive player uses an item of equipment or object to assist in catching a
  pass." (Reading (a).) -/
  | r_13_2_7 {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_2_k v s e i .objectAssist = true) :
      Core .r_13_2_7 v s e i (eff13_2 s false)
  /-- 13.2 (13.2.2–13.2.7), reading (b) (E-P3-2): the turnover takes effect at the acceptance
  (13.12 "an accepted turnover"; 9.5 "after an accepted breach"); the call only records it. -/
  | r_13_2_deferred {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_2_deferred v s e i = true) :
      Core .r_13_2_deferred v s e i (e_r_13_2_deferred s e)
  /-- 13.2 (13.2.2–13.2.7), reading (b): the acceptance of a 13.2 turnover call transfers
  possession, if no reading-(a) clause has already done so on this path. -/
  | r_13_2_accepted {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_2_accepted v s e i = true) :
      Core .r_13_2_accepted v s e i (e_r_13_2_accepted s)
  /-- 13.4: "After a “stall-out” call:" 13.4.3: "If the thrower contests a stall-out but also
  attempts a pass, and the pass is incomplete, then the turnover stands and play restarts with
  a check." (DEC-005, order "contest, then pass": an incomplete-pass event while the stall-out
  is contested. Reading (a) path: the turnover has happened and stands; reading (b) path: it
  takes effect (B22). Overlaps the 13.1 clauses on the same event, reported.) -/
  | r_13_4_3_afterContest {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_4_3_afterContest v s e = true) :
      Core .r_13_4_3_afterContest v s e i (e_r_13_4_3_afterContest v s e)
  /-- 13.4.3 (as above), DEC-005, order "pass, then contest": the stall-out is contested after
  the stalled thrower's pass was incomplete (`respond contest` opening the contest). -/
  | r_13_4_3_afterPass {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_4_3_afterPass s e i = true) :
      Core .r_13_4_3_afterPass v s e i (e_r_13_4_3_afterPass v s)
  /-- Definitions, "Possession of the disc": "A player can also establish possession when a disc
  that has already hit the ground is picked up, or is given to them, after a turnover, pull, or
  stoppage." (From `onGround`, or `awarded`, DEC-004.) -/
  | def_pickUp {v : View} {s : Slice} {e : Event} {i : Input} (h : g_def_pickUp s e = true) :
      Core .def_pickUp v s e i (pickUpEff s)
  /-- 13.5: "Any offensive player may establish possession of the disc after a turnover,
  except:" (13.5.1 / 13.5.2 are `designated`; a pick-up by another player is `breach_13_5`, no
  consequence stated, B14.) -/
  | r_13_5 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_5 s e = true) :
      Core .r_13_5 v s e i (pickUpEff s)
  /-- 13.6: "If the player in possession after a turnover, or after a pull that has already hit
  the ground, intentionally drops the disc, places the disc on the ground, or transfers
  possession of the disc, they must re-establish possession and restart play with a check."
  (Drops / places.) -/
  | r_13_6_drop {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_6_drop s e = true) :
      Core .r_13_6_drop v s e i (e_r_13_6_drop s)
  /-- 13.6 (as above): "... or transfers possession of the disc" (a handover to a team-mate). -/
  | r_13_6_transfer {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_6_transfer s e = true) :
      Core .r_13_6_transfer v s e i (e_r_13_6_transfer s)
  /-- 13.6 (as above), reading T1 (B10): "transfers possession of the disc" includes a pass. -/
  | r_13_6_pass {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_6_pass s e = true) :
      Core .r_13_6_pass v s e i (e_r_13_6_pass v s)
  /-- 13.12: "If, after an accepted turnover, play has continued unknowingly, play stops and the
  disc is returned to the turnover location, players resume their positions at the time the
  turnover occurred and play restarts with a check." Reading R-acc (B17): the turnover was
  accepted explicitly. (Location and positions: P4.) -/
  | r_13_12 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_13_12 s e = true) :
      Core .r_13_12 v s e i (e_r_13_12 s)
  /-- 13.12 (as above), reading R-unc (B17): a 13.1 turnover that nobody called or contested
  counts as accepted. -/
  | r_13_12_uncalled {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_13_12_uncalled s e = true) :
      Core .r_13_12_uncalled v s e i (e_r_13_12 s)
  /-- 8.1.2: "When the disc must be carried to the pivot location after the pull or a turnover,
  until a pivot point is established;" Reading (i) (B20): any pivot point ends it. (The 8.5
  window ends; 9.3.1 "once a pivot point is established after a turnover".) -/
  | r_8_1_2_end {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_8_1_2_end s e = true) :
      Core .r_8_1_2_end v s e i (e_r_8_1_2_end s)
  /-- 8.1.2 (as above), reading (ii) (B20): a pivot point not at the pivot location does not
  end it. -/
  | r_8_1_2_wrongLocation {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_8_1_2_wrongLocation s e = true) :
      Core .r_8_1_2_wrongLocation v s e i s
  /-- 8.1.3: "After a call which stops the play or any other stoppage, until the disc is checked
  in;" (the 13.6 / 13.12 / 13.4.3 "restart (play) with a check" ends at the check; Calls'
  `checkedIn`). -/
  | r_8_1_3_checkIn {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_8_1_3_checkIn e i = true) :
      Core .r_8_1_3_checkIn v s e i (e_r_8_1_3_checkIn s)
  /-- 8.5: "After a turnover, and after the pull, an offensive player must move at walking pace
  or faster to directly retrieve the disc and establish a pivot point." 8.5.2: "If the offence
  breaches 8.5, or 8.5.1, the defence may give a warning (“Delay of Game” ...)". (The breach is
  the giver's judgment; the window is 8.1.2.) -/
  | r_8_5_2_warning {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_8_5_2_warning s e = true) :
      Core .r_8_5_2_warning v s e i (e_r_8_5_2_warning s)
  /-- 8.5.2 (as above): "... or using a pre-stall for breaches of 8.5.1" (8.5.1 "after a
  turnover"; B15, B16). -/
  | r_8_5_2_preStall {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_8_5_2_preStall s e = true) :
      Core .r_8_5_2_preStall v s e i (e_r_8_5_2_warning s)
  /-- Not a rule clause (E-P3-7): Possession's snapshot of the call, on every call that Calls
  opens and on which no 13.2 clause fires. A 13.1-kind call reports a turnover that has
  happened, so it is no longer uncalled (B17). -/
  | fact_callMade {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_fact_callMade v s e i = true) :
      Core .fact_callMade v s e i (e_fact_callMade s e)
  /-- Not a rule clause: an accepted turnover call whose transfer has already happened (a 13.1
  kind, or a 13.2 call on a reading-(a) path) records the acceptance (13.12 R-acc). -/
  | fact_turnoverAccepted {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_fact_turnoverAccepted v s e i = true) :
      Core .fact_turnoverAccepted v s e i (e_fact_turnoverAccepted s)
  /-- Not a rule clause (P3 Step B round 1, Inv-P #5): 15.11 "If a player making any call
  subsequently determines that their call was incorrect, they can retract the call, by calling
  "Retracted". Play resumes as if an accepted breach has been caused by that player." The call
  is closed, so its snapshot in `pcall` is cleared. Only when no transfer was made on the call;
  GAP (candidate): after a reading-(a) transfer (`effected = true`) whether 15.11 undoes it is not
  stated, so no constructor (`P3.w_retract_effected_noResult`). -/
  | fact_retracted {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_fact_retracted s e i = true) :
      Core .fact_retracted v s e i (e_fact_retracted s)
  /-- 1.12: "If after discussion players cannot agree, or it is not clear and obvious: ... the
  disc must be returned to the last non-disputed thrower." 13.3: "If, after discussion, players
  cannot agree or it is unclear what occurred in the play, the disc must be returned to the last
  non-disputed thrower." 15.9.2: "if the opposition does not gain or retain possession, the disc
  must be returned to the last non-disputed thrower". (The possession half of Calls' directive
  `returnToLastNonDisputed t`; if the team changes, Definitions "Turnover".)
  GAP (candidate B9): no clause when that thrower does not exist. -/
  | r_1_12_disc {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_1_12_disc s e i = true) :
      Core .r_1_12_disc v s e i (e_r_1_12_disc s i)
  /-- 16.2.4.2.1: "If the team that called the foul or violation believes that possession has
  been affected by the foul or violation, the disc will be returned to the thrower for a check
  (unless the specific rule says otherwise)." Reading "the thrower" = the current thrower
  (Definitions "Thrower", the result has been determined) (B8). -/
  | r_16_2_4_2_1_current {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_16_2_4_2_1_current s e i = true) :
      Core .r_16_2_4_2_1_current v s e i (e_r_16_2_4_2_1_current s)
  /-- 16.2.4.2.1 (as above), reading "the thrower" = the thrower of the pass (B8). -/
  | r_16_2_4_2_1_passer {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_16_2_4_2_1_passer s e i = true) :
      Core .r_16_2_4_2_1_passer v s e i (e_r_16_2_4_2_1_passer s)
  /-- 16.2.4.1: "If the team that called the foul or violation gains or retains possession as a
  result of the pass, the play stands." (On "Play on", QP1-2.) -/
  | r_16_2_4_1_stands {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_16_2_4_1_stands e i = true) :
      Core .r_16_2_4_1_stands v s e i (e_stands s)
  /-- 15.9.1: "if the opposition gains or retains possession, any subsequent play stands." -/
  | r_15_9_1_stands {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_15_9_1_stands e i = true) :
      Core .r_15_9_1_stands v s e i (e_stands s)
  /-- 16.3: "... if the players involved from both teams agree that the event or call did not
  affect the outcome, the play stands." 16.3.1: "If the play resulted in a goal, the goal
  stands." -/
  | r_16_3_stands {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_16_3_stands e i = true) :
      Core .r_16_3_stands v s e i (e_stands s)
  /-- 11.4: "The following are out-of-bounds turnovers, and no catch is deemed to have occurred:
  11.4.1. any part of an offensive receiver is out-of-bounds when they contact the disc; or
  11.4.2. after an airborne catch, the receiver's first contact is out-of-bounds while still
  touching the disc." (P4 touch T-P2, DEC-009: Possession owns the transfer; from a disc in the
  air 11.4.1 is `r_13_1_3`, no catch state ever arises; from a recorded catch it is this clause.
  DEC-010: the disc is `awarded`. Provisional (D5): DEC-009, DEC-010. GAP (candidate F21): how
  the disc reaches the new offence is not stated. GAP (candidate F22): with a simultaneous
  catch, whether the defender's catch is an interception is not stated. GAP (candidate F25):
  the pull caught by an out-of-bounds receiver.) -/
  | r_11_4 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_11_4 s e = true) :
      Core .r_11_4 v s e i (e_r_11_4 s)
  /-- 8.1.2: "When the disc must be carried to the pivot location after the pull or a turnover,
  until a pivot point is established;" Reading I2 (B6, P4 touch T-P2): "must be carried" holds
  only when carrying is needed; a disc picked up where the pivot must be established needs no
  carrying, so this dead-play condition does not arise. Overlaps `def_pickUp` / `r_13_5`
  (reading I1). -/
  | r_8_1_2_noCarry_pickUp {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_8_1_2_noCarry_pickUp v s e = true) :
      Core .r_8_1_2_noCarry_pickUp v s e i (e_r_8_1_2_noCarry_pickUp s)
  /-- 8.1.2 (as above), reading I2 (B6): a catch (of the pull, 7.9; or an interception, 13.9 /
  13.11.1) after which the catcher already stands at the pivot location. Overlaps `r_12_2` /
  `r_12_3` / `r_13_1_2` (reading I1). Provisional (D5): DEC-011 (the interception's 13.7.2
  location). -/
  | r_8_1_2_noCarry_catch {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_8_1_2_noCarry_catch s e = true) :
      Core .r_8_1_2_noCarry_catch v s e i (e_r_8_1_2_noCarry_catch v s)
  /-- 7.1: "At the start of the game, after half-time or after a score, play commences with a throw by
  the defence, called a “pull”." Definitions, "Pull": "The throw by the defence to the offence
  that starts play at the beginning of a half or after a goal. The pull is not considered a
  legal pass." (P5; 8.1.1's `notInPlay` is left here. The receiving team is `offence` before
  the release, K13.) -/
  | r_7_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_7_1 s e = true) :
      Core .r_7_1 v s e i (e_r_7_1 s)
  /-- 7.8: "If an offensive player, in-bounds or out-of-bounds, touches the disc before it hits
  the ground, and the offensive team fails to subsequently establish possession, that is a
  turnover (a “dropped pull”)." Reading R-a (DEC-016): the dropped-pull turnover (the same
  result as 13.1.4), also when the touched pull goes out. -/
  | r_7_8 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_7_8 s e = true) :
      Core .r_7_8 v s e i (e_r_13_1_1 s)
  -- DEC-025: 7.8's former reading R-b (`r_7_8_oob`: "a pull caught out of bounds, play
  -- continues") is not in the text (it reads 7.8's "if" as "only if") and is removed; 11.4 governs.
  /-- 7.10 (possession half, DEC-015 reading R): "If the disc initially contacts the playing field
  and never becomes out-of-bounds, the thrower must establish a pivot point where the disc stops,
  even if that pivot point is in their defending end zone." With 8.5 "after the pull, an
  offensive player must move ... to directly retrieve the disc" and Definitions, "Possession of
  the disc": "picked up, or is given to them, after a turnover, pull, or stoppage": the receiving
  team keeps the disc. GAP-020 (K14 = B4): beside `r_13_1_1` (reading L). -/
  | r_7_10_land {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_7_10_land s e = true) :
      Core .r_7_10_land v s e i (e_r_7_land s)
  /-- 7.12 (possession half, DEC-015 reading R): "If the disc contacts the out-of-bounds area
  without first touching the playing field or an offensive player, the thrower may establish a
  pivot point either at the brick mark closest to their defending end zone, or at the location on
  the central zone closest to where the disc went out-of-bounds (Section 11.8)." (The
  receiving team keeps the disc. GAP-020 (K14): beside `r_13_1_3` / `r_13_1_1`.) -/
  | r_7_12_land {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_7_12_land s e = true) :
      Core .r_7_12_land v s e i (e_r_7_land s)
  /-- 4.5: "After a goal is scored, and the game has not been won or half time has not been
  reached: 4.5.1. the next point starts immediately; ... 4.5.3. the team that scored becomes
  defence and pulls next." (DEC-012: on `pointStarts`; DEC-020: the team
  that scored is Score's recorded `scorer`; the receiving team is `offence`, K13.) 8.1.1:
  "After the start of a point, until the pull is released" (`notInPlay`). -/
  | r_4_5 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_4_5 v e = true) :
      Core .r_4_5 v s e i (e_r_4_5 v s)
  /-- 19.1.4: "If the injured player had established possession of the disc, and the player has
  dropped the disc due to the injury, that player retains possession of the disc." (E-P6-9,
  DEC-035: the drop is its own event `injuryDrop`. The slice is unchanged: "retains possession"
  is this clause's own consequent, not a frame default; DEC-025's test is met.) -/
  | r_19_1_4 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_19_1_4 v s e = true) :
      Core .r_19_1_4 v s e i s
  /-- 19.2.3: "After a technical stoppage called while the disc is in the air, or if play has
  continued unknowingly:" 19.2.3.1: "If the call or issue did not affect play, the completion or
  turnover stands, and play restarts there;" (E-P6-4, DEC-030: reads Stoppages' pre-state;
  `tech_sync`. L10 (= A20): beside 8.1 "no turnover is possible".) -/
  | r_19_2_3_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_19_2_3 v e false = true) :
      Core .r_19_2_3_1 v s e i (e_r_19_2_3_1 s)
  /-- 19.2.3 (as above) 19.2.3.2: "If the call or issue did affect the play, the disc goes back
  to the thrower." (Q3: the current thrower. L39: no current thrower with the disc on the
  ground.) -/
  | r_19_2_3_2 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_19_2_3_2 v s e = true) :
      Core .r_19_2_3_2 v s e i (e_r_19_2_3_2 s)
  /-- 19.2.3 (as above) 19.2.3.2: "the disc goes back to the thrower", read as the player who threw
  the last pass (Q3 "last non-disputed thrower" ∈ {current, previous}; as `r_16_2_4_2_1_passer`).
  Not ranked against `r_19_2_3_2` (two readings of "the thrower"). -/
  | r_19_2_3_2_passer {v : View} {s : Slice} {e : Event} {i : Input}
      (h : (g_r_19_2_3 v e true && s.lastThrower.isSome) = true) :
      Core .r_19_2_3_2_passer v s e i (e_r_19_2_3_2_passer s)

/-! ## The executable version -/

/-- The guard of each clause. -/
def guard : Clause → View → Slice → Event → Input → Bool
  | .def_throw, _, s, e, _ => g_def_throw s e
  | .r_12_1, _, s, e, _ => g_r_12_1 s e
  | .r_12_1_1, _, s, e, _ => g_r_12_1_1 s e
  | .def_catch_end, _, s, e, _ => g_r_12_1_1 s e
  | .r_12_2, _, s, e, _ => g_r_12_2 s e
  | .r_12_3, _, s, e, _ => g_r_12_3 s e
  | .r_13_1_1, _, s, e, _ => g_r_13_1_1 s e
  | .r_13_1_1_1, _, s, e, _ => g_r_13_1_1_1 s e
  | .r_13_1_1_1_pull, _, s, e, _ => g_r_13_1_1_1_pull s e
  | .r_13_1_2, _, s, e, _ => g_r_13_1_2 s e
  | .r_13_1_3, _, s, e, _ => g_r_13_1_3 s e
  | .r_13_1_4, _, s, e, _ => g_r_13_1_4 s e
  | .r_8_1, v, s, e, i => g_r_8_1 v s e i
  | .r_13_2_1, v, s, e, i => g_r_13_2_1 v s e i
  | .r_13_2_2_atTen, v, s, e, _ => g_r_13_2_2_atTen v s e
  | .r_13_2_2_notAtUtter, v, s, e, _ => g_r_13_2_2_atTen v s e
  | .r_13_2_2, v, s, e, i => g_r_13_2_k v s e i .stallOut
  | .r_13_2_3, v, s, e, i => g_r_13_2_k v s e i .handover
  | .r_13_2_4, v, s, e, i => g_r_13_2_k v s e i .deflection
  | .r_13_2_5, v, s, e, i => g_r_13_2_k v s e i .selfCatch
  | .r_13_2_6, v, s, e, i => g_r_13_2_k v s e i .assist
  | .r_13_2_7, v, s, e, i => g_r_13_2_k v s e i .objectAssist
  | .r_13_2_deferred, v, s, e, i => g_r_13_2_deferred v s e i
  | .r_13_2_accepted, v, s, e, i => g_r_13_2_accepted v s e i
  | .r_13_4_3_afterContest, v, s, e, _ => g_r_13_4_3_afterContest v s e
  | .r_13_4_3_afterPass, _, s, e, i => g_r_13_4_3_afterPass s e i
  | .def_pickUp, _, s, e, _ => g_def_pickUp s e
  | .r_13_5, _, s, e, _ => g_r_13_5 s e
  | .r_13_6_drop, _, s, e, _ => g_r_13_6_drop s e
  | .r_13_6_transfer, _, s, e, _ => g_r_13_6_transfer s e
  | .r_13_6_pass, _, s, e, _ => g_r_13_6_pass s e
  | .r_13_12, _, s, e, _ => g_r_13_12 s e
  | .r_13_12_uncalled, _, s, e, _ => g_r_13_12_uncalled s e
  | .r_8_1_2_end, _, s, e, _ => g_r_8_1_2_end s e
  | .r_8_1_2_wrongLocation, _, s, e, _ => g_r_8_1_2_wrongLocation s e
  | .r_8_1_3_checkIn, _, _, e, i => g_r_8_1_3_checkIn e i
  | .r_8_5_2_warning, _, s, e, _ => g_r_8_5_2_warning s e
  | .r_8_5_2_preStall, _, s, e, _ => g_r_8_5_2_preStall s e
  | .fact_callMade, v, s, e, i => g_fact_callMade v s e i
  | .fact_turnoverAccepted, v, s, e, i => g_fact_turnoverAccepted v s e i
  | .fact_retracted, _, s, e, i => g_fact_retracted s e i
  | .r_1_12_disc, _, s, e, i => g_r_1_12_disc s e i
  | .r_16_2_4_2_1_current, _, s, e, i => g_r_16_2_4_2_1_current s e i
  | .r_16_2_4_2_1_passer, _, s, e, i => g_r_16_2_4_2_1_passer s e i
  | .r_16_2_4_1_stands, _, _, e, i => g_r_16_2_4_1_stands e i
  | .r_15_9_1_stands, _, _, e, i => g_r_15_9_1_stands e i
  | .r_16_3_stands, _, _, e, i => g_r_16_3_stands e i
  | .r_11_4, _, s, e, _ => g_r_11_4 s e
  | .r_8_1_2_noCarry_pickUp, v, s, e, _ => g_r_8_1_2_noCarry_pickUp v s e
  | .r_8_1_2_noCarry_catch, _, s, e, _ => g_r_8_1_2_noCarry_catch s e
  | .r_7_1, _, s, e, _ => g_r_7_1 s e
  | .r_7_8, _, s, e, _ => g_r_7_8 s e
  | .r_7_10_land, _, s, e, _ => g_r_7_10_land s e
  | .r_7_12_land, _, s, e, _ => g_r_7_12_land s e
  | .r_4_5, v, _, e, _ => g_r_4_5 v e
  | .r_19_1_4, v, s, e, _ => g_r_19_1_4 v s e
  | .r_19_2_3_1, v, _, e, _ => g_r_19_2_3 v e false
  | .r_19_2_3_2, v, s, e, _ => g_r_19_2_3_2 v s e
  | .r_19_2_3_2_passer, v, s, e, _ => g_r_19_2_3 v e true && s.lastThrower.isSome

/-- The effect of each clause. -/
def eff : Clause → View → Slice → Event → Input → Slice
  | .def_throw, v, s, _, _ => e_def_throw v s
  | .r_12_1, _, s, e, _ => e_r_12_1 s e
  | .r_12_1_1, _, s, _, _ => e_r_12_1_1 s
  | .def_catch_end, _, s, _, _ => e_r_12_1_1 s
  | .r_12_2, v, s, _, _ => e_r_12_2 v s
  | .r_12_3, v, s, _, _ => e_r_12_2 v s
  | .r_13_1_1, _, s, _, _ => e_r_13_1_1 s
  | .r_13_1_1_1, _, s, _, _ => s
  | .r_13_1_1_1_pull, _, s, _, _ => s
  | .r_13_1_2, _, s, _, _ => e_r_13_1_2 s
  | .r_13_1_3, _, s, _, _ => e_r_13_1_3 s
  | .r_13_1_4, _, s, _, _ => e_r_13_1_1 s
  | .r_8_1, v, s, e, i => e_r_8_1 v s e i
  | .r_13_2_1, _, s, _, _ => e_r_13_2_1 s
  | .r_13_2_2_atTen, _, s, _, _ => e_r_13_2_2_atTen s
  | .r_13_2_2_notAtUtter, _, s, _, _ => s
  | .r_13_2_2, _, s, _, _ => eff13_2 s true
  | .r_13_2_3, _, s, _, _ => eff13_2 s false
  | .r_13_2_4, _, s, _, _ => eff13_2 s false
  | .r_13_2_5, _, s, _, _ => eff13_2 s false
  | .r_13_2_6, _, s, _, _ => eff13_2 s false
  | .r_13_2_7, _, s, _, _ => eff13_2 s false
  | .r_13_2_deferred, _, s, e, _ => e_r_13_2_deferred s e
  | .r_13_2_accepted, _, s, _, _ => e_r_13_2_accepted s
  | .r_13_4_3_afterContest, v, s, e, _ => e_r_13_4_3_afterContest v s e
  | .r_13_4_3_afterPass, v, s, _, _ => e_r_13_4_3_afterPass v s
  | .def_pickUp, _, s, _, _ => pickUpEff s
  | .r_13_5, _, s, _, _ => pickUpEff s
  | .r_13_6_drop, _, s, _, _ => e_r_13_6_drop s
  | .r_13_6_transfer, _, s, _, _ => e_r_13_6_transfer s
  | .r_13_6_pass, v, s, _, _ => e_r_13_6_pass v s
  | .r_13_12, _, s, _, _ => e_r_13_12 s
  | .r_13_12_uncalled, _, s, _, _ => e_r_13_12 s
  | .r_8_1_2_end, _, s, _, _ => e_r_8_1_2_end s
  | .r_8_1_2_wrongLocation, _, s, _, _ => s
  | .r_8_1_3_checkIn, _, s, _, _ => e_r_8_1_3_checkIn s
  | .r_8_5_2_warning, _, s, _, _ => e_r_8_5_2_warning s
  | .r_8_5_2_preStall, _, s, _, _ => e_r_8_5_2_warning s
  | .fact_callMade, _, s, e, _ => e_fact_callMade s e
  | .fact_turnoverAccepted, _, s, _, _ => e_fact_turnoverAccepted s
  | .fact_retracted, _, s, _, _ => e_fact_retracted s
  | .r_1_12_disc, _, s, _, i => e_r_1_12_disc s i
  | .r_16_2_4_2_1_current, _, s, _, _ => e_r_16_2_4_2_1_current s
  | .r_16_2_4_2_1_passer, _, s, _, _ => e_r_16_2_4_2_1_passer s
  | .r_16_2_4_1_stands, _, s, _, _ => e_stands s
  | .r_15_9_1_stands, _, s, _, _ => e_stands s
  | .r_16_3_stands, _, s, _, _ => e_stands s
  | .r_11_4, _, s, _, _ => e_r_11_4 s
  | .r_8_1_2_noCarry_pickUp, _, s, _, _ => e_r_8_1_2_noCarry_pickUp s
  | .r_8_1_2_noCarry_catch, v, s, _, _ => e_r_8_1_2_noCarry_catch v s
  | .r_7_1, _, s, _, _ => e_r_7_1 s
  | .r_7_8, _, s, _, _ => e_r_13_1_1 s
  | .r_7_10_land, _, s, _, _ => e_r_7_land s
  | .r_7_12_land, _, s, _, _ => e_r_7_land s
  | .r_4_5, v, s, _, _ => e_r_4_5 v s
  | .r_19_1_4, _, s, _, _ => s
  | .r_19_2_3_1, _, s, _, _ => e_r_19_2_3_1 s
  | .r_19_2_3_2, _, s, _, _ => e_r_19_2_3_2 s
  | .r_19_2_3_2_passer, _, s, _, _ => e_r_19_2_3_2_passer s

/-- The executable version of each constructor: `fire c v s e i = some s'` iff
`Core c v s e i s'` (`core_iff`). -/
def fire (c : Clause) (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  guardIf (guard c v s e i) (eff c v s e i)

end UltimateLEAN.Play.Possession
