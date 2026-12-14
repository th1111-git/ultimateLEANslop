import UltimateLEAN.Play.Live

/-!
# StallCount (phase P2; proposal `proposals/P2-stepA.md`, revision 2, approved)

The port of the frozen legacy stall-count model (`UltimateLEAN/StallCount.lean`) onto the
Play pipeline, as the last stage after Calls. It owns the count, the 18.2.5.2 pause, the
9.3.2 / 9.3.3 facts and the snapshot of the pending call (E-2). Everything else it reads from
the pre-state through its `View`, and from the same event through its `Input` (Calls'
outcome and the P3 / P6 signals).

Conventions (proposal §4):
* 9.5 fires on the **resolution** of a call (Calls' `resolved` outcome on a `respond` event),
  never on the call itself (PLAN §3.3, QP1-1). "After a stoppage" (9.5 head) is the pre-state
  Calls status `stopped`.
* `x` is the snapshot `pending.x` taken at the call (9.6.1, 18.1.3; E-2). When 9.6.1's `x`
  does not exist (`maxN? = none`), there is no result (GAP-003).
* Every resolution clause also clears the snapshot (`pending := none`).
* Unmentioned fields are copied.
* "Breach by the defence / offence" and the caller's side of 15.9.3 / 15.11 are computed under
  both readings of DEC-002 (at the call, and now; candidate S3, provisional).

`Core` has one constructor per clause (33), indexed by `Clause`. `fire` is the executable
version of each constructor; `core_iff` (in `StallStage.lean`) proves they agree.
-/

namespace UltimateLEAN.Play.Stall

open UltimateLEAN (StallCount nextUtter? maxN? minusOne?)
open Calls (guardIf)

/-! ## Helpers -/

/-- 9.3 (with 8.5.2.1 and 18.2.5.2): the marker may start and continue the count. The legacy
`mayCount`, with `phase` replaced by `live` and `delayWarned` by the P3 view:
* 9.3.1 "Play is live" (first disjunct), or 8.5.2.1 "then 9.3.1 does not apply and the marker
  may commence the stall count";
* 9.3.2 within three metres; 9.3.3 (and 18.1.3.1) all defenders legally positioned;
* 18.2.5.2 the count is not paused. -/
def mayCount (v : View) (s : Slice) : Bool :=
  (live v || v.retrievalWarned) && s.markerInRange && s.defenceLegal && !s.paused

/-- 9.3.1, second disjunct, "or once a pivot point is established after a turnover", where
play is not live (candidate S13): the guard of `r_9_1_pivotAfterTurnover`. -/
def mayCountPT (v : View) (s : Slice) : Bool :=
  v.pivotAfterTurnover && !live v && s.markerInRange && s.defenceLegal && !s.paused

/-- 9.5 head, "After a stoppage in play": the pre-state Calls status is `stopped`. -/
def stoppedB (v : View) : Bool := v.callsStatus == .stopped

/-- The disc has been caught by the offence (a completed pass, 9.4 with E-1). -/
def caughtByOffence : Calls.DiscView → Bool
  | .caught .offence _ => true
  | _ => false

/-- The events on which a call is resolved and StallCount listens: every response except
"Contest" (a contest has no count consequence, the count waits for the resolution, QP1-1). -/
def isResolveEvent : Event → Bool
  | .respond r => r != .contest
  | _ => false

/-- The events that carried the stand-in's turnover signal in P2 (proposal P2 §3.9). Kept for
the P2 regression lemma `stall_P2inputs_unchanged`. -/
def turnoverEvent : Event → Bool
  | .discDown _ | .possessionEstablished _ _ _ => true
  | e => isResolveEvent e

/-- The events that carry Possession's turnover signal (P3 touch T-S1, proposal P3 §5.2 G1):
the disc comes down or goes out (13.1.1, 13.1.3, 13.1.4), possession is established (13.1.2),
a 13.2 turnover is called (reading (a)), any response (13.2.1, 13.2 reading (b), 13.4.3 after a
contest, the 1.12 / 13.3 / 15.9.2 returns), `claimAffected` (16.2.4.2.1 returns) and `utter`
(13.2.2 reading (a0): the marker starts to say "ten"). -/
def turnoverEvent₃ : Event → Bool
  | .discDown _ | .discOut | .possessionEstablished _ _ _ | .claimAffected | .utter | .respond _ => true
  | .call (.turnover k) _ _ _ => k.is13_2
  | _ => false

/-- The events on which a call is made: `call` and `discuss` (15.7). -/
def isCallEvent : Event → Bool
  | .call .. | .discuss => true
  | _ => false

/-- Calls' outcome when a call is made: the call opens the slot (`made`), lets play continue
(`continues`) or settles possession at the call (`possessionResult`, the late 16.2.4 calls). -/
def opensCall : Calls.CallOutcome → Bool
  | .made .. | .continues | .possessionResult _ => true
  | _ => false

/-- Calls' resolution, as StallCount reads it. -/
structure Resolved where
  k : Calls.SlotKind
  cs : Option Side
  wc : Bool
  res : Calls.Resolution
  d : Calls.Directive
  deriving DecidableEq, Repr

/-- The resolution carried by the input, on a resolving event. -/
def resolvedOf (e : Event) (i : Input) : Option Resolved :=
  if isResolveEvent e then
    match i.1.2 with
    | .resolved k cs wc r d => some ⟨k, cs, wc, r, d⟩
    | _ => none
  else none

/-- The caller's side under both readings of DEC-002 (candidate S3): `cs` is relative to the
current offence; at the call it is flipped if the offence has changed since. -/
def callerSides (v : View) (p : PendingSC) : Option Side → List Side
  | none => []
  | some c => if p.offenceAtCall = v.offence then [c] else [c, c.other]

/-- The side that breached, given the call's kind and class and the caller's side
(proposal §3.4): a foul or violation is the caller's opponents' breach (15.4–15.6), except a
pick, which is no one's (GAP-004, as in the legacy model); a marking / contact infraction is
the defence's, a travel the offence's (18.1.1, 17.6.1, 18.2.4); anything else is no breach. -/
def breachOf (k : Calls.SlotKind) (cls : StallClass) (c : Side) : Option Side :=
  match k with
  | .foul => some c.other
  | .violation _ => if cls = .pick then none else some c.other
  | .infraction .marking | .infraction .contact => some .defence
  | .infraction .travel => some .offence
  | _ => none

/-- The breach sides under both readings (DEC-002). -/
def breachSides (v : View) (p : PendingSC) (q : Resolved) : List Side :=
  (callerSides v p q.cs).filterMap (breachOf q.k p.cls)

/-- The legacy `coveredElsewhere`: 9.5.1 / 9.5.2 / 9.5.3 / 9.5.4 applies, or the call was
retracted or initiated incorrectly (15.11 / 15.9.3). 9.5.5's "all other calls" are the rest. -/
def coveredElsewhere (v : View) (p : PendingSC) (q : Resolved) : Bool :=
  (q.res == .accepted && !(breachSides v p q).isEmpty) ||
  (p.cls == .stallOut && q.wc) ||
  (q.res == .noEffect && q.d == .playStands) ||
  q.res == .retracted || q.res == .incorrect

/-- The legacy `g_9_5_5`: "all other calls, including pick", except a check violation
(carved out by 9.5.5.2's "However:"). P6 touch (DEC-036, review round 2 B1): a non-call stop
attempt (`SlotKind.attempt`) is not a "Call" (Definitions: a time-out is not listed), so 9.5.5
does not apply to it; 9.5's head ("After a stoppage in play") then applies with no sub-rule
(GAP-009's missing case). -/
def g_9_5_5 (v : View) (p : PendingSC) (q : Resolved) : Bool :=
  (!coveredElsewhere v p q || p.cls == .pick) && p.cls != .check && q.k != .attempt

/-- Restart the count at `n` (DEC-008: also records that the count restarted since the catch;
every count restart in this module goes through here). -/
def restartCount (s : Slice) (n : Fin 11) : Slice :=
  { s with count := .restartAt n, restartedSinceCatch := true }

/-- Restart at `n`, and clear the snapshot (every resolution clause). -/
def restart (s : Slice) (n : Fin 11) : Slice := { restartCount s n with pending := none }

/-- The snapshot taken at a call or a time-out. -/
def snapshot (v : View) (s : Slice) (cls : StallClass) : PendingSC :=
  { x := s.count, cls := cls, fastClaim := false, offenceAtCall := v.offence }

/-- The result of `r_9_4_turnover` (P3 touch T-S2): the count restarts at one; on a call event
that opens a call, the snapshot that `fact_callMade` would take is taken too (the count at the
call, the offence at the call), so that the call is not left without its 9.6.1 / 18.1.3
snapshot when a turnover happens on the call itself (reading (a) of 13.2). -/
def turnoverResult (v : View) (s : Slice) (e : Event) (i : Input) : Slice :=
  if isCallEvent e && opensCall i.1.2 then
    { restartCount s 1 with pending := some (snapshot v s (StallClass.ofEvent e)) }
  else (restartCount s 1)

/-! ## P5 guards and effects (proposal P5 §1.1, §1.3 row 20; touch T-S1) -/

/-- 4.5 (`r_4_5`): the next point starts (DEC-012, DEC-014). -/
def g_r_4_5 (v : View) (e : Event) : Bool :=
  match e with
  | .pointStarts => v.newPointDue
  | _ => false

/-- Calls resolved a false start called by the defence as accepted (7.5.1 "If the defence
chooses to call a false start", QP1-1: the remedy applies at the resolution). -/
def fsAccepted (i : Input) : Bool :=
  match i.1.2 with
  | .resolved (.violation .falseStart) (some .defence) _ .accepted _ => true
  | _ => false

/-- The thrower has established a pivot (7.5.1 "the thrower must establish a pivot point"): the
disc is held and no pivot is required. The same test as StartOfPlay's `Start.pivotDone`. -/
def pivotDone (v : View) : Bool := v.disc.isHeld && !v.pivotRequired

/-- 7.5.1 (`r_7_5_1`): the restart "as if a time-out had been called" opens a time-out snapshot,
at the resolution if the pivot is already established, or when it is established. -/
def g_r_7_5_1 (v : View) (e : Event) (i : Input) : Bool :=
  match e with
  | .respond .accept => fsAccepted i && pivotDone v
  | .pivotEstablished _ => v.fsAwaitPivot
  | _ => false
def e_r_7_5_1 (v : View) (s : Slice) : Slice := { s with pending := some (snapshot v s .timeOut) }

/-- Calls checked the disc in. -/
def checkedInB (i : Input) : Bool :=
  match i.1.2 with
  | .checkedIn _ => true
  | _ => false

/-- 20.3.6 applied at the check-in (reading R-proc of DEC-017): "The stall count restarts at
maximum nine (9). However if the marker has been switched, the stall count restarts at
“Stalling one (1)”." -/
def res751 (v : View) (s : Slice) : Option Slice :=
  s.pending.bind fun p =>
    if p.cls == .timeOut then
      if v.markerSwitchedInTO then some (restart s 1) else (maxN? 9 p.x).map (restart s)
    else none

def g_r_7_5_1_check (v : View) (s : Slice) (e : Event) (i : Input) : Bool :=
  (match e with
   | .check _ _ => true
   | _ => false) && checkedInB i && v.fsRestart && (res751 v s).isSome
def e_r_7_5_1_check (v : View) (s : Slice) : Slice := (res751 v s).getD s

/-! ## Clauses -/

/-- One tag per Core constructor (36 since P5). -/
inductive Clause
  | r_9_1 | r_9_1_pivotAfterTurnover | r_9_4_leave | fact_markerReturns | r_9_4_switch
  | r_9_4_sub | r_19_3_1 | fact_positioning | r_9_4_completion | r_9_4_turnover
  | r_18_2_5_2_resume | fact_callMade | fact_claimFastCount
  | r_9_5_1 | r_9_5_2 | r_9_5_3 | r_9_5_4 | r_9_5_5 | r_9_5_5_2 | r_19_1_2_timeOut
  | r_13_4_1_defBreach | r_13_4_1_contested | r_15_9_3_def | r_15_9_3_off
  | r_15_11_def | r_15_11_off | r_17_6_1_3 | r_18_1_3 | r_18_2_5_2
  | fact_timeOut | r_20_3_6 | r_20_3_6_switch | fact_catchDisc
  | r_4_5 | r_7_5_1 | r_7_5_1_check
  deriving DecidableEq, Repr

def Clause.all : List Clause :=
  [.r_9_1, .r_9_1_pivotAfterTurnover, .r_9_4_leave, .fact_markerReturns, .r_9_4_switch,
   .r_9_4_sub, .r_19_3_1, .fact_positioning, .r_9_4_completion, .r_9_4_turnover,
   .r_18_2_5_2_resume, .fact_callMade, .fact_claimFastCount,
   .r_9_5_1, .r_9_5_2, .r_9_5_3, .r_9_5_4, .r_9_5_5, .r_9_5_5_2, .r_19_1_2_timeOut,
   .r_13_4_1_defBreach, .r_13_4_1_contested, .r_15_9_3_def, .r_15_9_3_off,
   .r_15_11_def, .r_15_11_off, .r_17_6_1_3, .r_18_1_3, .r_18_2_5_2,
   .fact_timeOut, .r_20_3_6, .r_20_3_6_switch, .fact_catchDisc,
   .r_4_5, .r_7_5_1, .r_7_5_1_check]

theorem Clause.mem_all (c : Clause) : c ∈ Clause.all := by cases c <;> decide

theorem Clause.all_length : Clause.all.length = 36 := by decide

/-! ## Core: the transcribed clauses (proposal §4)

`Core c v s e i s'`: clause `c` fires on event `e` with input `i`, in slice `s` with view `v`,
giving the new slice `s'`. -/

inductive Core : Clause → View → Slice → Event → Input → Slice → Prop
  /-- 9.1 "The marker administers a stall count on the thrower by announcing “Stalling” and
  then counting from one (1) to ten (10). The interval between the start of each number in the
  stall count must be at least one (1) second."
  9.3 "The marker may only start and continue a stall count when: 9.3.1. Play is live, or once
  a pivot point is established after a turnover; 9.3.2. They are within three (3) metres of the
  thrower’s pivot point, or the pivot location if the thrower is not at that location; and
  9.3.3. All defenders are legally positioned (Section 18.1)."
  8.5.2.1 "If, after a warning, the offence continues to breach 8.5, or 8.5.1, then 9.3.1 does
  not apply and the marker may commence the stall count."
  18.1.3.1: the marker must not resume counting until illegal positioning is corrected (the
  same fact as 9.3.3).
  18.2.5.2 "Any stall count is paused ... until a pivot point is established at the correct
  location."
  Unlike the legacy model this covers "ten": the stall-out itself is 13.2.2 (P3), and the stop
  is Calls' `r_13_2_stop` on the stall-out call (S4). The one-second interval is a judgment,
  the fast-count call (18.1.1.1.3).
  GAP (GAP-001): 9.3 forbids counting but gives no resulting state when the marker counts
  anyway, so there is no constructor for `utter` when `mayCount` (and `mayCountPT`) is false. -/
  | r_9_1 {v : View} {s : Slice} {i : Input} (y : Fin 11)
      (hg : mayCount v s = true) (hy : nextUtter? s.count = some y) :
      Core .r_9_1 v s .utter i { s with count := .uttered y }
  /-- 9.3.1 "Play is live, or once a pivot point is established after a turnover;" (second
  disjunct, with 9.3.2 and 9.3.3 as above). Kept separate so that the second disjunct is
  visible by name (candidate S13): it fires only where play is not live. Under reading R-a
  (the disjunct is redundant) this constructor would have no result. -/
  | r_9_1_pivotAfterTurnover {v : View} {s : Slice} {i : Input} (y : Fin 11)
      (hg : mayCountPT v s = true) (hy : nextUtter? s.count = some y) :
      Core .r_9_1_pivotAfterTurnover v s .utter i { s with count := .uttered y }
  /-- 9.4 "If the marker moves beyond the appropriate three (3) metre radius, or a different
  player becomes the marker, the stall count must be restarted at “Stalling one (1)”." -/
  | r_9_4_leave {v : View} {s : Slice} {i : Input} :
      Core .r_9_4_leave v s .markerLeaves i
        { restartCount s 1 with markerInRange := false }
  /-- Not a rule clause: the event *is* the marker coming back within 3 m, so it sets the
  9.3.2 fact. -/
  | fact_markerReturns {v : View} {s : Slice} {i : Input} :
      Core .fact_markerReturns v s .markerReturns i { s with markerInRange := true }
  /-- 9.4 (as above), "... or a different player becomes the marker ...". -/
  | r_9_4_switch {v : View} {s : Slice} {i : Input} :
      Core .r_9_4_switch v s .markerSwitch i (restartCount s 1)
  /-- 9.4 (as above): the marker is substituted, so a different player becomes the marker
  (decision Q15: substitution is its own event).
  GAP (GAP-006): conflicts with 19.3.1 (`r_19_3_1`). -/
  | r_9_4_sub {v : View} {s : Slice} {i : Input} (eq : Bool) :
      Core .r_9_4_sub v s (.substitute .marker eq) i (restartCount s 1)
  /-- 19.3.1 "Substitute players take on the full state (location, possession, stall count
  etc) of the player they are substituting and may make a call on their behalf." (Count part;
  the rest is P6.) -/
  | r_19_3_1 {v : View} {s : Slice} {i : Input} (r : Role) (eq : Bool) :
      Core .r_19_3_1 v s (.substitute r eq) i s
  /-- Not a rule clause: sets the 9.3.3 fact the event describes. -/
  | fact_positioning {v : View} {s : Slice} {i : Input} (b : Bool) :
      Core .fact_positioning v s (.positioning b) i { s with defenceLegal := b }
  /-- 9.4 "If ... a different player becomes the marker, the stall count must be restarted at
  “Stalling one (1)”." A pass completed by a receiver, marked by a different defender (E-1).
  GAP (GAP-002): `possessionEstablished false` (the same defender marks the new thrower) has
  no constructor. -/
  | r_9_4_completion {v : View} {s : Slice} {i : Input} {sp : Spot} {gc : Bool}
      (hd : caughtByOffence v.disc = true) :
      Core .r_9_4_completion v s (.possessionEstablished true sp gc) i (restartCount s 1)
  /-- 9.4 again, after a turnover (Possession's signal): the new marker is a player of the
  other team ("Defensive player: Any player whose team is not in possession of the disc"), so
  necessarily "a different player becomes the marker".
  P3 touches: T-S1, the turnover events are `turnoverEvent₃` (on `utter`, reading (a0) of
  13.2.2, this overlaps `r_9_1`: candidate B21); T-S2, on a call event it also takes the
  snapshot of `fact_callMade` (`turnoverResult`), whose guard excludes this case. On every
  input of P2's Assume_SC both clauses give their P2 results (`stall_P2inputs_unchanged`). -/
  | r_9_4_turnover {v : View} {s : Slice} {e : Event} {i : Input}
      (he : turnoverEvent₃ e = true) (ht : i.2.turnover = true) :
      Core .r_9_4_turnover v s e i (turnoverResult v s e i)
  /-- 18.2.5.2 "Any stall count is paused, and the thrower may not throw the disc, until a
  pivot point is established at the correct location."
  GAP (candidate S11): a pivot established at an incorrect location while paused: no clause. -/
  | r_18_2_5_2_resume {v : View} {s : Slice} {i : Input} (hg : s.paused = true) :
      Core .r_18_2_5_2_resume v s (.pivotEstablished true) i { s with paused := false }
  /-- Not a rule clause: records the 9.6.1 / 18.1.3 snapshot at the call (E-2): 9.6.1 "the
  last agreed number fully uttered prior to the call"; 18.1.3 "the number last fully uttered
  before the call".
  P3 touch T-S2: not when the call event also carries a turnover signal; then `r_9_4_turnover`
  takes the same snapshot. -/
  | fact_callMade {v : View} {s : Slice} {e : Event} {i : Input}
      (hnt : (!(turnoverEvent₃ e && i.2.turnover)) = true)
      (he : isCallEvent e = true) (ho : opensCall i.1.2 = true) :
      Core .fact_callMade v s e i
        { s with pending := some (snapshot v s (StallClass.ofEvent e)) }
  /-- Not a rule clause (DEC-008): the event is a catch, so no count has been restarted since
  the catch. The count itself is unchanged (9.4 restarts it only when a different player
  becomes the marker, `r_9_4_completion`; GAP-002). -/
  | fact_catchDisc {v : View} {s : Slice} {i : Input} (c : Catcher) :
      Core .fact_catchDisc v s (.catchDisc c) i { s with restartedSinceCatch := false }
  /-- Not a rule clause: the thrower's 13.4.1 claim ("they believe a fast count occurred in
  such a manner that they did not have a reasonable opportunity to call fast count before a
  stall-out"), made while "the thrower still has possession of the disc". -/
  | fact_claimFastCount {v : View} {s : Slice} {i : Input} {p : PendingSC}
      (hp : s.pending = some p) (hc : p.cls = .stallOut) (hd : v.disc.isHeld = true) :
      Core .fact_claimFastCount v s .claimFastCount i
        { s with pending := some { p with fastClaim := true } }
  /-- 9.5 "After a stoppage in play the stall count is resumed as follows:"
  9.5.1 "After an accepted breach by the defence the stall count restarts at “Stalling one
  (1)”." The breach side is taken under both readings of DEC-002 (S3, provisional). -/
  | r_9_5_1 {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved} {p : PendingSC}
      (hr : resolvedOf e i = some q) (hp : s.pending = some p) (hst : stoppedB v = true)
      (hres : q.res = .accepted) (hb : (breachSides v p q).contains .defence = true) :
      Core .r_9_5_1 v s e i (restart s 1)
  /-- 9.5.2 "After an accepted breach by the offence the stall count restarts at maximum nine
  (9)." (9.6.1 for "maximum", with the snapshot.)
  GAP (GAP-003): when no number has been uttered, 9.6.1's x does not exist. -/
  | r_9_5_2 {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved} {p : PendingSC}
      (n : Fin 11) (hr : resolvedOf e i = some q) (hp : s.pending = some p)
      (hst : stoppedB v = true) (hres : q.res = .accepted)
      (hb : (breachSides v p q).contains .offence = true) (hn : maxN? 9 p.x = some n) :
      Core .r_9_5_2 v s e i (restart s n)
  /-- 9.5.3 "After a contested stall-out the stall count restarts at “Stalling eight (8)”."
  ("Contested" = the call was contested before its resolution, QP1-1.) -/
  | r_9_5_3 {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved} {p : PendingSC}
      (hr : resolvedOf e i = some q) (hp : s.pending = some p) (hst : stoppedB v = true)
      (hc : p.cls = .stallOut) (hwc : q.wc = true) :
      Core .r_9_5_3 v s e i (restart s 8)
  /-- 9.5.4 "After continuation of play in accordance with rule 16.3.2 the stall count restarts
  at “Stalling one (1)”." Fires on Calls' 16.3.2 outcome (`noEffect`, `playStands`); 9.5's
  "after a stoppage" is met by 16.3.2 itself ("restart play with a check"), so there is no
  pre-status guard (proposal §4; P1's A6). -/
  | r_9_5_4 {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved}
      (hr : resolvedOf e i = some q) (hres : q.res = .noEffect) (hd : q.d = .playStands) :
      Core .r_9_5_4 v s e i (restart s 1)
  /-- 9.5.5 "After all other calls, including “pick”, the stall count restarts at maximum six
  (6). However:" (the legacy guard `g_9_5_5`; check violations are carved out by 9.5.5.2).
  GAP (GAP-003): no x, no result. -/
  | r_9_5_5 {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved} {p : PendingSC}
      (n : Fin 11) (hr : resolvedOf e i = some q) (hp : s.pending = some p)
      (hst : stoppedB v = true) (hg : g_9_5_5 v p q = true) (hn : maxN? 6 p.x = some n) :
      Core .r_9_5_5 v s e i (restart s n)
  /-- 9.5.5.2 "If there is a violation called related to The Check (Section 10.), the stall
  count resumes at the same count that was determined prior to that violation." (The count
  at the call, E-2.) -/
  | r_9_5_5_2 {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved} {p : PendingSC}
      (hr : resolvedOf e i = some q) (hp : s.pending = some p) (hst : stoppedB v = true)
      (hc : p.cls = .check) :
      Core .r_9_5_5_2 v s e i { s with count := p.x, pending := none }
  /-- 19.1.2 "If the injury was not caused by an opponent, the player must choose either to be
  substituted, or to charge their own team with a time-out." With the time-out charged,
  20.3.6 "The stall count restarts at maximum nine (9)." also applies (the choice is P6's;
  here the stand-in view `injuryChargedTO`).
  GAP (GAP-012): an injury is a "Call" (Definitions), so 9.5.5 (max six) applies too. -/
  | r_19_1_2_timeOut {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved}
      {p : PendingSC} (n : Fin 11) (hr : resolvedOf e i = some q) (hp : s.pending = some p)
      (hk : q.k = .injury) (hc : v.injuryChargedTO = true) (hn : maxN? 9 p.x = some n) :
      Core .r_19_1_2_timeOut v s e i (restart s n)
  /-- 13.4 "After a “stall-out” call:" 13.4.1 "If the thrower still has possession of the
  disc, but they believe a fast count occurred in such a manner that they did not have a
  reasonable opportunity to call fast count before a stall-out, the play is treated as either
  an accepted defensive breach (9.5.1) or a contested stall-out (9.5.3)."
  GAP (GAP-007): "either ... or" with no criterion: two constructors. -/
  | r_13_4_1_defBreach {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved}
      {p : PendingSC} (hr : resolvedOf e i = some q) (hp : s.pending = some p)
      (hc : p.cls = .stallOut) (hf : p.fastClaim = true) (hd : v.disc.isHeld = true) :
      Core .r_13_4_1_defBreach v s e i (restart s 1)
  /-- 13.4.1 (as above), "... or a contested stall-out (9.5.3)". -/
  | r_13_4_1_contested {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved}
      {p : PendingSC} (hr : resolvedOf e i = some q) (hp : s.pending = some p)
      (hc : p.cls = .stallOut) (hf : p.fastClaim = true) (hd : v.disc.isHeld = true) :
      Core .r_13_4_1_contested v s e i (restart s 8)
  /-- 15.9.3 "The stall count resumes as if an accepted breach has been caused by the player
  who initiated the stoppage incorrectly." (→ 9.5.1 by the caller's side; both readings of
  DEC-002.) -/
  | r_15_9_3_def {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved} {p : PendingSC}
      (hr : resolvedOf e i = some q) (hp : s.pending = some p) (hst : stoppedB v = true)
      (hres : q.res = .incorrect) (hc : (callerSides v p q.cs).contains .defence = true) :
      Core .r_15_9_3_def v s e i (restart s 1)
  /-- 15.9.3 (as above) → 9.5.2 when the caller is on offence. -/
  | r_15_9_3_off {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved} {p : PendingSC}
      (n : Fin 11) (hr : resolvedOf e i = some q) (hp : s.pending = some p)
      (hst : stoppedB v = true) (hres : q.res = .incorrect)
      (hc : (callerSides v p q.cs).contains .offence = true) (hn : maxN? 9 p.x = some n) :
      Core .r_15_9_3_off v s e i (restart s n)
  /-- 15.11 "If a player making any call subsequently determines that their call was
  incorrect, they can retract the call, by calling "Retracted". Play resumes as if an accepted
  breach has been caused by that player." (Count part; Calls' `r_15_11` is the call part.)
  GAP (GAP-005): for an infraction, which never stopped play, 9.5 does not apply and nothing
  else gives the count: no constructor. -/
  | r_15_11_def {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved} {p : PendingSC}
      (hr : resolvedOf e i = some q) (hp : s.pending = some p) (hst : stoppedB v = true)
      (hres : q.res = .retracted) (hc : (callerSides v p q.cs).contains .defence = true) :
      Core .r_15_11_def v s e i (restart s 1)
  /-- 15.11 (as above) → 9.5.2 when the caller is on offence. -/
  | r_15_11_off {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved} {p : PendingSC}
      (n : Fin 11) (hr : resolvedOf e i = some q) (hp : s.pending = some p)
      (hst : stoppedB v = true) (hres : q.res = .retracted)
      (hc : (callerSides v p q.cs).contains .offence = true) (hn : maxN? 9 p.x = some n) :
      Core .r_15_11_off v s e i (restart s n)
  /-- 17.6.1.3 "... After a contact infraction that is not contested, play does not stop and
  the marker must resume the stall count at one (1)." (Count part; Calls' `r_17_6_1_3` is the
  stop part.) -/
  | r_17_6_1_3 {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved}
      (hr : resolvedOf e i = some q) (hres : q.res = .accepted)
      (hk : q.k = .infraction .contact) (hwc : q.wc = false) :
      Core .r_17_6_1_3 v s e i (restart s 1)
  /-- 18.1.3 "After all marking infractions listed in 18.1.1 and where play has not stopped,
  the marker must resume the stall count with the number last fully uttered before the call,
  minus one (1)."
  GAP (GAP-008): undefined when no number was uttered; gives "zero" after "one". -/
  | r_18_1_3 {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved} {p : PendingSC}
      (n : Fin 11) (hr : resolvedOf e i = some q) (hp : s.pending = some p)
      (hres : q.res = .accepted) (hk : q.k = .infraction .marking) (hst : stoppedB v = false)
      (hn : minusOne? p.x = some n) :
      Core .r_18_1_3 v s e i (restart s n)
  /-- 18.2.5 "After an accepted travel infraction is called (“travel”), play does not stop."
  18.2.5.2 "Any stall count is paused, and the thrower may not throw the disc, until a pivot
  point is established at the correct location." -/
  | r_18_2_5_2 {v : View} {s : Slice} {e : Event} {i : Input} {q : Resolved}
      (hr : resolvedOf e i = some q) (hres : q.res = .accepted)
      (hk : q.k = .infraction .travel) :
      Core .r_18_2_5_2 v s e i { s with paused := true, pending := none }
  /-- Not a rule clause: the snapshot at a time-out called by the thrower with possession,
  when the thrower's team has one remaining (20.3 "the thrower with possession"; the
  allotment is P6's, here the stand-in signal). 9.6.1's x is read as "prior to the time-out
  call" (candidate S9).
  GAP (GAP-009): a time-out with none remaining (20.4) has no count constructor: "the stall
  count they would have restarted play on" is not defined. -/
  | fact_timeOut {v : View} {s : Slice} {i : Input}
      (ht : i.2.timeOutAvailable = true) (hd : v.disc.isHeld = true) :
      Core .fact_timeOut v s (.timeOut .thrower) i
        { s with pending := some (snapshot v s .timeOut) }
  /-- 20.3.6 "The stall count restarts at maximum nine (9). However if the marker has been
  switched, the stall count restarts at “Stalling one (1)”." -/
  | r_20_3_6 {v : View} {s : Slice} {i : Input} {p : PendingSC} (n : Fin 11)
      (hp : s.pending = some p) (hc : p.cls = .timeOut) (hsw : v.markerSwitchedInTO = false)
      (hn : maxN? 9 p.x = some n) :
      Core .r_20_3_6 v s .timeOutEnds i (restart s n)
  /-- 20.3.6 (as above), "However if the marker has been switched ...". -/
  | r_20_3_6_switch {v : View} {s : Slice} {i : Input} {p : PendingSC}
      (hp : s.pending = some p) (hc : p.cls = .timeOut) (hsw : v.markerSwitchedInTO = true) :
      Core .r_20_3_6_switch v s .timeOutEnds i (restart s 1)
  /-- 4.5: "After a goal is scored, and the game has not been won or half time has not been
  reached: 4.5.1. the next point starts immediately; ..." (P5; DEC-012, DEC-014): the count of the new
  point has not started (9.1 "counting from one"). -/
  | r_4_5 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_4_5 v e = true) :
      Core .r_4_5 v s e i init
  /-- 7.5.1: "If the defence chooses to call a false start, the thrower must establish a pivot
  point as per 7.9, 7.10, 7.11, or 7.12 and then play restarts as soon as possible as if a time-out
  had been called at that location." Both readings of DEC-017 start here: the snapshot of a
  time-out (20.3.6's "maximum nine" needs the count; GAP-003, K9: at the start of a point no
  number has been uttered, GAP-003). Reading R-full continues with `r_20_3_6` at `timeOutEnds`;
  reading R-proc with `r_7_5_1_check` at the check-in. -/
  | r_7_5_1 {v : View} {s : Slice} {e : Event} {i : Input} (h : g_r_7_5_1 v e i = true) :
      Core .r_7_5_1 v s e i (e_r_7_5_1 v s)
  /-- 7.5.1 (as above), reading R-proc (DEC-017): the restart procedure of a time-out (20.3.2–
  20.3.6) applies at the check-in: 20.3.6 "The stall count restarts at maximum nine (9). However
  if the marker has been switched, the stall count restarts at “Stalling one (1)”." -/
  | r_7_5_1_check {v : View} {s : Slice} {e : Event} {i : Input}
      (h : g_r_7_5_1_check v s e i = true) :
      Core .r_7_5_1_check v s e i (e_r_7_5_1_check v s)

/-! ## The executable version of each constructor -/

def fire_r_9_1 (v : View) (s : Slice) : Event → Input → Option Slice
  | .utter, _ => (nextUtter? s.count).bind fun y => guardIf (mayCount v s) { s with count := .uttered y }
  | _, _ => none

def fire_r_9_1_pivotAfterTurnover (v : View) (s : Slice) : Event → Input → Option Slice
  | .utter, _ =>
    (nextUtter? s.count).bind fun y => guardIf (mayCountPT v s) { s with count := .uttered y }
  | _, _ => none

def fire_r_9_4_leave (_ : View) (s : Slice) : Event → Input → Option Slice
  | .markerLeaves, _ => some { restartCount s 1 with markerInRange := false }
  | _, _ => none

def fire_fact_markerReturns (_ : View) (s : Slice) : Event → Input → Option Slice
  | .markerReturns, _ => some { s with markerInRange := true }
  | _, _ => none

def fire_r_9_4_switch (_ : View) (s : Slice) : Event → Input → Option Slice
  | .markerSwitch, _ => some (restartCount s 1)
  | _, _ => none

def fire_r_9_4_sub (_ : View) (s : Slice) : Event → Input → Option Slice
  | .substitute .marker _, _ => some (restartCount s 1)
  | _, _ => none

def fire_r_19_3_1 (_ : View) (s : Slice) : Event → Input → Option Slice
  | .substitute _ _, _ => some s
  | _, _ => none

def fire_fact_positioning (_ : View) (s : Slice) : Event → Input → Option Slice
  | .positioning b, _ => some { s with defenceLegal := b }
  | _, _ => none

def fire_r_9_4_completion (v : View) (s : Slice) : Event → Input → Option Slice
  | .possessionEstablished true _ _, _ => guardIf (caughtByOffence v.disc) (restartCount s 1)
  | _, _ => none

def fire_r_9_4_turnover (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  guardIf (turnoverEvent₃ e && i.2.turnover) (turnoverResult v s e i)

def fire_r_18_2_5_2_resume (_ : View) (s : Slice) : Event → Input → Option Slice
  | .pivotEstablished true, _ => guardIf s.paused { s with paused := false }
  | _, _ => none

def fire_fact_callMade (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  guardIf (!(turnoverEvent₃ e && i.2.turnover) && isCallEvent e && opensCall i.1.2)
    { s with pending := some (snapshot v s (StallClass.ofEvent e)) }

def fire_fact_catchDisc (_ : View) (s : Slice) : Event → Input → Option Slice
  | .catchDisc _, _ => some { s with restartedSinceCatch := false }
  | _, _ => none

def fire_fact_claimFastCount (v : View) (s : Slice) : Event → Input → Option Slice
  | .claimFastCount, _ =>
    s.pending.bind fun p =>
      guardIf (p.cls == .stallOut && v.disc.isHeld) { s with pending := some { p with fastClaim := true } }
  | _, _ => none

/-- A resolution clause: the resolution `q` and the snapshot `p` (when `needP`). -/
def fireRes (s : Slice) (e : Event) (i : Input) (f : Resolved → PendingSC → Option Slice) :
    Option Slice :=
  (resolvedOf e i).bind fun q => s.pending.bind fun p => f q p

def fire_r_9_5_1 (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun q p =>
    guardIf (stoppedB v && q.res == .accepted && (breachSides v p q).contains .defence) (restart s 1)

def fire_r_9_5_2 (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun q p =>
    (maxN? 9 p.x).bind fun n =>
      guardIf (stoppedB v && q.res == .accepted && (breachSides v p q).contains .offence) (restart s n)

def fire_r_9_5_3 (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun q p => guardIf (stoppedB v && p.cls == .stallOut && q.wc) (restart s 8)

def fire_r_9_5_4 (_ : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  (resolvedOf e i).bind fun q => guardIf (q.res == .noEffect && q.d == .playStands) (restart s 1)

def fire_r_9_5_5 (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun q p =>
    (maxN? 6 p.x).bind fun n => guardIf (stoppedB v && g_9_5_5 v p q) (restart s n)

def fire_r_9_5_5_2 (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun _ p =>
    guardIf (stoppedB v && p.cls == .check) { s with count := p.x, pending := none }

def fire_r_19_1_2_timeOut (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun q p =>
    (maxN? 9 p.x).bind fun n => guardIf (q.k == .injury && v.injuryChargedTO) (restart s n)

def fire_r_13_4_1_defBreach (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun _ p => guardIf (p.cls == .stallOut && p.fastClaim && v.disc.isHeld) (restart s 1)

def fire_r_13_4_1_contested (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun _ p => guardIf (p.cls == .stallOut && p.fastClaim && v.disc.isHeld) (restart s 8)

def fire_r_15_9_3_def (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun q p =>
    guardIf (stoppedB v && q.res == .incorrect && (callerSides v p q.cs).contains .defence)
      (restart s 1)

def fire_r_15_9_3_off (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun q p =>
    (maxN? 9 p.x).bind fun n =>
      guardIf (stoppedB v && q.res == .incorrect && (callerSides v p q.cs).contains .offence)
        (restart s n)

def fire_r_15_11_def (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun q p =>
    guardIf (stoppedB v && q.res == .retracted && (callerSides v p q.cs).contains .defence)
      (restart s 1)

def fire_r_15_11_off (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun q p =>
    (maxN? 9 p.x).bind fun n =>
      guardIf (stoppedB v && q.res == .retracted && (callerSides v p q.cs).contains .offence)
        (restart s n)

def fire_r_17_6_1_3 (_ : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  (resolvedOf e i).bind fun q =>
    guardIf (q.res == .accepted && q.k == .infraction .contact && !q.wc) (restart s 1)

def fire_r_18_1_3 (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  fireRes s e i fun q p =>
    (minusOne? p.x).bind fun n =>
      guardIf (q.res == .accepted && q.k == .infraction .marking && !stoppedB v) (restart s n)

def fire_r_18_2_5_2 (_ : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  (resolvedOf e i).bind fun q =>
    guardIf (q.res == .accepted && q.k == .infraction .travel) { s with paused := true, pending := none }

def fire_fact_timeOut (v : View) (s : Slice) : Event → Input → Option Slice
  | .timeOut .thrower, i =>
    guardIf (i.2.timeOutAvailable && v.disc.isHeld) { s with pending := some (snapshot v s .timeOut) }
  | _, _ => none

def fire_r_20_3_6 (v : View) (s : Slice) : Event → Input → Option Slice
  | .timeOutEnds, _ =>
    s.pending.bind fun p =>
      (maxN? 9 p.x).bind fun n => guardIf (p.cls == .timeOut && !v.markerSwitchedInTO) (restart s n)
  | _, _ => none

def fire_r_20_3_6_switch (v : View) (s : Slice) : Event → Input → Option Slice
  | .timeOutEnds, _ =>
    s.pending.bind fun p => guardIf (p.cls == .timeOut && v.markerSwitchedInTO) (restart s 1)
  | _, _ => none

def fire_r_4_5 (v : View) (_ : Slice) (e : Event) (_ : Input) : Option Slice :=
  guardIf (g_r_4_5 v e) init

def fire_r_7_5_1 (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  guardIf (g_r_7_5_1 v e i) (e_r_7_5_1 v s)

def fire_r_7_5_1_check (v : View) (s : Slice) (e : Event) (i : Input) : Option Slice :=
  guardIf (g_r_7_5_1_check v s e i) (e_r_7_5_1_check v s)

/-- The executable version of each constructor: `fire c v s e i = some s'` iff
`Core c v s e i s'` (`core_iff`). -/
def fire : Clause → View → Slice → Event → Input → Option Slice
  | .r_9_1 => fire_r_9_1
  | .r_9_1_pivotAfterTurnover => fire_r_9_1_pivotAfterTurnover
  | .r_9_4_leave => fire_r_9_4_leave
  | .fact_markerReturns => fire_fact_markerReturns
  | .r_9_4_switch => fire_r_9_4_switch
  | .r_9_4_sub => fire_r_9_4_sub
  | .r_19_3_1 => fire_r_19_3_1
  | .fact_positioning => fire_fact_positioning
  | .r_9_4_completion => fire_r_9_4_completion
  | .r_9_4_turnover => fire_r_9_4_turnover
  | .r_18_2_5_2_resume => fire_r_18_2_5_2_resume
  | .fact_callMade => fire_fact_callMade
  | .fact_claimFastCount => fire_fact_claimFastCount
  | .r_9_5_1 => fire_r_9_5_1
  | .r_9_5_2 => fire_r_9_5_2
  | .r_9_5_3 => fire_r_9_5_3
  | .r_9_5_4 => fire_r_9_5_4
  | .r_9_5_5 => fire_r_9_5_5
  | .r_9_5_5_2 => fire_r_9_5_5_2
  | .r_19_1_2_timeOut => fire_r_19_1_2_timeOut
  | .r_13_4_1_defBreach => fire_r_13_4_1_defBreach
  | .r_13_4_1_contested => fire_r_13_4_1_contested
  | .r_15_9_3_def => fire_r_15_9_3_def
  | .r_15_9_3_off => fire_r_15_9_3_off
  | .r_15_11_def => fire_r_15_11_def
  | .r_15_11_off => fire_r_15_11_off
  | .r_17_6_1_3 => fire_r_17_6_1_3
  | .r_18_1_3 => fire_r_18_1_3
  | .r_18_2_5_2 => fire_r_18_2_5_2
  | .fact_timeOut => fire_fact_timeOut
  | .r_20_3_6 => fire_r_20_3_6
  | .r_20_3_6_switch => fire_r_20_3_6_switch
  | .fact_catchDisc => fire_fact_catchDisc
  | .r_4_5 => fire_r_4_5
  | .r_7_5_1 => fire_r_7_5_1
  | .r_7_5_1_check => fire_r_7_5_1_check

end UltimateLEAN.Play.Stall
