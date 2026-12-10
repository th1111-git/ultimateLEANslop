import UltimateLEAN.Basic

/-!
# Section 9: Stall Count (and the calls that interact with it)

`Core s e s'` has one constructor per rule clause, named after the rule number
(plus two `fact_` constructors that set the positional fact an event describes).
`Frame` holds the "nothing changes" defaults; they are not rule clauses and are only
used when the switch is on: `Rules frames s e s' := Core s e s' ∨ (frames ∧ Frame s e s')`.

Where the text gives no resulting state, there is deliberately no constructor
and a `-- GAP:` comment; see `GAPS.md`.
-/

namespace UltimateLEAN

/-! ## Helpers on the count -/

/-- The number the marker says next, if the text defines one.
After "ten" there is nothing to say (9.1 counts "from one (1) to ten (10)"). -/
def nextUtter? : StallCount → Option (Fin 11)
  | .restartAt n => some n
  | .uttered x => if h : x.val + 1 < 11 then some ⟨x.val + 1, h⟩ else none

/-- The next number, when it is below "ten" (an ordinary count step, 9.1). -/
def nextBelowTen? (c : StallCount) : Option (Fin 11) :=
  (nextUtter? c).filter (fun y => decide (y.val < 10))

/-- The next number is "ten" (13.2.2). -/
def reachesTen (c : StallCount) : Bool := nextUtter? c == some 10

/-- 9.6.1: resume at the lower of "x plus one" and "n", where x is the last agreed
number fully uttered. `none` when no number has been uttered (no `x` exists). -/
def maxN? (n : Fin 11) : StallCount → Option (Fin 11)
  | .uttered x => if h : x.val + 1 ≤ n.val then some ⟨x.val + 1, by omega⟩ else some n
  | .restartAt _ => none

/-- 18.1.3: "the number last fully uttered before the call, minus one (1)".
`none` when nothing has been uttered, or the last number was 0. -/
def minusOne? : StallCount → Option (Fin 11)
  | .uttered x => if h : 0 < x.val then some ⟨x.val - 1, by omega⟩ else none
  | .restartAt _ => none

/-- 9.3: the marker may start and continue the count. -/
def mayCount (s : State) : Bool :=
  -- 9.3.1 "Play is live, or once a pivot point is established after a turnover";
  -- (in this model establishing the pivot after a turnover makes play live, 8.1.2)
  -- 8.5.2.1 "then 9.3.1 does not apply and the marker may commence the stall count."
  (s.phase == .live || (s.phase == .awaitingPivot && s.delayWarned)) &&
  -- 9.3.2 within three metres
  s.markerInRange &&
  -- 9.3.3 all defenders legally positioned
  s.defenceLegal &&
  -- 18.2.5.2 "Any stall count is paused ... until a pivot point is established at the correct location."
  !s.paused

/-- Play stops; the count will restart at `n` at the check. -/
def stopAt (s : State) (n : Fin 11) : State :=
  { s with phase := .stopped, count := .restartAt n }

/-! ## Classifying calls -/

/-- Is the call a breach by `side`? Turnovers are not breaches ("A turnover is not
considered a violation", Definitions); nor are injury / technical stoppages. -/
def Call.breaches : Call → Side → Bool
  | .marking _, s | .markingViolation, s | .contact, s => s == .defence
  | .travel, s => s == .offence
  -- GAP-004 (observation): 18.3 never says whose breach a pick is ("prevented ... by
  -- another player", of either team), so a pick is not encoded as anyone's breach.
  | .pick _, _ => false
  | .checkViolation b, s | .foul b, s | .violation b, s => s == b
  -- 17.9.1 "accepted fouls are called by offensive and defensive players": both teams.
  | .offsettingFouls, _ => true
  | .stallOut _, _ | .turnover _, _ | .goal _, _ | .injury _ _, _ | .technical _, _ => false

/-- Who makes the call (15.4-15.6, 13.3, 14.2, 19.1.1, 19.2.1). Offsetting fouls are two
calls, one by each team, so there is no single caller (15.9.3 / 15.11 cannot be applied to
the pair as one event). -/
def Call.caller : Call → Option Side
  | .marking _ | .markingViolation | .contact => some .offence
  | .travel | .pick _ | .stallOut _ => some .defence
  | .checkViolation b | .foul b | .violation b => some b.other
  | .turnover c | .goal c | .injury c _ | .technical c => some c
  | .offsettingFouls => none

/-- 15.2 "A breach of the rules regarding a Marking or Travel breach is an infraction.
Infractions do not stop play." 17.6.1.3 also names "Contact" an infraction. -/
def Call.isInfraction : Call → Bool
  | .marking _ | .contact | .travel => true
  | _ => false

/-- Does making the call stop play? 16.1 for fouls / violations / stoppages,
15.2 for infractions. -/
def Call.callStops (c : Call) : Bool := !c.isInfraction

/-- Has play stopped once the call is resolved? 18.1.2 (contested marking infraction),
18.2.8 (contested travel), 17.6.1.3 (only an uncontested contact infraction keeps play going). -/
def stops (c : Call) (res : Resolution) : Bool :=
  c.callStops || (c.isInfraction && res == .contested)

def Call.isPick : Call → Bool
  | .pick _ => true
  | _ => false

def Call.isStallOut : Call → Bool
  | .stallOut _ => true
  | _ => false

def Call.isCheckViolation : Call → Bool
  | .checkViolation _ => true
  | _ => false

def Call.isInjuryTimeOut : Call → Bool
  | .injury _ true => true
  | _ => false

def Call.isMarking : Call → Bool
  | .marking _ => true
  | _ => false

/-- "an accepted breach by" `side`, after a stoppage in play. -/
def accBreach (c : Call) (res : Resolution) (side : Side) : Bool :=
  stops c res && res == .accepted && c.breaches side

def g_9_5_1 (c : Call) (res : Resolution) : Bool := accBreach c res .defence
def g_9_5_2 (c : Call) (res : Resolution) : Bool := accBreach c res .offence
def g_9_5_3 (c : Call) (res : Resolution) : Bool := c.isStallOut && res == .contested
def g_9_5_4 (res : Resolution) : Bool := res == .noEffect

/-- Calls whose stall count is given by 9.5.1-9.5.4 or by 15.9.3 / 15.11
("as if an accepted breach"). 9.5.5's "all other calls" are the rest. -/
def coveredElsewhere (c : Call) (res : Resolution) : Bool :=
  accBreach c res .defence || accBreach c res .offence || g_9_5_3 c res || g_9_5_4 res ||
  res == .retracted || res == .incorrect

/-- 9.5.5 "After all other calls, including "pick"". Its sub-clause 9.5.5.2 is introduced by
"However:", so check violations are carved out of 9.5.5 itself (but not out of 9.5.1-9.5.4). -/
def g_9_5_5 (c : Call) (res : Resolution) : Bool :=
  stops c res && (!coveredElsewhere c res || c.isPick) && !c.isCheckViolation

def g_15_9_3 (c : Call) (res : Resolution) (side : Side) : Bool :=
  res == .incorrect && c.callStops && c.caller == some side

def g_15_11 (c : Call) (res : Resolution) (side : Side) : Bool :=
  res == .retracted && c.callStops && c.caller == some side

/-! ## The rules: transcribed clauses (`Core`) -/

inductive Core : State → Event → State → Prop
  /- 9.1 "The marker administers a stall count on the thrower by announcing "Stalling"
     and then counting from one (1) to ten (10). The interval between the start of each
     number in the stall count must be at least one (1) second."
     9.3 "The marker may only start and continue a stall count when: 9.3.1 ... 9.3.2 ...
     9.3.3 ..."
     GAP (GAP-001): 9.3 forbids counting but gives no resulting state when the marker
     counts anyway (the remedy is a fast-count call, 18.1.1.1.1), so there is no
     constructor for `utter` when `mayCount s = false`. -/
  | r_9_1 {s : State} (y : Fin 11)
      (hg : mayCount s = true) (hy : nextBelowTen? s.count = some y) :
      Core s .utter { s with count := .uttered y }
  /- 13.2 "A turnover that transfers possession of the disc from one team to the other, and
     results in a stoppage of play, occurs when: ... 13.2.2. the thrower has not released the
     pass before the marker first starts to say the word "ten" in the stall count (a
     "stall-out");"
     The count is left at "ten" (the last number uttered); what count the new offence
     faces is GAP-002. -/
  | r_13_2_2 {s : State}
      (hg : (mayCount s && reachesTen s.count) = true) :
      Core s .utter { s with phase := .stopped, count := .uttered 10 }
  /- 9.4 "If the marker moves beyond the appropriate three (3) metre radius, or a different
     player becomes the marker, the stall count must be restarted at "Stalling one (1)"." -/
  | r_9_4_leave {s : State} :
      Core s .markerLeaves { s with markerInRange := false, count := .restartAt 1 }
  /- Not a rule clause: the event *is* the marker coming back within 3 m, so it sets the
     9.3.2 fact. (`fact_` = updates the fact the event describes; not a no-op.) -/
  | fact_markerReturns {s : State} :
      Core s .markerReturns { s with markerInRange := true }
  /- 9.4 (as above), "... or a different player becomes the marker ..." -/
  | r_9_4_switch {s : State} (b : Bool) :
      Core s (.markerSwitch b) { s with count := .restartAt 1 }
  /- 19.3.1 "Substitute players take on the full state (location, possession, stall count
     etc) of the player they are substituting and may make a call on their behalf."
     GAP (GAP-006): conflicts with 9.4 when the marker is substituted. -/
  | r_19_3_1 {s : State} (b : Bool) (hg : b = true) :
      Core s (.markerSwitch b) s
  /- Not a rule clause: sets the 9.3.3 fact the event describes. -/
  | fact_positioning {s : State} (b : Bool) :
      Core s (.positioning b) { s with defenceLegal := b }
  /- 8.1.2 Play is dead "When the disc must be carried to the pivot location after the
     pull or a turnover, until a pivot point is established" -/
  | r_8_1_2 {s : State} (hg : (s.phase == .awaitingPivot) = true) :
      Core s .pivotEstablished { s with phase := .live, delayWarned := false }
  /- 18.2.5.2 "Any stall count is paused, and the thrower may not throw the disc, until a
     pivot point is established at the correct location." -/
  | r_18_2_5_2_resume {s : State} (hg : (s.phase == .live && s.paused) = true) :
      Core s .pivotEstablished { s with paused := false }
  /- 8.5.2 "If the offence breaches 8.5, or 8.5.1, the defence may give a warning ("Delay of
     Game" or using a pre-stall for breaches of 8.5.1) or may call a "Violation"." -/
  | r_8_5_2 {s : State} (hg : (s.phase == .awaitingPivot) = true) :
      Core s .delayWarning { s with delayWarned := true }
  /- 9.4 "If ... a different player becomes the marker, the stall count must be restarted at
     "Stalling one (1)"."  A completed pass to a thrower marked by a different defender.
     (Other fields are unchanged: no rule addresses them.) -/
  | r_9_4_pass_newMarker {s : State} :
      Core s (.pass .completeNewMarker) { s with count := .restartAt 1 }
  /- 9.4 again, after a turnover (13.1.1 "the disc contacts the ground while it is not in the
     possession of an offensive player"): the new marker is a player of the other team, so
     necessarily "a different player becomes the marker". Play is dead until the pivot (8.1.2).
     GAP (GAP-002): a completed pass where the SAME defender marks the new thrower has no
     reset rule, so there is no constructor for `pass .completeSameMarker`. -/
  | r_9_4_turnover {s : State} :
      Core s (.pass .incomplete)
        { s with phase := .awaitingPivot, count := .restartAt 1, delayWarned := false }
  /- 9.5.1 "After an accepted breach by the defence the stall count restarts at
     "Stalling one (1)"." -/
  | r_9_5_1 {s : State} (c : Call) (res : Resolution) (hg : g_9_5_1 c res = true) :
      Core s (.call c res) (stopAt s 1)
  /- 9.5.2 "After an accepted breach by the offence the stall count restarts at maximum
     nine (9)."  (9.6.1 for "maximum") -/
  | r_9_5_2 {s : State} (c : Call) (res : Resolution) (n : Fin 11)
      (hg : g_9_5_2 c res = true) (hn : maxN? 9 s.count = some n) :
      Core s (.call c res) (stopAt s n)
  /- 9.5.3 "After a contested stall-out the stall count restarts at "Stalling eight (8)"." -/
  | r_9_5_3 {s : State} (c : Call) (res : Resolution) (hg : g_9_5_3 c res = true) :
      Core s (.call c res) (stopAt s 8)
  /- 9.5.4 "After continuation of play in accordance with rule 16.3.2 the stall count
     restarts at "Stalling one (1)"." -/
  | r_9_5_4 {s : State} (c : Call) (res : Resolution) (hg : g_9_5_4 res = true) :
      Core s (.call c res) (stopAt s 1)
  /- 9.5.5 "After all other calls, including "pick", the stall count restarts at maximum
     six (6)."
     GAP (GAP-003): when no number has been uttered, 9.6.1's x does not exist, so
     `maxN?` is `none` and there is no resulting state. -/
  | r_9_5_5 {s : State} (c : Call) (res : Resolution) (n : Fin 11)
      (hg : g_9_5_5 c res = true) (hn : maxN? 6 s.count = some n) :
      Core s (.call c res) (stopAt s n)
  /- 9.5.5.2 "If there is a violation called related to The Check (Section 10.), the stall
     count resumes at the same count that was determined prior to that violation." -/
  | r_9_5_5_2 {s : State} (c : Call) (res : Resolution) (hg : c.isCheckViolation = true) :
      Core s (.call c res) { s with phase := .stopped }
  /- 19.1.2 "If the injury was not caused by an opponent, the player must choose either to be
     substituted, or to charge their own team with a time-out."  With the time-out charged,
     20.3.6 "The stall count restarts at maximum nine (9)." also applies.
     GAP (GAP-012): an injury is a "Call" (Definitions), so 9.5.5 (max six) applies too. -/
  | r_19_1_2_timeOut {s : State} (c : Call) (res : Resolution) (n : Fin 11)
      (hg : c.isInjuryTimeOut = true) (hn : maxN? 9 s.count = some n) :
      Core s (.call c res) (stopAt s n)
  -- TODO 9.5.5.1 (thrower call + separate receiving breach) needs two simultaneous calls.
  /- 13.4.1 "If the thrower still has possession of the disc, but they believe a fast count
     occurred in such a manner that they did not have a reasonable opportunity to call fast
     count before a stall-out, the play is treated as either an accepted defensive breach
     (9.5.1) or a contested stall-out (9.5.3)."
     GAP (GAP-007): "either ... or" with no criterion: two constructors. -/
  | r_13_4_1_defBreach {s : State} (c : Call) (res : Resolution)
      (hg : (c == .stallOut true) = true) :
      Core s (.call c res) (stopAt s 1)
  | r_13_4_1_contested {s : State} (c : Call) (res : Resolution)
      (hg : (c == .stallOut true) = true) :
      Core s (.call c res) (stopAt s 8)
  /- 15.9.3 "The stall count resumes as if an accepted breach has been caused by the player
     who initiated the stoppage incorrectly."  (→ 9.5.1 / 9.5.2 by the caller's team) -/
  | r_15_9_3_def {s : State} (c : Call) (res : Resolution)
      (hg : g_15_9_3 c res .defence = true) :
      Core s (.call c res) (stopAt s 1)
  | r_15_9_3_off {s : State} (c : Call) (res : Resolution) (n : Fin 11)
      (hg : g_15_9_3 c res .offence = true) (hn : maxN? 9 s.count = some n) :
      Core s (.call c res) (stopAt s n)
  /- 15.11 "If a player making any call subsequently determines that their call was
     incorrect, they can retract the call, by calling "Retracted". Play resumes as if an
     accepted breach has been caused by that player."
     GAP (GAP-005): for an infraction, which never stopped play, 9.5 does not apply and
     nothing else gives the count: no constructor. -/
  | r_15_11_def {s : State} (c : Call) (res : Resolution)
      (hg : g_15_11 c res .defence = true) :
      Core s (.call c res) (stopAt s 1)
  | r_15_11_off {s : State} (c : Call) (res : Resolution) (n : Fin 11)
      (hg : g_15_11 c res .offence = true) (hn : maxN? 9 s.count = some n) :
      Core s (.call c res) (stopAt s n)
  /- 17.6.1.3 "... After a contact infraction that is not contested, play does not stop and
     the marker must resume the stall count at one (1)." -/
  | r_17_6_1_3 {s : State} (c : Call) (res : Resolution)
      (hg : (c == .contact && res == .accepted) = true) :
      Core s (.call c res) { s with count := .restartAt 1 }
  /- 18.1.3 "After all marking infractions listed in 18.1.1 and where play has not stopped,
     the marker must resume the stall count with the number last fully uttered before the
     call, minus one (1)."
     GAP (GAP-008): undefined when no number was uttered; gives "zero" after "one". -/
  | r_18_1_3 {s : State} (c : Call) (res : Resolution) (n : Fin 11)
      (hg : (c.isMarking && res == .accepted) = true) (hn : minusOne? s.count = some n) :
      Core s (.call c res) { s with count := .restartAt n }
  /- 18.2.5 "After an accepted travel infraction is called ("travel"), play does not stop."
     18.2.5.2 "Any stall count is paused ..." -/
  | r_18_2_5_2 {s : State} (c : Call) (res : Resolution)
      (hg : (c == .travel && res == .accepted) = true) :
      Core s (.call c res) { s with paused := true }
  /- 10.1 "... play must restart as quickly as possible with a check." -/
  | r_10_1 {s : State} (hg : (s.phase == .stopped) = true) :
      Core s .check { s with phase := .live }
  /- 20.3.6 "The stall count restarts at maximum nine (9). However if the marker has been
     switched, the stall count restarts at "Stalling one (1)"." -/
  | r_20_3_6 {s : State} (hr sw : Bool) (n : Fin 11)
      (hg : (hr && !sw) = true) (hn : maxN? 9 s.count = some n) :
      Core s (.timeOut hr sw) (stopAt s n)
  | r_20_3_6_switch {s : State} (hr sw : Bool) (hg : (hr && sw) = true) :
      Core s (.timeOut hr sw) (stopAt s 1)
  /- 20.4 "If the thrower attempts to call a time-out while play is live and when their team
     has no remaining time-outs, play is stopped. The marker must add two (2) seconds to the
     stall count they would have restarted play on before restarting play with a check."
     GAP (GAP-009): "the stall count they would have restarted play on" is not defined
     (and "seconds" are added to a count), so there is no constructor. -/

/-! ## Frame defaults (`Frame`): switchable, NOT rule clauses

Each of these says "no rule mentions this event in this situation, so nothing changes".
That is a default, not something the text says, so it is kept out of `Core` and only
used when the `frames` switch is on. All three are self-loops (`Frame.eq`). -/

inductive Frame : State → Event → State → Prop
  /- Establishing a pivot when play is live and the count is not paused, or during a
     stoppage: no rule attaches a consequence. -/
  | frame_pivot {s : State}
      (hg : ((s.phase == .live && !s.paused) || s.phase == .stopped) = true) :
      Frame s .pivotEstablished s
  /- A delay warning outside the 8.5 situation (after a turnover, before the pivot). -/
  | frame_delayWarning {s : State} (hg : (s.phase != .awaitingPivot) = true) :
      Frame s .delayWarning s
  /- A check when play is not stopped. -/
  | frame_check {s : State} (hg : (s.phase != .stopped) = true) :
      Frame s .check s

theorem Frame.eq {s s' : State} {e : Event} (h : Frame s e s') : s' = s := by
  cases h <;> rfl

/-- The rules, with or without the frame defaults. -/
def Rules (frames : Bool) (s : State) (e : Event) (s' : State) : Prop :=
  Core s e s' ∨ (frames = true ∧ Frame s e s')

/-! ## Executable candidates -/

def opt (c : Bool) (x : State) : List State := if c then [x] else []

def optO (c : Bool) (o : Option (Fin 11)) (f : Fin 11 → State) : List State :=
  if c then (o.map f).toList else []

/-- Successors under `Core`, one entry per constructor, in order. -/
def coreCandidates (s : State) : Event → List State
  | .utter =>
      optO (mayCount s) (nextBelowTen? s.count) (fun y => { s with count := .uttered y }) ++
      opt (mayCount s && reachesTen s.count) { s with phase := .stopped, count := .uttered 10 }
  | .markerLeaves => [{ s with markerInRange := false, count := .restartAt 1 }]
  | .markerReturns => [{ s with markerInRange := true }]
  | .markerSwitch b => [{ s with count := .restartAt 1 }] ++ opt b s
  | .positioning b => [{ s with defenceLegal := b }]
  | .pivotEstablished =>
      opt (s.phase == .awaitingPivot) { s with phase := .live, delayWarned := false } ++
      opt (s.phase == .live && s.paused) { s with paused := false }
  | .delayWarning => opt (s.phase == .awaitingPivot) { s with delayWarned := true }
  | .pass .completeNewMarker => [{ s with count := .restartAt 1 }]
  | .pass .completeSameMarker => []
  | .pass .incomplete =>
      [{ s with phase := .awaitingPivot, count := .restartAt 1, delayWarned := false }]
  | .call c res =>
      opt (g_9_5_1 c res) (stopAt s 1) ++
      optO (g_9_5_2 c res) (maxN? 9 s.count) (stopAt s) ++
      opt (g_9_5_3 c res) (stopAt s 8) ++
      opt (g_9_5_4 res) (stopAt s 1) ++
      optO (g_9_5_5 c res) (maxN? 6 s.count) (stopAt s) ++
      opt c.isCheckViolation { s with phase := .stopped } ++
      optO c.isInjuryTimeOut (maxN? 9 s.count) (stopAt s) ++
      opt (c == .stallOut true) (stopAt s 1) ++
      opt (c == .stallOut true) (stopAt s 8) ++
      opt (g_15_9_3 c res .defence) (stopAt s 1) ++
      optO (g_15_9_3 c res .offence) (maxN? 9 s.count) (stopAt s) ++
      opt (g_15_11 c res .defence) (stopAt s 1) ++
      optO (g_15_11 c res .offence) (maxN? 9 s.count) (stopAt s) ++
      opt (c == .contact && res == .accepted) { s with count := .restartAt 1 } ++
      optO (c.isMarking && res == .accepted) (minusOne? s.count)
        (fun n => { s with count := .restartAt n }) ++
      opt (c == .travel && res == .accepted) { s with paused := true }
  | .check => opt (s.phase == .stopped) { s with phase := .live }
  | .timeOut hr sw =>
      optO (hr && !sw) (maxN? 9 s.count) (stopAt s) ++
      opt (hr && sw) (stopAt s 1)

/-- Successors under `Frame`. -/
def frameCandidates (s : State) : Event → List State
  | .pivotEstablished => opt ((s.phase == .live && !s.paused) || s.phase == .stopped) s
  | .delayWarning => opt (s.phase != .awaitingPivot) s
  | .check => opt (s.phase != .stopped) s
  | _ => []

def candidates (frames : Bool) (s : State) (e : Event) : List State :=
  coreCandidates s e ++ (if frames then frameCandidates s e else [])

theorem mem_opt {c : Bool} {x y : State} : y ∈ opt c x ↔ c = true ∧ y = x := by
  cases c <;> simp [opt]

theorem mem_optO {c : Bool} {o : Option (Fin 11)} {f : Fin 11 → State} {y : State} :
    y ∈ optO c o f ↔ c = true ∧ ∃ n, o = some n ∧ y = f n := by
  cases c <;> cases o <;> simp [optO]

theorem core_iff (s s' : State) (e : Event) : Core s e s' ↔ s' ∈ coreCandidates s e := by
  constructor
  · intro h
    cases h <;> simp_all [coreCandidates, mem_opt, mem_optO]
  · intro h
    cases e <;>
      simp only [coreCandidates, List.mem_append, mem_opt, mem_optO, List.mem_singleton,
        List.not_mem_nil, or_assoc] at h
    case utter =>
      rcases h with ⟨hg, n, hn, rfl⟩ | ⟨hg, rfl⟩
      · exact .r_9_1 n hg hn
      · exact .r_13_2_2 hg
    case markerLeaves => subst h; exact .r_9_4_leave
    case pass r =>
      cases r <;> simp only [List.mem_singleton, List.not_mem_nil] at h <;> subst h
      · exact .r_9_4_pass_newMarker
      · exact .r_9_4_turnover
    case markerReturns => subst h; exact .fact_markerReturns
    case markerSwitch b =>
      rcases h with rfl | ⟨hg, rfl⟩
      · exact .r_9_4_switch b
      · exact .r_19_3_1 b hg
    case positioning b => subst h; exact .fact_positioning b
    case pivotEstablished =>
      rcases h with ⟨hg, rfl⟩ | ⟨hg, rfl⟩
      · exact .r_8_1_2 hg
      · exact .r_18_2_5_2_resume hg
    case delayWarning => obtain ⟨hg, rfl⟩ := h; exact .r_8_5_2 hg
    case call c res =>
      rcases h with ⟨hg, rfl⟩ | ⟨hg, n, hn, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ |
        ⟨hg, n, hn, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, n, hn, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ |
        ⟨hg, rfl⟩ | ⟨hg, n, hn, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, n, hn, rfl⟩ | ⟨hg, rfl⟩ |
        ⟨hg, n, hn, rfl⟩ | ⟨hg, rfl⟩
      · exact .r_9_5_1 c res hg
      · exact .r_9_5_2 c res n hg hn
      · exact .r_9_5_3 c res hg
      · exact .r_9_5_4 c res hg
      · exact .r_9_5_5 c res n hg hn
      · exact .r_9_5_5_2 c res hg
      · exact .r_19_1_2_timeOut c res n hg hn
      · exact .r_13_4_1_defBreach c res hg
      · exact .r_13_4_1_contested c res hg
      · exact .r_15_9_3_def c res hg
      · exact .r_15_9_3_off c res n hg hn
      · exact .r_15_11_def c res hg
      · exact .r_15_11_off c res n hg hn
      · exact .r_17_6_1_3 c res hg
      · exact .r_18_1_3 c res n hg hn
      · exact .r_18_2_5_2 c res hg
    case check => obtain ⟨hg, rfl⟩ := h; exact .r_10_1 hg
    case timeOut hr sw =>
      rcases h with ⟨hg, n, hn, rfl⟩ | ⟨hg, rfl⟩
      · exact .r_20_3_6 hr sw n hg hn
      · exact .r_20_3_6_switch hr sw hg

theorem frame_iff (s s' : State) (e : Event) : Frame s e s' ↔ s' ∈ frameCandidates s e := by
  constructor
  · intro h
    cases h <;> simp_all [frameCandidates, mem_opt]
  · intro h
    cases e <;> simp only [frameCandidates, mem_opt, List.not_mem_nil] at h
    case pivotEstablished => obtain ⟨hg, rfl⟩ := h; exact .frame_pivot hg
    case delayWarning => obtain ⟨hg, rfl⟩ := h; exact .frame_delayWarning hg
    case check => obtain ⟨hg, rfl⟩ := h; exact .frame_check hg

/-- The relation and the executable candidate list agree exactly, with or without frames. -/
theorem rules_iff (frames : Bool) (s s' : State) (e : Event) :
    Rules frames s e s' ↔ s' ∈ candidates frames s e := by
  cases frames <;> simp [Rules, candidates, core_iff, frame_iff]

/-! ## Reachable states -/

/-- Start of play: the pull has landed and the receiving team must establish a pivot
(8.1.2); no count yet; marker in range, defence legal (these facts change by events). -/
def start : State :=
  { phase := .awaitingPivot, count := .restartAt 1, paused := false,
    markerInRange := true, defenceLegal := true, delayWarned := false }

inductive Reachable (frames : Bool) : State → Prop
  | start : Reachable frames start
  | step {s s' : State} {e : Event} : Reachable frames s → Rules frames s e s' → Reachable frames s'

/-- The frame defaults are self-loops, so they never change which states are reachable. -/
theorem reachable_frames_iff (s : State) : Reachable true s ↔ Reachable false s := by
  constructor
  · intro h
    induction h with
    | start => exact .start
    | step _ hr ih =>
      rcases hr with hc | ⟨_, hf⟩
      · exact .step ih (Or.inl hc)
      · rw [hf.eq]; exact ih
  · intro h
    induction h with
    | start => exact .start
    | step _ hr ih =>
      rcases hr with hc | ⟨h, _⟩
      · exact .step ih (Or.inl hc)
      · cases h

/-- Follow a path, taking the first candidate at each step. -/
def runPath (frames : Bool) : State → List Event → Option State
  | s, [] => some s
  | s, e :: es =>
    match candidates frames s e with
    | s' :: _ => runPath frames s' es
    | [] => none

theorem reachable_of_run {frames : Bool} {s t : State} {es : List Event}
    (hs : Reachable frames s) (h : runPath frames s es = some t) : Reachable frames t := by
  induction es generalizing s with
  | nil => simp only [runPath, Option.some.injEq] at h; subst h; exact hs
  | cons e es ih =>
    simp only [runPath] at h
    split at h
    · rename_i s' rest hc
      have hmem : s' ∈ candidates frames s e := by rw [hc]; exact List.mem_cons_self
      exact ih (.step hs ((rules_iff frames s s' e).2 hmem)) h
    · exact absurd h (by simp)

theorem reachable_path {frames : Bool} {t : State} (es : List Event)
    (h : runPath frames start es = some t) : Reachable frames t :=
  reachable_of_run .start h

/-! ## The key theorems, restricted to reachable states -/

def Total (frames : Bool) : Prop :=
  ∀ s, Reachable frames s → ∀ e, ∃ s', Rules frames s e s'

def Deterministic (frames : Bool) : Prop :=
  ∀ s, Reachable frames s → ∀ e s₁ s₂, Rules frames s e s₁ → Rules frames s e s₂ → s₁ = s₂

/-- No successor state. -/
def NoSuccessor (frames : Bool) (s : State) (e : Event) : Prop := ∀ s', ¬ Rules frames s e s'

theorem noSuccessor_of_nil {frames : Bool} {s : State} {e : Event}
    (h : candidates frames s e = []) : NoSuccessor frames s e := by
  intro s' hr
  rw [rules_iff, h] at hr
  exact List.not_mem_nil hr

/-! ## Witnesses: one minimal, *reachable* counterexample per gap

Each witness state is proved reachable from `start` by an explicit path. `scripts/Search.lean`
checks exhaustively (BFS over all reachable states, frames on and off) that every failure
belongs to one of these families. Sections follow GAPS.md. -/

/-- Live play with the given count, everything else as at the start. -/
def sLive (c : StallCount) : State := { start with phase := .live, count := c }

/-- The receiving team establishes a pivot, then the marker says `n` numbers. -/
def counted (n : Nat) : List Event := .pivotEstablished :: List.replicate n .utter

theorem Reachable.anyFrames {s : State} (h : Reachable false s) (frames : Bool) :
    Reachable frames s := by
  cases frames
  · exact h
  · exact (reachable_frames_iff s).2 h

theorem Core.toRules {s s' : State} {e : Event} (h : Core s e s') (frames : Bool) :
    Rules frames s e s' := Or.inl h

theorem reach_s0 : Reachable false (sLive (.restartAt 1)) := reachable_path (counted 0) (by decide)
theorem reach_s1 : Reachable false (sLive (.uttered 1)) := reachable_path (counted 1) (by decide)
theorem reach_s5 : Reachable false (sLive (.uttered 5)) := reachable_path (counted 5) (by decide)
theorem reach_s7 : Reachable false (sLive (.uttered 7)) := reachable_path (counted 7) (by decide)

/-- After "ten": the stall-out has stopped play (13.2.2). -/
def sTen : State := { start with phase := .stopped, count := .uttered 10 }
theorem reach_ten : Reachable false sTen := reachable_path (counted 10) (by decide)

/-! ### Real conflicts and ambiguous wording: two (or three) rules or readings disagree -/

/-- At "five" the marker is injured (not by an opponent) and play stops; the injury is a
"Call" (Definitions), so 9.5.5 sets the restart to "six". -/
def sInjured : State := stopAt (sLive (.uttered 5)) 6
theorem reach_injured : Reachable false sInjured :=
  reachable_path (counted 5 ++ [.call (.injury .defence false) .accepted]) (by decide)

-- GAP-006 (three-way): the injured marker is then substituted. 9.4 restarts at "one";
-- 19.3.1 has the substitute take on "the stall count" (here: the "six" 9.5.5 set). The third
-- reading, 19.3.1 freezing the count at the "five" reached before the stoppage (overriding
-- 9.5.5), is not a separate constructor: in the model 9.5.5 has already applied.
theorem gap006_substitute_marker (frames : Bool) :
    Rules frames sInjured (.markerSwitch true) { sInjured with count := .restartAt 1 } ∧
    Rules frames sInjured (.markerSwitch true) sInjured ∧
    { sInjured with count := .restartAt 1 } ≠ sInjured :=
  ⟨(Core.r_9_4_switch true).toRules frames, (Core.r_19_3_1 true rfl).toRules frames, by decide⟩

-- GAP-007: the marker reaches "ten" (stall-out, play stops); the thrower says the count was
-- too fast to call: 13.4.1 allows "Stalling one" (9.5.1) or "Stalling eight" (9.5.3).
theorem gap007_either (frames : Bool) :
    Rules frames sTen (.call (.stallOut true) .contested) (stopAt sTen 1) ∧
    Rules frames sTen (.call (.stallOut true) .contested) (stopAt sTen 8) ∧
    stopAt sTen 1 ≠ stopAt sTen 8 :=
  ⟨(Core.r_13_4_1_defBreach _ _ rfl).toRules frames,
    (Core.r_13_4_1_contested _ _ rfl).toRules frames, by decide⟩

/-- At "seven" an offensive foul is contested (restart at six, 9.5.5); after the check the
marker says "six". -/
def pathCheckViolation : List Event :=
  counted 7 ++ [.call (.foul .offence) .contested, .check, .utter]
theorem reach_s6_after_restart : Reachable false (sLive (.uttered 6)) :=
  reachable_path pathCheckViolation (by decide)

-- GAP-010: ... then the defence calls a check violation (an offensive player moved before the
-- check, 10.7.3), accepted: 9.5.2 gives "seven", 9.5.5.2 keeps the count as it was.
theorem gap010_check_violation (frames : Bool) :
    Rules frames (sLive (.uttered 6)) (.call (.checkViolation .offence) .accepted)
      (stopAt (sLive (.uttered 6)) 7) ∧
    Rules frames (sLive (.uttered 6)) (.call (.checkViolation .offence) .accepted)
      { sLive (.uttered 6) with phase := .stopped } ∧
    stopAt (sLive (.uttered 6)) 7 ≠ { sLive (.uttered 6) with phase := .stopped } :=
  ⟨(Core.r_9_5_2 _ _ 7 rfl rfl).toRules frames, (Core.r_9_5_5_2 _ _ rfl).toRules frames,
    by decide⟩

-- GAP-011: the thrower released at "five"; a receiver and their defender call fouls on each
-- other, both accepted (offsetting fouls, 17.9.1), disc back to the thrower: 9.5.1 gives
-- "one", 9.5.2 gives "six". (The pass in flight is not modelled; `s5` is the thrower's count.)
theorem gap011_offsetting (frames : Bool) :
    Rules frames (sLive (.uttered 5)) (.call .offsettingFouls .accepted)
      (stopAt (sLive (.uttered 5)) 1) ∧
    Rules frames (sLive (.uttered 5)) (.call .offsettingFouls .accepted)
      (stopAt (sLive (.uttered 5)) 6) ∧
    stopAt (sLive (.uttered 5)) 1 ≠ stopAt (sLive (.uttered 5)) 6 :=
  ⟨(Core.r_9_5_1 _ _ rfl).toRules frames, (Core.r_9_5_2 _ _ 6 rfl rfl).toRules frames,
    by decide⟩

-- GAP-012 (ambiguous wording): at "seven", an offensive player is injured (not by an
-- opponent) and charges a time-out (19.1.2). If that is a 20.3 time-out, 20.3.6 gives "eight";
-- as an injury call, 9.5.5 gives "six". The model encodes both readings, taking no side.
theorem gap012_injury_timeout (frames : Bool) :
    Rules frames (sLive (.uttered 7)) (.call (.injury .offence true) .accepted)
      (stopAt (sLive (.uttered 7)) 6) ∧
    Rules frames (sLive (.uttered 7)) (.call (.injury .offence true) .accepted)
      (stopAt (sLive (.uttered 7)) 8) ∧
    stopAt (sLive (.uttered 7)) 6 ≠ stopAt (sLive (.uttered 7)) 8 :=
  ⟨(Core.r_9_5_5 _ _ 6 rfl rfl).toRules frames,
    (Core.r_19_1_2_timeOut _ _ 8 rfl rfl).toRules frames, by decide⟩

/-! ### Missing cases: the text gives no answer -/

-- GAP-003: pivot established, marker has not said "one" yet, accepted offensive foul:
-- 9.6.1's x does not exist.
theorem gap003_no_x (frames : Bool) :
    NoSuccessor frames (sLive (.restartAt 1)) (.call (.foul .offence) .accepted) := by
  cases frames <;> exact noSuccessor_of_nil (by decide)

-- GAP-008: marker has said "one"; accepted straddle: 18.1.3 says resume at "zero".
theorem gap008_zero :
    Core (sLive (.uttered 1)) (.call (.marking .straddle) .accepted)
      { sLive (.uttered 1) with count := .restartAt 0 } :=
  .r_18_1_3 _ _ 0 rfl rfl
-- GAP-008: marker has said nothing yet; accepted straddle: "minus one" of nothing.
theorem gap008_nothing (frames : Bool) :
    NoSuccessor frames (sLive (.restartAt 1)) (.call (.marking .straddle) .accepted) := by
  cases frames <;> exact noSuccessor_of_nil (by decide)

-- GAP-009: at "five", the thrower calls a time-out with none remaining (20.4).
theorem gap009_no_timeouts (frames : Bool) :
    NoSuccessor frames (sLive (.uttered 5)) (.timeOut false false) := by
  cases frames <;> exact noSuccessor_of_nil (by decide)

-- GAP-005: at "five", the defence calls travel and then retracts it (15.11); no pass was
-- completed, so 18.1.2.1 does not apply (and it covers marking infractions only).
theorem gap005_retracted_travel (frames : Bool) :
    NoSuccessor frames (sLive (.uttered 5)) (.call .travel .retracted) := by
  cases frames <;> exact noSuccessor_of_nil (by decide)

/-! ### Unstated assumption -/

-- GAP-002: at "five", a completed pass, and the same defender marks the new thrower:
-- no rule restarts the count.
theorem gap002_same_marker (frames : Bool) :
    NoSuccessor frames (sLive (.uttered 5)) (.pass .completeSameMarker) := by
  cases frames <;> exact noSuccessor_of_nil (by decide)
-- By contrast, after a turnover 9.4 does restart the count (the marker must change).
theorem turnover_restarts :
    Core (sLive (.uttered 5)) (.pass .incomplete)
      { sLive (.uttered 5) with phase := .awaitingPivot, count := .restartAt 1 } :=
  .r_9_4_turnover

/-! ### Observations (not counted as gaps) -/

-- GAP-001: the marker leaves the 3 m radius and keeps counting (9.3.2): the model has no
-- resulting state; the rules treat the uttered number as the count and give the thrower a
-- fast-count call.
theorem reach_out_of_range :
    Reachable false { sLive (.restartAt 1) with markerInRange := false } :=
  reachable_path [.pivotEstablished, .markerLeaves] (by decide)
theorem gap001_illegal_count (frames : Bool) :
    NoSuccessor frames { sLive (.restartAt 1) with markerInRange := false } .utter := by
  cases frames <;> exact noSuccessor_of_nil (by decide)

-- GAP-004: with a pick no longer encoded as anyone's breach, the accepted-pick conflict is
-- gone. What remains: a pick that is retracted (15.11 → as if the caller's team breached,
-- "one") vs 9.5.5 "including pick" ("six"); similarly for 9.5.4 and 15.9.3.
theorem gap004_retracted_pick (frames : Bool) :
    Rules frames (sLive (.uttered 7)) (.call (.pick .offence) .retracted)
      (stopAt (sLive (.uttered 7)) 1) ∧
    Rules frames (sLive (.uttered 7)) (.call (.pick .offence) .retracted)
      (stopAt (sLive (.uttered 7)) 6) ∧
    stopAt (sLive (.uttered 7)) 1 ≠ stopAt (sLive (.uttered 7)) 6 :=
  ⟨(Core.r_15_11_def _ _ rfl).toRules frames, (Core.r_9_5_5 _ _ 6 rfl rfl).toRules frames,
    by decide⟩

/-! ### Modelling artefacts -/

-- Counting after "ten": reachable only by restarting play with a check after "ten" WITHOUT
-- any stall-out call, which 13.3 forbids ("they must make the appropriate call
-- immediately"); calls and checks are independent inputs in the model.
theorem art_after_ten_reach : Reachable false (sLive (.uttered 10)) :=
  reachable_path (counted 10 ++ [.check]) (by decide)
theorem art_after_ten (frames : Bool) : NoSuccessor frames (sLive (.uttered 10)) .utter := by
  cases frames <;> exact noSuccessor_of_nil (by decide)

-- Retracting offsetting fouls: offsetting fouls are two calls, the model has one event, so a
-- retraction (of one of them) has no single caller for 15.11 / 15.9.3.
theorem art_offsetting_retracted (frames : Bool) :
    NoSuccessor frames (sLive (.uttered 5)) (.call .offsettingFouls .retracted) := by
  cases frames <;> exact noSuccessor_of_nil (by decide)

/-! ### What the frame defaults cover up

Without frames these reachable situations have no successor; with frames they are no-ops.
None of them is a gap or observation above. -/

theorem frame_covers_check :
    NoSuccessor false (sLive (.restartAt 1)) .check ∧
    Rules true (sLive (.restartAt 1)) .check (sLive (.restartAt 1)) :=
  ⟨noSuccessor_of_nil (by decide), Or.inr ⟨rfl, .frame_check rfl⟩⟩
theorem frame_covers_pivot :
    NoSuccessor false (sLive (.restartAt 1)) .pivotEstablished ∧
    Rules true (sLive (.restartAt 1)) .pivotEstablished (sLive (.restartAt 1)) :=
  ⟨noSuccessor_of_nil (by decide), Or.inr ⟨rfl, .frame_pivot rfl⟩⟩
theorem frame_covers_delayWarning :
    NoSuccessor false (sLive (.restartAt 1)) .delayWarning ∧
    Rules true (sLive (.restartAt 1)) .delayWarning (sLive (.restartAt 1)) :=
  ⟨noSuccessor_of_nil (by decide), Or.inr ⟨rfl, .frame_delayWarning rfl⟩⟩

/-! ### The key theorems fail on reachable states, with or without frames -/

theorem not_total (frames : Bool) : ¬ Total frames := fun h =>
  let ⟨_, hr⟩ := h _ (reach_s5.anyFrames frames) (.pass .completeSameMarker)
  gap002_same_marker frames _ hr

theorem not_deterministic (frames : Bool) : ¬ Deterministic frames := fun h =>
  let w := gap006_substitute_marker frames
  w.2.2 (h _ (reach_injured.anyFrames frames) _ _ _ w.1 w.2.1)


end UltimateLEAN
