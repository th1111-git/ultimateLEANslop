# QUESTIONS

Interpretive or design decisions not covered by PLAN.md §8. Nothing here has been chosen;
each lists the options. Answers go into PLAN.md §8 once decided.

## P1 (Calls), raised at Step A (`proposals/P1-stepA.md`)

### Blocking (interpretive, change types)

**QP1-1. Is "contested" an outcome, or the start of a discussion?**
- Text treating it as an outcome: 9.5.3 "After a contested stall-out the stall count restarts
  at “Stalling eight (8)”"; 17.2.2 "If the foul is contested, the disc is returned to the
  thrower"; 17.5.3 "If the force-out foul is contested, the disc is returned to the thrower if
  ..."; 18.1.2.1 "a contested or retracted marking infraction must be treated as a violation".
- Text treating it as opening a discussion: 13.3 "If the opposition disagrees they may call
  "contest" and play must stop. If, after discussion, players cannot agree ... the disc must be
  returned to the last non-disputed thrower"; 1.12 "If after discussion players cannot agree";
  10.1 "The check may only be delayed for the discussion of a call."
- Affects: whether the call slot has a `contested` status, which responses may follow a contest,
  and whether the check may follow a contest directly.
- Options: (a) contest is final: it resolves the call (slot cleared), and 1.12 / 13.3
  "cannot agree" apply only to calls not yet contested; (b) contest opens a discussion: the call
  stays open as `contested` and needs a second response (accept / retract / noEffect /
  cannotAgree / incorrect) before the check; (c) both: the contest emits a `contested` outcome
  (so 9.5.3 / 17.2.2 can fire) and leaves the call `contested`; a later discussion response is
  optional, and the check may follow either way. (c) is closest to transcribing both groups of
  text, but it lets two remedies apply in sequence (e.g. 17.2.2's "returned to the thrower",
  then 1.12's "last non-disputed thrower", who may be the previous thrower).

**QP1-2. Does 16.2.4.1's "the play stands" close the call?**
- 16.2.4.1: "If the team that called the foul or violation gains or retains possession as a
  result of the pass, the play stands. Play can continue without a stoppage if the player who
  made the foul or violation call makes a “Play on” call". Decision Q4 makes acceptance an
  explicit response, and nothing here says the call is accepted, withdrawn or void.
- Affects: whether the slot is cleared at 16.2.4.1. With one slot (Q5), an open call blocks
  every later call until it is answered.
- Options: (a) 16.2.4.1 closes the call (slot cleared, no response needed); (b) the call stays
  open and still needs a response (accept / contest / retract / ...), play continuing meanwhile;
  (c) the call closes only on "Play on"; without play-on it stays open into the stoppage.

**QP1-3. What happens when no "Play on" is called after 16.2.4.1?**
- The text says only that play "can continue without a stoppage if" the caller calls "Play on"
  "as soon as possible". It never states that play stops otherwise.
- Under decision Q8, "as soon as possible" elapsing is an input event
  (`limitExceeded playOnWindow`).
- Options: (a) transcribe only what is stated: no clause for the elapsed window; the case is a
  candidate missing case (A3), and the event has no Core coverage (a D2 finding); (b) read the
  "if" as "only if": the elapsed window stops play (a constructor `r_16_2_4_1_noPlayOn`, logged
  as an interpretive reading); (c) play stops at 16.2.4.1 already, and "Play on" un-stops it.

### Confirmations (literal encoding proposed; please confirm or overrule)

**QP1-4. 16.2.1 timing.** A foul is called against the thrower, who then attempts a pass. The
proposal transcribes 16.1 literally (play stops at the call) and 16.2.1 on the later `pass`
event (play continues), so dead play (8.1.3) holds in between and will meet 8.3 ("The thrower
may not transfer possession of the disc during dead play") in P3. Alternative: a "stop pending"
status between the call and the thrower's next action; this status is not in the text.

### Design (non-blocking for P1)

**QP1-5. Reporting the per-event alphabet for physical events.** `pass`,
`possessionEstablished` and `pickUp` are in Calls' alphabet (16.2.1, 16.2.4), but Calls has
clauses for them only while a call is pending. In `alphabet` mode every ordinary pass is then a
Calls "no result". Options: (a) keep P0's per-event alphabet and report these as one class
("physical event, no Calls situation; covered by the situational frame"), never as gaps;
(b) amend P0 with a state-dependent scope predicate (changes `Framework.lean`, needs approval);
(c) split the events. Proposal assumes (a) unless told otherwise.

**QP1-6. Who transcribes kind-specific stop/continue sentences?** Calls owns the play-stop
status (PLAN §2.3), so 18.1.2, 18.1.4, 18.2.6, 18.2.8, 17.6.1.3, 7.5.2, 19.1.6, 19.2.1, 20.3 and
20.4 can only change it through Calls constructors, which need the call kind that PLAN gives to
Infractions. Options: (a) at P5–P7, add those sentences as Calls-owned shared constructors (†)
and move the kind (or a stop-relevant projection of it) into the Calls slot; (b) make the stop
status a disjunction of per-module flags, like `dead` (PLAN §2.2); (c) give the event the
stop-relevant kind directly. Not needed for P1; needed before P5.
