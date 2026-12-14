# P6 touch to Calls: non-call stop attempts through 16.1 / 15.9 (DEC-036), design note, revision 2

Status: **accepted with changes (review round 2) and built**. Revision 2 applies B1–B5 and the
DEC-036 addendum (B3, option (a): `equipmentFix (r : Role)`). Every changed verdict is
**provisional, depends on DEC-036** (D5).

DEC-036 (option (a)): a time-out attempt and an "equipment" call are attempts "to stop play in any
way" (16.1: "Whenever a foul or violation call is made, or a player attempts to stop play in any way,
play stops immediately and no turnover is possible (unless in situations specified in 15.9, 16.2, and
16.3)"). Calls transcribes 16.1's stop for them; 15.9 ("After a player initiates a stoppage
incorrectly ...") applies through the existing response `respond (incorrect t)`.

## 1. Types and events

- **`SlotKind.attempt`** (D4 shape, AUTO-DECISION for the type only): a stop attempt that is not a
  call. `isAttempt .attempt = true`; `isFV`, `isFIV`, `isInfraction`, `isTurnover` are `false`. No
  `CallType` value (a time-out is not a "Call", Definitions), no slice field.
- **`Event.equipmentFix (r : Role)`** (DEC-036 addendum, B3 (a)): the caller. Every module other
  than Calls ignores `r` (`P6.stop_ignores_equipCaller`; StartOfPlay, Possession, FieldLoc, Score and
  StallCount have the event outside their alphabets: `P6.equipment_outside_others`). The role does
  not choose between the two readings of "equipment".
- **`CallsView.live : Bool := false`** (B5): projected by the P6 harness as `live (sview g)`, the
  shared 8.2 `Play.live` on StallCount's view of the **pre-state**. No module reads another's
  same-event output through it, so `seq_swap_start_stop` / `seq_swap_stop_start`, `granted_sync`,
  `tech_sync_*` and `newPoint_sync6` are unaffected (they rebuild unchanged). `false` in the P1–P5
  harnesses.

## 2. Alphabet and the clause

`Calls.alphabet` gains `timeOut _` and `equipmentFix _` (`alphabet_iff` restated: the P1 events,
`pointStarts`, and `isAttemptEvent`).

```
| r_16_1_attempt_noCall (he : attemptCaller e = some r) (hl : v.live = true) (hs : s.slot = none) :
    Core .r_16_1_attempt_noCall v s e
      (withCall s .stopped (PendingCall.new .attempt (some (v.teamOf r.side)) false v.disc.throwNow))
      (.made .attempt (some r.side) true)
```

Guard: only what 16.1 says (live play, the slot free). `callerTeam = some team(r)` for both
`timeOut r` and `equipmentFix r` (addendum condition 1). Calls: 54 clauses (appended last, so the
candidate order of every existing path is unchanged).

## 3. How an attempt slot closes (B2)

- **15.9** on `respond (incorrect t)`: `r_15_9_1` / `r_15_9_2` unchanged (they read only the slot's
  caller team).
- **The check-in** (10.1: "Whenever play stops during a point for a foul, violation, contested
  turnover, specified turnover, contested goal, stoppage, discussion, or at the completion of a
  time-out, play must restart as quickly as possible with a check"): the four check-in clauses
  (`r_10_5_discIn`, `r_10_6_1_1`, `r_10_6_1_2`, `r_10_6_2`) admit a pending slot of kind `attempt`
  (`checkSlotOk`), and `checkedIn` clears the slot (unchanged for every other case, where the slot is
  already empty). So a granted time-out restarts as before (`timeOutEnds`, then the check), and a
  refused one (20.4: "before restarting play with a check") restarts at the check.
- **Generic accept and retract do not close it**: `q4_accept` (Q4: acceptance of a call) and
  `r_15_11` (15.11: "If a player making any call ...") now require `kind ≠ attempt`. An `accept` /
  `retract` on an attempt has no Calls result: named class **QP1-attemptResponse** (a response that
  concerns a call, given to a non-call attempt), never gap evidence. `contest` was already restricted
  to fouls, infractions and violations (15.10). 16.3 (`noEffect`, "the event or call") and 1.12
  (`cannotAgree`) still apply.
- Witness: `P6.wAttemptClose`.

## 4. StallCount (B1)

- **9.5.5 does not fire on an attempt** (`g_9_5_5` gains `q.k ≠ attempt`): a time-out is not a
  "Call" (Definitions), which GAP-009 rests on. 9.5's head ("After a stoppage in play") applies with
  no sub-rule: GAP-009's missing case.
- **15.9.3** applies only on `respond (incorrect _)` (its guards already read `res = incorrect`);
  with no StallCount snapshot for a refused attempt it has no result (`wAttemptClose`). D5: any
  witness whose failing step uses 15.9.3 after `equipmentFix r` is provisional and never headlined.

## 5. Overlaps (both outcomes shown, logged; never resolved in a guard)

| Overlap | Both outcomes | Log (re-derived, B1) |
|---|---|---|
| with `ST.r_20_3` (live, disc held, any n) | Calls: play stopped, an attempt slot; Stoppages: the 20.3 time-out begins (StallCount's time-out snapshot) | no double count: 9.5.5 does not apply to the attempt and `accept` does not close it; StallCount restarts by 20.3.6 at `timeOutEnds`, the check-in closes the slot. Remaining interplay: `respond noEffect` during the 75 s gives StallCount's 9.5.4 ("Stalling one") before 20.3.6 at `timeOutEnds` (logged, not resolved) |
| with `ST.r_20_4` (live, none remaining) | both stop play; Calls opens the slot | `gap009_P6_touch`: Stoppages `stopped20_4`, the slot `attempt`; the check-in closes both (20.4 "before restarting play with a check"); StallCount still has no result at the attempt (GAP-009) and none at the check-in. With the disc held, L36 (`r_20_3` too) as before |
| with `ST.r_10_3` | **no overlap**: proved, `P6.r_10_3_attempt_disjoint` (10.3 needs a stoppage open, i.e. dead play; 16.1's clause needs live play) | — |
| with 19.2.2 | no same-step overlap (19.2.2 is a `call technical` event) | reading note (L17 / GAP-028 (b)) |

## 6. Classes (B4)

- **QP1-noAttempt** (Calls, named situational class): exactly `timeOut _` / `equipmentFix _` with play
  not live (`P6.qp1NoAttempt`). Under `alphabet` such a step has no Calls result, so **alphabet-mode
  totality now hides every dead-play time-out step behind this class** (stated in REPORT.md §12).
- Live play with the slot occupied: the existing one-slot class **A21** (Q5, artefact;
  `P6.a21Attempt`).
- **QP6-attempt** (Stoppages, named situational class): no Stoppages result on an attempt that Calls
  handles by 16.1 (`P6.qp6Attempt`).

## 7. Changed verdicts and witnesses (provisional DEC-036)

| Item | Change |
|---|---|
| `wL2` (GAP-015 (d)) | **changes (QP1-noAttempt)**: two module no-results (Calls QP1-noAttempt, Stoppages L2) |
| `wL3` | **changes (QP1-noAttempt)**: no global successor under `alphabet`; one under `full` |
| `wL24` / GAP-009's dead part | **changes (QP1-noAttempt)** (Calls no result under `alphabet`); `r_20_3` alone as before |
| `delta_dead_timeOut` | unchanged (Stoppages / stand-in comparison only; Calls under `full` is the frame) |
| `gap009_P6`, `gap009_P6_n1`, `gap009_P6_air` | same Stoppages / StallCount results; Calls now opens an attempt slot on the step (live play) (`gap009_P6_touch`) |
| `allot_matters`, L36 (`pair_20_3_20_4`, `L36_stands`), `wL25`, `noDecrement_core`, `wL20` / `pFsTO6` | same Stoppages results; the live time-out also opens Calls' attempt slot (in `wL25` and `pFsTO6` the time-out is in dead play: QP1-noAttempt) |
| `wL35` | path shortened: the check-in during the 75 s now closes the attempt slot directly (the old path's foul call finds the slot occupied: A21) |
| `gap013_P6_n1`, `unequal_reach` | no time-out step (charges only): unchanged |
| Theorem-1 family 1 | the time-out is in dead play (pivot required): QP1-noAttempt under `alphabet`; the `full` witnesses rebuild unchanged |
| GAP-023 (a) (`wL37`), (b) (`wL4`), GAP-028 (a) (`wL17_L38`) | **QP6-attempt** (D6 reclassification with this evidence); leftovers pending: the pass in the air when play stops on a time-out attempt (`wL37`) |
| GAP-023 search variant (thrower role, disc loose) | dead play: QP1-noAttempt + Stoppages no result: remains pending |
| P2–P5 harnesses and global searches | `live = false` there: every `timeOut` / `equipmentFix` step is QP1-noAttempt under `alphabet`; the `full` results are unchanged |

## 8. Statements restated

`SlotKind`, `SlotKind.isAttempt`, `CallsView`, `checkedIn`, `checkSlotOk`, `attemptCaller`,
`Clause` / `Clause.all` / `Clause.all_length` (54), `Core`, `fire`, `core_fire` / `fire_core`,
`fire_outside`, `alphabet`, `isAttemptEvent`, `alphabet_iff`, `calls_call_factors`,
`calls_role_factors`, `CallsProps.core_overlap` (no new pair), `CallsWitness.coverage`,
`Stall.g_9_5_5`, `P6.cview`, `P6.new_events_outside` (`equipmentFix` left the list),
COVERAGE rows 16.1, 10.3, REPORT.md §10 (Calls' alphabet).
