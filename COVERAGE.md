# COVERAGE

Every numbered clause of `refs/WFDF-Rules-of-Ultimate-2025-2028.pdf` (368 clauses), mapped
per DECISION_POLICY.md S1 to exactly one category:

- **TRANSITION**: a Lean constructor (target = its fully-qualified name);
- **TYPE/CONST**: a Lean type, field or constant;
- **INPUT**: a judgment encoded as an event parameter (target = the event constructor);
- **META**: used by the precedence / frames machinery (target = the definition);
- **EXCLUDED**: last resort, with a one-line justification in the note;
- **UNMAPPED**: not yet accounted for (allowed until P10; `scripts/coverage.sh --strict`
  rejects it).

Targets are fully-qualified Lean names, comma-separated when a clause needs several;
`scripts/coverage.sh` checks that each one exists in the build. Rows whose first cell is not
a rule number (`Intro`, `Def:<term>`, `Appendices`) are optional extras.

**Out of scope (S7).** The appendices referred to in the Introduction and the Legal License
are not in `refs/`; their rules are not covered here.

| Rule | Category | Target | Note |
|---|---|---|---|
| 1.1 | UNMAPPED | | |
| 1.2 | UNMAPPED | | |
| 1.2.1 | UNMAPPED | | |
| 1.3 | UNMAPPED | | |
| 1.3.1 | UNMAPPED | | |
| 1.3.2 | UNMAPPED | | |
| 1.3.3 | UNMAPPED | | |
| 1.3.4 | UNMAPPED | | |
| 1.3.5 | UNMAPPED | | |
| 1.3.6 | UNMAPPED | | |
| 1.3.7 | UNMAPPED | | |
| 1.3.8 | UNMAPPED | | |
| 1.3.9 | UNMAPPED | | |
| 1.3.10 | INPUT | `UltimateLEAN.Play.Event.call` | whether a call is made is the caller's judgment |
| 1.4 | UNMAPPED | | |
| 1.5 | UNMAPPED | | |
| 1.5.1 | UNMAPPED | | |
| 1.5.2 | UNMAPPED | | |
| 1.5.3 | UNMAPPED | | |
| 1.5.4 | UNMAPPED | | |
| 1.5.5 | UNMAPPED | | |
| 1.6 | UNMAPPED | | |
| 1.6.1 | UNMAPPED | | |
| 1.6.2 | UNMAPPED | | |
| 1.6.3 | UNMAPPED | | |
| 1.6.4 | UNMAPPED | | |
| 1.6.5 | UNMAPPED | | |
| 1.6.6 | UNMAPPED | | |
| 1.6.7 | UNMAPPED | | |
| 1.7 | UNMAPPED | | |
| 1.7.1 | UNMAPPED | | |
| 1.7.2 | UNMAPPED | | |
| 1.7.3 | UNMAPPED | | |
| 1.7.4 | INPUT | `UltimateLEAN.Play.Event.call` | call type `spirit`; stop via `Core.r_16_1_attempt`; missing procedure A25; P6: Stoppages has no clause (no procedure, S5) |
| 1.8 | UNMAPPED | | |
| 1.9 | UNMAPPED | | |
| 1.10 | INPUT | `UltimateLEAN.Play.Event.respond` | who discusses; responses carry no responder |
| 1.10.1 | INPUT | `UltimateLEAN.Play.Event.respond` | informing a team-mate precedes `retract` / `accept` |
| 1.10.2 | INPUT | `UltimateLEAN.Play.Event.respond` | who may take part in the discussion |
| 1.11 | INPUT | `UltimateLEAN.Play.Event.call`, `UltimateLEAN.Play.Event.respond` | players make and resolve all calls |
| 1.12 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_1_12`, `UltimateLEAN.Play.Possession.Core.r_1_12_disc` | possession half: Possession |
| 1.12.1 | INPUT | `UltimateLEAN.Play.Event.respond` | folded into `cannotAgree t` |
| 1.12.2 | INPUT | `UltimateLEAN.Play.Event.respond` | folded into `cannotAgree t` |
| 2.1 | TYPE/CONST | `UltimateLEAN.Play.AbsZone`, `UltimateLEAN.Play.Field.fieldLength`, `UltimateLEAN.Play.Field.fieldWidth`, `UltimateLEAN.Play.Field.endZoneDepth`, `UltimateLEAN.Play.Field.centralLength` | figure dimensions read from the rendered page; `Field.dims_consistent` |
| 2.2 | TYPE/CONST | `UltimateLEAN.Play.Field.PerimeterLine`, `UltimateLEAN.Play.Field.perimeterLineCount` |  |
| 2.3 | TYPE/CONST | `UltimateLEAN.Play.AbsZone.out` |  |
| 2.4 | TYPE/CONST | `UltimateLEAN.Play.Zone.central` | goal line in the central zone |
| 2.5 | TYPE/CONST | `UltimateLEAN.Play.Field.PivotLoc.brick`, `UltimateLEAN.Play.Field.brickDistance`, `UltimateLEAN.Play.Field.brickLineLength` |  |
| 2.6 | TYPE/CONST | `UltimateLEAN.Play.Field.coneCount` |  |
| 2.7 | UNMAPPED | | |
| 3.1 | UNMAPPED | | |
| 3.2 | UNMAPPED | | |
| 3.3 | UNMAPPED | | |
| 3.4 | UNMAPPED | | |
| 4.1 | META | `UltimateLEAN.Play.P5.pointOver` | point end = `UltimateLEAN.Play.Field.Score.Slice.goal`; read by `AfterGoal` and `newPointDue`; "a game consists of points" P9 (partial) |
| 4.2 | UNMAPPED | | |
| 4.3 | UNMAPPED | | |
| 4.4 | TYPE/CONST | `UltimateLEAN.Play.P5.start` | first point of the first half (the global start); second half P9 |
| 4.5 | TRANSITION | `UltimateLEAN.Play.Start.Core.r_4_5` | condition via `newPointDue`, whose projection uses the stub `P5.gameGoesOn` (DEC-018, P9) |
| 4.5.1 | TRANSITION | `UltimateLEAN.Play.Start.Core.r_4_5`, `UltimateLEAN.Play.Calls.Core.r_4_5`, `UltimateLEAN.Play.Possession.Core.r_4_5`, `UltimateLEAN.Play.Field.Loc.Core.r_4_5`, `UltimateLEAN.Play.Field.Score.Core.r_4_5`, `UltimateLEAN.Play.Stall.Core.r_4_5` | `P5.newPoint_sync`; event `Event.pointStarts` (DEC-012); K1 |
| 4.5.2 | TYPE/CONST | `UltimateLEAN.Play.P5.defends_after_4_5` | `P5.zones_4_5_2` (relative zones unchanged) |
| 4.5.3 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_4_5`, `UltimateLEAN.Play.Field.Score.Core.r_14_1` | scorer recorded at the goal (DEC-020), `offence := scorer.other`; K2 (superseded) |
| 5.1 | TYPE/CONST | `UltimateLEAN.Play.Teams.maxOnField`, `UltimateLEAN.Play.Teams.minOnField` | S4; unread (Q13) |
| 5.2 | TYPE/CONST | `UltimateLEAN.Play.Teams.Representative` | S4; read by 1.2.1 / 3.1 (P9) |
| 5.3 | TRANSITION | `UltimateLEAN.Play.Start.Core.r_5_3` | K6 |
| 5.4 | UNMAPPED | | |
| 6.1 | TYPE/CONST | `UltimateLEAN.Play.P5.InitialChoice` | pre-game choice = parameter of `start₅` |
| 6.1.1 | TYPE/CONST | `UltimateLEAN.Play.P5.InitialChoice.receiver` |  |
| 6.1.2 | TYPE/CONST | `UltimateLEAN.Play.P5.InitialChoice.receiverDefends` | absolute shadow only (Q6) |
| 6.2 | TYPE/CONST | `UltimateLEAN.Play.P5.InitialChoice` |  |
| 6.3 | UNMAPPED | | |
| 6.4 | UNMAPPED | | |
| 7.1 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_7_1` |  |
| 7.1.1 | INPUT | `UltimateLEAN.Play.Event.limitExceeded` | `LimitKind.pullPrep`; uncovered (K4) |
| 7.2 | TRANSITION | `UltimateLEAN.Play.Start.Core.r_7_2_signal`, `UltimateLEAN.Play.Start.Core.r_7_2_pull` | K3 |
| 7.3 | INPUT | `UltimateLEAN.Play.Event.call` | `violation falseStart` |
| 7.4 | INPUT | `UltimateLEAN.Play.Event.call` | `violation offside` |
| 7.5 | TYPE/CONST | `UltimateLEAN.Play.Calls.entitled` | with `Start.Slice.offTouched`; A22 class; K7, K16 |
| 7.5.1 | TRANSITION | `UltimateLEAN.Play.Start.Core.r_7_5_1_res`, `UltimateLEAN.Play.Start.Core.r_7_5_1_pivot`, `UltimateLEAN.Play.Start.Core.r_7_5_1_restart`, `UltimateLEAN.Play.Stall.Core.r_7_5_1`, `UltimateLEAN.Play.Stall.Core.r_7_5_1_check` | QP1-1; DEC-017; `fs_sync` (DEC-014); K8, K9 |
| 7.5.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_7_5_2_ground`, `UltimateLEAN.Play.Field.Loc.Core.r_7_5_2_brick` | stop at the call is `Core.r_16_1_call`; the brick restart is FieldLoc's (P5) |
| 7.6 | TYPE/CONST | `UltimateLEAN.Play.Start.lineupBinds` |  |
| 7.7 | TYPE/CONST | `UltimateLEAN.Play.Start.breach_7_7` | no consequence (K12) |
| 7.8 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_7_8` | DEC-016 (R-a); R-b removed by DEC-025; K15 = GAP-021 |
| 7.9 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_7_9` | F6 |
| 7.10 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_7_10`, `UltimateLEAN.Play.Possession.Core.r_7_10_land` | F6, F10; possession half DEC-015 (K14) |
| 7.11 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_7_11` | F10 |
| 7.11.1 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_7_11_1` |  |
| 7.12 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_7_12_options`, `UltimateLEAN.Play.Field.Loc.Core.r_7_12_signal`, `UltimateLEAN.Play.Field.Loc.Core.r_7_12_open`, `UltimateLEAN.Play.Field.Loc.Core.r_7_12_closed`, `UltimateLEAN.Play.Possession.Core.r_7_12_land` | F7; possession half `Possession.Core.r_7_12_land` (DEC-015) |
| 8.1 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_8_1`, `UltimateLEAN.Play.dead` | "no turnover is possible" (P3); disjunction of the 8.1.x definitions |
| 8.1.1 | TYPE/CONST | `UltimateLEAN.Play.dead_8_1_1` | disc not in play; source `Possession.Slice.disc = notInPlay`, entered by `Possession.Core.r_4_5` / `start₅`, left by `Possession.Core.r_7_1` |
| 8.1.2 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_8_1_2_end`, `UltimateLEAN.Play.Possession.Core.r_8_1_2_wrongLocation`, `UltimateLEAN.Play.dead_8_1_2`, `UltimateLEAN.Play.Possession.Core.r_8_1_2_noCarry_pickUp`, `UltimateLEAN.Play.Possession.Core.r_8_1_2_noCarry_catch` | source `Possession.Slice.pivotReq` (P3); B20; B6 reading I2 (P4) |
| 8.1.3 | TRANSITION | `UltimateLEAN.Play.dead_8_1_3`, `UltimateLEAN.Play.Possession.Core.r_8_1_3_checkIn` | Calls status + other stoppage; "other stoppage" includes `Possession.Slice.checkRequired`; P6: and Stoppages `phase ∈ {running, after, stopped20_4}` |
| 8.1.4 | TYPE/CONST | `UltimateLEAN.Play.dead_8_1_4` | disc on the ground; source `Possession.Slice.disc` (P3) |
| 8.1.5 | META | `UltimateLEAN.Play.Field.QP4_move` | named frame class: movement events during dead play with no consequence; exceptions (13.11.2/13.11.3, 7.3/7.4, 10.2.3, 8.5.3, 9.4) excluded from the class |
| 8.2 | TYPE/CONST | `UltimateLEAN.Play.live` |  |
| 8.3 | TYPE/CONST | `UltimateLEAN.Play.Possession.breach_8_3` | no consequence stated (B12, A1) |
| 8.4 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_8_4` | Def "Where the disc stops" |
| 8.4.1 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_8_4_1`, `UltimateLEAN.Play.Field.Loc.Core.r_8_4_1_unstated` | F8 |
| 8.5 | INPUT | `UltimateLEAN.Play.Event.delayWarning` | breach judgment; window guard of `r_8_5_2_warning` (P3) |
| 8.5.1 | INPUT | `UltimateLEAN.Play.Event.delayWarning` | time limit as a judgment (Q8); `DelayKind.preStall`; the zone is now `Field.Loc.Slice.discZone`, the limit stays a judgment (Q8) |
| 8.5.1.1 | INPUT | `UltimateLEAN.Play.Event.delayWarning` | as 8.5.1 |
| 8.5.1.2 | INPUT | `UltimateLEAN.Play.Event.delayWarning` | as 8.5.1 |
| 8.5.2 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_8_5_2_warning`, `UltimateLEAN.Play.Possession.Core.r_8_5_2_preStall` | violation part: Calls call, remedy P7; B15, B16 |
| 8.5.2.1 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_1`, `UltimateLEAN.Play.Possession.Core.r_8_1_2_end` | guard (`retrievalWarned`, Possession's); "continues to breach" ends at the pivot |
| 8.5.3 | UNMAPPED | | |
| 8.5.4 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_8_5_4` | F9 |
| 9.1 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_1` | interval is J (fast count) |
| 9.2 | UNMAPPED | | |
| 9.3 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_1` | guard `mayCount` |
| 9.3.1 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_1`, `UltimateLEAN.Play.Stall.Core.r_9_1_pivotAfterTurnover` | first disjunct: guard `live`; second disjunct: separate constructor (S13) |
| 9.3.2 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_1`, `UltimateLEAN.Play.Stall.Core.fact_markerReturns` |  |
| 9.3.3 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_1`, `UltimateLEAN.Play.Stall.Core.fact_positioning` |  |
| 9.4 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_4_leave`, `UltimateLEAN.Play.Stall.Core.r_9_4_switch`, `UltimateLEAN.Play.Stall.Core.r_9_4_sub`, `UltimateLEAN.Play.Stall.Core.r_9_4_completion`, `UltimateLEAN.Play.Stall.Core.r_9_4_turnover` |  |
| 9.5 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_5_1`, `UltimateLEAN.Play.Stall.Core.r_9_5_2`, `UltimateLEAN.Play.Stall.Core.r_9_5_3`, `UltimateLEAN.Play.Stall.Core.r_9_5_4`, `UltimateLEAN.Play.Stall.Core.r_9_5_5` | head: "after a stoppage" guard |
| 9.5.1 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_5_1` |  |
| 9.5.2 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_5_2` |  |
| 9.5.3 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_5_3` |  |
| 9.5.4 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_5_4` |  |
| 9.5.5 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_5_5` |  |
| 9.5.5.1 | UNMAPPED | | |
| 9.5.5.2 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_5_5_2` |  |
| 9.6 | TYPE/CONST | `UltimateLEAN.maxN?` | legacy definition reused |
| 9.6.1 | TYPE/CONST | `UltimateLEAN.maxN?`, `UltimateLEAN.Play.Stall.PendingSC.x` | snapshot (E-2) |
| 10.1 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_10_5_discIn`, `UltimateLEAN.Play.Calls.Core.r_10_6_1_1`, `UltimateLEAN.Play.Calls.Core.r_10_6_1_2`, `UltimateLEAN.Play.Calls.Core.r_10_6_2`, `UltimateLEAN.Play.Stop.Core.fact_checkedIn` | plus theorem `Calls.stopped_exits`; P6: "at the completion of a time-out" = Stoppages `phase = after` via `checkPendingElsewhere`; L27, L35 |
| 10.2 | TYPE/CONST | `UltimateLEAN.Play.Calls.restore10_2` |  |
| 10.2.1 | TYPE/CONST | `UltimateLEAN.Play.Calls.restore10_2` |  |
| 10.2.2 | TYPE/CONST | `UltimateLEAN.Play.Calls.restore10_2` |  |
| 10.2.2.1 | TYPE/CONST | `UltimateLEAN.Play.Calls.restore10_2` |  |
| 10.2.2.2 | TYPE/CONST | `UltimateLEAN.Play.Calls.restore10_2` |  |
| 10.2.2.3 | TYPE/CONST | `UltimateLEAN.Play.Calls.restore10_2` |  |
| 10.2.3 | INPUT | `UltimateLEAN.Play.Event.check` | `stationaryPositioned` judgment |
| 10.3 | TRANSITION | `UltimateLEAN.Play.Stop.Core.r_10_3` | P6; event `UltimateLEAN.Play.Event.equipmentFix` (caller role, DEC-036 addendum; ignored outside Calls, `P6.stop_ignores_equipCaller`); in live play Calls' 16.1 attempt (DEC-036); `P6.r_10_3_attempt_disjoint`; L16, L17 (QP6-attempt), L38 |
| 10.4 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_10_4` |  |
| 10.5 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_10_5_warning`, `UltimateLEAN.Play.Calls.Core.r_10_5_discIn` |  |
| 10.6 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_10_6_1_1`, `UltimateLEAN.Play.Calls.Core.r_10_6_1_2`, `UltimateLEAN.Play.Calls.Core.r_10_6_2` |  |
| 10.6.1 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_10_6_1_1`, `UltimateLEAN.Play.Calls.Core.r_10_6_1_2` |  |
| 10.6.1.1 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_10_6_1_1` |  |
| 10.6.1.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_10_6_1_2` |  |
| 10.6.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_10_6_2` |  |
| 10.7 | UNMAPPED | | |
| 10.7.1 | UNMAPPED | | |
| 10.7.2 | UNMAPPED | | |
| 10.7.3 | UNMAPPED | | |
| 10.7.4 | UNMAPPED | | |
| 10.7.5 | UNMAPPED | | |
| 11.1 | TYPE/CONST | `UltimateLEAN.Play.Zone.out` | classification is J of `discOut` |
| 11.2 | INPUT | `UltimateLEAN.Play.Event.discOut`, `UltimateLEAN.Play.Event.possessionEstablished` | defenders always in-bounds; F3, F22 |
| 11.3 | INPUT | `UltimateLEAN.Play.Event.discOut` |  |
| 11.3.1 | INPUT | `UltimateLEAN.Play.Event.discOut`, `UltimateLEAN.Play.Event.possessionEstablished` |  |
| 11.3.2 | INPUT | `UltimateLEAN.Play.Event.possessionEstablished` | `Spot.outside` |
| 11.3.2.1 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_11_3_2_1` | F4, F5 |
| 11.3.3 | INPUT | `UltimateLEAN.Play.Event.discOut` | AF-held: no `discOut` from `held` |
| 11.3.4 | INPUT | `UltimateLEAN.Play.Event.discOut` |  |
| 11.4 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_11_4`, `UltimateLEAN.Play.Possession.Core.r_13_1_3` | DEC-009 |
| 11.4.1 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_1_3`, `UltimateLEAN.Play.Possession.Core.r_11_4` |  |
| 11.4.2 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_11_4` | DEC-010; F21, F22 (provisional DEC-009/010) |
| 11.5 | TYPE/CONST | `UltimateLEAN.Play.Field.discInBounds` | F14; "when play starts" = `Event.pullReleased` |
| 11.6 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_11_6` | status is J of `discOut` |
| 11.7 | INPUT | `UltimateLEAN.Play.Event.discOut` | flight over the out-of-bounds area is not contact |
| 11.8 | TYPE/CONST | `UltimateLEAN.Play.Field.PivotLoc.centralNearestOB` | label (Q7) |
| 11.8.1 | TYPE/CONST | `UltimateLEAN.Play.Field.PivotLoc.centralNearestOB` | as 11.8 |
| 11.8.2 | TYPE/CONST | `UltimateLEAN.Play.Field.PivotLoc.centralNearestOB` | as 11.8; F3 |
| 11.9 | TYPE/CONST | `UltimateLEAN.Play.Field.retrievalRadius`, `UltimateLEAN.Play.Field.nonPlayerMayRetrieve` | F16 |
| 12.1 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_12_1` |  |
| 12.1.1 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_12_1_1` |  |
| 12.2 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_12_2` |  |
| 12.3 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_12_3` | B13 |
| 12.4 | UNMAPPED | | |
| 12.5 | UNMAPPED | | |
| 12.5.1 | UNMAPPED | | |
| 12.6 | UNMAPPED | | |
| 12.6.1 | UNMAPPED | | |
| 12.6.2 | UNMAPPED | | |
| 12.6.3 | UNMAPPED | | |
| 12.7 | UNMAPPED | | |
| 12.7.1 | UNMAPPED | | |
| 12.7.2 | UNMAPPED | | |
| 12.7.3 | UNMAPPED | | |
| 12.8 | UNMAPPED | | |
| 12.9 | UNMAPPED | | |
| 12.10 | UNMAPPED | | |
| 13.1 | TYPE/CONST | `UltimateLEAN.Play.Possession.transfer` | head; cause: `Possession.PosOut.cause` (DEC-011) |
| 13.1.1 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_1_1` | B1, B4 |
| 13.1.1.1 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_1_1_1`, `UltimateLEAN.Play.Possession.Core.r_13_1_1_1_pull` | B5, DEC-001 |
| 13.1.2 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_1_2` | B1 caveat (`interception_dead_typeOnly`) |
| 13.1.3 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_1_3` | B1, B4; a caught disc going out is `Possession.Core.r_11_4` (P4) |
| 13.1.4 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_1_4` | 7.8 (`Possession.Core.r_7_8`) has the same result |
| 13.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_13_2_stop`, `UltimateLEAN.Play.Possession.Core.r_13_2_deferred`, `UltimateLEAN.Play.Possession.Core.r_13_2_accepted` | stoppage: Calls; transfer: Possession (E-P3-2) |
| 13.2.1 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_2_1` | provisional P7; DEC-002 |
| 13.2.2 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_2_2_atTen`, `UltimateLEAN.Play.Possession.Core.r_13_2_2_notAtUtter`, `UltimateLEAN.Play.Possession.Core.r_13_2_2`, `UltimateLEAN.Play.Possession.Core.r_13_2_deferred`, `UltimateLEAN.Play.Possession.Core.r_13_2_accepted` | B3, B11, B21 |
| 13.2.3 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_2_3`, `UltimateLEAN.Play.Possession.Core.r_13_2_deferred`, `UltimateLEAN.Play.Possession.Core.r_13_2_accepted` | B3 |
| 13.2.4 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_2_4`, `UltimateLEAN.Play.Possession.Core.r_13_2_deferred`, `UltimateLEAN.Play.Possession.Core.r_13_2_accepted` | B3 |
| 13.2.5 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_2_5`, `UltimateLEAN.Play.Possession.Core.r_13_2_deferred`, `UltimateLEAN.Play.Possession.Core.r_13_2_accepted` | B3 |
| 13.2.6 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_2_6`, `UltimateLEAN.Play.Possession.Core.r_13_2_deferred`, `UltimateLEAN.Play.Possession.Core.r_13_2_accepted` | B3 |
| 13.2.7 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_2_7`, `UltimateLEAN.Play.Possession.Core.r_13_2_deferred`, `UltimateLEAN.Play.Possession.Core.r_13_2_accepted` | B3 |
| 13.3 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_13_3_call`, `UltimateLEAN.Play.Calls.Core.r_13_3_contest`, `UltimateLEAN.Play.Calls.Core.r_13_3_unresolved`, `UltimateLEAN.Play.Possession.Core.r_1_12_disc` | possession half: Possession |
| 13.4 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_13_4_1_defBreach`, `UltimateLEAN.Play.Stall.Core.r_13_4_1_contested` | head |
| 13.4.1 | TRANSITION | `UltimateLEAN.Play.Stall.Core.fact_claimFastCount`, `UltimateLEAN.Play.Stall.Core.r_13_4_1_defBreach`, `UltimateLEAN.Play.Stall.Core.r_13_4_1_contested` |  |
| 13.4.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_13_4_2` | DEC-005; P1 touch T-C2 |
| 13.4.3 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_4_3_afterContest`, `UltimateLEAN.Play.Possession.Core.r_13_4_3_afterPass` | DEC-005; B22, B23 (provisional) |
| 13.5 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_5` |  |
| 13.5.1 | TYPE/CONST | `UltimateLEAN.Play.Possession.Slice.designated`, `UltimateLEAN.Play.Possession.breach_13_5` | set by `r_13_1_2`; B14 |
| 13.5.2 | TYPE/CONST | `UltimateLEAN.Play.Possession.Slice.designated`, `UltimateLEAN.Play.Possession.breach_13_5` | set by `r_13_2_1`; B14 |
| 13.6 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_6_drop`, `UltimateLEAN.Play.Possession.Core.r_13_6_transfer`, `UltimateLEAN.Play.Possession.Core.r_13_6_pass` | B10 |
| 13.7 | TYPE/CONST | `UltimateLEAN.Play.Field.tlCandidates` | E-P4-7; F1 |
| 13.7.1 | TYPE/CONST | `UltimateLEAN.Play.Field.tl_13_7_1` | F1 |
| 13.7.2 | TYPE/CONST | `UltimateLEAN.Play.Field.tl_13_7_2` | recorded by `Field.Loc.base` |
| 13.7.3 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_13_7_3_call` | F18 |
| 13.7.4 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_13_7_4_call` | zone: `Event.turnoverLocationIn`; F20 |
| 13.7.5 | INPUT | `UltimateLEAN.Play.Event.turnoverLocationIn` | snapshot `Field.Loc.Core.r_13_7_5_call` |
| 13.8 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_13_8` | F3, F4, F24 |
| 13.8.1 | META | `UltimateLEAN.Play.Field.Prec.textual` | 13.8 over 13.9-13.11 |
| 13.9 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_13_9` |  |
| 13.10 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_13_10` |  |
| 13.11 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_13_11` |  |
| 13.11.1 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_13_11_1_stay`, `UltimateLEAN.Play.Field.Loc.Core.r_13_11_1_fake` |  |
| 13.11.2 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_13_11_2` |  |
| 13.11.2.1 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_13_11_2_1` |  |
| 13.11.3 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_13_11_1_stay`, `UltimateLEAN.Play.Field.Loc.Core.r_13_11_1_fake`, `UltimateLEAN.Play.Field.Loc.Core.r_13_11_2`, `UltimateLEAN.Play.Field.Loc.Core.r_13_11_2_1` | irreversibility: the `determined` guards; F15 |
| 13.12 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_12`, `UltimateLEAN.Play.Possession.Core.r_13_12_uncalled`, `UltimateLEAN.Play.Field.Loc.Core.r_13_12_loc` | Q17; B17 (two readings); location: Field (P4) |
| 14.1 | TRANSITION | `UltimateLEAN.Play.Field.Score.Core.r_14_1` | Callahan included (F23) |
| 14.1.1 | INPUT | `UltimateLEAN.Play.Event.possessionEstablished` | `goalContacts` |
| 14.1.2 | TRANSITION | `UltimateLEAN.Play.Field.Score.Core.r_14_1` |  |
| 14.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_14_2_call`, `UltimateLEAN.Play.Calls.Core.r_14_2_contest`, `UltimateLEAN.Play.Calls.Core.r_14_2_retract` | "deemed made when the player established possession" = Score's event (P4); K1 (vs 4.5.1) |
| 14.3 | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_14_3`, `UltimateLEAN.Play.Field.Loc.Core.r_14_3_crossed` | F5, F6; `Field.applies_14_3` |
| 14.4 | TRANSITION | `UltimateLEAN.Play.Field.Score.Core.r_14_1` | the event of the goal; the point ends here (4.1, `P5.pointOver`); the scoring team is recorded (DEC-020) |
| 15.1 | TYPE/CONST | `UltimateLEAN.Play.CallType.foul` | non-minor contact is a judgment |
| 15.1.1 | UNMAPPED | | |
| 15.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_15_2` | category is `CallType.infraction` |
| 15.3 | TYPE/CONST | `UltimateLEAN.Play.CallType.violation` |  |
| 15.4 | TYPE/CONST | `UltimateLEAN.Play.Calls.entitled` | no consequence stated (A22); `entitled` gains `offTouched` (7.5) |
| 15.5 | TYPE/CONST | `UltimateLEAN.Play.Calls.entitled` | `entitled` gains `offTouched` (7.5) |
| 15.5.1 | TYPE/CONST | `UltimateLEAN.Play.Calls.entitled` |  |
| 15.6 | TYPE/CONST | `UltimateLEAN.Play.Calls.entitled` | `entitled` gains `offTouched` (7.5) |
| 15.7 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_15_7` | first sentence's stop is `Core.r_16_1_call` |
| 15.8 | INPUT | `UltimateLEAN.Play.Event.respond` | via `incorrect t` |
| 15.9 | INPUT | `UltimateLEAN.Play.Event.respond` | `incorrect t` |
| 15.9.1 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_15_9_1`, `UltimateLEAN.Play.Possession.Core.r_15_9_1_stands` |  |
| 15.9.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_15_9_2`, `UltimateLEAN.Play.Possession.Core.r_1_12_disc` | possession half: Possession |
| 15.9.3 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_15_9_3_def`, `UltimateLEAN.Play.Stall.Core.r_15_9_3_off` |  |
| 15.10 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_15_10` |  |
| 15.11 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_15_11`, `UltimateLEAN.Play.Stall.Core.r_15_11_def`, `UltimateLEAN.Play.Stall.Core.r_15_11_off` |  |
| 15.12 | UNMAPPED | | |
| 15.13 | EXCLUDED |  | refers to the WFDF Hand Signals, absent from `refs/` (S7); manner of communicating, no state |
| 16.1 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_1_call`, `UltimateLEAN.Play.Calls.Core.r_16_1_attempt`, `UltimateLEAN.Play.Calls.Core.r_16_1_attempt_noCall` | P6 touch (DEC-036, provisional): non-call stop attempts (`timeOut r`, `equipmentFix r`) in live play; classes QP1-noAttempt, QP1-attemptResponse |
| 16.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_2_1`, `UltimateLEAN.Play.Calls.Core.r_16_2_2`, `UltimateLEAN.Play.Calls.Core.r_16_2_3_called`, `UltimateLEAN.Play.Calls.Core.r_16_2_3_occurs` |  |
| 16.2.1 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_2_1` |  |
| 16.2.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_2_2` |  |
| 16.2.3 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_2_3_called`, `UltimateLEAN.Play.Calls.Core.r_16_2_3_occurs` |  |
| 16.2.4 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_2_4_1`, `UltimateLEAN.Play.Calls.Core.r_16_2_4_2`, `UltimateLEAN.Play.Calls.Core.r_16_2_4_1_pull`, `UltimateLEAN.Play.Calls.Core.r_16_2_4_2_pull` |  |
| 16.2.4.1 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_2_4_1`, `UltimateLEAN.Play.Calls.Core.r_16_2_4_1_pull`, `UltimateLEAN.Play.Calls.Core.r_16_2_4_1_late`, `UltimateLEAN.Play.Calls.Core.r_16_2_4_1_late_pull`, `UltimateLEAN.Play.Calls.Core.r_16_2_4_1_playOn`, `UltimateLEAN.Play.Possession.Core.r_16_2_4_1_stands` |  |
| 16.2.4.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_2_4_2`, `UltimateLEAN.Play.Calls.Core.r_16_2_4_2_pull`, `UltimateLEAN.Play.Calls.Core.r_16_2_4_2_late`, `UltimateLEAN.Play.Calls.Core.r_16_2_4_2_late_pull` |  |
| 16.2.4.2.1 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_2_4_2_1`, `UltimateLEAN.Play.Possession.Core.r_16_2_4_2_1_current`, `UltimateLEAN.Play.Possession.Core.r_16_2_4_2_1_passer` | B8 (two readings) |
| 16.3 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_3_1`, `UltimateLEAN.Play.Calls.Core.r_16_3_2`, `UltimateLEAN.Play.Possession.Core.r_16_3_stands` | "not superseded" lives in the Calls Textual layer |
| 16.3.1 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_3_1`, `UltimateLEAN.Play.Possession.Core.r_16_3_stands` | `goalScored` projected from `Field.Score.Slice.goal` (P4) |
| 16.3.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_16_3_2`, `UltimateLEAN.Play.Possession.Core.r_16_3_stands` | `goalScored` projected from `Field.Score.Slice.goal` (P4) |
| 17.1 | UNMAPPED | | |
| 17.1.1 | UNMAPPED | | |
| 17.2 | UNMAPPED | | |
| 17.2.1 | UNMAPPED | | |
| 17.2.1.1 | UNMAPPED | | |
| 17.2.2 | UNMAPPED | | |
| 17.3 | UNMAPPED | | |
| 17.3.1 | UNMAPPED | | |
| 17.3.2 | UNMAPPED | | |
| 17.4 | UNMAPPED | | |
| 17.4.1 | UNMAPPED | | |
| 17.5 | UNMAPPED | | |
| 17.5.1 | UNMAPPED | | |
| 17.5.1.1 | UNMAPPED | | |
| 17.5.1.2 | UNMAPPED | | |
| 17.5.2 | UNMAPPED | | |
| 17.5.3 | UNMAPPED | | |
| 17.6 | UNMAPPED | | |
| 17.6.1 | UNMAPPED | | |
| 17.6.1.1 | UNMAPPED | | |
| 17.6.1.2 | UNMAPPED | | |
| 17.6.1.3 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_17_6_1_3`, `UltimateLEAN.Play.Stall.Core.r_17_6_1_3` |  |
| 17.7 | UNMAPPED | | |
| 17.7.1 | UNMAPPED | | |
| 17.7.2 | UNMAPPED | | |
| 17.8 | UNMAPPED | | |
| 17.8.1 | UNMAPPED | | |
| 17.8.1.1 | UNMAPPED | | |
| 17.8.2 | UNMAPPED | | |
| 17.9 | UNMAPPED | | |
| 17.9.1 | UNMAPPED | | |
| 17.9.2 | UNMAPPED | | |
| 17.9.2.1 | UNMAPPED | | |
| 18.1 | UNMAPPED | | |
| 18.1.1 | UNMAPPED | | |
| 18.1.1.1 | UNMAPPED | | |
| 18.1.1.1.1 | UNMAPPED | | |
| 18.1.1.1.2 | UNMAPPED | | |
| 18.1.1.1.3 | UNMAPPED | | |
| 18.1.1.1.4 | UNMAPPED | | |
| 18.1.1.1.5 | UNMAPPED | | |
| 18.1.1.2 | UNMAPPED | | |
| 18.1.1.3 | UNMAPPED | | |
| 18.1.1.4 | UNMAPPED | | |
| 18.1.1.5 | UNMAPPED | | |
| 18.1.1.5.1 | UNMAPPED | | |
| 18.1.1.5.2 | UNMAPPED | | |
| 18.1.1.6 | UNMAPPED | | |
| 18.1.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_18_1_2`, `UltimateLEAN.Play.Calls.Core.r_18_1_2_contactReading` |  |
| 18.1.2.1 | UNMAPPED | | |
| 18.1.3 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_18_1_3` |  |
| 18.1.3.1 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_1` | guard `defenceLegal` (same fact as 9.3.3) |
| 18.1.4 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_18_1_4` |  |
| 18.1.4.1 | INPUT | `UltimateLEAN.Play.Event.call` | `MVGround.notCorrected` |
| 18.1.4.2 | INPUT | `UltimateLEAN.Play.Event.call` | `MVGround.noCount` |
| 18.1.4.3 | INPUT | `UltimateLEAN.Play.Event.call` | `MVGround.egregious` |
| 18.1.4.4 | INPUT | `UltimateLEAN.Play.Event.call` | `MVGround.pattern` |
| 18.1.5 | UNMAPPED | | |
| 18.2 | UNMAPPED | | |
| 18.2.1 | UNMAPPED | | |
| 18.2.1.1 | UNMAPPED | | |
| 18.2.1.1.1 | UNMAPPED | | |
| 18.2.1.1.2 | UNMAPPED | | |
| 18.2.2 | UNMAPPED | | |
| 18.2.3 | UNMAPPED | | |
| 18.2.3.1 | UNMAPPED | | |
| 18.2.4 | UNMAPPED | | |
| 18.2.4.1 | UNMAPPED | | |
| 18.2.4.2 | UNMAPPED | | |
| 18.2.4.3 | UNMAPPED | | |
| 18.2.4.4 | UNMAPPED | | |
| 18.2.4.5 | UNMAPPED | | |
| 18.2.5 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_18_2_5` | 18.2.5.1 and 18.2.5.3 UNMAPPED (P7); 18.2.5.2 mapped in P2 |
| 18.2.5.1 | UNMAPPED | | |
| 18.2.5.2 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_18_2_5_2`, `UltimateLEAN.Play.Stall.Core.r_18_2_5_2_resume` |  |
| 18.2.5.3 | UNMAPPED | | |
| 18.2.6 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_18_2_6` | partial: remedy P7 |
| 18.2.7 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_18_2_7` |  |
| 18.2.8 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_18_2_8` |  |
| 18.3 | UNMAPPED | | |
| 18.3.1 | UNMAPPED | | |
| 18.3.1.1 | UNMAPPED | | |
| 18.3.2 | UNMAPPED | | |
| 18.3.3 | UNMAPPED | | |
| 18.3.3.1 | UNMAPPED | | |
| 19.1 | TYPE/CONST | `UltimateLEAN.Play.CallType.injury` | P6; heading; the cause is a parameter (E-P6-1, DEC-027) |
| 19.1.1 | TRANSITION | `UltimateLEAN.Play.Stop.Core.r_19_1_1` | P6; the caller is the injured player (E-P6-2, DEC-028); L33 (single record) |
| 19.1.2 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_19_1_2_timeOut`, `UltimateLEAN.Play.Stop.Core.r_19_1_2_sub`, `UltimateLEAN.Play.Stop.Core.r_19_1_2_charge`, `UltimateLEAN.Play.Stop.Core.r_19_1_2_chargeTO` | P6: "partial" removed; GAP-012 (two readings), GAP-013 (L6); L5, L7, L30 |
| 19.1.3 | TRANSITION | `UltimateLEAN.Play.Stop.Core.r_19_1_3_stay`, `UltimateLEAN.Play.Stop.Core.r_19_1_3_sub` | P6; L29 |
| 19.1.4 | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_19_1_4` | P6; event `UltimateLEAN.Play.Event.injuryDrop` (E-P6-9, DEC-035 and addendum) |
| 19.1.5 | INPUT | `UltimateLEAN.Play.Event.call` | P6; the deemed call time is the event order (Q8); limitation L26 |
| 19.1.6 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_19_1_6`, `UltimateLEAN.Play.Calls.Core.r_19_1_6_end`, `UltimateLEAN.Play.Stop.Core.r_19_1_6` | P6: "partial" removed; L8, L34 |
| 19.2 | TYPE/CONST | `UltimateLEAN.Play.CallType.technical` | P6; heading |
| 19.2.1 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_19_2_1`, `UltimateLEAN.Play.Stop.Core.fact_technical` | P6: 19.2.1.1 / 19.2.1.2 mapped below |
| 19.2.1.1 | INPUT | `UltimateLEAN.Play.Event.call` | P6; the alert reaches the model as a technical call (Q13) |
| 19.2.1.2 | TRANSITION | `UltimateLEAN.Play.Stop.Core.r_19_2_1_2_limit`, `UltimateLEAN.Play.Stop.Core.r_19_2_1_2_limit_any`, `UltimateLEAN.Play.Stop.Core.r_19_2_1_2_sub`, `UltimateLEAN.Play.Stop.Core.r_19_2_1_2_charge`, `UltimateLEAN.Play.Stop.Core.r_19_2_1_2_chargeTO`, `UltimateLEAN.Play.Stop.Core.r_19_2_1_2_subbed` | P6; `LimitKind.wound`; two readings of the scope (technical only / any stoppage, L12, review round 1); GAP-012 (c); L11 |
| 19.2.2 | INPUT | `UltimateLEAN.Play.Event.call` | P6; a technical by the thrower; the stop is `Calls.Core.r_19_2_1`; L17 |
| 19.2.3 | TRANSITION | `UltimateLEAN.Play.Stop.Core.fact_technical`, `UltimateLEAN.Play.Stop.Core.r_19_2_3_cont` | P6; "in the air" = `isInAir` (E-P6-8, DEC-034); L27 (b) |
| 19.2.3.1 | TRANSITION | `UltimateLEAN.Play.Stop.Core.r_19_2_3_1`, `UltimateLEAN.Play.Possession.Core.r_19_2_3_1` | P6; `tech_sync_1`; L10 |
| 19.2.3.2 | TRANSITION | `UltimateLEAN.Play.Stop.Core.r_19_2_3_2`, `UltimateLEAN.Play.Possession.Core.r_19_2_3_2`, `UltimateLEAN.Play.Possession.Core.r_19_2_3_2_passer` | P6; two readings of "the thrower" (Q3, review round 1); `tech_sync_2`; L39 residual |
| 19.3 | TRANSITION | `UltimateLEAN.Play.Stop.Core.r_19_3`, `UltimateLEAN.Play.Stop.Core.r_19_3_opp`, `UltimateLEAN.Play.Stop.Core.r_19_3_wound` | P6; `Event.substitute` `eq` (E-P6-3, DEC-029); L11, L18, L19, L32 |
| 19.3.1 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_19_3_1`, `UltimateLEAN.Play.P6.sub_roles_19_3_1` | P6: "partial" removed (roles, Q13); GAP-006 |
| 20.1 | INPUT | `UltimateLEAN.Play.Event.timeOut` | P6; the "T" is the event |
| 20.2 | TRANSITION | `UltimateLEAN.Play.Stop.Core.r_20_2`, `UltimateLEAN.Play.Stop.Core.r_20_2_end` | P6; no Core decrement (DEC-026; layer `TOAccounting`); L2, L3, L22, L23, L31 |
| 20.3 | TRANSITION | `UltimateLEAN.Play.Stop.Core.r_20_3`, `UltimateLEAN.Play.Stop.Core.r_20_3_end` | P6; no Core decrement (DEC-026; layer `TOAccounting`); overlaps `r_20_4` at 0 with the disc held (L36: a Core overlap that no layer resolves, only because SpecificText needs full guard inclusion; never headlined); `granted_sync`; L4, L24, L25, L31 |
| 20.3.1 | TYPE/CONST | `UltimateLEAN.Play.Stop.subForbidden_20_3_1` | P6; no consequence (L14) |
| 20.3.2 | META | `UltimateLEAN.Play.P6.restartAtPivot_20_3_2` | P6; no Core transition: carried by FieldLoc's alphabet frame (FieldLoc unchanged across a time-out), so it holds only with frames on |
| 20.3.3 | TYPE/CONST | `UltimateLEAN.Play.Stop.throwerSame_20_3_3` | P6; L13 |
| 20.3.4 | TYPE/CONST | `UltimateLEAN.Play.Stop.order_20_3_4_5` | P6; E-P6-5 (DEC-031) |
| 20.3.5 | TYPE/CONST | `UltimateLEAN.Play.Stop.order_20_3_4_5` | P6; E-P6-5 (DEC-031); L15 |
| 20.3.6 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_20_3_6`, `UltimateLEAN.Play.Stall.Core.r_20_3_6_switch`, `UltimateLEAN.Play.Stop.Core.fact_markerSwitched` | P6: `fact_markerSwitched` is the source of `markerSwitchedInTO` |
| 20.4 | TRANSITION | `UltimateLEAN.Play.Stop.Core.r_20_4` | P6; stop part; "+2" and the stall-out not transcribed (GAP-009, D2); Core overlap with `r_20_3` at 0 (DEC-026, L36); L37 |
| Def:Call | TYPE/CONST | `UltimateLEAN.Play.CallType` | Definitions "Call"; terms list vs 14.2, 19.2.1 (A18); P6: `injury` carries its cause (E-P6-1) |
| Def:Stoppage of play | TYPE/CONST | `UltimateLEAN.Play.Calls.stoppageOfPlayDef` | compared with 10.1 by `Calls.stoppage_lists` (A17); P6: L23 (a 20.2 time-out needs no check) |
| Def:Affect the play | INPUT | `UltimateLEAN.Play.Event.claimAffected`, `UltimateLEAN.Play.Event.respond`, `UltimateLEAN.Play.Event.affectsPlay` | judgment; P6: `affectsPlay` (19.2.3, DEC-032) |
| Def:Spirit Stoppage | INPUT | `UltimateLEAN.Play.Event.call` | call type `spirit`; P6: Stoppages has no clause (S5 hook) |
| Def:Possession of the disc | TRANSITION | `UltimateLEAN.Play.Possession.Core.def_pickUp`, `UltimateLEAN.Play.Possession.Core.r_12_2` | DEC-004 (`awarded`) |
| Def:Pull | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_7_1` | P5 |
| Def:Play | TYPE/CONST | `UltimateLEAN.Play.P5.inPlay` | P5; basis of DEC-019 |
| Def:Thrower | TYPE/CONST | `UltimateLEAN.Play.Possession.throwerTeam` | B9 |
| Def:Throw | TRANSITION | `UltimateLEAN.Play.Possession.Core.def_throw` |  |
| Def:Catch | TRANSITION | `UltimateLEAN.Play.Possession.Core.def_catch_end` |  |
| Def:Interception | TRANSITION | `UltimateLEAN.Play.Possession.Core.r_13_1_2` |  |
| Def:Turnover | TYPE/CONST | `UltimateLEAN.Play.Possession.PosOut.turnover`, `UltimateLEAN.Play.Possession.PosOut.cause` | `transfer_turnover`; B18; cause DEC-011 |
| Def:Pre-stall | TYPE/CONST | `UltimateLEAN.Play.DelayKind.preStall` | B15 |
| Def:Offensive player | TYPE/CONST | `UltimateLEAN.Play.Possession.Slice.offence` | roles relative |
| Def:Defensive player | TYPE/CONST | `UltimateLEAN.Play.Possession.Slice.offence` | roles relative |
| Def:Central zone | TYPE/CONST | `UltimateLEAN.Play.Zone.central` | P4 |
| Def:End zone | TYPE/CONST | `UltimateLEAN.Play.AbsZone.endZone` | P4 |
| Def:Attacking end zone | TYPE/CONST | `UltimateLEAN.Play.Zone.attackEZ` | P4 |
| Def:Defending end zone | TYPE/CONST | `UltimateLEAN.Play.Zone.defendEZ` | P4 |
| Def:Goal line | TYPE/CONST | `UltimateLEAN.Play.Field.PivotLoc.goalLine` | P4 |
| Def:Out-of-bounds (OB) | TYPE/CONST | `UltimateLEAN.Play.Zone.out` | P4 |
| Def:Perimeter lines | TYPE/CONST | `UltimateLEAN.Play.Field.PerimeterLine` | P4 |
| Def:Playing Field | TYPE/CONST | `UltimateLEAN.Play.FieldZone` | P4 |
| Def:Line | INPUT | `UltimateLEAN.Play.Event.discOut` | P4 |
| Def:Ground | INPUT | `UltimateLEAN.Play.Event.discDown` | P4 |
| Def:Pivot Location | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.def_pivotLoc_established` | P4; P6: "after a time-out" = `P6.restartAtPivot_20_3_2` |
| Def:Pivot | TYPE/CONST | `UltimateLEAN.Play.Field.PivotLoc.choice13_11` | P4 |
| Def:Where the disc stops | TRANSITION | `UltimateLEAN.Play.Field.Loc.Core.r_8_4` | P4 |
