# P5 Step A: StartOfPlay and the global start (proposal, no Lean), revision 2

Revision 2 applies the arbiter's DEC-012 … DEC-022 and rules-reviewer round 1 (CHANGES). Map:
E-P5-1 → DEC-012, 2 → DEC-013, 3 → DEC-014, 4 → DEC-015 (D1, not an AUTO-DECISION), 5 → DEC-016 (D1),
6 → DEC-017 (D1), 7 → DEC-018, 8 → DEC-019, 9 → DEC-020 (**overruled**), 10 → DEC-021, 11 → DEC-022.

| # | Change | Where |
|---|---|---|
| 1 | DEC-020: Score's `goal : Bool` becomes `goal : Option Team` (the scoring team, recorded at the goal); `Pos.Core.r_4_5` sets `offence := scorer.other`. K2 retyped as "artefact risk (E-P5-9), superseded by DEC-020"; Step B checks whether `score.goal` survives a 1.12 / 14.2 return (if so, filed under K1) | §0.2, §1.1, §2, §3, §6.2, §9, §10 |
| 2 | DEC-014: `newPoint_sync` is proved; the 7.5.1 restart and snapshot get `fs_sync` theorems, or each mismatch is reported as a finding | §4.2 |
| 3 | DEC-018: `gameGoesOn` appears only in the harness projection of `newPointDue`, never in a Core guard | §0.2, §3.3 |
| 4 | DEC-021: the approved P2 AS-view stays as a named definition; P2 verdicts under both; new no-results / determinism sets on widened views are candidates; P3's G3 violation (B12 / B24) stays a logged finding | §7.3 |
| 5 | DEC-022: projection lemma `tau5_proj3` stated and to be proved | §7.2 |
| 6 | `limitExceeded pullPrep` joins StartOfPlay's alphabet: K4 is a no-result under `alphabet` and a coverage finding | §1.3, §2, §3.5 |
| 7 | `pointStarts` without `newPointDue` is Meaningless in every module that has it in its alphabet (one shared predicate) | §4.1 |
| 8 | New refinement finding: under reading L alone, `start₄`, `posStart` and `Legacy.start` are unreachable by a real pull; `theorem2_*` hold only via K14 reading R; witnesses through `landPrefix` / `oobPrefix` carry "via K14 reading R"; `airPrefix` / `catchPrefix` preferred | §5.2, §6.2 |
| 9 | Failures are re-proved on `Step5`'s candidates at `t`, not on `proj₄ t`; a narrowing "changes" verdict only appends a dated line until D6; new GAP IDs only after refutation labels and the family map | §6.1, §6.2 |
| 10 | K7 (ii): 16.1's parenthetical quoted; a Textual **candidate** row for 7.5's "(7.8 still applies)"; "stands under every layer" dropped | §2, §5.3 |
| 11 | `r_7_8_oob`'s post-slice stated and justified; `r_7_8_disjoint` (no overlap with `r_7_8`); the two readings of 7.8 are never ranked by precedence | §1.3, §5.3 |
| 12 | Provisional marks: K1 (DEC-012, DEC-019), K2 (DEC-012, DEC-020), K8 / K9 (DEC-014), every witness through `pointStarts` (DEC-012), QP5-afterGoal and §4.6 group 2 (DEC-019); K15 (DEC-009). QP5-afterGoal is a decidable predicate. K6 (b) vs 5.1 left to the refuter | §2, §4.6 |

Scope (PLAN.md §2.3 "StartOfPlay", §6 row P5): 4.4, 4.5, 5.3, 6 (inputs), 7, 8.1.1. The Game layer
(4.2, 4.3, 6.3) is P9 (S2) and is not modelled here. P5 also carries these obligations:
- the **global `start`**, and re-witnessing every earlier candidate and GAP witness from it (§6);
- **DEFERRED-001** (refinement theorem 2) and **DEFERRED-003** (firm deadline: items 2 and 5) (§7);
- **F25**: transcribe 7.8 and add a 7.8 vs 11.4 SpecificText row (§1.4, §5.3);
- replacing the stand-in start facts and seeds (`start₂`, `start₃`, `start₄`, `posStart`, `locStart`,
  StallCount's `init` as a "start"), and the `AfterGoal` layer's "masked pending P5" items (§4.6, §8);
- the 7.5 entitlement (P1 §8) and the P4 note on `w_F4_besideAttackEZ` (§9).

StartOfPlay is a tier-2 module (PLAN §2.2), a sibling of Infractions (P7) and Stoppages (P6, still the
stand-in `Env`). It reads Calls' outcome on the same event and the pre-state of every module through
its view.

All quotations were checked against a fresh `pdftotext -layout` extraction of
`refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`. Every rule number cited exists in that file.

**No QUESTIONS.md entry.** Every choice below is settled by a standing answer (Q1, Q3, Q4, Q6, Q7, Q8,
Q13, Q15, Q16/S2, Q17, QP1-1, QP1-5, QP1-6), by D1 applied to stated readings, or by D4 (encoding
choices E-P5-1 … E-P5-11, §0.2, now DEC-012 … DEC-022). The candidates that depend on an
AUTO-DECISION are marked provisional (D5).

---

## 0. Standing answers applied, and encoding choices

### 0.1 Standing answers

| Item | Rule | Effect here |
|---|---|---|
| Roles, not players | Q13 | "The puller", "a player on offence" (7.2), "all offensive players" (7.3) are roles or sides. A substitution (5.3) changes no slice field, because no player identity is stored. 5.1 (5–7 players) becomes a constant (S4). |
| Zones relative to the offence | Q6 | 4.5.2 ("the teams switch the end zone that they are defending") changes nothing in the relative zones. Theorem `P5.zones_4_5_2` checks this against an absolute shadow (§3.6). 6.1.2's end choice exists only in that shadow. |
| No clock | Q8 | 7.1.1 "without unreasonable delay" becomes the input event `limitExceeded pullPrep`. 20.2's 75 s and 7.5.1's "as soon as possible" are not timed. |
| Acceptance is explicit; remedy at resolution | Q4, QP1-1 | 7.5.1 ("If the defence chooses to call a false start, …") is a remedy, so it applies once, at the resolution `accepted` of the false-start call. It does not apply at the call. 7.5.2's ground event is a stop/continue sentence and stays P1's (`r_7_5_2_ground`, QP1-6). |
| Unknowing continuation | Q17 (a) | Not used by P5. |
| Time-out allotment | Q1 | 20.2 and the allotment are P6's. The P5 harness keeps P4's time-out stand-in. |
| Game layer | S2 | 4.2, 4.3 and 6.3 are P9. 4.5's condition "the game has not been won or half time has not been reached" is read from a **stub** `P5.gameGoesOn`, which is constant `true` in P5 (DEC-018). It occurs only in the harness projection of `newPointDue`; Core guards read `v.newPointDue`. Any finding that needs half time or the end of the game belongs to P9. |
| Appendices | S7 | Not needed. |
| DEC-001 | DECISIONS.md | The pull is "a pass" under reading R2 only. P5 inherits A5 (16.2.4 after the pull) unchanged. It becomes globally witnessable (§6). |
| DEC-004 / DEC-010 | DECISIONS.md | After a transfer the disc is `awarded`. Unchanged. |
| DEC-009 | DECISIONS.md | Possession owns every change of `offence`, including those caused by the pull (7.8, landings) and by 4.5.3. |
| DEC-011 | DECISIONS.md | The new Possession turnover clause (`r_7_8`) has cause `stop` (13.7.1). `causeOf_clause` is re-proved. |
| DEFERRED-001 / 002 / 003 | DECISIONS.md | §7. |

### 0.2 Encoding choices put to the reviewer

| ID | Choice | Rule applied | Why |
|---|---|---|---|
| E-P5-1 (DEC-012) | **The start of a point is an input event `pointStarts`.** It is admitted only after a goal (`Meaningless` otherwise; the first point is the global `start`, 4.4). | D4 (c), AUTO-DECISION | The text names this moment several times: 8.1.1 "After the start of a point", 20.2 "After the start of a point and before both teams have signalled readiness … between the start of the point and subsequent pull", 4.4 "starts when the half starts". 4.5.1 "the next point starts immediately" cannot fire on the goal event itself. The goal is Score's output (tier 3), and a reset driven by it would have to run before Score in the same event, which is a pipeline cycle (PLAN §2.2). An event is the least state (D4 (b): none). Reading the next arbitrary event as "the start" would make every event also a reset (§2, K1). |
| E-P5-2 (DEC-013) | **StartOfPlay's slice is small** (§3.1). PLAN's "point stage" is a derived definition `Start.stage`, not state: "pull not released" is Possession's `disc = notInPlay` (E-P3-1), "pull in air / touched" is Possession's `Flight.pull t`, "goal" is Score's `goal`, and "which team pulls" is `offence.other` before the pull. | D4 (a), AUTO-DECISION | One owner per field. Storing a stage in StartOfPlay would duplicate three fields already owned by Possession and Score. |
| E-P5-3 (DEC-014) | **No same-event remedy signal in P5.** StartOfPlay's output is always quiet (`Start.out_quiet`). Each module reacts to `pointStarts` (4.5) and to 7.5.1's restart through its own constructor, which reads the pre-state view. All the `r_4_5` guards read one derived bit, `newPointDue := score.goal.isSome && gameGoesOn` (pre-state). Theorem `newPoint_sync`: on every global step, either every `r_4_5` fires or none does. | D4 (b), AUTO-DECISION | Nothing downstream needs a StartOfPlay decision taken on the same event. A `Remedy` input would change Possession's and StallCount's input types and every P2–P4 theorem stated over them. `newPoint_sync` gives the guarantee a signal would give: no partial reset. Calls comes before StartOfPlay, so it could not read a signal anyway. The sibling `par` and the `Remedy` type arrive with P6/P7. |
| E-P5-4 (DEC-015) | **Possession half of 7.10 / 7.12 (an untouched pull lands).** New Possession constructors `r_7_10_land` and `r_7_12_land` keep the receiving team in possession. They sit **beside** 13.1.1 / 13.1.3 (B4), not in place of them. | D1 (DEC-015: not an AUTO-DECISION; nothing is provisional on it) | Reading L (literal 13.1.1): "the disc contacts the ground while it is not in the possession of an offensive player (a “down”)", so an untouched pull that lands is a turnover to the pulling team. This is P3's B4 and the only result today. Reading R (retain): 7.10 "the thrower must establish a pivot point where the disc stops", 8.5 "after the pull, an offensive player must move … to directly retrieve the disc and establish a pivot point", and Def. "Possession of the disc": "picked up … after a turnover, pull, or stoppage". Under reading R the receiving team keeps the disc. Both readings are encoded, and B4 becomes a visible determinism failure with a SpecificText row (§5.3). DEC-015 confirms D1 and the owner. Under reading L alone the stand-in starts are unreachable (refinement finding, §5.2), so every witness through `landPrefix` / `oobPrefix` is labelled "via K14 reading R" (§6.2). |
| E-P5-5 (DEC-016) | **7.8: two readings.** R-a: 7.8 adds the dropped-pull turnover (`r_7_8`, the same result as 13.1.4, extended to `discOut`). R-b: 7.8's "in-bounds or out-of-bounds … fails to subsequently establish possession" presupposes that an out-of-bounds offensive touch of the pull does not by itself end the play (`r_7_8_oob`: on `discOut` from `caught offence|both (pull _)`, no turnover). R-b competes with `r_11_4` (F25). | D1 | Reading R-b is the P4 refuter's (P4-refutation F25). Under R-a, 7.8 is redundant for an out-of-bounds player (already 11.4.1), and that redundancy is the argument for R-b. Provisional on DEC-009 (`r_11_4` exists through it). |
| E-P5-6 (DEC-017) | **7.5.1 "as if a time-out had been called": two readings.** R-full: a whole time-out (the restart waits for `timeOutEnds`, then 20.3.6). R-proc: only the restart procedure (20.3.2–20.3.6 at the check-in). Both are encoded as StallCount constructors. Whether a time-out is charged to the allotment is P6's (Q1, K9). | D1 (DEC-017; not an AUTO-DECISION) | The text does not say which parts of a time-out apply. |
| E-P5-7 (DEC-018) | **Game stub** `P5.gameGoesOn := true`, a definition, not a field, used **only** in the harness projection `newPointDue := score.goal.isSome && gameGoesOn`; no Core guard mentions it. | D2 for P5's scope (S2: the Game layer is P9) | 4.5's condition needs the score. P9 replaces the stub and re-runs every `r_4_5` verdict. |
| E-P5-8 (DEC-019) | **`AfterGoal` stays a switchable layer** (never Core, never an Assume or Meaningless). It is extended to admit `pointStarts` (4.5.1) and `substitute _` (5.3 "after a goal is scored"). It is on by default. Every "masked pending P5" entry is re-classified (§4.6). | D4 (c), AUTO-DECISION | 4.1 "Each point ends with the scoring of a goal" and Def. "Play" ("prior to the scoring of a goal") say that there is no play after a goal. Neither text says that nothing *may* happen. The restriction therefore stays out of Core. |
| E-P5-9 (DEC-020, overruled) | ~~read `offence` at `pointStarts`~~. **Now:** Score's slice is `goal : Option Team` (`none` = no goal). `FS.Core.r_14_1` records the team whose player established possession (pre-state `offence`, or the interceptor's team for an interception goal). `Pos.Core.r_4_5` sets `offence := scorer.other`, reading the recorded team through `Possession.View.scorer`. | CLAUDE.md convention 1, then D4 (a), (b) (DEC-020, AUTO-DECISION) | The proposed reading encoded another condition than the text's whenever a return changes `offence` before `pointStarts`. Provisional (D5, DEC-020): K2 and any witness that reads the recorded scorer. |
| E-P5-10 (DEC-021) | **StallCount's AS-view widening** (DEFERRED-003 item 5): admit `disc = inAir _` together with `pivotRequired = true`. This is the text-backed residual (c) of P3 round 3: B12 (8.3), B24 (8.1.2 after a 13.2 turnover during a flight). The approved AS-view stays as the named definition `Stall.asViewP2`; the widened one is the new `Stall.asViewP5`. No StallCount Core guard or effect changes. | D4 (c), AUTO-DECISION | Needed to state G3 on reachable states. P2 verdicts are reported under both definitions; every new no-result or determinism set on a widened view is a candidate, never closed by a clause in P5. |
| E-P5-11 (DEC-022) | **DEFERRED-003 item 2 is discharged on the P5 harness** (`tau₅`, `Canon₅` from the global start). P3's statement is derived from the **proved** projection lemma `tau5_proj3` (§7.2); if that lemma fails, the item is escalated, not asserted. | D4 (c), AUTO-DECISION | The refinement claim is about the global model. The P3 blocker was the missing real catch / pick-up events, and P5's events have them. |

---

## 1. Clause list

Notation: Owner `SP` = StartOfPlay (`UltimateLEAN.Play.Start`), `Pos` = Possession, `FL` =
`Field.Loc`, `FS` = `Field.Score`, `K` = Calls, `SC` = StallCount. "C" means Core constructor. "J"
means judgment (event input). "T" means type or constant. "M" means meta (layer or frame class).

### 1.1 Section 4 (point and goal)

| # | Rule | One-line paraphrase (checked against the PDF) | Encoding |
|---|---|---|---|
| 1 | 4.1 | A game consists of points; each point ends with the scoring of a goal. | M `P5.pointOver` (`score.goal.isSome`): the `AfterGoal` layer and `newPointDue` read it. "A game consists of a number of points" is P9's (partial). |
| 2 | 4.4 | The first point of each half starts when the half starts. | T `P5.start` (the first point of the game = the global start). The second half is P9 (6.3). |
| 3 | 4.5 | After a goal, if the game is not won and half time is not reached, 4.5.1–4.5.3 apply. | C `SP.Core.r_4_5` (guard `v.newPointDue`; the harness projects it as `score.goal.isSome && gameGoesOn`, DEC-018). |
| 4 | 4.5.1 | The next point starts immediately. | C `r_4_5` in every module (E-P5-3): `K.Core.r_4_5` (Calls → `init`; also P1 §8's "reset Calls at the start of a point"), `Pos.Core.r_4_5`, `FL.Core.r_4_5` (→ `empty`), `FS.Core.r_4_5` (`goal := false`), `SC.Core.r_4_5` (→ `init`), `SP.Core.r_4_5`; the `Env` stand-in row resets to `env₀`. `newPoint_sync`. "Immediately": E-P5-1, K1. |
| 5 | 4.5.2 | The teams switch the end zone they defend. | T `P5.defends_after_4_5` (absolute shadow) + theorem `zones_4_5_2`: with 4.5.3, the new offence attacks the end zone in which the goal was scored, so the relative zones need no update. |
| 6 | 4.5.3 | The team that scored becomes defence and pulls next. | C `Pos.Core.r_4_5`: `offence := scorer.other`, where `scorer` is Score's recorded team (`View.scorer`, DEC-020), `disc := notInPlay`, every other field reset as in `posStart₅`. One constructor per module, so 4.5.1 and 4.5.3 share `Pos.Core.r_4_5`. If `scorer = none` the guard fails (`newPointDue` already requires `isSome`). |

Not in P5: 4.2, 4.3 (P9).

### 1.2 Section 5 (teams; S4) and Section 6 (starting a game)

| # | Rule | Paraphrase | Encoding |
|---|---|---|---|
| 7 | 5.1 | 5 to 7 players per team on the field during each point. | T `Teams.maxOnField := 7`, `Teams.minOnField := 5`. No rule in the model reads them (Q13). |
| 8 | 5.2 | Each team designates a captain and a spirit captain. | T `Teams.Representative` (`captain \| spiritCaptain`). Read later by 1.2.1 (P9) and 3.1 (P9). |
| 9 | 5.3 | Unlimited substitutions after a goal and before the team signals readiness. | C `SP.Core.r_5_3` on `substitute r`. Guard: (a goal has been scored this game: `prevGoal`, or the pre-state goal) and the side of `r` has not signalled readiness, and the pull is not released. The slice is unchanged. K6 covers the cases outside the window. |
| — | 5.4 | Mixed ratio. | Not in P5: P9 (S6). |
| 10 | 6.1 | Representatives fairly determine which team chooses first. | T `P5.InitialChoice` (a parameter of the global start). |
| 11 | 6.1.1 | Choice: receive or throw the initial pull. | T `P5.InitialChoice.receiver`. |
| 12 | 6.1.2 | Choice: which end zone to defend initially. | T `P5.InitialChoice.receiverDefends : End` (absolute shadow only, Q6). |
| 13 | 6.2 | The other team gets the remaining choice. | T `P5.InitialChoice` (the two fields together are the pair of choices). |
| — | 6.3, 6.4 | Switch at half; Mixed discussion. | Not in P5: P9 (S2, S6). |

### 1.3 Section 7 (the pull), 7.1–7.8

| # | Rule | Paraphrase | Encoding |
|---|---|---|---|
| 14 | 7.1 | At the start of the game, after half time or a score, play commences with a throw by the defence, the "pull". | C `Pos.Core.r_7_1` on `pullReleased` from `disc = notInPlay`: `disc := inAir (pull false)`, `lastThrower := some offence.other` (the puller), `prevThrower := none`. Also Def. "Pull". |
| 15 | 7.1.1 | Teams must prepare for the pull without unreasonable delay. | J `limitExceeded pullPrep` (Q8). The event is in StartOfPlay's alphabet, but no clause states a consequence: a StartOfPlay no-result under `alphabet` (K4) and an uncovered event (D2 coverage finding). |
| 16 | 7.2 | The pull may be made only after both teams have signalled readiness (the puller and an offensive player raise a hand). | C `SP.Core.r_7_2_signal` on `signalReady side` (before the release): sets that side's flag. C `SP.Core.r_7_2_pull` on `pullReleased` with both flags set: the slice is unchanged; this is the permission. A pull without both flags has no StartOfPlay clause (K3). |
| 17 | 7.3 | After readiness, offensive players stand with one foot on their defending goal line without moving relative to one another until the release. | J `call (violation falseStart) …`: the breach is the caller's judgment. |
| 18 | 7.4 | After readiness, defensive players keep their feet behind the goal-line plane until the release. | J `call (violation offside) …`. |
| 19 | 7.5 | The opposing team may call the violation; it must be called before the offence touches the disc (7.8 still applies). | T `Calls.entitled` grows (P1 §8): `violation falseStart` is entitled for a caller on the defence, `violation offside` for one on the offence, and both only if `¬ offTouched` (new argument, StartOfPlay's field). A late call is in the A22 class. "7.8 still applies": K7. |
| 20 | 7.5.1 | If the defence calls a false start, the thrower establishes a pivot per 7.9–7.12, then play restarts as if a time-out had been called there. | C `SP.Core.r_7_5_1_res` (resolution `accepted`, QP1-1): `fs := awaitPivot`, or `restartAsTO` if the pivot is already established. C `SP.Core.r_7_5_1_pivot` (`pivotEstablished _` with `fs = awaitPivot`): `fs := restartAsTO`. C `SP.Core.r_7_5_1_restart` (Calls outcome `checkedIn _` with `fs = restartAsTO`): `fs := none`. StallCount: C `SC.Core.r_7_5_1` (opens the time-out snapshot, x as `snapshot` gives it) and C `SC.Core.r_7_5_1_check` (R-proc, E-P5-6). The harness counts `fs = restartAsTO` as "other stoppage" (8.1.3, 10.1). |
| 21 | 7.5.2 | If the offence calls offside, they let the disc hit the ground untouched, then resume as if a brick had been called (no check). | Existing `K.Core.r_7_5_2_ground` (status). New C `FL.Core.r_7_5_2_brick` on `discDown _` with Calls' `continuationEnded (violation offside) false`: `pivotLoc := brick`, `determined := true` (7.12's binding brick). It overlaps `r_7_10` / `r_7_12_options`, with a SpecificText row (§5.3). "Untouched": K10. |
| 22 | 7.6 | Once the pull is released, all players may move in any direction. | T `Start.lineupBinds` (the 7.3 / 7.4 window: readiness signalled, pull not released). Movement itself is not state (8.1.5, `Field.QP4_move`). |
| 23 | 7.7 | No defender may touch the disc after a pull until an offensive player contacts it or it hits the ground. | T `Start.breach_7_7` (a decidable predicate on view and event). No consequence is stated: K12. |
| 24 | 7.8 | An offensive player, in- or out-of-bounds, touches the disc before it hits the ground, and the offence fails to establish possession: a turnover ("dropped pull"). | C `Pos.Core.r_7_8` (R-a; guard `(isDown e ∨ e = discOut) ∧ disc = inAir (pull true)`, effect as `r_13_1_4`, cause `stop`). C `Pos.Core.r_7_8_oob` (R-b, DEC-016): guard `e = discOut ∧ disc = caught (offence \| both) (pull _)`; **post-slice: the Possession slice unchanged, output `turnover = false`**. This is the clause's transcribed effect, not a frame default: R-b's whole content is "the out-of-bounds touch does not by itself end the play" (7.8 "in-bounds or out-of-bounds … and the offensive team fails to subsequently establish possession"), and the disc stays caught because "A disc … caught by a player, is considered part of that player" (Def. "Possession") and 11.6 "A disc that has been caught by an offensive player has the same in/out-of-bounds status as that player". The out-of-bounds status itself is FieldLoc's (`discZone`, `touchedOB`), not a Possession field, so nothing in Possession's slice records it. The clause is guarded, quoted and named, so it is a Core constructor; a situational frame would fire on any unhandled event and say nothing about 7.8. `r_7_8_disjoint`: the guards of `r_7_8` (`inAir`) and `r_7_8_oob` (`caught`) never hold together, so the two readings never overlap and are never ranked. |

### 1.4 7.10 / 7.12 possession half, and 8.1.1

| # | Rule | Paraphrase | Encoding |
|---|---|---|---|
| 25 | 7.10 (possession half) | The untouched pull lands on the field: the thrower (receiving team) establishes the pivot where it stops. | C `Pos.Core.r_7_10_land`: `discDown z` with `z ≠ out` from `inAir (pull false)`: `disc := onGround true`, `pivotReq := afterPull`, no transfer. Beside `r_13_1_1` (B4, E-P5-4). COVERAGE: re-target of 7.10. |
| 26 | 7.12 (possession half) | The untouched pull goes out without touching the field or an offensive player: the thrower may choose brick or the central-zone point. | C `Pos.Core.r_7_12_land`: `discOut` (or `discDown out`) from `inAir (pull false)`: as above. Beside `r_13_1_3` / `r_13_1_1`. Re-target of 7.12. |
| 27 | 8.1.1 | Play is dead after the start of a point until the pull is released. | Existing `P.dead_8_1_1` (Possession's `notInPlay`). Its source is now real: entered by `Pos.Core.r_4_5` and at `start`, left by `Pos.Core.r_7_1`. Re-target. |

7.9–7.12 (location halves) are P4's, done. The landing after 7.11 / 7.11.1 (a landed pull that rolls
out) needs no new possession clause: play is dead then (8.1.2, 8.1.4), and `r_8_1` already gives the
no-transfer result (B1).

### 1.5 Definitions used

| Definition | Use |
|---|---|
| "Pull": "The throw by the defence to the offence that starts play at the beginning of a half or after a goal. The pull is not considered a legal pass." | `Pos.Core.r_7_1`. Optional row `Def:Pull`. |
| "Play": "The time after the Pull has commenced and prior to the scoring of a goal." | T `P5.inPlay` (definition: pull released, no goal). Optional row `Def:Play`. Basis of E-P5-8. |
| "Offensive player": "A player whose team is in possession of the disc." | Before the pull, 7.1 / 7.3 call the receiving team "offence" while the puller holds the disc. The model sets `offence := receiver` (K13, observation). |
| "Possession of the disc": "… picked up, or is given to them, after a turnover, pull, or stoppage." | Reading R of E-P5-4. |
| "Player": "The people who are actually participating in the current point of play." | 5.3 substitutions change who is a "player". Roles only (Q13); no row. |

**Count:** StartOfPlay 8 Core constructors (`r_4_5`, `r_5_3`, `r_7_2_signal`, `r_7_2_pull`,
`fact_offTouched`, `r_7_5_1_res`, `r_7_5_1_pivot`, `r_7_5_1_restart`). Touches: Possession +6
(`r_7_1`, `r_7_8`, `r_7_8_oob`, `r_7_10_land`, `r_7_12_land`, `r_4_5`; 50 → 56). FieldLoc +2
(`r_7_5_2_brick`, `r_4_5`; 33 → 35). Score +1 (`r_4_5`). Calls +1 (`r_4_5`; 52 → 53). StallCount +3
(`r_4_5`, `r_7_5_1`, `r_7_5_1_check`; 33 → 36). `fact_offTouched` is a `fact_` constructor: it sets the
fact the event describes ("the offence touches the disc", 7.5). It is not a no-op.

### 1.6 PDF hits for pull / start / line-up / point / half / offside / brick / readiness / signal terms, and their owners

`grep -n -i -E "pull|start|line up|lined up|point|half|offside|false start|brick|readiness|ready|signal"`
(pivot-point hits excluded) on the fresh extraction. "line up" / "lined up" have no hit.

| Hit (rule) | Term | Owner |
|---|---|---|
| Introduction "about half the width" | half | none (description; not a numbered clause) |
| 1.3.4, 1.3.6 "viewpoint" | point | P10 (Section 1, S5) |
| 2.5 brick marks | brick | P4 (done, `F.PivotLoc.brick`) |
| 4.1, 4.4, 4.5, 4.5.1, 4.5.3 | point, starts, pulls | **P5** |
| 4.2, 4.3 (half time) | half | P9 |
| 5.1 "each point", 5.3 "signals readiness for the pull" | point, readiness, pull | **P5** |
| 6.1.1 "initial pull", 6.3 "start of the second half" | pull, start, half | **P5** (6.1.1), P9 (6.3) |
| 7.1–7.8 (all) | pull, start, readiness, offside, false start | **P5** |
| 7.9–7.12 "catches the pull", "brick" | pull, brick | P4 (location halves, done); **P5** (possession halves of 7.10 / 7.12) |
| 8.1.1 "start of a point … pull is released" | start, pull | **P5** |
| 8.1.2 "after the pull" | pull | P3 (done) |
| 8.5 "after the pull" | pull | P3 (done; B16) |
| 9.1 "start of each number", 9.3 "start and continue", 9.4 "restarted", 9.5.x / 9.6 "restarts" | start | P2 (done) |
| 10.1 "during a point" | point | P1 (done); **P5** finding K7 (a stoppage before the pull) |
| 10.4 "ready", 10.6 "restart play", 10.7.2 "restarts play" | ready, start | P1 (done) / P7 |
| 11.5 "when play starts or restarts" | start | P4 (`F.discInBounds`); **P5** re-target note: "play starts" = `pullReleased` |
| 12.7.1 "point of contact", 12.8 "single point" | point | P7 (judgment) |
| 13.1.4 "during the pull … dropped pull" | pull | P3 (done); related to 7.8 (P5) |
| 13.2.2 "first starts to say" | start | P3 (done) |
| 13.4.3, 13.6 "restart play with a check", 13.6 "after a pull that has already hit the ground" | start, pull | P3 (done) |
| 13.11.2.1 "signal the goal line option", 13.11.3 "signaling" | signal | P4 (done) |
| 13.12 "play restarts with a check" | start | P3 / P4 (done) |
| 14.1.1 "points of ground contact" | point | P4 (done) |
| 14.2 "must restart with a check" | start | P1 (done); **P5** finding K1 |
| 15.13 "WFDF Hand Signals" | signal | P10 (signals absent from `refs/`, S7) |
| 16.3.2 "restart play with a check" | start | P1 (done) |
| 17.2.2 "play restarts with a check", 17.9.2 "single point" | start, point | P7 |
| 18.1.1.1.1 / .2 / .5 "starts … the stall count", 18.2.1.1.2 "points of contact", 18.2.6 "must restart with a check" | start, point | P2 / P7 |
| 19.1.6, 19.2.3.1 "play restarts there" | start | P6 |
| 20.2 "start of a point … signalled readiness … subsequent pull" | start, readiness, pull | P6 (time-out); **P5** supplies the window (readiness flags) and finding K5 |
| 20.3 "After the pull", 20.3.2 "restarted", 20.3.6 "restarts" | pull, start | P6; 20.3.6 P2 (done) |
| Def. "Pivot Location" "after the pull" | pull | P4 (done) |
| Def. "Play", "Pull" | pull | **P5** (optional rows) |
| Def. "Player" "current point of play" | point | Q13 (no row) |
| Def. "Possession of the disc" "after a turnover, pull, or stoppage" | pull | P3 (done); used by E-P5-4 |
| Def. "Stoppage of play" "restart play" | start | P1 (done) |

---

## 2. Flagged ambiguities and candidates (new, K-series)

All are **candidates** until Step B gives each a witness path from the global `start` (§6). "Expr." says
whether the types can express the situation.

| ID | Rules | Type | Situation | Expr. |
|---|---|---|---|---|
| **K1** | 4.5.1, 14.4, 4.1 vs 14.2 | contradiction (provisional DEC-012, DEC-019) | A goal (14.1; 14.4 "deemed … when the player established possession") ends the point. 4.5.1 says the next point "starts immediately", but 14.2 lets a goal call be contested or retracted, after which "play must restart with a check" (in the old point). Witness: goal, `call goal`, `respond contest`, `pointStarts`: `K.Core.r_4_5` discards a contested goal call, and nothing restarts the old point. Predicate `clash_4_5_14_2`. Merges P4's F12 (labelled "artefact risk"). | yes |
| **K2** | 4.5.3, 1.12, 13.3 | **artefact risk (E-P5-9), superseded by DEC-020**; provisional (DEC-012, DEC-020) | Under the overruled E-P5-9 a return after the goal (`cannotAgree previous`, `r_1_12_disc`) could change `offence` before `pointStarts`, and the pull would go to the wrong team. With DEC-020 the scorer is recorded at the goal, so that failure is expected to be gone. **Step B check:** after a 1.12 / 14.2 return following a goal, is `score.goal` still `some _`? If yes, the remaining finding is 1.12 / 14.2 (the goal is disputed and the disc returned) vs Score (the goal stands and the next point can start), filed under **K1**. If the K2 failing step disappears, that is reported as "changes" with DEC-020 as the reason. | yes (needs a return that changes `offence`) |
| **K3** | 7.2 | missing case | The pull is released before both teams have signalled readiness: 7.2 "may be made only after"; no consequence is stated. StartOfPlay has no clause (no-result under `alphabet`; the `full` frame covers it). | yes |
| **K4** | 7.1.1 | missing case (D2 coverage) | "Unreasonable delay" in preparing for the pull: no consequence. `limitExceeded pullPrep` is in StartOfPlay's alphabet with no clause: a no-result under `alphabet`, and the event is uncovered. | yes |
| **K5** | 20.2, 20.3 | missing case (provisional P6) | A time-out after both teams have signalled readiness and before the pull: 20.2 covers "before both teams have signalled readiness", and 20.3 covers "After the pull". | yes (stand-in has no row; P6 confirms) |
| **K6** | 5.3 | missing case (weak) + observation | (a) A substitution after the team signalled readiness and before the pull: 5.3's window is closed, and no rule says what follows. (b) Before the first point of the game no goal has been scored, so 5.3 ("after a goal is scored") does not cover the initial line-up. Whether 5.1 ("on the field during each point") answers (b) is left to the refuter. | yes |
| **K7** | 7.5, 16.1, 8.1, 8.1.3, 10.1 | (i) missing case; (ii) contradiction candidate whose precedence status is open (§5.3) | A false start or offside is called **before** the release. 16.1: "Whenever a foul or violation call is made, or a player attempts to stop play in any way, play stops immediately and no turnover is possible (unless in situations specified in 15.9, 16.2, and 16.3)". The parenthetical does **not** list 7.5. (i) The pull is then released while Calls is `stopped`: 10.1 requires a check, but 7.1 says play commences with the pull; nothing restarts play, so the whole pull is dead play (8.1.3). (ii) 7.5 "(7.8 still applies)": a dropped pull is then `r_8_1` (no transfer, 8.1 / 16.1) and `r_7_8` / `r_13_1_4` (turnover). Whether 7.5's parenthetical ranks 7.8 over the stop is the Textual candidate row of §5.3. The same clash arises for a call made while the pull is in the air if 16.2.3 does not apply (reading R1 of DEC-001). | yes |
| **K8** | 7.5.1, 7.8, 13.7 | missing case (provisional DEC-014) | A false start is accepted, but the offence drops the pull (7.8 "still applies"): a turnover. "The thrower must establish a pivot point as per 7.9, 7.10, 7.11, or 7.12": none of these applies after a turnover (13.7 does), so the "time-out" restart has no location rule. | yes |
| **K9** | 7.5.1, 20.2, 20.3, 9.6.1 | ambiguous wording (D1, DEC-017) + instance of GAP-003; provisional DEC-014 | "As if a time-out had been called": with or without 75 s, and charged to the allotment or not (E-P5-6; allotment P6). Under both readings the count restart (20.3.6 "maximum nine") has no x (nothing was ever uttered), so this is a **witness for GAP-003's 7.5.1 instance** from the global start. | yes |
| **K10** | 7.5.2, 16.2.3, 16.2.4.1 | missing case | After calling offside, the offence catches the pull anyway (7.5.2 "must let the disc hit the ground untouched"). No consequence is stated. Under DEC-001 R2, 16.2.4.1 makes "the play stand"; under R1 nothing applies. Provisional on DEC-001. | yes |
| **K11** | 7.5.2 vs 7.10, 7.12 | precedence (not a gap if resolved) | `r_7_5_2_brick` vs `r_7_10` / `r_7_12_options` on the landing. SpecificText row (§5.3). Reported as "stands only with precedence off". | yes |
| **K12** | 7.7, 13.1.2, Def. "Interception", 15.6 | missing case (= P3 search candidate "the pulling team catches the pull", B13 family) | A defender touches or catches the untouched pull. 7.7 forbids it and states no consequence. 13.1.2 needs "a pass", and "The pull is not considered a legal pass", so the defender's `possessionEstablished` has no Possession clause. | yes |
| **K13** | Def. "Offensive player", 7.1, 7.3 | observation | Before the pull, the text calls the receiving team "offence" although the puller's team holds the disc. | no Lean failure (reading note) |
| **K14** (= B4) | 13.1.1, 13.1.3 vs 7.10, 7.12, 8.5, Def. "Possession" | contradiction | An untouched pull lands: reading L gives a turnover to the pulling team, reading R gives retention (E-P5-4). Now a Core determinism failure with a SpecificText row (§5.3). P3's B4 is re-filed under K14. | yes |
| **K15** (= F25 re-stated) | 7.8 R-b vs 11.4.1 / 11.4.2 | contradiction (provisional DEC-009; not on DEC-016, which is D1) | A pull caught by an out-of-bounds receiver: `r_7_8_oob` (no turnover) vs `r_11_4`. SpecificText row 7.8 over 11.4; F25's weakest layer is re-stated. | yes |
| **K16** | 7.5 "the offence", 13.1.4 | ambiguous wording (weak) | After a dropped-pull turnover the "offence" is the pulling team. "Before the offence touches the disc" then has two referents. `offTouched` keeps the first touch by the original receivers. | yes |
| **K17** | 7.5 "touches", 13.1.4 "touches" | **limitation, not a finding** | A touch of the pull without a catch (a tip) is not an event: only `catchDisc` + `catchLost` and `discContact` (on the ground) exist. `offTouched` is set by those events. | no |
| **K18** | 4.4, 4.5 (half / game end) | limitation (P9) | The stub `gameGoesOn` never fails in P5. | no (P9) |

**Earlier candidates whose status P5 changes:** B4 → K14. F25 → K15 (and §5.3). B13 / P3's "the pulling
team catches the pull" → K12. GAP-003's 7.5.1 sentence ("A false start … always hits this case") gets a
witness (K9). A5 (DEC-001) and B5 become reachable through a real pull. F6, F7, F10, B1, B9 (ii)
("previous thrower right after the pull: the puller") now run through a real pull from `start`.

---

## 3. Types

### 3.1 StartOfPlay slice (`Play/StartTypes.lean`)

```
inductive FSState | none | awaitPivot | restartAsTO      -- 7.5.1
structure Start.Slice where
  readyO     : Bool     -- 7.2: a player on offence has raised a hand
  readyD     : Bool     -- 7.2: the puller has raised a hand
  offTouched : Bool     -- 7.5: the offence has touched the disc since the pull
  prevGoal   : Bool     -- 5.3: a goal has been scored in this game before this point (false at start)
  fs         : FSState  -- 7.5.1
```
The raw size is 2·2·2·2·3 = 48. `Start.init` = all false / `none`. `r_4_5` sets
`{ init with prevGoal := true }`. Derived and not stored (E-P5-2): `Start.stage v s :=
prePull (readiness flags) | inPlay | goalScored`, from Possession's `disc` and Score's `goal`.

### 3.2 StartOfPlay view (pre-state, read-only)

`disc : Possession.DiscState`, `offence : Team`, `pivotReq : PivotReq` (Possession); `goal : Option Team`
(Score, DEC-020); `newPointDue : Bool` (harness: `score.goal.isSome && gameGoesOn`, the only place the
stub occurs, DEC-018). Input: Calls' `CallOutcome`
(tier 1). Output: `Start.Out := Unit`-like quiet (`out_quiet`).

### 3.3 New view fields in other modules (defaults keep P2–P4 harnesses unchanged)

| Module | Field | Projection in the P5 harness | P2–P4 harnesses |
|---|---|---|---|
| Score (`Slice`, P4 touch, DEC-020) | `goal : Bool` → `goal : Option Team` | `r_14_1` records the scoring team | P4 harness: `goal.isSome` wherever a Bool was read |
| Calls (`CallsView`) | none new; `goalScored` exists, projected as `score.goal.isSome` | `checkPendingElsewhere := env.otherStoppage ‖ pos.checkRequired ‖ sop.fs == restartAsTO` | unchanged |
| Possession (`View`) | `newPointDue : Bool := false`, `scorer : Option Team := none` | `score.goal.isSome && gameGoesOn`; `score.goal` | `false`, `none` |
| FieldLoc (`View`), Score (`View`) | `newPointDue : Bool := false` | `score.goal.isSome && gameGoesOn` | `false` |
| StallCount (`View`) | `newPointDue : Bool := false`, `fsAwaitPivot : Bool := false`, `fsRestart : Bool := false` | from `sop.fs`; `otherStoppage` also includes `fs == restartAsTO` | `false` |
| `Calls.entitled` | extra argument `offTouched : Bool` | `sop.offTouched` | `false` (the old behaviour) |

### 3.4 Events (additions to `Play.Event`)

| Event | Meaning | Module(s) |
|---|---|---|
| `signalReady (side : Side)` | 7.2: that side's readiness signal (offence: "a player on offence"; defence: "the puller") | SP |
| `pullReleased` | 7.1, 7.2, 7.6, 8.1.1: the pull is released | SP, Pos |
| `pointStarts` | the start of the next point (4.5.1; E-P5-1) | every module |
| `limitExceeded pullPrep` (new `LimitKind`) | 7.1.1 "unreasonable delay" (Q8) | none (K4) |

Events: 1,139 → 1,144 values (`signalReady` 2, `pullReleased` 1, `pointStarts` 1, `limitExceeded pullPrep` 1). No existing event changes its parameters, so P1–P4 patterns are unchanged.

### 3.5 Alphabets

- **StartOfPlay:** `pointStarts`, `signalReady _`, `pullReleased`, `substitute _`, `respond _` (7.5.1
  resolution), `check _ _` (7.5.1 restart), `pivotEstablished _`, `catchDisc _`, `discContact _ _`,
  `pickUp _`, `possessionEstablished _ _ _`, `limitExceeded pullPrep` (7.1.1 names the obligation; no
  clause states a consequence, so K4 is a no-result under `alphabet`). Everything else is outside.
- **Additions to the others:** Calls `pointStarts`. Possession `pullReleased`, `pointStarts`. FieldLoc,
  Score, StallCount `pointStarts`. `limitExceeded pullPrep` has no Core clause anywhere, so it is also
  the coverage finding K4.
- REPORT.md §10 is extended with StartOfPlay's alphabet and the changed lists.

### 3.6 Absolute shadow (4.5.2, 6.1.2)

`P5.Shadow := { recvDefends : End }`, set from `InitialChoice.receiverDefends`. On a turnover,
`attEnd` flips. On `pointStarts`, `defends_after_4_5` switches both teams' ends, and 4.5.3 swaps the
roles. Theorem `zones_4_5_2`: the offence's attacking end is unchanged across `pointStarts`, which
matches `Zone.ofAbs` with no `swap`. So no relative zone is updated by `r_4_5`, and FieldLoc's reset to
`empty` loses no information.

---

## 4. Assume / Guarantee, frames

### 4.1 `Assume_Start` (decidable, on view, slice, event, input)

- **AS-oc:** Calls' outcome has a shape Calls can give (`Stall.ocShapeB`).
- **AS-phys:** `signalReady _`, `pullReleased` only with `disc = notInPlay`.
- **Meaningless, `pointStarts` without `newPointDue`** (its own class, never a gap): the first point is
  `start` (4.4), and a start without a goal presupposes a situation that does not exist. One shared
  predicate `P5.meaninglessPointStarts (newPointDue : Bool) (e : Event) := e == pointStarts && !newPointDue`
  is a disjunct of the Meaningless predicate of **every** module with `pointStarts` in its alphabet
  (Calls, StartOfPlay, Possession, FieldLoc, Score, StallCount), each reading its own view's
  `newPointDue`. At harness level `P5.meaninglessG` is the same test on `G5`; `meaningless_agree` proves
  the module and harness tests coincide on projected views.

### 4.2 Guarantees and edges

- **GSP-1:** the output is quiet (`out_quiet`). The edges StartOfPlay → Env / Possession / Field /
  StallCount are trivial. Order independence with the `Env` stand-in: `seq_swap_of_ignores` both ways.
- **GSP-2 (`newPoint_sync`, proved, DEC-014):** on every `Step5` step, either all six `r_4_5`
  constructors fire or none does (their guards are `e = pointStarts ∧ v.newPointDue` on views projected
  from the same pre-state).
- **GSP-3 (`fs_sync`, DEC-014):** the 7.5.1 effects that span StartOfPlay and StallCount fire together:
  (a) `SC.r_7_5_1` (snapshot) fires iff `SP.r_7_5_1_pivot` fires, or `SP.r_7_5_1_res` fires with
  `fs := restartAsTO`; (b) `SC.r_7_5_1_check` fires iff `SP.r_7_5_1_restart` fires (both on Calls'
  `checkedIn _` with pre-state `fs = restartAsTO`). Under R-full, `SC.r_20_3_6` restarts the count at
  `timeOutEnds`, while StartOfPlay clears `fs` only at the check-in; this staging is stated in the
  theorem, not hidden. If a part of `fs_sync` is false, every step where one side fires without the other
  is reported as a finding (PLAN §8 D1), with its path.
- **Possession's AP-phys** gains `pullReleased → disc = notInPlay`. `Guarantee_Calls ⇒ AP` is re-proved.
- **Calls' A-goal** ("goal → disc not in the air"): with the `AfterGoal` layer on it now holds on every
  reachable state, because `pointStarts` is the only way out of a goal state into play. This is proved
  as `aGoal_P5` (an invariant over `Reach5 true`). With the layer off it is still violated (class
  QP5-afterGoal, §4.6).
- **Inv-SP (candidate invariants, checked by search, not assumed):** `offTouched → disc ≠ notInPlay`;
  `fs ≠ none → disc ≠ notInPlay`; `(readyO ∨ readyD) ∧ disc = notInPlay → ¬ goal`. A violated one is
  reported with its path.

### 4.3 Frames

- **Alphabet frames:** §3.5.
- **Situational frames, named classes** (listed in REPORT.md, never gaps):
  - QP5-ready: `signalReady` after the release (also Meaningless by AS-phys);
  - QP5-noFS: `respond`, `check`, `pivotEstablished` with no false-start situation;
  - QP5-touch: a contact event with no pull to touch (`offTouched` already set, or the disc is not the pull);
  - QP5-sub: `substitute` during the point (19.3 and P6 own it; StartOfPlay has nothing to say).
- **Candidates rather than classes:** `pullReleased` without both flags (K3); `substitute` after the
  readiness signal (K6 a).

### 4.4 Order independence and pipeline

P5 pipeline: `seq Calls (seq Start (seq Env5 (seq Possession (seq FieldLoc (seq Score Stall)))))`.
`Env5` is P4's `Env4` plus a `pointStarts` row (→ `env₀`). StartOfPlay and `Env5` are the tier-2
placeholders; P6/P7 replace them with `par` and the `Remedy` type (E-P5-3).

### 4.5 Global `start` (`Play/P5Harness.lean`)

```
start₅ (c : InitialChoice) : G5 :=
  { env := env₀, calls := Calls.init, sop := Start.init,
    pos := Possession.posStart₅ c.receiver, loc := Field.Loc.empty, score := ⟨false⟩, stall := Stall.init }
posStart₅ r := { posStart with offence := r, disc := .notInPlay, lastThrower := none, pivotReq := .none }
Reach5 ag m g := ∃ c, Reachable (Step5 ag m) (start₅ c) g
```
`Step5 ag m` is P4's `Step4` construction over `G5`, with the extended `AfterGoal` gate. There are
two starts (`receiver = A` and `B`). No symmetry theorem is claimed: Step B runs both.

### 4.6 `AfterGoal` after P5: what ends a point, and the masked items

- **What ends a point:** the goal event (`possessionEstablished` with `r_14_1`, 14.4; 4.1). From a
  goal state the next point starts with `pointStarts` (4.5.1). Before `pointStarts`, only the 14.2
  events (as in P4) and 5.3 substitutions are admitted with the layer on. `pointStarts` resets every
  module (`newPoint_sync`). After it, the state is a pre-pull state of the next point, with the
  receiving team = the team that did not score.
- **The masked entries of P4** (present only with the layer off: play continuing after a goal) are
  re-run from global goal seeds (§6.3). Each entry is put into exactly one of three groups:
  1. the named class **QP5-afterGoal** (META, listed in REPORT.md; provisional DEC-019): a play event
     after a goal and before `pointStarts`; it presupposes "Play" after the scoring of a goal (Def. "Play",
     4.1). It is a decidable predicate `P5.qp5AfterGoal (g : G5) (e : E5) : Bool := g.score.goal.isSome
     && !afterGoalAdmits₅ e`, so the triage is by script and every entry's class is checkable;
  2. a candidate that survives inserting `pointStarts` first (re-run in the new point; provisional
     DEC-012, DEC-019);
  3. K1 (the 14.2 flow against 4.5.1; K2 under DEC-020 folds into it, §2).

  An entry is never called unreachable. The P4 harness and its masked list are kept as they are
  (regression baseline).

---

## 5. Theorems planned (Step B)

### 5.1 Module level (`Start*.lean`)

`core_iff`, `rules_iff` (every mode), `alphabet_sound`, `mono`, `out_quiet`, `total_full`. Then, over
`ReachableEnv` (slice 48 × view), proved by `decide`: `not_total` (coreOnly / alphabet: K3) and `det`
(StartOfPlay is expected deterministic in every mode, since no two constructors share an event and
guard; if `decide` finds a pair, it is reported).

### 5.2 Harness, start, refinement (`P5Harness.lean`, `Refinement5.lean`)

- `step5_iff`, `runPath5`, `reach_of_run5`, `reach5_mono` (layer), `total5_full` (layer off), `aGoal_P5`.
- `newPoint_sync`, `zones_4_5_2`.
- **Prefixes** (`P5Prefix.lean`), proved by `decide` for both choices of receiver:
  - `airPrefix := [signalReady offence, signalReady defence, pullReleased]`;
  - `landPrefix := airPrefix ++ [discDown central]` (the `r_7_10_land` alternative);
  - `catchPrefix := airPrefix ++ [catchDisc offence, possessionEstablished false (field central) false]`;
  - `oobPrefix := airPrefix ++ [discOut]` (`r_7_12_land`).

  `prefix_air : proj₄ (run airPrefix) = start₄air` and `prefix_land : proj₄ (run landPrefix) = start₄`
  (the latter via K14 reading R),
  and through `start₄_proj` the same for `start₃` / `start₃air`. The P2 stand-in start: `start₂_view`
  says `start₂`'s environment facts equal the views projected from the `landPrefix` state. **These
  theorems replace the stand-in status** of `start₂/₃/₄`, `posStart`, `posStartAir`, `locStart` and
  `Field.Loc.empty` as starts. They stay as definitions, and each is proved to be (the projection of) a
  state reachable from `start₅`. If a projection differs, the difference is reported, not patched.
- Module `ReachableEnv` relations (Calls, StallCount, Possession, FieldLoc) gain a constructor for the
  real module start (`posStart₅`, `empty`, `init`). The old start constructors are proved derivable
  from it (`posStart_reach`, `locStart_reach`). They stay for regression.
- **DEFERRED-001, theorem 2:** `theorem2_land : alpha₅ (run landPrefix) = UltimateLEAN.start` and
  `theorem2_pickUp : alpha₅ (run (landPrefix ++ [pickUp false])) = UltimateLEAN.start`, with `alpha₅
  := alpha₄ ∘ proj₄`. **Both hold only via K14 reading R** (the landing step uses `r_7_10_land`); the
  theorem statements and REPORT.md say so. A failure is a refinement finding (DEC-003 style), not a patch.
- **Refinement finding `t2_readingL` (DEC-003 style, not a gap):** under reading L alone (the relation
  `Step5L` = `Step5` with the `r_7_10_land` / `r_7_12_land` alternatives removed, a filter defined
  outside Core), `start₄`, `posStart` and `Legacy.start` are **unreachable by a real pull**. Statement:
  `∀ c g, Reachable (Step5L ag m) (start₅ c) g → ¬ (proj₄ g).pos = posStart` and
  `… → alpha₅ g ≠ UltimateLEAN.start ∨ ¬ landedUntouched g`, proved through an inductive invariant (under
  L, `pivotReq = afterPull` holds only with `disc = held true` or `caught _ (pull _)`, i.e. after a
  catch, never with `onGround true`). If the kernel proof of the invariant does not fit the budget, the
  one-step statement (the landing from `run airPrefix` has, under L, exactly the `r_13_1_1` successor and
  its projection is not `start₄`) is proved by `decide`, and the general claim is reported as search
  evidence only, labelled so. The finding means: every P2–P4 result stated from `start₂/₃/₄` rests on
  reading R of the untouched-pull landing.

### 5.3 Precedence (`P5Precedence.lean`; extends the module-qualified `Clause` enum)

| Row | Layer | Quotation / guard inclusion | Expected verdict |
|---|---|---|---|
| `Pos.r_7_10_land`, `Pos.r_7_12_land` over `Pos.r_13_1_1`, `Pos.r_13_1_3` (K14 = B4) | SpecificText | guard inclusion (an untouched pull landing ⊂ a down / out); 7.10 / 7.12 are in Section 7 "The Pull" and start "If the disc initially contacts the playing field" / "contacts the out-of-bounds area" (the pull); Introduction "some rules cover specific situations and override the general case" | K14 resolved under SpecificText; stands with precedence off |
| `Pos.r_7_8_oob` over `Pos.r_11_4` (K15 = F25) | SpecificText | `F25_pull_incl` (exists); 7.8 "in-bounds or out-of-bounds" | F25: weakest layer SpecificText (resolved), stands with precedence off |
| `FL.r_7_5_2_brick` over `FL.r_7_10`, `FL.r_7_12_options` (K11) | SpecificText | guard inclusion (the landing with an offside pending ⊂ the pull landing); 7.5.2 "as if a brick has been called" names the offside case | resolved under SpecificText |
| `SP.r_7_5_1_*` over Calls' 16.2.4.2.1 return (false start resolved after 16.2.4.2) | Textual | 16.2.4.2.1 "(unless the specific rule says otherwise)" | resolved by the text |
| `Pos.r_7_8` over `Pos.r_8_1` in the 7.5 situation (a false-start / offside call pending, K7 ii) | **Textual, candidate row** (needs reviewer approval before it is added to the layer) | For: 7.5 "This must be called before the offence touches the disc (7.8 still applies)": the parenthetical is attached to the 7.5 call and says 7.8's dropped-pull turnover survives it, i.e. it ranks 7.8 over the call's stop (16.1 "no turnover is possible"). Against: the parenthetical names no rule it overrides; 16.1's own exception list "(unless in situations specified in 15.9, 16.2, and 16.3)" does not include 7.5, and 8.1 / 8.1.3 (dead until the check) are not mentioned at all; "still applies" may only mean "the 7.5 call does not cancel 7.8 where 7.8 otherwise applies". The row is guarded to the situation "a 7.5 call pending and `r_8_1` firing only through `dead_8_1_3`" | **open**: reported under each candidate setting (row in / row out); no verdict "stands under every layer" until the row is decided |
| `Pos.r_7_8` vs `Pos.r_7_8_oob` | none, never | `r_7_8_disjoint` (no common situation); two readings of one rule are never ranked by precedence | — |

`layers_acyclic` is re-proved for every union of layers (P1–P5 rows).

### 5.4 Global theorems

- `not_total5` / `not_det5` (per mode and layer setting) with global witnesses.
- `coverage_P5`: every event is handled by a Core clause in a state reachable from `start₅`, except the
  listed `uncovered₅`. The expected list: A3 `limitExceeded playOnWindow`; A15's and A32's `check`
  variants; `timeOut` for a role other than the thrower (P6); `limitExceeded pullPrep` (K4); P2's
  `pivotEstablished false`, unless P3 has closed it (re-checked). This **replaces** the stand-in-based
  coverage theorems `coverage` (P1, module), `coverage_P2`, `coverage_P3`, `coverage_P4` as the D2
  claim. They are kept as regression.

---

## 6. The global start: re-witnessing every candidate and GAP witness

### 6.1 Rules for the verdict (D5, D6, D7)

For every item below, Step B records one of these verdicts, with a theorem or a search line:
- **witnessed (global):** a `runPath5` path from `start₅ c` (both layer settings stated), and the
  failure re-proved **on `Step5`'s own candidates at the end state `t`** (`cands5 ag m t e`, the stage
  candidates computed from `t`'s P5 views), never on `proj₄ t`. The new clauses (`r_7_10_land`,
  `r_7_8_oob`, `r_4_5`, …) can fill a no-result or change a determinism set, so a P4 verdict does not
  carry over by projection. If the witness depends on no
  AUTO-DECISION and no stand-in alternative, it **becomes `GAP-NNN`** (new IDs from GAP-014, D7).
- **witnessed, provisional:** as above, but the path or the failing step uses an AUTO-DECISION
  (DEC-001 … DEC-011 and the new P5 DECs), so it is marked "provisional (depends on DEC-NNN)" (D5).
  Or it uses a P6 stand-in alternative (`Env5`, e.g. `injuryChoiceTO`), so it is marked "provisional
  (P6)". Or it touches a generic call remedy, so it is marked "provisional (P7)" (PLAN §6). It still
  becomes a GAP entry, never headlined.
- **not found:** no global path within the search bound (§6.3) and no hand path. It **stays a
  candidate**, with the reason (e.g. "needs a view combination Possession never produces"). It is never
  reclassified as an artefact without D6.
- **changes / gone:** the old witness no longer fails on the global path (e.g. a new clause fires). This
  is reported with the reason and the clause. A "gone" verdict, and a "changes" verdict that narrows an
  existing GAP, only append a dated line to the entry; the entry's type, strength and text change only
  after D6 (refuter verdict with quoted text **and** rules-reviewer APPROVE).
- **ID assignment:** new GAP IDs (from GAP-014) are assigned only after the P5 refutation labels are in
  and the reviewer has approved the family map. Until then the Step B report lists "GAP-to-be" rows.

Items that are **not** re-witnessed, because they were never failures or were classified with reasons in
an approved step: artefacts (A21, A34, the 19.1.6 ART); named frame classes and Meaningless classes
(QP1-5, QP1-5b, QP3-*, QP4-*); limitations (B22a, K17, K18); refinement findings (DEC-003; not gaps);
reading notes without a model situation (A12, A18, A30, F9 geometry, F15, F16, F20). Observations with
a witness (A17, S5, S12, F11, F23, K13) are logged under GAPS.md "Observations (not counted)" only if a
global witness exists.

Labels from refutation passes (P2, P4: "weakened", "artefact risk", "stands") are carried into the new
entry's history line verbatim. They are not applied as reclassifications (D6). Every new entry goes
through the P5 refutation pass (phase end, step 5).

**Distinct gaps:** an echo is filed under its parent entry, not as a new ID. The known echo links
from the reports are F19 → F1 / F2; F3 → F4 (folded by the refuter); S6 ↔ B18 ↔ P2's R1; F2 ↔ B18 ↔
P4's R3; B12 ↔ A1 ↔ A14; A24 ↔ GAP-007's "old G5"; F12 ↔ K1; K2 → K1; K9 → GAP-003. The reviewer
approves the family map before IDs are assigned.

### 6.2 Procedure (Step B, `Play/P5Witness.lean`, `Play/PlayGaps5.lean`)

1. **Lift harness witnesses.** Every witness that starts at `start₄` / `start₄air` / `start₃` /
   `start₃air` (P3 `PossWitness`, P4 `FieldWitness`, `PlayGaps3` / `PlayGaps4`, `w_A1_breach83`,
   `w_S6_B18`, the B / F witnesses) is replayed from `start₅ ⟨A, _⟩`. **Preference order:** a path from
   `airPrefix` or `catchPrefix` wherever one exists (the script first tries to reach the old witness's
   failing situation from these, e.g. a pick-up after the pull is caught and dropped, or a pass after
   `catchPrefix`); only otherwise `landPrefix ++ path` or `oobPrefix ++ path`, and then the theorem's
   docstring and the GAP entry carry **"via K14 reading R"**. The successor index of each step is recomputed by `scripts/Rewitness.lean`,
   which picks the candidate whose P4 projection equals the old step's successor. The theorem `wP5_<id>`
   states `runPath5 … = some t` and the failing check **re-stated on `Step5`'s candidates at `t`** (the
   stage that fails, with its P5 view and the P5 input), by `decide`. Verdict: persists / changes
   (reason) / gone (reason).
2. **P2 harness witnesses** (`gap001` … `gap012`, `gap003_injury`, `gap007_accepted`, `gap012_thrower`,
   `gap009_dead`, S-candidates with `start₂` paths). The P3 / P4 versions exist for every GAP
   (`PlayGaps3/4`), so these are lifted through step 1. S-candidates with only `start₂` paths are
   translated by hand: P2 stand-in events become the P3 events that produce the same view
   (`pickUp`, `catchDisc`, `possessionEstablished` …). Where no translation exists, search (step 3)
   is used.
3. **Module-only witnesses** (P1 A-candidates: env-reachable Calls slices with free views; P2 module
   witnesses; FieldLoc / Possession `ReachableEnv` rows). A decidable **match predicate** `matchX : G5 →
   E5 → Bool` describes the failing (view, slice, event, input) of the module witness (the
   `failure_lifts` premise). The global search (§6.3) reports the first state, if any, where it holds.
   The path is printed and then proved with `runPath5`.
4. **P5 candidates K1–K16:** hand paths first (§2 gives each one), then search. **K2 check (DEC-020):**
   after a goal, `call goal`, `respond contest`, `respond (cannotAgree previous)` (and the 14.2 retraction
   variant), Step B evaluates `score.goal` at `t`. If it is still `some _`, the finding "1.12 / 14.2 return
   vs Score's goal" is filed under K1, with K2 marked superseded.
5. **Existing GAP-001 … GAP-013:** `gapNNN_P5` from `start₅`, verdict persists / changes / gone,
   appended as a dated line to each entry (H5, append-only). GAP-011 (Calls-only, P1 witness) and
   GAP-013 (no Lean witness; time-out accounting, P6) get a global path if the search finds one, or the
   line "not re-witnessed: …".
6. **Every candidate ID** gets one row in a table in the Step B report: ID, source witness, method (1–4),
   verdict, GAP ID (if any), provisional dependencies, refutation label. The full list is A1–A35, S1–S13,
   B1–B24, F1–F26, P2's R1 / R2, P4's R2 / R3, and K1–K16.

### 6.3 The global search (`scripts/GlobalSearch.lean`, `lake exe globalsearch`, output `scripts/global-search-output.txt`)

BFS over `Step5 ag full`, with hash-consing, the P4 representative-event reduction (`Spot.rep`,
representative call roles where Calls' verdict does not depend on them, justified by
`calls_ignores_spot` and the existing factorisation lemmas), and both `AfterGoal` settings.

| Run | Seeds | Depth | Purpose | Budget estimate |
|---|---|---|---|---|
| G-pre | `start₅ A`, `start₅ B` | 6 | pre-pull and first contact: K3–K8, K10, K12, K16, A5 | ≤ 15 min |
| G-seed | the four prefix states × 2 receivers | 4 | everything P4 searched from `start₄` / `start₄air` (now from proved-reachable seeds), plus the 7.5 / 7.8 / landing alternatives | ≈ 4 × P4's 11 min |
| G-goal | goal states reached from the seeds (hand paths: pass, catch in the attacking end zone, `possessionEstablished … true`), then `pointStarts` | 4 | K1, K2, the masked list, the second point's pre-pull | ≤ 15 min |
| G-match | every match predicate of step 3 against all states visited by G-pre / G-seed / G-goal | — | module-only candidates | negligible |

Reported per run: no-result classes per stage under `alphabet` (triaged by script into named classes /
candidates / residue, as in P3 round 3); determinism sets per stage (each set within the module's
overlap list, or a finding); Inv-SP / Inv-F / Inv-P / G3 violations with their first paths; coverage
(events that fire some Core clause); and the order-independence check SP ↔ Env5. If a run exceeds its
budget, it is cut to the next lower depth, and the cut is stated (D8 evidence).

---

## 7. DEFERRED items (firm deadline: before the P5 Step B report)

### 7.1 DEFERRED-001 (refinement theorem 2)

This is discharged by `theorem2_land` / `theorem2_pickUp` (§5.2), against the real pull from `start₅`.
Then `alpha₅_start` is the P5 analogue of `alpha_start₂` / `alpha₄_start₄`, and `t1_families_P5`
re-checks the six theorem-1 families from the global start (persists / changes).

### 7.2 DEFERRED-003 item 2 (theorems 3 (ii), 3b, 4 at the seven anchors)

This is done first in Step B, before any other P5 work. Under E-P5-11 it is done on the P5 harness:
`tau₅` maps legacy events to P5 event lists using real Possession events (legacy `pass` ↦ `[pass,
catchDisc offence, possessionEstablished nm rep false]`, `pickUp` ↦ `[pickUp false]`, etc.).
`Canon₅` builds each anchor from `landPrefix`. Theorems 3 (ii), 3b and 4 are checked at the seven
anchors by `decide` on `runPath5`. **Projection lemma (DEC-022, to be proved):** `tau5_proj3 : ∀ anchor
a, ∀ legacy event e₀, runPath5 full (Canon₅ a) (tau₅ e₀) = some t → ∃ t₃, runPath3 full (proj₃ (Canon₅ a))
(proj₃E (tau₅ e₀)) = some t₃ ∧ proj₃ t = t₃` (`proj₃E` drops the P4 / P5-only events and maps
`possessionEstablished` to its P3 arguments), proved per anchor and per legacy event by `decide`. P3's
theorems 3 (ii), 3b, 4 at the anchors are then derived from it, not asserted. If `tau5_proj3` fails at an
anchor (a P5 clause changes the P3-visible result there), the failure is recorded as a refinement finding,
and the arbiter is asked through QUESTIONS.md before the report whether DEFERRED-003 item 2 is discharged
on P5 only (recorded in DECISIONS.md if so). If an anchor check does not fit the budget (P2's evidence: about 16 s per
state; seven anchors is about 2 min), the item is **escalated to the arbiter** through QUESTIONS.md
before the report. It is not re-deferred.

### 7.3 DEFERRED-003 item 5 (G3, Inv-P kernel proofs; StallCount's AS-view widening)

- DEC-021 widens StallCount's AS-view as a **new** definition `Stall.asViewP5`; the approved one stays
  as `Stall.asViewP2`. P2's `Stall.*` verdicts are reported under both. Every new no-result or
  determinism set that appears only on the widened views is logged as a candidate (D2, D7), never closed
  by a clause in P5. P3's G3 violation (B12 pass before the pivot, B24 13.2 turnover during a flight)
  stays a **logged finding** with its path; the widening makes G3 provable over reachable states, it does
  not erase the record.
- **Inv-P** (as restated in P3 round 3, with the two (c) residuals admitted) and **G3** (Possession's
  produced Stall view satisfies the widened AS-view) are proved as inductive invariants over `Reach5`
  (`reachable_inv`). Preservation is proved per module over only the fields each invariant mentions.
  Possession's part uses the `core_overlap` technique (symbolic, row files built in parallel; P3's
  evidence is about 48 min CPU for 47 rows). Calls, StartOfPlay, FieldLoc, Score and StallCount leave
  the mentioned fields unchanged or have small proofs.
- If the Possession preservation proof does not finish within the phase budget, the open rows are
  **escalated to the arbiter** with per-row time evidence before the report. They are not re-deferred.

DEFERRED-002 (universal 3b / 4) stays dated P10. It can now use `Canon₅`.

---

## 8. How P5 replaces the stubs

| Stub / stand-in | P5 replacement |
|---|---|
| `start₂`, `start₃`, `start₃air`, `start₄`, `start₄air` (stand-in starts, DEFERRED-001) | `start₅` + `prefix_*` theorems: each old start is a projection of a state proved reachable from `start₅` (§5.2) |
| `posStart`, `posStartAir` (PossEnv), `locStart`, `Loc.empty` (FieldEnv), StallCount `init` as start | `posStart₅`, `Loc.empty`, `Stall.init` as the real module starts; `posStart_reach`, `locStart_reach` |
| `DiscState.notInPlay` "driven by P5" (E-P3-1) | `Pos.Core.r_4_5` (enter), `Pos.Core.r_7_1` (leave); 8.1.1's source is real |
| `Live.lean` "8.1.1 owner P5" | the same definition, now reached |
| `Alpha.domB` "not before the pull, not the pull in the air (P5)" | unchanged definition; `theorem2_*` start inside `dom` |
| `AfterGoal` "stand-in for 4.1 and 4.5 (P5)" | 4.1 / 4.5.1 are now Core (`r_4_5` in every module). The layer stays switchable (E-P5-8), with `pointStarts` and `substitute` admitted. The masked list is re-classified (§4.6) |
| Calls' A-goal (conditional on `AfterGoal`) | `aGoal_P5` on `Reach5 true` |
| P1 §8 "P5 must reset Calls' slice at the start of a point" | `K.Core.r_4_5` |
| P1 §8 7.5 entitlement | `Calls.entitled` with `offTouched` (§3.3) |
| P1 `r_7_5_2_ground` "the brick restart is P5" | `FL.Core.r_7_5_2_brick` |
| P3 B4 "provisional P5", B13 / "pulling team catches the pull (7.7 / P5)" | K14, K12 |
| P4 F10 / F25 "provisional P5" | re-witnessed from a real pull; F25 → K15 with the SpecificText row |
| P4 `Score.goal : Bool` | `Score.goal : Option Team` (DEC-020) |
| P4 "Revisit at P5": `w_F4_besideAttackEZ` | comment added: `defendEZ` (in the spot) is relative to the **pre-catch** offence, so the interceptor now attacks that end zone (no proof change) |

---

## 9. Regression plan (P1–P4 re-run and explained, never patched)

### 9.1 Always

`scripts/regress.sh` (legacy hashes, no sorry / axiom / native_decide, legacy search byte-identical:
H1, must not change), `lake build`, `scripts/coverage.sh`.

### 9.2 Touches to approved modules

| ID | File(s) | Change | Check |
|---|---|---|---|
| T-E1 | `Event.lean` | 3 events + `LimitKind.pullPrep` | builds; pattern matches with `_` unaffected; exhaustive matches extended |
| T-C1 | `Calls*.lean`, `scripts/CallsSearch.lean` | `r_4_5` (53 clauses); `pointStarts` in the alphabet; `signalReady`, `pullReleased`, `limitExceeded pullPrep` outside; `entitled` gains `offTouched`; `core_overlap` re-proved (`r_4_5` is alone on its event) | P1 theorems rebuild; search re-run |
| T-S1 | `Stall*.lean`, `scripts/StallSearch.lean` | `r_4_5`, `r_7_5_1`, `r_7_5_1_check` (36); new view fields with defaults; `asViewP2` kept, `asViewP5` added (DEC-021) | P2 verdicts **re-run under both AS-views**; search re-run |
| T-P1 | `Poss*.lean`, `PossOverlap*.lean` | 6 constructors (56); `View.newPointDue`; AP-phys `pullReleased`; `posStart₅`; `causeOf_clause` re-proved; new overlap rows (`r_7_10_land` / `r_13_1_1`, `r_7_12_land` / `r_13_1_3`, `r_7_8_oob` / `r_11_4`, `r_7_8` / `r_8_1`) | P3 verdicts **re-run, not patched** |
| T-F1 | `FieldLoc.lean`, `FieldStage.lean`, `FieldTypes.lean`, `FieldOverlap.lean`, Score | `r_7_5_2_brick`, `FL.r_4_5`, `FS.r_4_5`; view field; **Score `goal : Option Team` (DEC-020)**, `r_14_1` records the scorer; `Score.det`, `Score.not_total`, `cause_shape` re-proved | P4 verdicts re-run, every change reported |
| T-H | `P2Harness`, `P3Harness`, `P4Harness`, witnesses, `PlayGaps*`, `Refine*` | new view fields default `false` / `none`; `entitled … false`; P4 harness reads `score.goal.isSome` (DEC-020); the harnesses and their starts unchanged | every witness rebuilds unchanged, or the change is reported |

### 9.3 Expected changes

| Output / theorem | Expected | Reason |
|---|---|---|
| `scripts/search-output.txt` | **no change** | H1 |
| `calls-search-output.txt` | new classes for `pointStarts` only (the `r_4_5` result; Meaningless without a goal view); no other class changes | T-C1 |
| `stall-search-output.txt` | `pointStarts` classes; AS-view widening may add `inAir`+pivot views (the classes listed) | T-S1, E-P5-10 |
| `poss-search-output.txt` (P3 harness, from `start₃air`) | **changes**: new determinism sets `[r_13_1_1, r_7_10_land]`, `[r_13_1_3, r_7_12_land]`, possibly `[r_13_1_4, r_7_8]` (equal results expected, so no set), `[r_11_4, r_7_8_oob]`; `w_B4` gains an alternative | T-P1, E-P5-4, E-P5-5 |
| `field-search-output.txt` | **changes**: the landing alternative (no turnover) appears from `start₄air`; `r_7_5_2_brick` sets need an offside call (in the representative set? if not, no change) | T-P1, T-F1 |
| P3 `not_det`, `not_det3` | still false; overlap list grows | T-P1 |
| P3 / P4 `total_full`, `total3_full`, `total4_full` | still true | frames unchanged |
| P4 `w_F10`, `w_B4_field`, `w_F6_*`, `w_F7`, `w_F25`, `w_B1_field`, `w_B4` | indices may shift (a new alternative on the landing); the failing step persists | E-P5-4 / 5; re-proved, each change reported |
| `coverage`, `coverage_P2/3/4` | unchanged (the new events are outside, or added only with real witnesses) | — |
| `field-search-output.txt`, `FieldWitness` printing | Score's goal printed as `some A` instead of `true` | DEC-020; not a class change |
| Refinement theorem-1 families (P2–P4) | persist | no StallCount clause changed on those paths |

### 9.4 Carried items

All GAP-001 … 013 and every candidate, re-witnessed from `start₅` (§6). The P2–P4 harnesses stay as
regression baselines; their witnesses are re-proved, not moved.

---

## 10. COVERAGE.md entries moved off UNMAPPED in P5

Prefixes: `SP.` = `UltimateLEAN.Play.Start.`, `Pos.` = `UltimateLEAN.Play.Possession.`, `FL.` =
`UltimateLEAN.Play.Field.Loc.`, `FS.` = `UltimateLEAN.Play.Field.Score.`, `K.` =
`UltimateLEAN.Play.Calls.`, `SC.` = `UltimateLEAN.Play.Stall.`, `Ev.` = `UltimateLEAN.Play.Event.`,
`P5.` = `UltimateLEAN.Play.P5.`, `Tm.` = `UltimateLEAN.Play.Teams.`.

| Rule | Category | Intended Lean name | Note |
|---|---|---|---|
| 4.1 | META | `P5.pointOver` | point end = `FS.Slice.goal`; read by `AfterGoal` and `newPointDue`; "a game consists of points" P9 (partial) |
| 4.4 | TYPE/CONST | `P5.start` | first point of the first half; second half P9 |
| 4.5 | TRANSITION | `SP.Core.r_4_5` | condition via `newPointDue`, whose projection uses the stub `P5.gameGoesOn` (DEC-018, P9) |
| 4.5.1 | TRANSITION | `SP.Core.r_4_5`, `K.Core.r_4_5`, `Pos.Core.r_4_5`, `FL.Core.r_4_5`, `FS.Core.r_4_5`, `SC.Core.r_4_5` | `newPoint_sync`; event `Ev.pointStarts` (DEC-012); K1 |
| 4.5.2 | TYPE/CONST | `P5.defends_after_4_5` | `zones_4_5_2` (relative zones unchanged) |
| 4.5.3 | TRANSITION | `Pos.Core.r_4_5`, `FS.Core.r_14_1` | scorer recorded at the goal (DEC-020), `offence := scorer.other`; K2 (superseded) |
| 5.1 | TYPE/CONST | `Tm.maxOnField`, `Tm.minOnField` | S4; unread (Q13) |
| 5.2 | TYPE/CONST | `Tm.Representative` | S4; read by 1.2.1 / 3.1 (P9) |
| 5.3 | TRANSITION | `SP.Core.r_5_3` | K6 |
| 6.1 | TYPE/CONST | `P5.InitialChoice` | pre-game choice = parameter of `start₅` |
| 6.1.1 | TYPE/CONST | `P5.InitialChoice.receiver` | |
| 6.1.2 | TYPE/CONST | `P5.InitialChoice.receiverDefends` | absolute shadow only (Q6) |
| 6.2 | TYPE/CONST | `P5.InitialChoice` | |
| 7.1 | TRANSITION | `Pos.Core.r_7_1` | |
| 7.1.1 | INPUT | `Ev.limitExceeded` | `LimitKind.pullPrep`; uncovered (K4) |
| 7.2 | TRANSITION | `SP.Core.r_7_2_signal`, `SP.Core.r_7_2_pull` | K3 |
| 7.3 | INPUT | `Ev.call` | `violation falseStart` |
| 7.4 | INPUT | `Ev.call` | `violation offside` |
| 7.5 | TYPE/CONST | `K.entitled` | with `SP.Slice.offTouched`; A22 class; K7, K16 |
| 7.5.1 | TRANSITION | `SP.Core.r_7_5_1_res`, `SP.Core.r_7_5_1_pivot`, `SP.Core.r_7_5_1_restart`, `SC.Core.r_7_5_1`, `SC.Core.r_7_5_1_check` | QP1-1; DEC-017; `fs_sync` (DEC-014); K8, K9 |
| 7.6 | TYPE/CONST | `SP.lineupBinds` | |
| 7.7 | TYPE/CONST | `SP.breach_7_7` | no consequence (K12) |
| 7.8 | TRANSITION | `Pos.Core.r_7_8`, `Pos.Core.r_7_8_oob` | DEC-016; `r_7_8_disjoint`; K15 |

That is 23 rows: Section 4 (6), Section 5 (3), Section 6 (4), Section 7 (10). After P5: Section 4 keeps
4.2, 4.3 (P9); Section 5 keeps 5.4 (P9, S6); Section 6 keeps 6.3 (P9), 6.4 (P9, S6); Section 7 has no
UNMAPPED row.

**Re-targets** (rows already mapped):

| Rule | Now | After P5 |
|---|---|---|
| 7.5.2 | TRANSITION `K.Core.r_7_5_2_ground` ("partial: brick restart P5") | + `FL.Core.r_7_5_2_brick`; "partial" removed |
| 7.10 | TRANSITION `FL.Core.r_7_10` | + `Pos.Core.r_7_10_land` (possession half, DEC-015; K14) |
| 7.12 | TRANSITION `FL.Core.r_7_12_*` | + `Pos.Core.r_7_12_land` |
| 8.1.1 | TYPE/CONST `P.dead_8_1_1` ("stand-in view field, owner P5") | same target; note: source `Pos.Slice.disc = notInPlay`, entered by `Pos.Core.r_4_5` / `start₅`, left by `Pos.Core.r_7_1` |
| 11.5 | TYPE/CONST `F.discInBounds` | note: "when play starts" = `Ev.pullReleased` |
| 13.1.4 | TRANSITION `Pos.Core.r_13_1_4` | note: 7.8 (`Pos.Core.r_7_8`) has the same result |
| 14.2 | TRANSITION (Calls) | note: K1 (vs 4.5.1) |
| 14.4 | TRANSITION `FS.Core.r_14_1` | note: the point ends here (4.1, `P5.pointOver`); the scoring team is recorded (DEC-020) |
| 15.4–15.6 | TYPE/CONST `K.entitled` | note: `entitled` gains `offTouched` (7.5) |

**Optional `Def:` rows added:** `Def:Pull` TRANSITION `Pos.Core.r_7_1`; `Def:Play` TYPE/CONST `P5.inPlay`.

**Not moved (owners):** 4.2, 4.3, 6.3 (P9, S2); 5.4, 6.4 (P9, S6); Section 3 (P9, S4); 20.2 (P6; P5
supplies the readiness window and K5); 1.x (P10).

---

## 11. Step B order and deliverables

1. DEFERRED-003 items 2 and 5 (§7.2, §7.3): done, or escalated, before anything else is reported.
2. T-E1, `StartTypes`, `Start`, `StartStage`, `StartEnv`, `StartProps` (module theorems, §5.1), `Teams`.
3. Touches T-C1, T-S1, T-P1, T-F1, T-H, with P1–P4 re-runs (§9).
4. `P5Harness` (start, prefixes, `aGoal_P5`, `newPoint_sync`, `fs_sync`, `zones_4_5_2`,
   `meaningless_agree`), `Refinement5` (theorem 2 via reading R, `t2_readingL`, theorem-1 families,
   `tau5_proj3`).
5. `P5Precedence` (§5.3), `P5Coverage` (`coverage_P5`).
6. `scripts/Rewitness.lean`, `scripts/GlobalSearch.lean` and its output; `P5Witness`, `PlayGaps5`
   (§6); GAPS.md new entries (GAP-014 …) and appended lines; the family map, for review before IDs are
   fixed.
7. COVERAGE.md (§10), REPORT.md §10 alphabets and the frame classes QP5-*; the `w_F4_besideAttackEZ`
   comment.
8. `scripts/regress.sh`, `lake build`, `scripts/coverage.sh`. Nothing is committed.
