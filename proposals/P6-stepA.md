# P6 Step A: Stoppages (proposal, no Lean), revision 4

Revision 4 applies rules-reviewer round 2 (CHANGES, items 1–5 and the non-blocking items) and the
DEC-035 addendum:

| # | Review item | Change | Where |
|---|---|---|---|
| V1 | 1 | L36 relabelled: a Core overlap that no layer resolves, only because SpecificText needs full guard inclusion; on the overlap `r_20_4`'s scope is narrower (20.4: "when their team has no remaining time-outs"). Step B lemma `r_20_4_held_incl` (restricted inclusion: `r_20_4` guard ∧ `disc = held _` → `r_20_3` guard). L36 is flagged for the refutation pass and is never headlined. The same wording is used in §0.3, the §5.3 row, the GAP-009 row and the COVERAGE 20.3 row. The precedence machinery is unchanged | §0.3, §2, §5.2, §5.3, §6, §8 |
| V2 | 2 | E-P6-9 cites the DEC-035 addendum; `injuryDrop` is in Possession's alphabet only. `injuryDrop_sync` is also removed from the DEC-030 condition list (coordinator note) | §0.2, revision-2 table |
| V3 | 3 | QP6-fsTO's guard widened to `phase ∉ {pre, running}` (else `phase = after` with `fs = restartAsTO` was unclassified). QP6-fsTO changes P5's R-full results globally (the P4/P5 stand-in always admitted `timeOutEnds`, `P4Harness.lean` `envCands`). New §6.2 lists every affected item with its verdict, marked "changes (QP6-fsTO)" and re-witnessed under `full`. §5.1 / §5.4 `not_total` under `alphabet` expect the QP6-fsTO instances; failures reported per module | §5.1, §5.4, §6.2 |
| V4 | 4 | `fact_checkedIn` also has no clause with `inj.status = subChosen` (the announced substitution and the opponent's 19.3 right would be silently dropped): L27 (a) extended | §1.4 row 29, §2 L27 |
| V5 | 5 | L34 split: (a) the Core no-result (no `ST.r_4_5` at `pointStarts` while a choice is pending, both `AfterGoal` settings; gap candidate); (b) the extra blocking by `AfterGoal` (a layer effect, listed with the layer, never a gap). The resets of `phase = running` and `techAfter = true` by `ST.r_4_5` are listed with L34 | §1.6, §2, §4.3 |
| V6 | non-blocking | GAP-009: the held-disc live witness is primary, the in-air one is an extra; REPORT.md says a frame default carries 20.3.2; Step B confirms that the `thrower` role denotes the releaser while the disc is in the air (L37) | §6, §8, §2 L37 |

Revision 3 history follows.

Revision 3 applies rules-reviewer round 1 (CHANGES, items 1–10 and the cheap non-blocking items):

| # | Review item | Change | Where |
|---|---|---|---|
| R1 | 1 | `r_19_3_opp` loses "(and not the first guard)" and the `eq = false` restriction; its overlap with `r_19_3` (the opponent's substitution is itself after an injury or due to equipment) is new candidate L32; no text ranks them, so no §5.3 row | §1.3, §2 |
| R2 | 2 | `r_19_3`, `r_19_3_wound`, `r_19_2_1_2_subbed` fire on `status ∈ {choice, subChosen}`: the substitution itself is the choice "to be substituted"; `playerChoice sub` stays as the optional announcement | §1.3 |
| R3 | 3 | `r_19_1_1` gains the guard `inj = none` (as `r_19_2_1_2_limit` has); a second injury or wound while a record exists is a Stoppages no-result, logged as L33 (limitation of the single record, not a gap candidate) | §1.1, §1.2, §2 |
| R4 | 4 | Silent discards removed: `fact_checkedIn` also needs `techAfter = false` (else L27 (b)); `ST.r_4_5` needs `inj.status ∉ {continuing, choice}` (else L34); `fact_checkedIn` with `phase ∈ {pre, running}` has no clause (L35) | §1.4, §1.6, §2 |
| R5 | 5 | `r_20_4`'s exact disc guard is `live` only (Definitions "Thrower" includes the player who has just thrown); guard inclusion in `r_20_3` fails, so the SpecificText row is withdrawn: the held-disc overlap at 0 stands under every layer (L36); new candidate L37 (thrower with the pass in the air, time-outs left) | §1.4, §2, §5.3, §6 |
| R6 | 6 | `r_7_5_1_toEnd` removed; its situation is the named class QP6-fsTO. `r_19_1_4_note` removed and `injuryDrop` taken out of Stoppages' alphabet (no Stoppages clause mentions it); `injuryDrop_sync` dropped | §1.1, §1.4, §3.4, §4 |
| R7 | 7 | The injury → pass in the air → goal path is L34 (19.1.6 vs 4.5.1), listed among the effects of `AfterGoal` on | §2, §4.3 |
| R8 | 8 | D5 marks for DEC-027 on every item whose failing step reads the cause (L6 both parts, L8, L29, L30, L5, L7, GAP-012, GAP-013); L27 holds for all three causes (not provisional) | §2, §6 |
| R9 | 9 | §4.3 candidate list corrected (L3, L24 removed; L32–L38 added); L38: `equipmentFix` in dead play without a stoppage | §2, §4.3 |
| R10 | 10 | COVERAGE re-target: `Def:Affect the play` gains `Ev.affectsPlay` | §8 |
| R11 | non-blocking | 20.3.2 → META (realised by FieldLoc's alphabet frame); both scopes for `throwerSame_20_3_3` (L13) and the wound question under 20.3.1's "except for injury" (L14); QP6-phys class size in REPORT.md; reachability of `r_19_2_1_2_limit`'s window; the `otherStoppage` projections checked against P5 | §1.4, §2, §3.2, §5.2, §8, §9 |

Revision 2 history follows.

Revision 2 applies the arbiter's DEC-026 … DEC-035 (DECISIONS.md). Map: Q-P6-1 → DEC-026 (option (b)),
E-P6-1 → DEC-027, 2 → DEC-028, 3 → DEC-029, 4 → DEC-030, 5 → DEC-031, 6 → DEC-032, 7 → DEC-033,
8 → DEC-034, 9 → DEC-035.

| # | Change | Where |
|---|---|---|
| 1 | DEC-026: `r_20_2` / `r_20_3` have no allotment guard and no decrement in Core; new switchable layer `TOAccounting` (non-Core, default on) decrements on a 20.2 / 20.3 time-out when the count is > 0, and adds nothing at 0; new missing case L31 ("no rule says that calling a time-out uses one up"); every verdict states the `TOAccounting` setting | §0.3, §1.4, §4.4, §5 |
| 2 | L3, L24, L25 re-stated under (b); the `r_20_3` / `r_20_4` overlap at 0 in live play is a **Core** overlap under both layer settings (SpecificText row) | §1.4, §2, §5.1, §5.3 |
| 3 | `gap009_P6` (and `gap013_P6`) at n = 1 after a granted time-out are provisional (DEC-026): they need `TOAccounting` on | §6 |
| 4 | DEC-030's conditions: `tech_sync`, `granted_sync` and `seq_swap_of_ignores` (both ways) are proved (`injuryDrop_sync` dropped in revision 3, R6; DEC-035 addendum), not only planned; every one-sided firing is a finding | §4.2, §5.2, §9 |
| 5 | DEC-033's condition: unequal counter pairs are shown reachable from `start₆`, or REPORT.md lists the unreached ones as a limitation | §5.2, §9 |
| 6 | DEC-031's REPORT.md note (deviation from PLAN §2.3), with DEC-028's limitation and the `TOAccounting` layer entry | §4.3, §9 |
| 7 | §0.2 cites the DECs; provisional marks name the DEC numbers (D5) | §0.2, §2, §6 |

Scope (PLAN.md §2.3 "Stoppages", §6 row P6): 19, 20 (with time-out accounting), 10.3, 19.3
substitution as its own event (Q15). 5.3 was done with StartOfPlay in P5 (`SP.Core.r_5_3`). P6 also
carries:
- the replacement of the stand-in environment (`P2.EnvSlice` / `P4.Env4Slice`, `Env4Evt.injuryChoiceTO`,
  the signal `EnvSig.timeOutAvailable`) by a real module, in a new harness `P6Harness` (the P2–P5
  harnesses stay as regression baselines);
- the time-out allotment parameter n ∈ {0, 1, 2} (standing answer Q1) and its missing-case entry;
- GAP-013 (no Lean witness so far), GAP-015 (d) (= GAP-016, "pending P6"), the P5 candidate "a
  time-out called inside the 7.5.1 procedure" (`wFsSyncA_timeOut`), P2 candidate R2 (20.3's
  thrower-only time-outs), P2 candidates S9 / S10, P1 candidates A20 and A25 (the S5 hook), and the
  "provisional P6" marks on GAP-009, GAP-012, GAP-015 (d) and on every witness that uses the stand-in
  event `injuryChoiceTO` (§6).

Stoppages is a tier-2 module (PLAN §2.2), a sibling of StartOfPlay (P5) and Infractions (P7). It reads
Calls' outcome on the same event and the pre-state of every module through its view.

All quotations were checked against a fresh `pdftotext -layout` extraction of
`refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`. Every rule number cited exists in that file.

**No open question.** Q-P6-1 is settled by DEC-026 (option (b)); the encoding choices E-P6-1 … E-P6-9
are DEC-027 … DEC-035 (AUTO-DECISIONs). Everything else is settled by a standing answer (Q1, Q8, Q13,
Q15, Q17, QP1-1, QP1-5, QP1-6, S5), by D1 applied to stated readings, or by D2. Candidates that depend
on an AUTO-DECISION are marked "provisional (depends on DEC-NNN)" (D5).

---

## 0. Standing answers applied, encoding choices, open question

### 0.1 Standing answers

| Item | Rule | Effect here |
|---|---|---|
| Time-out allotment | Q1 (c) | A parameter n ∈ {0, 1, 2}; both teams start with n (E-P6-7). The missing allotment is logged as a missing case (candidate L1, §2). The period of the allotment (game, half) and any reset are not stated either; P6 resets nothing (D2), P9 owns half time. |
| No clock | Q8 | 20.2 / 20.3's "seventy-five (75) seconds" is the existing input event `timeOutEnds`; 19.2.1.2's "seventy (70) seconds" is a new `limitExceeded (wound r)`. 10.3's "briefly" is not timed. |
| Roles, not players | Q13 | "The injured player", "the thrower", "substitute players" are roles. 19.3.1 ("take on the full state (location, possession, stall count etc)") needs no slice change outside StallCount's existing `r_19_3_1`. |
| Substitution is its own event | Q15 | `substitute r eq` (E-P6-3 adds the 19.3 judgment `eq`). GAP-006 stays as in P2–P5. |
| Unknowing continuation | Q17 (a) | 19.2.3 "if play has continued unknowingly" uses the existing event `unknowingContinuation` (shared with 13.12, Possession). |
| Acceptance explicit; remedy at resolution | Q4, QP1-1 | An injury or technical call is resolved by Calls as before. The 19.1.2 / 19.1.3 choice is its own event (`playerChoice`), admitted before and after Calls' resolution (D1 on the unstated timing; S10, L7). |
| Calls owns stop/continue | QP1-6 | 19.1.6 (continue) and 19.2.1 (stop) stay in Calls. Stoppages owns the consequences: choice, charge, substitution rights, the time-out phases, 19.2.3's outcome. |
| Spirit Stoppage | S5 (Q11 superseded) | 1.7.4 stays INPUT (`call spirit …`, stop by `K.Core.r_16_1_attempt`, P1). Its missing procedure is A25. P6 adds no Stoppages clause for it (D2: no procedure in the text); §1.6 states the hook. |
| Last non-disputed thrower | Q3 | 19.2.3.2 "the disc goes back to the thrower" is the current thrower (the thrower of the pass in the air, or of the play that continued). |
| Game layer | S2 | Half time and a reset of the allotment are P9. |
| Appendices | S7 | Not needed. |
| DEC-014 | DECISIONS.md | Precedent for E-P6-4 (per-module constructors reading the pre-state, plus sync theorems, instead of a same-event remedy signal). |
| DEC-017 | DECISIONS.md | 7.5.1 R-full / R-proc stay as encoded. P6 decides nothing about charging the 7.5.1 "as if" time-out to the allotment: D2 (silent), candidate L21. |
| DEC-019 | DECISIONS.md | `AfterGoal` admits neither `timeOut` nor the new events after a goal (unchanged set plus nothing): a 20.2 time-out is "after the start of a point", which needs `pointStarts` first. |
| DEC-025 | DECISIONS.md | Precedent: a clause whose only effect is "nothing changes" cannot be a second reading of an "if" clause. Applied to A20 reading (ii) (§1.3, L10) and to the second reading of 19.3 for wounds (L11). |

### 0.2 Encoding choices (AUTO-DECISIONs DEC-027 … DEC-035)

Each row is accepted by the arbiter as written; the DEC is given in the first column. Conditions the
arbiter attached are in §4.2 (DEC-030), §5.2 (DEC-033) and §9 (REPORT.md notes, DEC-028, DEC-031).

| ID | Choice | Rule applied | Why |
|---|---|---|---|
| E-P6-1 (DEC-027) | **The injury cause is a parameter of the injury call:** `CallType.injury (c : InjuryCause)`, `InjuryCause := notByOpponent \| byOpponent \| byOpponentFoul`. Calls ignores it (`toSlotKind` unchanged; theorem `calls_ignores_injuryCause`). | CLAUDE.md convention 2 (the judgment is an input), then D4 (a), (c) | 19.1.2 / 19.1.3 need "caused by an opponent" at the choice, and 19.1.6 needs "the result of a foul by an opponent" at the end of the continuation, an event that cannot carry it (`possessionEstablished`, `discDown`). The cause belongs to the injury (19.1.5: the stoppage "is considered to have been called at the time of the injury"). The alternative (the cause on `playerChoice`, plus a new event for 19.1.6) adds an event with an ordering of its own and cannot express L8. Three values, not two Bools: a foul by an opponent that injures is caused by that opponent; the fourth combination has no reading (D3 checked: no reading needs it). Adds 48 event values, no slice state outside Stoppages. |
| E-P6-2 (DEC-028) | **The caller of an injury call is the injured player** (its role and side). A team-mate's call (19.1.1 "or by any player on the injured player's team") is the same event. | D4 (b), (c) | Nothing in 19 depends on which team-mate calls. This is the convention of every earlier witness (`gap012_thrower`: "call injury thrower"). Limitation: a call by an opponent of the injured player is not expressible (19.1.1 gives it no consequence either). |
| E-P6-3 (DEC-029) | **`substitute (r : Role) (eq : Bool)`**: `eq` is the judgment "due to illegal or faulty equipment" (19.3). StallCount and StartOfPlay ignore it (`stall_ignores_subEq`, `start_ignores_subEq`). | Convention 2, then D4 (b) | The reason for a substitution is a judgment about that event. Storing an "equipment issue" in the slice would infer the reason from the state (10.3's extension need not end in a substitution). 4 → 8 event values. |
| E-P6-4 (DEC-030) | **No `Remedy` type and no `par` in P6.** Stoppages' only same-event output is `granted : Bool` (a 20.3 time-out begins), which replaces the stand-in's `EnvSig.timeOutAvailable` for StallCount's `fact_timeOut`. Possession reacts to 19.1.4 and 19.2.3 through its own constructors, which read Stoppages' **pre-state** through its view; theorems `tech_sync` and `granted_sync` (§4.2). The pipeline stays `seq` with Start and Stop swappable (`seq_swap_of_ignores` both ways). `Remedy` and `par` arrive with P7, where two non-quiet siblings first exist. | D4 (b), DEC-014 precedent | PLAN §2.3 lists a Stoppages `Remedy`. Every consumer in P6 can read the deciding fact from the pre-state on the same event, as with 7.5.1 in P5. A `Remedy` input would change Possession's input type and every P3–P5 statement over it, for no case P6 needs. PLAN §2.2's 20.4 "would-be count" signal is not built: its base is GAP-009's missing case (D2, §1.4 row 20.4). |
| E-P6-5 (DEC-031) | **20.3.4 / 20.3.5 are TYPE/CONST** (a decidable ordering predicate), not restart sub-steps with events. | Convention 3, D4 (b) | No rule attaches a consequence to these steps, positions are not modelled (Q7; 10.2 is TYPE/CONST `K.restore10_2` for the same reason), and a `positionsSet` event would only create no-results. Deviation from PLAN §2.3 ("restart sub-steps 20.3.4 → 20.3.5"), stated here. |
| E-P6-6 (DEC-032) | **19.2.3's judgment is a new Stoppages / Possession event `affectsPlay (b : Bool)`** ("the call or issue did / did not affect play"; Definitions "Affect the play"). | Convention 2, D4 (b), (c) | The existing `claimAffected` (16.2.4.2.1) is a different judgment ("the calling team believes"), and `respond noEffect` (16.3) is an agreement of "the players involved". Reusing either would make Calls react too. |
| E-P6-7 (DEC-033) | **One n for both teams.** `start₆ (c : InitialChoice) (n : Fin 3)` sets both counters to n. | D4 (b) | Q1 says "a parameter n per team; results for n ∈ {0, 1, 2}". Asymmetric pairs add runs, and every witness needs only "the team of the caller has k left". No symmetry theorem is claimed. |
| E-P6-8 (DEC-034) | **"Called while the disc is in the air" (19.2.3) is `disc.isInAir` at the technical call**, recorded in Stoppages (`techAfter`). Calls' `throwInvolved` is not reused: it also counts a caught disc. | D4 (a), (c) | "In the air" excludes a caught disc. One owner: Stoppages records its own fact. |
| E-P6-9 (DEC-035; DEC-035 addendum) | **19.1.4's drop is a new event `injuryDrop`** ("the player has dropped the disc due to the injury"), in Possession's alphabet (DEC-035 addendum: removed from Stoppages' alphabet, with `r_19_1_4_note` and `injuryDrop_sync`). | Convention 2, D4 (b) | A held disc cannot reach the ground in the existing model (`downable` is false on `held`), so no existing event expresses it. Consequence for precedence: 19.1.4 has no overlap with 13.1.1 only because of this encoding (§5.3, SpecificEncoding row, reported, not used). |

### 0.3 Q-P6-1 settled: DEC-026, option (b)

**Calling a time-out (20.2, 20.3) does not decrement the allotment in Core** (D2: no sentence states the
update). The presupposed default goes into a named switchable layer **`TOAccounting`** (non-Core,
listed in REPORT.md's layer list, **default on**, D4 (c), DEC-019 precedent):
- with the layer on, a step on which `ST.Core.r_20_2` or `ST.Core.r_20_3` fires also decrements the
  caller's team (20.2: `team(r)`; 20.3: the offence) **when that team's count is > 0**; at 0 the layer
  adds nothing (no guard, no stop, no no-result of its own);
- it is a post-stage transform of Stoppages' result inside `Step6 ag ta m` (`ta` = the layer switch),
  never a Core guard, never an Assume or Meaningless predicate; `toAccounting_mono`: the layer changes
  only `toLeftA` / `toLeftB`, so every step with it on is a step with it off up to those two fields.
- Every P6 verdict states its `TOAccounting` setting; the global search reports both.
- New missing case **L31**: "no rule says that calling a time-out uses one up" (with L1).
- Unchanged under every setting: the 19.1.2 / 19.2.1.2 "charge their own team with a time-out"
  decrements are Core (the text's own word); the 7.5.1 "as if" time-out charges nothing (D2, L21).
- Consequence reported, not avoided: with no allotment guard on `r_20_3`, at 0 in live play `r_20_3`
  and `r_20_4` overlap **in Core under both layer settings** (revision 3: no SpecificText row, since `r_20_4` also covers a thrower whose pass is in the air). L36 is a Core overlap that no layer resolves, only because SpecificText needs full guard inclusion; on the overlap `r_20_4`'s scope is narrower (20.4: "when their team has no remaining time-outs"); it is flagged for the refutation pass and never headlined.
- Provisional (D5, depends on DEC-026): every verdict or witness that needs a 20.2 / 20.3 decrement,
  i.e. that holds only with `TOAccounting` on.

---

## 1. Clause list

Notation: Owner `ST` = Stoppages (`UltimateLEAN.Play.Stop`), `Pos` = Possession, `K` = Calls, `SC` =
StallCount, `FL` = `Field.Loc`, `SP` = StartOfPlay. "C" = Core constructor, "J" = judgment (event
input), "T" = type / constant / predicate, "M" = meta. `team(r)` = the team of role `r` in the
pre-state. `toLeft t` = team `t`'s remaining time-outs.

### 1.1 19.1 Injury Stoppage

| # | Rule | Quotation (this edition) | Encoding |
|---|---|---|---|
| 1 | 19.1 | "Injury Stoppage" (heading) | T `CallType.injury` (E-P6-1). |
| 2 | 19.1.1 | "An injury stoppage, “Injury”, may be called by the injured player, or by any player on the injured player's team." | C `ST.Core.r_19_1_1` on `call (.injury c) r _ _` when Calls' outcome on the event opened the call (`made .injury _ true` or `continues`) **and `inj = none`** (R3): `inj := some ⟨team(r), injury c, thrower := (r = thrower ∧ disc held), status⟩` with `status := continuing` if Calls' outcome is `continues` (19.1.6), else `choice`. E-P6-2. If Calls did not open the call (slot occupied), Stoppages has no clause: class QP6-call (Calls' verdict owns it). With a record already present (an earlier injury or wound whose stoppage has not ended) there is no clause: L33 (the single record is a stated limitation; the obligation of the first record is never overwritten). |
| 3 | 19.1.2 | "If the injury was not caused by an opponent, the player must choose either to be substituted, or to charge their own team with a time-out." | C `ST.Core.r_19_1_2_sub` (`playerChoice sub`, cause `notByOpponent`, status `choice`, Calls not `continuing`): status `subChosen`. **Two readings (D1, GAP-012):** C `ST.Core.r_19_1_2_charge` (R-charge: only the allotment): `toLeft inj.team -= 1`, status `charged`; C `ST.Core.r_19_1_2_chargeTO` (R-full: a 20.3 time-out): the same and `phase := running`. Both are defined only when `toLeft inj.team > 0` (the decrement of a `Fin 3` at 0 is undefined): GAP-013 (L6). `playerChoice stay` with cause `notByOpponent` has no clause (L6). Existing `SC.Core.r_19_1_2_timeOut` reads `injuryChargedTO := (inj.status = charged)`. |
| 4 | 19.1.3 | "If the injury was caused by an opponent, the player may choose to stay or to be substituted." | C `ST.Core.r_19_1_3_stay` (status `stayed`), C `ST.Core.r_19_1_3_sub` (status `subChosen`), for cause `byOpponent` or `byOpponentFoul`. `playerChoice chargeTO` here has no clause (L29). |
| 5 | 19.1.4 | "If the injured player had established possession of the disc, and the player has dropped the disc due to the injury, that player retains possession of the disc." | C `Pos.Core.r_19_1_4` on `injuryDrop` (E-P6-9), guard `v.injuredHolder` (Stoppages view: `inj` of kind `injury _`, `thrower = true`, `team = offence`) and `disc = held _`: **post-slice unchanged** ("retains possession"; the clause states retention, it is not a frame default; DEC-025's test is met: the effect is the clause's own consequent). Stoppages has no clause on `injuryDrop` (19.1.4 gives Stoppages no consequent), so the event is outside Stoppages' alphabet (R6); Possession reads Stoppages' pre-state through `injuredHolder`. |
| 6 | 19.1.5 | "The injury stoppage is considered to have been called at the time of the injury, unless the injured player chooses to continue play before the stoppage is called." | J (event order, Q8): the `call (.injury _)` event is placed at the moment 19.1.5 names (the injury, or later if the player continued). Limitation L26: events between an injury and a later actual call (9.6.1's x, 19.1.6's "in the air") cannot be told apart from events after the call. |
| 7 | 19.1.6 | "If the disc was in the air when the injury stoppage was called, play continues until either a player establishes possession, or the disc hits the ground. If the injury is not the result of a foul by an opponent, the completion or turnover stands, and play restarts there after the stoppage." | First sentence: existing `K.Core.r_19_1_6`, `K.Core.r_19_1_6_end` (P1). Second sentence: C `ST.Core.r_19_1_6` on Calls' outcome `continuationEnded .injury _` with `inj.status = continuing` and cause ≠ `byOpponentFoul`: status `choice`. "Stands": Possession has already applied the physical result on that event (Calls was `continuing`, so not dead); theorem `stands_19_1_6` (no later clause before the check-in reverts it, checked on every reached state). With cause `byOpponentFoul` no clause fires (L8). |

### 1.2 19.2 Technical Stoppage

| # | Rule | Quotation | Encoding |
|---|---|---|---|
| 8 | 19.2 | "Technical Stoppage" (heading) | T `CallType.technical`. |
| 9 | 19.2.1 | "Any player who recognises a condition that endangers players, including if a player has an open or bleeding wound, should call a technical stoppage by calling “technical” or “stop”. Play must stop immediately." | Existing `K.Core.r_19_2_1` (stop). New C `ST.Core.fact_technical` on the technical call that Calls opened: `techAfter := disc.isInAir` (19.2.3's first condition, E-P6-8). Re-target only. |
| 10 | 19.2.1.1 | "A team-mate, coach, or designated official, should actively alert players to any condition that endangers players." | J `Event.call` (technical): the alert reaches the model only as a player's technical call; coaches and officials are not agents (Q13). |
| 11 | 19.2.1.2 | "A player who has an issue regarding an open or bleeding wound has seventy (70) seconds to effectively address the issue. If they need additional time to address the issue, they must choose either to be substituted, or to charge their own team with a time-out." | C `ST.Core.r_19_2_1_2_limit` on `limitExceeded (wound r)` (new `LimitKind.wound (r : Role)`, Q8) with a technical call pending in Calls (19.2.1.2 is a sub-clause of 19.2.1, which links the wound to the technical stoppage) and `inj = none` (with a record present: no clause, L33): `inj := ⟨team(r), wound, r = thrower ∧ held, choice⟩`. Choice: C `ST.Core.r_19_2_1_2_sub`; **two readings as 19.1.2 (D1, GAP-012 (c)):** C `ST.Core.r_19_2_1_2_charge`, C `ST.Core.r_19_2_1_2_chargeTO` (same effects and the same `toLeft > 0` definedness as row 3). A wound limit during a non-technical stoppage: no clause (L12). |
| 12 | 19.2.2 | "The thrower may call a technical stoppage during play to replace a severely damaged disc." | J `Event.call` (technical by the thrower; "severely damaged disc" is the caller's judgment). The stop is `K.Core.r_19_2_1`. Related reading note L17 (10.3 "active play may not be stopped for this purpose"). |
| 13 | 19.2.3 | "After a technical stoppage called while the disc is in the air, or if play has continued unknowingly:" | C `ST.Core.fact_technical` (row 9) and C `ST.Core.r_19_2_3_cont` (`unknowingContinuation` with a technical call pending: `techAfter := true`). |
| 14 | 19.2.3.1 | "If the call or issue did not affect play, the completion or turnover stands, and play restarts there;" | C `ST.Core.r_19_2_3_1` (`affectsPlay false`, `techAfter`, technical pending): `techAfter := false`. C `Pos.Core.r_19_2_3_1` (same guard from the views, E-P6-4): the play's result stands. Effect: if the disc came down during the stopped play after a throw by the offence (`disc = onGround _` with the down withheld by `r_8_1`), the 13.1 transfer (cause `down`, DEC-011); if the defence caught it, the 13.1.2 transfer; otherwise unchanged. Step B states the effect per disc state; if Possession's dead-play state does not keep enough to tell "turnover" from "completion", that is reported as a finding (L10), not patched with new state. |
| 15 | 19.2.3.2 | "If the call or issue did affect the play, the disc goes back to the thrower." | C `ST.Core.r_19_2_3_2` (`affectsPlay true`): `techAfter := false`. C `Pos.Core.r_19_2_3_2`: the disc is returned to the thrower (the effect Possession already uses for Calls' `returnToThrower`, current thrower, Q3). |

### 1.3 19.3 Substitution after injury or equipment

| # | Rule | Quotation | Encoding |
|---|---|---|---|
| 16 | 19.3 | "If a player is substituted after an injury, or due to illegal or faulty equipment, the opposing team may also choose to substitute one player." | C `ST.Core.r_19_3` on `substitute r eq` when (`inj.status ∈ {choice, subChosen}`, kind `injury _`, `team(r) = inj.team`) or `eq = true`: `oppMay := some team(r).other`; `inj := none` in the first case; `markerSwitched` updated as in row 27 when `r = marker`. The substitution itself is the injured player's choice "to be substituted" (19.1.2, 19.1.3), so `status = choice` suffices (R2); `playerChoice sub` (`subChosen`) is the optional earlier announcement of the same choice. C `ST.Core.r_19_3_opp` on `substitute r eq` (any `eq`: 19.3 states no reason for the opponent's substitution) with `oppMay = some team(r)`: `oppMay := none` ("one player"). No exclusion against `r_19_3`: when the opponent's substitution is itself after an injury of theirs or due to equipment, both fire with different results (`oppMay := none` vs `oppMay := some team(r).other`): L32 (R1). **Wound substitutions, two readings (D1, L11):** C `ST.Core.r_19_3_wound` (a 19.2.1.2 wound is "an injury": as `r_19_3`) and C `ST.Core.r_19_2_1_2_subbed` (it is not; both on `status ∈ {choice, subChosen}`, R2: the substitution executes 19.2.1.2's choice, `inj := none`, `oppMay` unchanged). The second has its own consequent (the chosen substitution is carried out), so it is not a DEC-025 "nothing changes" reading. `oppMay` has no expiry (D2; L18). |
| 17 | 19.3.1 | "Substitute players take on the full state (location, possession, stall count etc) of the player they are substituting and may make a call on their behalf." | Re-target: existing `SC.Core.r_19_3_1` (count part) + M theorem `ST.sub_roles_19_3_1`: a substitution changes no Possession, FieldLoc, Score or Calls field (roles, Q13); "make a call on their behalf": calls are by role (`K.entitled`). "Partial" removed. GAP-006 unchanged. |

A20 reading (ii) ("a technical called with the disc in the air lets play continue, as 19.1.6") is **not
encoded**: 19.2.3 does not say that play continues; it says the result "stands", which reading (i)
(Calls' stop, then `r_19_2_3_1` at the judgment) also gives. A continuing status would be inferred,
not transcribed (DEC-025 precedent). Recorded in L10 for the reviewer.

### 1.4 20 Time-Outs

| # | Rule | Quotation | Encoding |
|---|---|---|---|
| 18 | 20.1 | "The player calling a time-out must form a "T" with their hands, or with one hand and the disc, and should call "time-out" to opposition players." | J `Event.timeOut (caller : Role)` (the "T" is the event; 20.4 "attempts to call" is the same event). |
| 19 | 20.2 | "After the start of a point and before both teams have signalled readiness, a player from either team may call a time-out. The time-out extends the time between the start of the point and subsequent pull by seventy-five (75) seconds." | C `ST.Core.r_20_2` on `timeOut r` (any role) with `disc = notInPlay`, `goal = none` (after the start of a point: `start₆` or `pointStarts`), `¬(readyO ∧ readyD)` (StartOfPlay view): `phase := pre`. No allotment guard and no decrement in Core (DEC-026); with `TOAccounting` on, `toLeft team(r) -= 1` when `> 0` (L3, L31). C `ST.Core.r_20_2_end` on `timeOutEnds` with `phase = pre`: `phase := none`. No `granted` (there is no count before the pull). The window between both signals and the pull has no clause (L2 = GAP-015 (d)). |
| 20 | 20.3 | "After the pull only a thrower with possession of the disc may call a time-out. The time-out starts when the “T” is formed, and lasts seventy-five (75) seconds. After such a time-out:" | C `ST.Core.r_20_3` on `timeOut thrower` with `disc = held _` (possession; `held` implies after the pull): `phase := running`, `markerSwitched := false`, output `granted = true`. No allotment guard and no decrement in Core (DEC-026); with `TOAccounting` on, `toLeft offence -= 1` when `> 0`. Because there is no allotment guard, at 0 in live play with the disc held it overlaps `r_20_4` in Core under both layer settings (L36; no SpecificText row, §5.3); at 0 in dead play it fires alone (L24). No "live" condition (the text has none). C `ST.Core.r_20_3_end` on `timeOutEnds` with `phase = running`: `phase := after` (20.3.1–20.3.6 apply). A non-thrower's time-out after the pull has no clause (L4). |
| 21 | 20.3.1 | "Substitutions are not allowed, except for injury." | T `ST.subForbidden_20_3_1` (decidable: `phase ∈ {running, after}` and the substitution is not after an injury). No consequence is stated (L14). |
| 22 | 20.3.2 | "Play is restarted at the pivot location." | M (META, R11) theorem `ST.restartAtPivot_20_3_2`: FieldLoc's slice is unchanged on `timeOut`, `timeOutEnds` and the check-in that ends a time-out (FieldLoc's alphabet frame; under `coreOnly` this is a FieldLoc no-result, not a gap). Definitions, "Pivot Location": "after a time-out". |
| 23 | 20.3.3 | "The thrower must remain the same." | T `ST.throwerSame_20_3_3` (decidable: no `substitute thrower _` while `phase ∈ {running, after}`). L13 (vs 20.3.1's injury exception). |
| 24 | 20.3.4 | "All other offensive players must establish a stationary position, at any location." | T `ST.order_20_3_4_5` (E-P6-5). |
| 25 | 20.3.5 | "Once the offensive players have selected positions, defensive players must then establish a stationary position, at any location." | T `ST.order_20_3_4_5` (E-P6-5). L15. |
| 26 | 20.3.6 | "The stall count restarts at maximum nine (9). However if the marker has been switched, the stall count restarts at “Stalling one (1)”." | Existing `SC.Core.r_20_3_6`, `SC.Core.r_20_3_6_switch` (P2). New source of their view `markerSwitchedInTO`: Stoppages' `markerSwitched`, set by row 27. Re-target note. |
| 27 | (20.3.6 fact) | — | C `ST.Core.fact_markerSwitched` on `markerSwitch` while `phase ∈ {running, after}` or StartOfPlay's `fs = restartAsTO` (7.5.1's "as if a time-out", both readings of DEC-017): `markerSwitched := true`. A substitution of the marker in that window sets the same bit inside `r_19_3` / `r_19_3_opp` / `r_19_3_wound` / `r_19_2_1_2_subbed` (a different player becomes the marker, as `SC.Core.r_9_4_sub` reads it, Q15). A `fact_` constructor (it sets the fact the event describes). |
| 28 | 20.4 | "If the thrower attempts to call a time-out while play is live and when their team has no remaining time-outs, play is stopped. The marker must add two (2) seconds to the stall count they would have restarted play on before restarting play with a check. If this results in a stall count of ten (10) or above, this is a "stall-out" turnover." | C `ST.Core.r_20_4` on `timeOut thrower` with `live` (8.2, the shared `Play.live`) and `toLeft offence = 0`, **and no disc guard** (R5): Definitions, "Thrower": "The offensive player in possession of the disc, or the player who has just thrown the disc prior to when the result of the throw has been determined", so the thrower may attempt a time-out with the pass in the air (`disc = inAir _` or `caught _ _`) while play is live: `phase := stopped20_4` (a stoppage until the check, 8.1.3, 10.1). The second and third sentences are **not transcribed**: "the stall count they would have restarted play on" has no defined base (GAP-009, D2), so neither the "+2" nor the stall-out turnover can be computed. StallCount keeps no clause on this branch (GAP-009 persists, now with the real allotment). At 0 in live play with the disc held, `r_20_3` fires too (DEC-026: no allotment guard), so Stoppages has two results (`granted` + `running` vs `stopped20_4`); `r_20_4`'s guard is not included in `r_20_3`'s (it also covers a pass in the air), so no SpecificText row applies and the overlap stands under every layer (L36). With the pass in the air and time-outs left, neither fires (L37). In dead play with none remaining 20.4 does not apply and `r_20_3` grants (L24). |
| 29 | (10.1 / 8.1.3 fact) | 10.1: "… or at the completion of a time-out, play must restart as quickly as possible with a check." 8.1.3: "After a call which stops the play or any other stoppage, until the disc is checked in" | C `ST.Core.fact_checkedIn` on Calls' outcome `checkedIn _`, when no choice is pending or announced but not carried out (`inj.status ∉ {continuing, choice, subChosen}`, V4), no 19.2.3 judgment is pending (`techAfter = false`, R4 (a)) and `phase ∈ {none, after, stopped20_4}`: `phase := none`; `markerSwitched := false`; `inj := none`; `oppMay` kept (L18). No clause, so nothing is silently dropped: with a choice pending or a chosen substitution not yet made (`subChosen`: clearing `inj` would drop the substitution and, with it, the opponent's 19.3 right, since `r_19_3` reads `inj`) (L27 (a)); with `techAfter = true` (L27 (b): the check-in comes before 19.2.3's "did / did not affect play"); with `phase ∈ {pre, running}` (L35: a check-in for another stoppage while a 20.2 time-out or the 75 s of a 20.3 time-out run). |
| 30 | (DEC-017 R-full) | 7.5.1: "… play restarts as soon as possible as if a time-out had been called at that location." | **No Stoppages constructor** (R6). `timeOutEnds` with `phase ∉ {pre, running}` (V3: `none`, `after` or `stopped20_4`) and `fs = restartAsTO` (reading R-full's "as if" time-out runs out; StallCount's `r_20_3_6` fires, DEC-017) is the named situational-frame class **QP6-fsTO**: the 7.5.1 time-out is owned by StartOfPlay's `fs` and StallCount's snapshot (DEC-013, DEC-014, DEC-017), and 7.5.1 gives Stoppages no consequent. Encoding it in Stoppages (e.g. `phase := after`) was rejected: it would duplicate `fs` (two owners, D4 (a)) and is not a reading of 7.5.1 beside DEC-017's two. Under `alphabet`, every R-full path therefore has a Stoppages no-result at `timeOutEnds`, reported in class QP6-fsTO (never a gap); under `full` it is covered. Whether the 7.5.1 time-out is charged: D2, not charged, L21. |

### 1.5 10.3 Equipment

| # | Rule | Quotation | Encoding |
|---|---|---|---|
| 31 | 10.3 | "Any player may briefly extend a stoppage of play to fix faulty equipment (“equipment”), but active play may not be stopped for this purpose." | New event `equipmentFix` (the call "equipment"). C `ST.Core.r_10_3` with the 8.1.3 disjunct true (a stoppage is open: Calls `stopped`, Stoppages `phase ∈ {running, after, stopped20_4}`, or Possession's `checkRequired`): slice unchanged (the permission; as `SP.Core.r_7_2_pull`). In live play no clause (L17). 10.1 "The check may only be delayed for the discussion of a call" vs 10.3: L16. |

### 1.6 The S5 hook, 4.5, and restart clauses already mapped

- **Spirit Stoppage (1.7.4, Definitions "Spirit Stoppage").** Calls opens a `spirit` slot and stops play
  (`r_16_1_attempt`). Stoppages gives it nothing (no procedure, D2): it counts as a stoppage only
  through Calls' `stopped` status (8.1.3), so `equipmentFix` (10.3) and a 20.3 time-out are admitted
  during it. A25 (no procedure; closed only by the generic responses) is re-witnessed from `start₆`
  and is offered for a GAP ID in Step B (it persisted from `start₅` in P5, `wA8_A11_A25`). 1.7.4 stays
  INPUT.
- **4.5.1** C `ST.Core.r_4_5` on `pointStarts` with `newPointDue` **and `inj.status ∉ {continuing,
  choice}`** (R4 (b)): every field back to `Stop.init` except `toLeftA`, `toLeftB` (nothing says the
  allotment is per point; D2; L1). With a 19.1.2 / 19.1.3 choice still pending (the 19.1.6 path: the pass
  in the air is caught for a goal) there is no clause: L34 (a). `ST.r_4_5` also resets `phase = running` (a 20.3 time-out whose 75 s have not ended) and `techAfter = true` (a 19.2.3 judgment not yet made) to `Stop.init` values; these resets are listed with L34 (no clause states what happens to them at a new point; D2). `newPoint_sync` gains this constructor and is
  re-stated as "all `r_4_5` fire or none does, except on L34 (a) states, where Stoppages' is the one that
  does not fire" (each such step is a finding with its path).
- **13.x restarts after stoppages** (13.2, 13.4.3, 13.6, 13.12 "play restarts with a check") are
  mapped (P1, P3, P4); P6 re-transcribes none. 13.12 and 19.2.3 share `unknowingContinuation`
  (Possession `r_13_12*`, Stoppages `r_19_2_3_cont`): different modules, so no overlap; Step B checks
  that both may fire on one event without a sibling conflict (they write different slices).
- **9.5 / 9.5.5** ("After all other calls"): an injury and a technical are calls (Definitions "Call");
  a time-out is not. 20.4's stop is a stoppage (9.5 head) with no applicable 9.5.x (GAP-009).
- **Definitions "Stoppage of play"** ("… injury or time-out, that requires a check to restart play"):
  a 20.2 time-out before the pull needs no check (there is no play to restart): observation L23.

**Count.** Stoppages: 28 Core constructors (`r_19_1_1`, `r_19_1_2_sub`, `r_19_1_2_charge`,
`r_19_1_2_chargeTO`, `r_19_1_3_stay`, `r_19_1_3_sub`, `r_19_1_6`, `fact_technical`,
`r_19_2_1_2_limit`, `r_19_2_1_2_sub`, `r_19_2_1_2_charge`, `r_19_2_1_2_chargeTO`, `r_19_2_3_cont`,
`r_19_2_3_1`, `r_19_2_3_2`, `r_19_3`, `r_19_3_opp`, `r_19_3_wound`, `r_19_2_1_2_subbed`, `r_20_2`,
`r_20_2_end`, `r_20_3`, `r_20_3_end`, `r_20_4`, `fact_markerSwitched`, `fact_checkedIn`,
`r_10_3`, `r_4_5`). One has an unchanged post-slice by its own text (`r_10_3`, the permission, as
`SP.Core.r_7_2_pull`; accepted in review round 1). `r_19_1_4_note` and `r_7_5_1_toEnd` of revision 2
are withdrawn (R6).
Possession +3 (`r_19_1_4`, `r_19_2_3_1`, `r_19_2_3_2`; 55 → 58). Calls, StartOfPlay, FieldLoc, Score,
StallCount: no new constructor (type and view touches only, §9.2).

---

## 2. Flagged ambiguities and candidates (new, L-series)

All are **candidates** until Step B gives each a witness path from `start₆` (§6). "Expr." says whether
the types can express the situation. Provisional marks follow D5.

| ID | Rules | Type | Situation | Expr. |
|---|---|---|---|---|
| **L1** | 20.4, 19.1.2, 19.2.1.2 | missing case (standing Q1; not provisional) | The number of time-outs per team, and the period they belong to (game, half), are never stated; 20.4 ("no remaining time-outs") and 19.1.2 ("charge") presuppose them. Lean evidence: `allot_matters` (the same path, `catchPrefix ++ [timeOut thrower]`, gives Stoppages `[r_20_3, r_20_4]` for n = 0 and `[r_20_3]` alone for n ≥ 1, in Core, either layer setting). To be entered as a new GAP in Step B. | yes (by parameter) |
| **L2** (= GAP-015 (d), GAP-016) | 20.2, 20.3, 20.4 | missing case | Both teams signalled readiness; before the pull any player calls a time-out. 20.2 ends at "both teams have signalled", 20.3 starts "After the pull". With the real module: Stoppages has no clause for `timeOut r`, every `r` (`wL2`). The "pending P6" mark is answered by a dated line. | yes |
| **L3** (re-stated, DEC-026) | 20.2, 20.4 | missing case (weak) | A team with no time-outs left calls one before the pull. 20.2 permits it; 20.4 covers only "the thrower … while play is live". Under DEC-026 `r_20_2` fires in Core (no allotment guard), and `TOAccounting` adds nothing at 0, so there is **no no-result**: a time-out at 0 before the pull is granted in every setting, and nothing in the text says whether it should be. Witness `wL3` (n = 0, `timeOut r` from `start₆`). Not provisional (n = 0 needs no decrement). | yes (n = 0) |
| **L4** (P2 R2 (ii)) | 20.3, 20.4, 15.3 | missing case (weak) | After the pull a receiver or a defender calls a time-out. 20.3 "only a thrower with possession of the disc may call a time-out"; no consequence is stated (20.4 is about the thrower). | yes |
| **L5** (P2 R2 (i)) | 19.1.2, 20.3 | ambiguous wording; folds into GAP-012; provisional (depends on DEC-027: `r_19_1_2_chargeTO` needs cause `notByOpponent`); not provisional on DEC-028 (the injured receiver is the caller) | An injured receiver (not by an opponent) charges a time-out. Under R-full (`r_19_1_2_chargeTO`) this is a 20.3 time-out that no thrower called. | yes |
| **L6** (= GAP-013) | 19.1.2, 19.2.1.2, 20.4 | missing case; provisional (depends on DEC-027, both parts: the charge and the "stay" no-result both read cause `notByOpponent`; for the wound twin, not provisional on DEC-027) | Injured, not by an opponent, the team has no time-outs left: `playerChoice chargeTO` has no Stoppages result (decrement undefined), and `playerChoice stay` has none either (19.1.2 "must choose"). **First Lean witness of GAP-013** (`gap013_P6`, §6). The wound version (19.2.1.2, `limitExceeded (wound r)` then `playerChoice chargeTO` at 0) reads no cause and is the non-provisional witness. | yes |
| **L7** (= S10) | 19.1.2, 9.5.5, 20.3.6 | ordering finding (PLAN §8 D1); provisional (depends on DEC-027: the charge needs `notByOpponent`) | The choice to charge a time-out before Calls resolves the injury call gives GAP-012's two counts (`r_9_5_5` vs `r_19_1_2_timeOut`); the same choice after the resolution gives only 9.5.5's count, because StallCount has nothing on `playerChoice`. The text fixes no order, so both paths exist. Logged as an order dependence, not resolved. | yes |
| **L8** | 19.1.6, 17.x | missing case, provisional (P7; depends on DEC-027) | An injury caused by an opponent's foul is called with the disc in the air: 19.1.6 says what happens only "If the injury is not the result of a foul by an opponent". No Stoppages clause at the end of the continuation. | yes |
| **L9** | 19.1.2, 19.1.3 vs 19.1.6 | observation | 19.1.2 / 19.1.3 use "caused by an opponent", 19.1.6 "the result of a foul by an opponent": two different judgments (hence three cause values). | no failure |
| **L10** (= A20) | 19.2.1, 8.1, 8.1.3, 16.1 vs 19.2.3.1 | contradiction candidate; provisional (depends on DEC-030, DEC-032, DEC-034) | A technical is called while a pass is in the air; play stops (19.2.1 "Play must stop immediately", 16.1); the pass is intercepted or dropped during the stoppage, where 8.1 says "no turnover is possible" (`r_8_1`: no transfer); the issue did not affect play: 19.2.3.1 "the completion or turnover stands" (`Pos.r_19_2_3_1` transfers). Predicate `clash_8_1_19_2_3`. Reading (ii) (play continues, as 19.1.6) is not encoded (§1.3); if the reviewer requires it, it becomes a Calls constructor beside `r_19_2_1` with a SpecificText / Textual pair as A19 (a). Also: if Possession's dead-play state cannot tell a dropped pass from a completion, "stands" is not computable (reported, not patched). | yes |
| **L11** | 19.3 vs 19.2.1.2 | ambiguous wording | A player with a bleeding wound is substituted after 70 s. Is that "substituted after an injury" (19.3)? `r_19_3_wound` vs `r_19_2_1_2_subbed`: two results (`oppMay` set or not). Never ranked by precedence (two readings of one text). | yes |
| **L12** | 19.2.1.2 | missing case (weak) | A wound issue during an injury stoppage or a time-out (no technical call): 19.2.1.2 sits under 19.2.1. `limitExceeded (wound r)` has no clause. | yes |
| **L13** | 20.3.1 vs 20.3.3 | contradiction candidate (predicates) | After a time-out the thrower is injured and substituted: 20.3.1 allows substitutions "for injury"; 20.3.3 "The thrower must remain the same." Witness: `r_19_3` fires while `throwerSame_20_3_3` is false (`clash_20_3_1_3`). Reported under both scopes of "After such a time-out" (`phase = after` only, and `phase ∈ {running, after}`), as L14. | yes |
| **L14** | 20.3.1 | missing case (weak) + ambiguous wording | A substitution not for injury after a 20.3 time-out: forbidden, no consequence. Also: does 20.3.1 ("After such a time-out") cover the 75 s themselves? `subForbidden_20_3_1` takes `phase ∈ {running, after}`; Step B reports both scopes. And whether a 19.2.1.2 wound substitution is "for injury" (the L11 question again, here for 20.3.1's exception); both answers reported. | yes |
| **L15** | 10.4, 10.2 (head), 20.3.4, 20.3.5 | ambiguous wording (reading) | 10.2 applies "except in the case of a time-out", yet 10.4 asks the verifiers to check team-mates "positioned as per 10.2". After a time-out the reference is empty; 20.3.4 / 20.3.5 give a different positioning. | no (positions are not modelled) |
| **L16** | 10.1 vs 10.3 | contradiction candidate (reading) | 10.1: "The check may only be delayed for the discussion of a call." 10.3: "Any player may briefly extend a stoppage of play to fix faulty equipment". | no (no clock) |
| **L17** | 10.3, 16.1, 19.2.2 | missing case (weak) + observation | `equipmentFix` during live play: 10.3 "active play may not be stopped for this purpose", no consequence; 16.1 "a player attempts to stop play in any way, play stops immediately"; 19.2.2 is the one exception (the thrower, a damaged disc). | yes (live state) |
| **L18** | 19.3 | observation | No time limit for the opponent's substitution: `oppMay` persists until used or until `pointStarts`. | yes |
| **L19** | 5.3, 19.1.2, 19.1.3, 19.2.1.2, 19.3, 20.3.1 | missing case (weak) | A substitution during a point with no injury, wound, equipment or 19.3 right: no rule permits, forbids or gives a consequence. Replaces the residue of P5's class QP5-sub ("19.3 and P6 own it"), which is re-scoped to "no StartOfPlay situation". | yes |
| **L20** (`wFsSyncA_timeOut`) | 7.5.1, 20.3, 20.3.6 | missing case / ambiguous (provisional DEC-014, DEC-017) | After a false start is accepted and before the pivot, the thrower calls a real time-out: two overlapping time-outs (7.5.1's "as if" and 20.3's). No rule orders them, and the StallCount snapshot is taken twice. Re-witnessed on the real module; verdict persists / changes. | yes |
| **L21** | 7.5.1, 20.4 | missing case (D2) | Whether 7.5.1's "as if a time-out had been called" is charged to the allotment (and to which team) is not stated. P6 charges nothing; the K9 / GAP-003 7.5.1 instance is unaffected. | no failure (reading note with path) |
| **L22** | 20.2, 7.2 | missing case (weak) | During a 20.2 time-out the pull is released, or the teams signal readiness; and whether a signal given before the time-out survives it. 20.2 only says the time-out "extends the time … by seventy-five (75) seconds". StartOfPlay does not read Stoppages (no rule says it should). | yes |
| **L23** | Def. "Stoppage of play", 10.1, 20.2 | observation (A17 family) | A 20.2 time-out is a stoppage that "requires a check", but before the pull there is nothing to check in. | yes |
| **L24** (= GAP-009 weak part; re-stated, DEC-026) | 20.3, 20.4 | missing case (weak) | The thrower attempts a time-out with none left while play is dead. 20.4 needs live play; under DEC-026 `r_20_3` has no allotment guard, so it **fires alone in Core** and the time-out is granted (StallCount's `fact_timeOut` takes the snapshot). The earlier "no clause" form is gone; what remains is that the text gives a team with no time-outs left a full time-out whenever play is dead, and that 20.4's penalty depends on live play. Witness `wL24` (n = 0: `catchPrefix ++ [call (foul receiving) marker, timeOut thrower]`); not provisional at n = 0; the n = 1 variant is provisional (DEC-026). The old P2–P5 `gap009_dead` no-result is reported as **changes** (dated line only, D6). | yes |
| **L25** (re-stated, DEC-026) | 20.3 | observation (weak) | A time-out called during a running time-out: `r_20_3` fires again (no decrement in Core; with `TOAccounting` on a second decrement when > 0). The text is silent. | yes |
| **L26** | 19.1.5 | **limitation, not a finding** | The deemed call time is the event order; physical events between an injury and a later call cannot be represented. | no |
| **L27** | 19.1.2, 19.2.1.2, 19.2.3, 10.1 | missing case (weak); not provisional (holds for all three causes and for wounds) | (a) The disc is checked in while the injured (or wounded) player's choice is still pending (status `choice`, any cause), or after the player chose to be substituted but before the substitution is made (status `subChosen`, V4: 19.1.2 / 19.1.3 "choose … to be substituted" and 19.3 "the opposing team may also choose" state no lapse at the restart, so the record is not cleared); (b) the disc is checked in after a technical stoppage of the 19.2.3 kind before the "did / did not affect play" judgment (`techAfter = true`). `fact_checkedIn` has no clause in either case (R4 (a)). | yes |
| **L28** | 20.3.5, 20.3.6, 9.4 | observation (Step B checks) | The defence may pick a new marker after the 75 s (20.3.5), after `SC.r_20_3_6` has already restarted the count at `timeOutEnds` (P2 staging). 9.4 (`r_9_4_switch`) then restarts at one, which agrees with 20.3.6's "However". Expected: no failure. | yes |
| **L29** | 19.1.3 | missing case (weak); provisional (depends on DEC-027) | An injury caused by an opponent and the player charges a time-out: 19.1.3 offers "stay" or "be substituted" only. No clause. | yes |
| **L31** (DEC-026) | 20.2, 20.3, 20.4 | missing case | No rule says that calling a time-out uses one up; 20.4's "remaining" presupposes it. In Core the counters fall only through 19.1.2 / 19.2.1.2 charges; the `TOAccounting` layer supplies the default. Lean evidence: `noDecrement_core` (with the layer off, `catchPrefix ++ [timeOut thrower, timeOutEnds]` leaves `toLeft` = n). | yes |
| **L32** (R1) | 19.3 | ambiguous wording / missing case | The opposing team uses its 19.3 substitution for a player who is itself injured (or has faulty equipment). `r_19_3_opp` (the right is used up) and `r_19_3` (a new right for the first team) both fire: two results. No text says whether a 19.3 substitution can itself start a new 19.3 right; no text ranks the two, so no precedence row. | yes |
| **L33** (R3) | 19.1, 19.2.1.2 | **limitation (single record), not a gap candidate** | A second injury (or a wound limit) while an earlier injury or wound record is still open: `r_19_1_1` / `r_19_2_1_2_limit` have no clause (guard `inj = none`). The text allows several injuries; the bounded slice keeps one. Reported as a limitation with its path; never entered as a gap (D7). | yes |
| **L34** (R4 (b), R7, V5) | 19.1.6, 19.1.2, 19.1.3 vs 4.5.1, 4.1 | (a) missing case (gap candidate); (b) layer effect, never a gap | (a) **Core no-result, both `AfterGoal` settings:** an injury is called while the pass is in the air (19.1.6: play continues) and the pass is caught for a goal; the injured player's choice is still pending (status `continuing` or `choice`). `ST.r_4_5` has no clause on `pointStarts` while the choice is pending: the 19.1.2 obligation ("must choose") and 4.5.1 "the next point starts immediately" are not reconciled by any text. Witness under the layer off (the choice can still be made after the goal, but a `pointStarts` before it has no Stoppages result) and under the layer on. (b) **Extra blocking by `AfterGoal`** (layer effect): with the layer on, `playerChoice` is not admitted after the goal (and `substitute` only as a 5.3 substitution), so the pending choice can never be resolved and the next point is blocked; with the layer off the choice can be made after the goal and (a) is avoidable. Listed with the layer in REPORT.md (§4.3), never entered as a gap. Also listed here (V5, non-blocking): `ST.r_4_5` resets `phase = running` and `techAfter = true` silently (D2). | yes ((a) only) |
| **L35** (R4 (c)) | 20.2, 20.3, 10.1 | missing case (weak) | A check-in ends another stoppage (e.g. a foul call made during the 75 s) while a 20.2 time-out or the 75 s of a 20.3 time-out are running. 20.3 "lasts seventy-five (75) seconds"; 10.1 "play must restart as quickly as possible with a check". `fact_checkedIn` has no clause. | yes |
| **L36** (R5, V1) | 20.3 vs 20.4 | a Core overlap that no layer resolves, only because SpecificText needs full guard inclusion; on the overlap `r_20_4`'s scope is narrower (20.4: "when their team has no remaining time-outs") (Core, both `TOAccounting` settings); **flagged for the refutation pass; never headlined** | The thrower holds the disc, play is live, the team has no time-outs left, and the thrower calls one. 20.3 ("only a thrower with possession of the disc may call a time-out") grants it (`r_20_3`, no allotment guard, DEC-026); 20.4 stops play (`r_20_4`). `r_20_4`'s full guard is not included in `r_20_3`'s (Definitions "Thrower" covers a thrower whose pass is in the air), so no SpecificText row; on the held-disc overlap itself the inclusion holds (Step B lemma `r_20_4_held_incl`: `r_20_4` guard ∧ `disc = held _` → `r_20_3` guard) and `r_20_4` is the narrower clause there. No Textual ranking. The two results are reported as an artefact of the all-or-nothing SpecificText test, not as evidence of a contradiction in the text. Witness: `allot_matters` at n = 0. | yes |
| **L37** (R5) | 20.3, 20.4, Def. "Thrower" | missing case | The thrower has just released a pass (in the air), play is live, the team has time-outs left, and the thrower calls one. 20.3 needs "possession of the disc"; 20.4 needs "no remaining time-outs". Stoppages has no clause (no-result) for n ≥ 1. Witness `wL37`: `catchPrefix ++ [pass, timeOut thrower]`, n = 1. Step B confirms (lemma or comment with evidence from Possession / Calls) that the `thrower` role denotes the releaser while the disc is in the air (Definitions "Thrower": "or the player who has just thrown the disc prior to when the result of the throw has been determined"); if it does not, L37 is re-stated. | yes |
| **L38** (R9) | 10.3, 8.1.1, 8.1.2, 8.1.4 | missing case (weak) | `equipmentFix` in dead play that is not a stoppage: before the pull (8.1.1), while the disc is carried to the pivot (8.1.2), or with the disc on the ground (8.1.4). 10.3 lets a player "extend a stoppage of play"; play is not active, but there is no stoppage to extend. No clause. | yes |
| **L30** | 19.1.2 R-full, 20.3.6, 9.5.5 | candidate, GAP-012 family; provisional (depends on DEC-027; the wound twin `r_19_2_1_2_chargeTO` gives a cause-free witness, preferred) | After an R-full charge (`phase := running`), StallCount has no clause on `timeOutEnds` (its pending snapshot is the injury call's, class `other`, and the count was restarted at the resolution). Reported with GAP-012, not patched. | yes |

**Earlier candidates whose status P6 changes:** A20 → L10. S10 → L7. P2 R2 → L4 (ii) + L5 (i). S9
(9.6.1's x "prior to the call" for a time-out) is re-checked on `r_20_3`'s snapshot: unchanged
reading, re-witnessed. K5 → L2. `wFsSyncA_timeOut` → L20. K9's allotment half → L21. A19 (a) (injury
in the air: `r_16_1_attempt` vs `r_19_1_6`) and A25 (Spirit) are re-witnessed from `start₆`, Calls
unchanged.

---

## 3. Types

### 3.1 Stoppages slice (`Play/StopTypes.lean`)

```
inductive InjuryCause | notByOpponent | byOpponent | byOpponentFoul    -- CallTypes.lean (E-P6-1)
inductive TOPhase | none | pre | running | after | stopped20_4          -- 20.2 / 20.3 / 20.4
inductive InjKind | injury (c : InjuryCause) | wound                   -- 19.1 / 19.2.1.2
inductive InjStatus | continuing | choice | stayed | subChosen | charged
structure InjRec where
  team    : Team        -- the injured (wounded) player's team (absolute: survives a turnover in 19.1.6)
  kind    : InjKind
  thrower : Bool        -- the player held the disc at the call (19.1.4; L5)
  status  : InjStatus
structure Stop.Slice where
  toLeftA        : Fin 3          -- 20.4 "remaining time-outs" (Q1)
  toLeftB        : Fin 3
  phase          : TOPhase
  markerSwitched : Bool           -- 20.3.6 "if the marker has been switched"
  inj            : Option InjRec  -- 19.1, 19.2.1.2
  techAfter      : Bool           -- 19.2.3: "called while the disc is in the air, or … continued unknowingly"
  oppMay         : Option Team    -- 19.3: the team that "may also choose to substitute one player"
```
Raw size 3 · 3 · 5 · 2 · (1 + 2·4·2·5) · 2 · 3 = 43,740 (PLAN estimated 4.9·10³ with fewer facts; the
growth is `inj`'s cause and status, and `oppMay`). `Stop.init n` = `toLeftA = toLeftB = n`, `phase =
none`, everything else empty. `r_4_5` keeps the counters.

### 3.2 View (pre-state, read-only) and signals

View `Stop.View`: Calls `status`, `slotKind : Option SlotKind` (technical / injury pending);
Possession `disc : DiscView`, `offence : Team`; StartOfPlay `readyBoth : Bool`, `fsRestart : Bool`;
Score `goal.isSome`; derived `live : Bool` (the shared `Play.live`), `stoppage813 : Bool` (the 8.1.3
disjunct); `newPointDue`. Input: Calls' `CallOutcome`. Output: `granted : Bool` (E-P6-4).

Derived bits read by the other modules (projected by `P6Harness`; defaults keep the P2–P5 harnesses
unchanged):

| Module | Field | P6 projection | P2–P5 |
|---|---|---|---|
| Calls (`CallsView`) | `checkPendingElsewhere` | `pos.checkRequired ∨ fs = restartAsTO ∨ stop.phase ∈ {after, stopped20_4}` (10.1 "at the completion of a time-out") | unchanged (stand-in) |
| Possession (`View`) | `otherStoppage` | `stop.phase ∈ {running, after, stopped20_4}` (8.1.3 "any other stoppage") | stand-in |
| Possession (`View`), new | `injuredHolder : Bool := false`, `techAfter : Bool := false`, `techPending : Bool := false` | from `stop.inj`, `stop.techAfter`, Calls' slot | `false` |
| StallCount (`View`) | `otherStoppage`, `injuryChargedTO`, `markerSwitchedInTO` | `stop.phase ∈ {running, after, stopped20_4} ∨ fs = restartAsTO`; `inj.status = charged`; `stop.markerSwitched` | stand-in |
| StallCount (`Input`) | `EnvSig.timeOutAvailable` | Stoppages' `granted` (name kept; meaning "a 20.3 time-out begins", documented) | stand-in |

### 3.3 Events (additions and changes to `Play.Event`)

| Event | Meaning | Module(s) |
|---|---|---|
| `call (.injury c) …` (changed, E-P6-1) | `CallType.injury` gains `InjuryCause` | K (ignores `c`), ST |
| `substitute r eq` (changed, E-P6-3) | `eq`: "due to illegal or faulty equipment" (19.3) | ST, SC, SP (the last two ignore `eq`) |
| `playerChoice (c : PlayerChoice)`, `PlayerChoice := stay \| sub \| chargeTO` | 19.1.2, 19.1.3, 19.2.1.2 (replaces the stand-in `Env4Evt.injuryChoiceTO` in the P6 harness) | ST |
| `affectsPlay (b : Bool)` (E-P6-6) | 19.2.3 judgment | ST, Pos |
| `injuryDrop` (E-P6-9) | 19.1.4 "dropped the disc due to the injury" | Pos |
| `equipmentFix` | 10.3 "equipment" | ST |
| `limitExceeded (wound r)` (new `LimitKind.wound (r : Role)`) | 19.2.1.2's 70 s (Q8) | ST |

Events: 1,144 → 1,207 values (+48 injury calls, +4 substitutions, +3 `playerChoice`, +2 `affectsPlay`,
+1 `injuryDrop`, +1 `equipmentFix`, +4 `limitExceeded (wound _)`). `timeOut _` and `timeOutEnds`
already exist.

### 3.4 Alphabets

- **Stoppages:** `call (.injury _) ..`, `call .technical ..`, `timeOut _`, `timeOutEnds`,
  `playerChoice _`, `substitute _ _`, `markerSwitch`, `unknowingContinuation`, `affectsPlay _`,
  `equipmentFix`, `limitExceeded (wound _)`, `check ..` (check-in), `possessionEstablished
  _ _ _` and `discDown _` (19.1.6's continuation end), `pointStarts`. Everything else is outside.
- **Additions to the others:** Possession `affectsPlay _`, `injuryDrop`. No other module gains an event;
  the new events are outside Calls, StartOfPlay, FieldLoc, Score and StallCount
  (`new_events_outside_*`).
- REPORT.md §10 gains Stoppages' alphabet and the changed Possession list.

---

## 4. Assume / Guarantee, frames

### 4.1 `Assume_Stop` (decidable)

- **AS-oc:** Calls' outcome has a shape Calls can give (`Stall.ocShapeB`).
- **Meaningless** (presupposition fails, never gaps): `timeOutEnds` with no time-out running (`phase ∉
  {pre, running}` and `fs ≠ restartAsTO`); `affectsPlay _` without `techAfter`; `injuryDrop` without a
  held disc and an injury record; `playerChoice _` with `inj = none`; `limitExceeded (wound _)` with no
  stoppage open; `pointStarts` without `newPointDue` (P5's shared predicate).

### 4.2 Guarantees, edges, sync

- **GST-1:** `granted = true` only on `timeOut thrower` with `disc = held _`; this is StallCount's
  existing precondition for `fact_timeOut`. `Guarantee_Stop ⇒ Assume_Stall` by `decide`.
- **`granted_sync`:** on every `Step6` step, `ST.r_20_3` fires iff StallCount's input
  `timeOutAvailable` is true.
- **`tech_sync`** (E-P6-4): `ST.r_19_2_3_1` fires iff `Pos.r_19_2_3_1` fires, and likewise for
  `_2` (both guards read the same pre-state bits). A step where one fires without the other is a
  finding with its path.
- **`newPoint_sync`** extended with `ST.r_4_5`.
- **Order independence:** StartOfPlay and Stoppages do not read each other's same-event output:
  `seq_swap_of_ignores` both ways.
- **DEC-030's conditions (binding for Step B):** `tech_sync`, `granted_sync` and `seq_swap_of_ignores` for StartOfPlay / Stoppages in both
  orders are **proved theorems** over `Step6` (all modes, both `TOAccounting` settings), not search
  checks. Every reachable step on which one side of a two-module effect fires without the other is a
  finding, reported with its path. The 20.4 "would-be count" signal is not built (GAP-009, D2).
- **Inv-ST (candidate invariants, checked by search, not assumed):** `toLeftX ≤ n` and non-increasing;
  `phase = running` → StallCount's pending snapshot has class `timeOut` (expected to fail after an
  R-full charge: L30); `oppMay = some t` → a 19.3 substitution by `t.other` happened in this point;
  `techAfter` → a technical slot is pending in Calls. A violation is reported with its path.

### 4.3 Frames

- **Alphabet frames:** §3.4.
- **Layers:** `TOAccounting` (DEC-026, default on) joins REPORT.md's layer list beside `AfterGoal`
  and `CaptainsOverride`.
- **Situational frames, named classes** (listed in REPORT.md, never gaps): QP6-call (an injury /
  technical call Calls did not open); QP6-check (a `check` that Calls does not turn into a check-in);
  QP6-switch (`markerSwitch` outside a time-out); QP6-cont (`unknowingContinuation` with no technical
  pending); QP6-phys (`possessionEstablished` / `discDown` with no 19.1.6 continuation ending);
  QS6-preTO (StallCount: a 20.2 time-out or its end, before any count exists).
- **Candidates rather than classes** (each a Stoppages no-result under `alphabet` that the text leaves
  open): L2, L4, L6, L8, L12, L17, L19, L27, L29, L34 (a), L35, L37, L38; L33 is a no-result reported as a
  limitation. L3 and L24 are **not** no-results under DEC-026 (`r_20_2` / `r_20_3` fire at 0). L14 and
  L22 are reading candidates without a Stoppages no-result.
- **Class QP6-fsTO** (R6): `timeOutEnds` during 7.5.1's reading-R-full "as if" time-out (`phase ∉
  {pre, running}`, `fs = restartAsTO`; V3 widens revision 3's `phase = none` so that the state after a
  real time-out inside 7.5.1 (`phase = after`) is classified too): Stoppages has no consequent. Under `alphabet` every R-full path has this
  no-result; the affected P5 results are listed in §6.2 (V3).
- **Effects of turning `AfterGoal` on** (listed with the layer in REPORT.md): as in P5, plus L34 (b) (with
  the layer on, an injury choice pending at a goal can no longer be made, so the next point is
  blocked; a layer effect, never a gap; the Core part L34 (a) is a candidate under both settings).
- **QP6-phys size:** REPORT.md gives the number of (state, event) pairs in QP6-phys per search run, as
  for QP1-5.

### 4.4 Pipeline and start (`Play/P6Harness.lean`)

```
pipeline₆ := seq Calls (seq Start (seq Stop (seq Possession (seq FieldLoc (seq Score Stall)))))
G6 := { calls, sop, stop : Stop.Slice, pos, loc, score, stall }      -- no stand-in env
E6 := Event                                                          -- no Env4Evt
start₆ (c : InitialChoice) (n : Fin 3) : G6 := { start₅ c without env with stop := Stop.init n }
Reach6 ag ta m n g := ∃ c, Reachable (Step6 ag ta m) (start₆ c n) g   -- ta: TOAccounting (DEC-026)
```
`Step6 ag ta m` is `Step5`'s construction over `G6`, with the same `AfterGoal` gate and the
`TOAccounting` transform of §0.3 when `ta = true` (the `AfterGoal` gate admits no new
event). `proj₅env : G6 → G5` maps Stoppages' slice to the stand-in `Env4Slice` (`otherStoppage`,
`injuryChargedTO`, `markerSwitchedInTO` as in §3.2), for the refinement check of §5.2.

---

## 5. Theorems planned (Step B)

### 5.1 Module level (`Stop*.lean`)

`core_iff`, `rules_iff` (every mode), `alphabet_sound`, `mono`, `total_full`. Over `ReachableEnv`
(slice 43,740 × views; by compiled search plus `decide` on witnesses, as P3): `not_total` (coreOnly /
alphabet; expected exactly the §4.3 candidates and classes, including the QP6-fsTO instances under
`alphabet`, V3), `not_det` with the expected pairs only:
`r_19_1_2_charge` / `r_19_1_2_chargeTO`, `r_19_2_1_2_charge` / `r_19_2_1_2_chargeTO` (GAP-012),
`r_19_3_wound` / `r_19_2_1_2_subbed` (L11); `r_20_3` / `r_20_4` at 0, live, disc held (Core, DEC-026, L36: a Core overlap that no layer resolves, only because SpecificText needs full guard inclusion; on the overlap `r_20_4`'s scope is narrower (20.4: "when their team has no remaining time-outs");
the layer does not change Core); `r_19_3` / `r_19_3_opp` (L32). Any other pair is reported.

### 5.2 Harness and refinement (`P6Harness.lean`, `Refinement6.lean`)

- `step6_iff`, `runPath6`, `reach_of_run6`, `afterGoal_mono`, `total6_full` (layer off).
- `granted_sync`, `tech_sync`, `seq_swap_of_ignores` (both orders) (proved,
  DEC-030), `newPoint_sync`, `restartAtPivot_20_3_2`, `sub_roles_19_3_1`, `stands_19_1_6`
  (search-checked on every reached state, kernel statement on the witness paths), `allot_matters` (L1),
  `noDecrement_core` (L31), `toAccounting_mono` (DEC-026), `r_20_4_held_incl` (V1: `r_20_4` guard ∧
  `disc = held _` → `r_20_3` guard; documents L36's restricted inclusion; it feeds no precedence layer).
- **Reachability of `r_19_2_1_2_limit`'s window** (non-blocking item): a hand path to a technical call
  pending with `inj = none` and `limitExceeded (wound r)` firing (e.g. `catchPrefix ++ [call technical
  marker, limitExceeded (wound receiver)]`), proved by `decide`.
- **`otherStoppage` projections checked against P5:** Possession's `otherStoppage` omits `fs =
  restartAsTO` and StallCount's includes it; this is P5's status quo (`P5.pview` takes the stand-in's
  `otherStoppage` alone, `P5.sview` adds `fsRestartPending`). Step B states it as a lemma
  (`otherStoppage_P5_agree`) and changes neither.
- **DEC-033's condition:** `unequal_reach`: for each n ≥ 1, a hand path from `start₆ c n` to a state with
  `toLeftA ≠ toLeftB` by a 19.1.2 charge (Core under every `TOAccounting` setting; e.g. `catchPrefix ++
  [call (.injury notByOpponent) thrower, playerChoice chargeTO]`), proved by `decide`, and a search
  report of which unequal pairs `(a, b)` with `a, b ≤ 2` are reached. Every pair that would be an
  unequal **start** and is not reached (e.g. `(2, 0)` with n = 2 needs two charges by one team) is listed
  in REPORT.md as a limitation of DEC-033; a verdict that rests on an unreached pair is a limitation, not
  a gap. No symmetry theorem is claimed.
- **Prefixes:** `airPrefix`, `catchPrefix`, `landPrefix` re-proved on `G6` for each n (`prefix6_*`),
  with `proj₅env` of the result equal to P5's prefix state.
- **Stand-in refinement (`stop_refines_env`):** for every event except the new ones, Stoppages' (slice
  projected by `proj₅env`, `granted`) is one of `P4.envCands` alternatives on the projected state.
  Expected deltas, each reported (a refinement finding in the DEC-003 style, not a gap): a 20.2 time-out
  by a non-thrower; `timeOut thrower` in dead play with one remaining (the stand-in offered a
  non-granted alternative; `r_20_3` grants); every stand-in alternative no real clause gives (the
  stand-in-only class of P2).
- **Legacy α:** `phase` derivation reads `otherStoppage` from Stoppages; `alpha₆ := alpha₅ ∘ proj₅env`;
  theorem-1 families re-checked from `start₆` (persist / change).

### 5.3 Precedence (`P6Precedence.lean`)

| Row | Layer | Quotation / guard inclusion | Expected verdict |
|---|---|---|---|
| `ST.r_20_4` vs `ST.r_20_3` (Core overlap at 0, live, disc held; both `TOAccounting` settings, DEC-026) | **none** (row withdrawn, R5) | guard inclusion fails in full: `r_20_4` (live, thrower, none remaining) also covers a thrower whose pass is in the air (Definitions "Thrower": "or the player who has just thrown the disc prior to when the result of the throw has been determined"), where `r_20_3` (possession) does not apply; on the overlap the inclusion holds (`r_20_4_held_incl`) and 20.4's scope is narrower ("when their team has no remaining time-outs"); no sentence ranks 20.4 over 20.3 (Textual) | L36: a Core overlap that no layer resolves, only because SpecificText needs full guard inclusion; on the overlap `r_20_4`'s scope is narrower (20.4: "when their team has no remaining time-outs"); flagged for the refutation pass, never headlined |
| `Pos.r_19_1_4` vs `Pos.r_13_1_1` | SpecificEncoding (reported, not added to a layer that resolves anything) | no overlap, only because the drop is its own event (E-P6-9); 13.1.1 "the disc contacts the ground while it is not in the possession of an offensive player" | — (stated so the encoding's effect is visible) |
| `ST.r_19_1_2_charge` vs `ST.r_19_1_2_chargeTO`; wound twins; `ST.r_19_3_wound` vs `ST.r_19_2_1_2_subbed` | none, never | two readings of one text are never ranked | GAP-012, L11 stand under every layer |
| L10 (if reading (ii) is added on review) | Textual against (16.1's exceptions "15.9, 16.2, and 16.3" omit 19) / SpecificText for (19.2.3 is narrower) | as A19 (a) | reported under each layer |

`layers_acyclic` re-proved for every union of layers (P1–P6 rows).

### 5.4 Global theorems

- `not_total6` / `not_det6` per mode, per n ∈ {0, 1, 2}, `AfterGoal` on and off (and the
  `TOAccounting` on and off (DEC-026; default on), with global witnesses. `not_total6` under `alphabet`
  expects the QP6-fsTO instances (§6.2); failures are reported per module (which stage has no result).
- `coverage_P6`: every event is handled by a Core clause in a state reachable from `start₆ c n` for some
  n. Expected `uncovered₆`: P5's list (`check` variants of A15 / A32, `limitExceeded playOnWindow`,
  `limitExceeded pullPrep`, `requestContactPoint defence` if still not reached) minus `injuryChoiceTO`
  (gone with the stand-in). `timeOut r` for a non-thrower is now covered (20.2 before the pull).
  Replaces `coverage_P5` as the D2 claim; P1–P5 coverage theorems stay as regression.

---

## 6. Re-witnessing from `start₆` (carried items)

Verdict rules as P5 §6.1 (witnessed / provisional / not found / changes / gone; failures re-proved on
`Step6`'s candidates at the end state; "changes"/"gone" only append a dated line until D6; new GAP IDs
only after the P6 refutation labels and the reviewer's family map).

| Item | Plan | Expected verdict |
|---|---|---|
| GAP-009 | `gap009_P6` live at n = 0 with the **disc held** (primary witness; not provisional) and at n = 1 after one granted time-out (**provisional, depends on DEC-026**: reaching 0 needs `TOAccounting` on); extra witness: the pass in the air at n = 0; the dead-play part is L24 | live: persists on the `r_20_4` branch (StallCount no-result). In the primary witness Stoppages also has the Core `r_20_3` alternative (L36: a Core overlap that no layer resolves, only because SpecificText needs full guard inclusion; on the overlap `r_20_4`'s scope is narrower (20.4: "when their team has no remaining time-outs"); never headlined); in the extra (in-air) witness only `r_20_4` fires and the StallCount no-result stands alone. The "provisional P6" mark is answered by a dated line; dead part: **changes** (`r_20_3` grants, L24), dated line only (D6) |
| GAP-012 | `gap012_P6` (receiver and thrower) with `call (.injury notByOpponent) r`, `playerChoice chargeTO`, `respond accept`; plus the late-choice order (L7). **Provisional (depends on DEC-027)**: the failure needs cause `notByOpponent` (with `byOpponent` there is no charge clause). The wound version (19.2.1.2, GAP-012 (c)) is cause-free and is added as `gap012c_P6` | persists, no longer on a stand-in; L5 folded in; L7 and L30 logged |
| GAP-013 | `gap013_P6` (injury) at n = 0 and at n = 1 after one earlier 19.1.2 charge: **provisional (depends on DEC-027)** (the charge reads cause `notByOpponent`); at n = 1 after `catchPrefix ++ [timeOut thrower, timeOutEnds, check …]`: provisional (depends on DEC-026 and DEC-027). Cause-free witness `gap013w_P6` (the wound, 19.2.1.2, at n = 0): not provisional, preferred | first Lean witness; dated line ("no Lean witness" superseded) |
| GAP-015 (d) / GAP-016 | `wL2` = `rdy ++ [timeOut r]` for each role | persists with the real module; "pending P6" answered by dated lines; the merge stands |
| GAP-006 | `gap006_P6` (`call (.injury notByOpponent) marker`, `playerChoice sub`, `substitute marker false`) | persists (StallCount unchanged); Stoppages adds `oppMay` only |
| GAP-003 (injury instance), GAP-001 … GAP-021 | replayed from `start₆` with the event translation `injuryChoiceTO ↦ playerChoice chargeTO`, `.injury ↦ .injury notByOpponent`, `.substitute r ↦ .substitute r false` | persist unless a Stoppages clause changes the failing step (reported) |
| `wFsSyncA_timeOut` | L20 on `G6` | persists / changes; see §6.2 for its continuation through `timeOutEnds` |
| A19 (a), A20, A25, S9, S10, P2 R2, K5, K9 | as §2 | A20 → L10, S10 → L7, R2 → L4 + L5, K5 → L2, K9 → L21; A19 (a), A25, S9 persist |
| L1 … L30 | hand paths first (each ≤ 6 events from `catchPrefix` or `rdy`), then search | per item |

#### 6.2 Results changed by QP6-fsTO (V3)

The P4/P5 Stoppages stand-in always admitted `timeOutEnds` (`P4Harness.lean`, `envCands`:
`.inl .timeOutEnds => [({ x with markerSwitchedInTO := false }, false)]`). The real module has no
clause for `timeOutEnds` with `phase ∉ {pre, running}` and `fs = restartAsTO` (class QP6-fsTO), so under
`alphabet` every path that ends 7.5.1's R-full "as if" time-out with `timeOutEnds` now stops at a
Stoppages no-result. Each item below is re-witnessed under `full` (where the situational frame
admits the step) and marked **changes (QP6-fsTO)**; under `alphabet` the step is reported as a
QP6-fsTO instance, never a gap. Step B reports the failures per module at that step (Stoppages: the
QP6-fsTO no-result; the other stages as before).

| Item | Path through `fs = restartAsTO` → `timeOutEnds` | Verdict | Re-witnessed in |
|---|---|---|---|
| DEC-017 R-full witnesses (`SC.r_20_3_6` firing at `timeOutEnds` after `SP.r_7_5_1_pivot` / `r_7_5_1_res` set `fs := restartAsTO`; the R-full branch of the 7.5.1 restart) | false start accepted, pivot, `timeOutEnds` | **changes (QP6-fsTO)**: R-full result unchanged under `full`; under `alphabet` it stops at Stoppages | `full` |
| K9 / GAP-003 7.5.1 instance (`wK9`, `fs_sync_b_converse_fails`) | `pK9` itself ends at the check without `timeOutEnds` (unchanged under both modes); its R-full continuation (`pK9 ++ [timeOutEnds, check …]`) passes through QP6-fsTO | the `pK9` witness persists; the R-full continuation: **changes (QP6-fsTO)** | `pK9`: `alphabet` and `full`; R-full continuation: `full` |
| L20 `wFsSyncA_timeOut` (`pFsTO` = `catchPrefix ++ [fsByMarker, respond accept, timeOut thrower]`, then the pivot) | the real time-out puts Stoppages in `phase = running` (n ≥ 1), so the first `timeOutEnds` closes it (`r_20_3_end`); a second `timeOutEnds` for the 7.5.1 "as if" time-out finds `phase = after`, `fs = restartAsTO`: QP6-fsTO (StallCount's snapshot is also taken twice, L20). At n = 0 the time-out call is L36 / GAP-009 instead | witness `pFsTO` persists; continuations with two `timeOutEnds`: **changes (QP6-fsTO)** | `full` (the second `timeOutEnds`) |
| GAP-003 and any GAP-001 … GAP-021 witness, K-item or P5 global-search result (`scripts/global-search-output.txt`) whose path contains `timeOutEnds` with `fs = restartAsTO` and no running 20.2 / 20.3 time-out | as found by the Step B replay (§6 row "GAP-003 (injury instance), GAP-001 … GAP-021") | **changes (QP6-fsTO)** where it applies; listed by name in REPORT.md | `full` |
| `coverage_P5` / `coverage_P6` witnesses reached through such a step | as above | re-checked; any witness that needs the step is moved to a `full`-reachable path and the change is stated | `full` |

No other path reaches `fs = restartAsTO` (it is set only by `SP.r_7_5_1_res` / `r_7_5_1_pivot`). The
list is closed in Step B by a search over the P5 witness paths for the pair (`fs = restartAsTO`,
`timeOutEnds`).

**Search** (`scripts/GlobalSearch.lean` extended, not run in Step A): per n ∈ {0, 1, 2}, G-pre from
`start₆` at depth 4 and G-seed from the three prefixes at depth 3, `AfterGoal` on; the P5 measured cost
(G-pre depth 5 ≈ 1 h 45 min, 8.8× per level) puts depth 4 at about 12 min per n. Any cut is stated
(DEC-023 evidence). Hand paths are the primary evidence for every L item.

---

## 7. Regression plan

### 7.1 Always

`scripts/regress.sh` (legacy hashes, forbidden terms, legacy search byte-identical: must not change,
H1), `lake build`, `scripts/coverage.sh`.

### 7.2 Touches to approved modules

| ID | File(s) | Change | Check |
|---|---|---|---|
| T-E1 | `CallTypes.lean`, `Event.lean` | `CallType.injury (c : InjuryCause)` (43 → 45 call types); `substitute r eq`; 5 new events; `LimitKind.wound r` | builds; `.injury` / `.substitute r` patterns become `.injury _` / `.substitute r _` |
| T-C1 | `Calls*.lean`, `scripts/CallsSearch.lean` | patterns only; `calls_ignores_injuryCause`; new events outside the alphabet | P1 theorems rebuild; search re-run (counts change by the new call types only) |
| T-S1 | `Stall*.lean` | patterns only (`r_9_4_sub`, `r_19_3_1` on `.substitute r _`); `stall_ignores_subEq`; new events outside | P2 verdicts unchanged; search re-run |
| T-P1 | `Poss*.lean`, `PossOverlap*.lean` | +3 constructors (58); view fields with defaults; `affectsPlay`, `injuryDrop` in the alphabet; `causeOf_clause` re-proved (`r_19_2_3_1` cause = the withheld turnover's); overlap rows for the new constructors | P3 verdicts re-run, not patched |
| T-SP1 | `Start*.lean` | `r_5_3` on `.substitute r _`; `start_ignores_subEq` | P5 verdicts unchanged |
| T-H | `P2…P5Harness`, witnesses, `PlayGaps*`, `P5*` | event-pattern updates only; the stand-ins and their starts unchanged; witnesses using `call .injury` get `notByOpponent` | every witness rebuilds unchanged, or the change is reported |

### 7.3 Expected changes

| Output / theorem | Expected | Reason |
|---|---|---|
| `scripts/search-output.txt` | **no change** | H1 |
| `calls-search-output.txt`, `stall-search-output.txt`, `poss-search-output.txt`, `field-search-output.txt`, `global-search-output.txt` | event counts change (new call types and substitutions); no class changes except Possession's new constructors on the new events (absent from the P3–P5 harnesses' event lists unless added) | T-E1, T-P1 |
| P2–P5 `coverage*` | unchanged (new events are outside, or the harness event lists are kept) | — |
| P2–P5 witnesses through `injuryChoiceTO` | unchanged on their harnesses; re-proved on `G6` with `playerChoice chargeTO` | §6 |

---

## 8. COVERAGE.md entries moved off UNMAPPED in P6

Prefixes: `ST.` = `UltimateLEAN.Play.Stop.`, `Pos.` = `UltimateLEAN.Play.Possession.`, `K.` =
`UltimateLEAN.Play.Calls.`, `SC.` = `UltimateLEAN.Play.Stall.`, `Ev.` = `UltimateLEAN.Play.Event.`,
`CT.` = `UltimateLEAN.Play.CallType.`.

| Rule | Category | Intended Lean name | Note |
|---|---|---|---|
| 10.3 | TRANSITION | `ST.Core.r_10_3` | event `Ev.equipmentFix`; L16, L17 |
| 19.1 | TYPE/CONST | `CT.injury` | heading; cause parameter (E-P6-1) |
| 19.1.1 | TRANSITION | `ST.Core.r_19_1_1` | caller = injured player (E-P6-2) |
| 19.1.3 | TRANSITION | `ST.Core.r_19_1_3_stay`, `ST.Core.r_19_1_3_sub` | L29 |
| 19.1.4 | TRANSITION | `Pos.Core.r_19_1_4` | event `Ev.injuryDrop` (E-P6-9) |
| 19.1.5 | INPUT | `Ev.call` | deemed call time = event order (Q8); limitation L26 |
| 19.2 | TYPE/CONST | `CT.technical` | heading |
| 19.2.1.1 | INPUT | `Ev.call` | the alert reaches the model as a technical call (Q13) |
| 19.2.1.2 | TRANSITION | `ST.Core.r_19_2_1_2_limit`, `ST.Core.r_19_2_1_2_sub`, `ST.Core.r_19_2_1_2_charge`, `ST.Core.r_19_2_1_2_chargeTO`, `ST.Core.r_19_2_1_2_subbed` | `LimitKind.wound`; GAP-012 (c); L11, L12 |
| 19.2.2 | INPUT | `Ev.call` | technical by the thrower; stop `K.Core.r_19_2_1` |
| 19.2.3 | TRANSITION | `ST.Core.fact_technical`, `ST.Core.r_19_2_3_cont` | E-P6-8 |
| 19.2.3.1 | TRANSITION | `ST.Core.r_19_2_3_1`, `Pos.Core.r_19_2_3_1` | `tech_sync`; L10 |
| 19.2.3.2 | TRANSITION | `ST.Core.r_19_2_3_2`, `Pos.Core.r_19_2_3_2` | `tech_sync` |
| 19.3 | TRANSITION | `ST.Core.r_19_3`, `ST.Core.r_19_3_opp`, `ST.Core.r_19_3_wound` | `Ev.substitute` `eq` (E-P6-3, DEC-029); L11, L18, L32 |
| 20.1 | INPUT | `Ev.timeOut` | the "T" is the event |
| 20.2 | TRANSITION | `ST.Core.r_20_2`, `ST.Core.r_20_2_end` | no Core decrement (DEC-026; layer `TOAccounting`); L2, L3, L22, L31 |
| 20.3 | TRANSITION | `ST.Core.r_20_3`, `ST.Core.r_20_3_end` | no Core decrement (DEC-026; layer `TOAccounting`); overlaps `r_20_4` at 0 with the disc held (L36: a Core overlap that no layer resolves, only because SpecificText needs full guard inclusion; on the overlap `r_20_4`'s scope is narrower (20.4: "when their team has no remaining time-outs"); never headlined); `granted_sync`; L4, L24, L25, L31 |
| 20.3.1 | TYPE/CONST | `ST.subForbidden_20_3_1` | no consequence (L14) |
| 20.3.2 | META | `ST.restartAtPivot_20_3_2` | realised by FieldLoc's alphabet frame (FieldLoc unchanged across a time-out); the theorem states it; REPORT.md says that 20.3.2 is carried by a frame default (no Core clause), so it holds only with frames on (`alphabet` / `full`) |
| 20.3.3 | TYPE/CONST | `ST.throwerSame_20_3_3` | L13 |
| 20.3.4 | TYPE/CONST | `ST.order_20_3_4_5` | E-P6-5 |
| 20.3.5 | TYPE/CONST | `ST.order_20_3_4_5` | E-P6-5; L15 |
| 20.4 | TRANSITION | `ST.Core.r_20_4` | stop part; "+2" and the stall-out not transcribed (GAP-009, D2); Core overlap with `r_20_3` at 0 (DEC-026) |

That is 23 rows: 10.3 (1), Section 19 (13), Section 20 (9). After P6, Sections 19 and 20 have no
UNMAPPED row; Section 10 keeps 10.7–10.7.5 (P7).

**Re-targets** (rows already mapped):

| Rule | Now | After P6 |
|---|---|---|
| 19.1.2 | TRANSITION `SC.Core.r_19_1_2_timeOut` ("partial: the choice itself is P6") | + `ST.Core.r_19_1_2_sub`, `ST.Core.r_19_1_2_charge`, `ST.Core.r_19_1_2_chargeTO`; "partial" removed; GAP-012, GAP-013 |
| 19.1.6 | TRANSITION `K.Core.r_19_1_6`, `K.Core.r_19_1_6_end` ("partial: completion or turnover stands P6") | + `ST.Core.r_19_1_6`; "partial" removed; `stands_19_1_6`; L8 |
| 19.2.1 | TRANSITION `K.Core.r_19_2_1` ("19.2.1.1/.2 stay UNMAPPED (P6)") | + `ST.Core.fact_technical`; note removed |
| 19.3.1 | TRANSITION `SC.Core.r_19_3_1` ("partial: location / possession / call on their behalf P6") | + `ST.sub_roles_19_3_1`; "partial" removed |
| 20.3.6 | TRANSITION `SC.Core.r_20_3_6`, `SC.Core.r_20_3_6_switch` | + `ST.Core.fact_markerSwitched` (source of `markerSwitchedInTO`) |
| 8.1.3 | TRANSITION `dead_8_1_3`, `Pos.Core.r_8_1_3_checkIn` | note: "any other stoppage" = Stoppages `phase ∈ {running, after, stopped20_4}` |
| 10.1 | TRANSITION (Calls check-in constructors) | note: "at the completion of a time-out" = Stoppages `phase = after` via `checkPendingElsewhere`; + `ST.Core.fact_checkedIn` |
| 1.7.4, Def:Spirit Stoppage | INPUT `Ev.call` | note: Stoppages has no clause (no procedure, S5 hook, A25) |
| Def:Call | TYPE/CONST `UltimateLEAN.Play.CallType` | note: `injury` carries its cause (E-P6-1) |
| Def:Stoppage of play | TYPE/CONST `K.stoppageOfPlayDef` | note: L23 (20.2 needs no check) |
| Def:Affect the play | INPUT `Ev.claimAffected`, `Ev.respond` | + `Ev.affectsPlay` (19.2.3, DEC-032) |
| Def:Pivot Location | TRANSITION (FieldLoc) | note: "after a time-out" = `ST.restartAtPivot_20_3_2` |

**Not moved (owners):** 10.7–10.7.5, 18.3.3.1 (P7); Section 3 (P9, S4); 1.x except 1.7.4 (P10).

---

## 9. Step B order and deliverables

1. T-E1 (types and events), `StopTypes`, `Stop`, `StopStage`, `StopEnv`, `StopProps` (module theorems,
   §5.1).
2. Touches T-C1, T-S1, T-P1, T-SP1, T-H with P1–P5 re-runs (§7).
3. `P6Harness` (start, prefixes, sync theorems, `allot_matters`), `Refinement6` (`stop_refines_env`,
   theorem-1 families).
4. `P6Precedence` (§5.3), `P6Coverage` (`coverage_P6`).
5. `P6Witness`, `PlayGaps6` (§6); GAPS.md dated lines for GAP-003, 006, 009, 012, 013, 015, 016 and the
   replayed entries; "GAP-to-be" rows for L-items (IDs after review).
6. COVERAGE.md (§8); REPORT.md: §10 (Stoppages alphabet, QP6-* / QS6-* classes); the layer list
   gains `TOAccounting` (DEC-026, default on, both settings reported); **the DEC-031 note** that
   20.3.4 / 20.3.5 are a TYPE/CONST ordering predicate (`ST.order_20_3_4_5`), not restart sub-steps
   with events, a stated deviation from PLAN §2.3 (no rule attaches a consequence to them; positions
   are not modelled, Q7); the DEC-028 limitation (a call by an opponent of the injured player, and which
   team-mate called, are not expressible); the DEC-033 limitation list (unequal start pairs not
   reached), if any.
7. `scripts/regress.sh`, `lake build`, `scripts/coverage.sh`. Nothing is committed.

DEC-030's sync and swap lemmas and DEC-033's reachability evidence are deliverables of steps 3 and 5:
the Step B report is not complete without them (or, for DEC-033, the REPORT.md limitation list).
