# P7 Step A: Infractions (proposal, no Lean), revision 3

## Changes in rev. 3 (rules-reviewer round 2: CHANGES, one required change; round-1 items all resolved)

| # | Item | Change | Where |
|---|---|---|---|
| R | `row_15_12` ranked every two-call pair | Narrowed to what 15.12 says: "If multiple breaches occur on the same play or before play stops". The row applies only when **both** pending calls have a breach kind (`CallType.fine? ≠ none`: foul, infraction, violation) **and** the 15.12 condition holds: the same play (Q9: the same non-`none` `throwInvolved` recorded at both calls) or both breaches before play stopped (encoding stated: each call was made while Calls' status was not `stopped`, recorded per record as `beforeStop`). Every other two-call pair (injury, technical, spirit, the DEC-036 attempt slot, `discuss`, breaches on different plays or after play stopped) is ranked by nothing: both instances stand under every layer, reported as two-result cases under the new candidate **N30**. The note-3 case (a foul during a granted time-out: attempt slot + foul) is an N30 case, not a 15.12 case | E-P7-4, §1.1 row 2, §2 N30, §3.2, §5.4, §6.3 note 3, §8 row 15.12 |
| (a) | Possession clause counts | Recomputed from `Possession.Clause.all`: 59 at the end of P6 (including `r_19_2_3_2_passer`), 68 after P7. Re-proved pairs restated: 115 old–old pairs involving `r_13_2_1` or `fact_callMade`, and 567 unordered pairs of distinct clauses involving a new clause (plus the 9 self-pairs) | §4.3 |
| (b) | `thrResolved` reset | Reset at the pop of the receiving-breach snapshot (by `r_9_5_5_1_after` or any other clause popping it), at the check-in, and at `r_4_5`; `thrResolved = false` added to `stall_oneSlot_agree`'s hypotheses | §4.3, E-P7-11 |
| (c) | N29 | Marked provisional on E-P7-2 and routed through the refutation pass. Its "no rule says" claim is checked against the restart sentences of 17.x / 18.x: 17.2.2 "play restarts with a check", 18.2.6 "Play must restart with a check" (and 14.2, 13.4.3, 16.3.2 for other kinds) state a check after that call, which supports a `stopped` status after resolving such a call (N29 (a) weakened for those kinds); none of them says anything about the remaining pending call, so the residue is the copying clauses and case (b) | §2 N29 |


## Changes in rev. 2 (rules-reviewer round 1: CHANGES)

Passed in round 1 and unchanged: quotations, coverage arithmetic (96 rows, 44 left), 18.3.3 EXCLUDED,
E-P7-15, E-P7-1 in principle.

| # | Review item | Change | Where |
|---|---|---|---|
| 1 | E-P7-2 / 4: the stack plus "respond answers the latest call" decided 15.12 inside the event semantics | With two calls pending, `respond r` has **two readings, both encoded** (D1): one clause instance answers the later call (top), one the earlier call (under). Calls' outcome says which (`resolved` / new `resolvedUnder`). 15.12 is a **Textual** precedence row (top-answering over under-answering instances), quoting "should be resolved in reverse sequence (latest breach first, earliest breach last)". Q8 ("breach order = call order") is kept only as the stated encoding of breach time on which that row's ranking rests. D3 is no longer invoked, so nothing goes to QUESTIONS.md. N21 now shows both orders in Core; N6, GAP-011's two-call route and the 9.5.5.1 order cases are re-derived | §0.1, E-P7-2, E-P7-4, §2 (N6, N21), §3.4, §4.2, §5.4, §6.1 |
| 2 | 9.5.5.1 "other order … last one wins" was a silent resolution | New StallCount clause `r_9_5_5_1_after` and field `thrResolved`: when the call involving the thrower was resolved first, 9.5.5.1 keeps its count at the receiving breach's resolution, beside 9.5.x. Two results, candidate **N27** with witness `wN27` | §1.4 row 55, E-P7-11, §2 N27, §4.3 |
| 3 | 17.2.2's contested guard excluded `res ∈ {retracted, incorrect}` | Exclusion removed (QP1-1). Overlaps with 15.11 (retract) and 15.9 (incorrect) are shown (candidate **N28**); no text ranks them, so no precedence row. Audit: `r_17_5_2_contested` had the same exclusion (removed); `r_17_5_3_out` / `_in` and `r_18_1_2_1` had none (`r_18_1_2_1` reads `wc ∨ retracted` by its own text) | §1.2 rows 9, 20, 21, E-P7-10, §1.3 row 41, §2 N28 |
| 4 | Possession overlap does not carry over | §4.3 restated: every rows file re-elaborates (time claim corrected to "as P3: about 2.5–3 h CPU"); transfer lemma `overlap_transfer` for clauses with unchanged guards; exact list of re-proved pairs; `pos_quiet_agree`'s hypotheses include the alphabet, `callsDepth = 0` and the view alignment | §4.3 |
| 5 | §6.1 asserted "persists" too early | Carried verdicts now read "persists via `run7_proj` if `carried_P7` confirms the side condition; otherwise re-witnessed on G7 and reported as persists or changes". The carried witnesses with a non-quiet resolution or a second call are listed. GAP-026 (d)'s narrowing and GAP-011's split are D6 reclassifications (refuter + reviewer APPROVE) | §6.1 |
| 6 | D8 must never defer one reading of a D1 pair | §9.3: D1 pairs are deferred together or not at all (9.5.5.1 narrow / wide, `_contactReading` twins, `_current` / `_passer`, `max9` / `max6`, the two response readings) | §9.3 |
| 7 | Sibling pre-state remedies: how clashes show | New §5.5: per sibling remedy (19.1.6, 19.2.3.1, 19.2.3.2, 7.5.1 R-full / R-proc), the pairs with Infractions' remedies and the mechanism (two results, or a violated sync / stands theorem reported as a finding). N25 restated as a violation of `stands_19_1_6`. E-P7-1 records the departure from PLAN §2.2's `par` / `Merge` | E-P7-1, §2 N25, §5.5 |
| 8 | T-2S: the play status after a pop | §4.2a: the status is the one the resolving clause sets (most copy it, which by P1 §4 only means "silent on stopping"). Where that conflicts with the remaining call's own text (a stopped status over a pending infraction, 15.2 "Infractions do not stop play"; a continuing status over a pending stopping call), it is candidate **N29** with witnesses, never an implicit fold | §4.2a, §2 N29 |
| 9 | R7-2 false as written | Restated: every `Step6` lifts to a `Step7` with the same projection, or the step is in a named, reported Δ class. Planned as **expected refuted** in the strict form; the refuting classes are reported (DEC-003) | §7.3 |
| notes | E-P7-3 accepted as a D4 limitation; AUTO-DECISIONs need DEC entries | N19 / A21 are reported only as limitations. New §10 "For the arbiter to record" lists the AUTO-DECISIONs with their D5 marks | §2, §10 |

Scope (PLAN.md §2.3 "Infractions", §6 row P7): 15.1–15.3 (classification), 17 (fouls and their
remedies), 18 (infractions and violations), 2.7, the 7.5 / 10.7.5 / 8.5.2 remedies, and the second
pending-call slot (9.5.5.1, 15.12, 17.9). Infractions is a tier-2 module, a sibling of StartOfPlay
(P5) and Stoppages (P6). By standing answer QP1-6 it owns the kind-specific remedies; Calls keeps the
generic stop / continue rules.

P7 also carries:
- the items marked provisional "until P7" in P1–P6 (§6): GAP-011, GAP-026 (d), A4, A7, A24, the
  QP3-res class, 13.2.1, and the P2 / P3 notes that re-target call snapshots to Infractions' fine kind;
- the P6 Step B review round 3 notes 1 and 3 (and note 2's pointer to P10) (§6.3);
- 12.4–12.10, which P3 / P4 assigned to P7 as the judgments of foul calls (INPUT rows, §1.5).

All quotations were checked against a fresh `pdftotext -layout` extraction of
`refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`. Every rule number cited exists in that file.

**Summary.**
- 96 COVERAGE.md rows move off UNMAPPED (§8): 140 UNMAPPED → 44 (Section 1, 3.1–3.4, 4.2, 4.3,
  5.4, 6.3, 6.4, 9.2 remain, owners P9 / P10).
- New Core constructors: 23 in Infractions (16 remedy / rule clauses, 7 `fact_` and reset), 9 in
  Possession, 1 in Score, 1 in FieldLoc, 6 in StallCount (5 rule clauses, 1 `fact_`), 2 in Calls
  (42 in total; §1, §4). Calls' response constructors also gain a slot index (two readings with two
  calls pending, §4.2). The rest of the 96 rows are INPUT, TYPE/CONST, META or (one) EXCLUDED.
- Cross-module touches (§4): Calls (second slot), StallCount (second snapshot, the note-1 snapshot),
  Possession (remedy input, snapshot re-target), FieldLoc and Score (remedy input), Stoppages
  (view projection only), the `CallType` type (remedy judgments as call parameters).
- 20 interpretive / encoding items, E-P7-1 … E-P7-20 (§0.2). Each has a proposed reading under
  DECISION_POLICY; none needs the arbiter beyond recording the AUTO-DECISIONs listed in §10.
  **QUESTIONS.md stays empty** (rev. 2 no longer invokes D3 for 15.12).
- 30 expected new candidates N1–N30 (§2), none proven yet.

---

## 0. Standing answers, encoding choices

### 0.1 Standing answers applied

| Item | Rule | Effect here |
|---|---|---|
| Calls owns stop/continue, Infractions owns remedies | QP1-6 | Every stop / continue clause of 15, 16, 17.6.1.3, 18.1.2, 18.1.4, 18.2.5–18.2.8 stays in Calls (already Core). Infractions transcribes only remedies (who gets the disc, goal awarded, where). |
| Acceptance is explicit; a remedy applies once, at resolution; "contested"-worded and agreement-worded rules both apply | Q4, QP1-1 | 17.2.2 "If the foul is contested", 17.5.3, 18.1.2.1 fire at the resolution when `wasContested`; 17.2.2 / 17.3.2 / 17.9.1 "accepted" fire on `accepted`. A contested call later agreed-accepted gets both (A24, N4). |
| Judgment calls are inputs | CLAUDE.md conv. 2 | Which foul occurred (12.4–12.10, 17.x.1), whether a travel or marking breach occurred (18.1.1.x, 18.2.1–18.2.4), "would have been a goal" (17.3.2, 17.5.2), "most relevant foul" (17.1.1), "whichever is applicable" (17.4.1), simultaneous contact (17.9.2) are parameters of the `call` event (E-P7-6). |
| Two slots | Q5 | "One pending-call slot in P1–P6, two from P7; a third only if needed." No reading-found case needs a third (§4.7, N18). |
| Last non-disputed thrower | Q3 | `current | previous` (17.9.1, E-P7-8). |
| Same play | Q9 | "From a release (or the pull) until possession is established or the disc is down" (17.9.1, 15.12, E-P7-9). |
| Locations are labels; time is event order | Q7, Q8 | Positional remedies (17.8.2, 18.3.2, 18.3.3.1, 18.2.6's "return to the location occupied") are TYPE/CONST (10.2 precedent, `Calls.restore10_2`); the two-second delays (17.8.1.1, 18.3.1.1) and "without delay" (18.2.5.1) are INPUT (event order). |
| Roles, not players | Q13 | "The fouled player" is the caller's role (15.4: "Only the player fouled may claim a foul"). |
| Unknowing continuation | Q17 | Not used by P7. |
| Sibling merge never resolves | PLAN §8 D1 | E-P7-1: StartOfPlay and Stoppages emit no `Remedy`, so the merge is vacuous; every clash between an Infractions remedy and a sibling's pre-state reaction shows as two consumer results and is logged. |
| Precedence never in a Core guard | CLAUDE.md | 15.12 "should be resolved in reverse sequence (latest breach first, earliest breach last)", 16.2.4.2.1 "(unless the specific rule says otherwise)", 10.7.5 "(unless 16.3 applies)", 18.1.5 "(unless 18.1.2.1 applies)", 17.1.1 "not superseded by any other foul rule", 16.3 "not superseded by any other rule" become Textual rows in `P7Precedence.lean` (§5.4), never guards or event semantics. |
| DEC-014, DEC-030 | DECISIONS.md | Precedent for same-event reactions through the pre-state with sync theorems; E-P7-1 departs from it only where QP1-6 requires a signal. |
| DEC-036 | DECISIONS.md | The attempt slot (`SlotKind.attempt`) takes part in the two-slot design (§4.2); note 1's fix (E-P7-15) is provisional on DEC-036 as the attempt slot is. |
| Appendices | S7 | Not needed (no hand signals, 15.13 stays EXCLUDED). |

### 0.2 Interpretive and encoding items (E-P7-n)

"AUTO" marks an AUTO-DECISION (D3 / D4): anything whose witness depends on it is provisional (D5).
Until the arbiter assigns DEC numbers, §2 and §6 name the E-item.

| ID | Item | Proposed reading | Rule applied |
|---|---|---|---|
| E-P7-1 (AUTO) | **How remedies reach tier 3.** | Infractions emits a same-event `Remedy` signal (§3.4), read by Possession, Score, FieldLoc and StallCount. Infractions is a `seq` stage after Stoppages: `seq calls (seq start (seq stop (seq infr (seq pos …))))`. `seq_swap_of_ignores` is proved both ways for (Start, Infr) and (Stop, Infr). No `par` / `Merge` instance: StartOfPlay's output is `Unit` and Stoppages' `Bool`, neither is a `Remedy`, so no two non-quiet siblings of the same type exist; PLAN §8 D1 holds vacuously, and a clash between an Infractions remedy and a sibling's pre-state reaction (e.g. 19.1.6 vs 17.x, N25) shows as two results of the consumer. | QP1-6 first (Infractions owns the remedies, so its Core clauses must decide them and it cannot write the consumers' slices: a signal is the only route); then D4 (a) one owner per field, (b) no `par` / no new output type for the siblings. DEC-014 / DEC-030's pre-state route was considered and rejected: it would put the remedy clauses in the consumers, against QP1-6's allocation. **Departure from PLAN §2.2 (to be recorded in the DEC entry):** PLAN's tier 2 is `par` with a symmetric `Merge` of the siblings' remedies; this design uses `seq` with swap proofs, and the siblings' remedies (StartOfPlay's 7.5.1, Stoppages' 19.1.6 / 19.2.3) stay realised through the pre-state, so their clashes with Infractions' remedies are made visible by the mechanisms of §5.5 (two results, or a violated sync / stands theorem reported as a finding), not by `Merge`. |
| E-P7-2 (AUTO for the shape) | **Shape of the second slot, and which call a response answers.** | Two slots: `slot` (earlier call) and `slot2` (later call, only when `slot` is occupied); no new event. `respond r` carries no target, so with two calls pending it has **two readings, both encoded**: a clause instance answering the later call (index `top`) and one answering the earlier call (index `under`). Calls' outcome names the index (`resolved` for `top`, new `resolvedUnder` for `under`), so every consumer pops the matching record / snapshot. On a one-slot state only `top` exists (the P6 behaviour). 15.12's order is **not** in the event semantics: it is the Textual row of §5.4. | D1 for the target (the event does not say which call is answered; both are possible and the text only says the order "should" be reverse); D4 for the shape: (a) Calls stays the only owner of the slots; (b) no new event (the 309 uses of `respond` in 44 files keep their meaning on one-slot states); (c) the response event is what players do, and they answer one call at a time. Rejected: a stack that answers only the top (decides 15.12 in Core: reviewer round 1); a `respondSecond` event (more events, every consumer touched, and it would still need both readings). |
| E-P7-3 (AUTO) | **Which calls may take the second slot.** | Every call that opens a slot today, **except turnover calls and goal calls**; `discuss` (15.7) keeps requiring no call at all. So Possession's turnover snapshot `pcall` and FieldLoc's 13.7.3 / 13.7.4 snapshots stay single. | D4 (b): turnover / goal calls in slot 2 would need a second `pcall` and a second 13.7 snapshot. (c): 15.12 speaks of "breaches", and Def. "Turnover": "A turnover is not considered a violation". Limitation N19 (e.g. a stall-out call while a fast-count infraction is pending stays the one-slot class A21). |
| E-P7-4 (AUTO for the breach-time encoding) | **15.12's order.** | Core admits both response orders (E-P7-2). 15.12 is a **Textual** precedence row, **restricted (rev. 3) to 15.12's own scope**: with two calls pending, both of a breach kind (`CallType.fine? ≠ none`) and either on the same play (Q9: the same non-`none` `throwInvolved` at both calls) or both made before play stopped (encoding: Calls' status was not `stopped` at each call, Infractions' per-record `beforeStop`), every `top`-answering instance outranks the `under`-answering instance on the same step; every other two-call pair is ranked by nothing (N30), quoting 15.12 "the outcomes should be resolved in reverse sequence (latest breach first, earliest breach last)". The row's ranking needs the breaches' order, which the model encodes as **breach order = call order** (Q8: time is event order); this encoding is stated with the row, and every verdict resting on the row is reported with the weakest layer "Textual (with the Q8 breach-time encoding)". Where the encoding misorders (a delayed call of an earlier breach: 17.8.1.1, 18.3.1.1 "may delay the call up to two (2) seconds"; a 16.2.3 breach "occurs when the disc is in the air" called after a later call), the row ranks the wrong instance: N21, both orders present in Core. Simultaneous breaches (17.9.2) have no order: the row ranks by call order only because of the encoding (N6). | D1 / CLAUDE.md for Core (both orders; precedence only in a layer); Textual layer for 15.12 (quoted); D4 (b), (c) for the breach-time encoding (no new event parameter; Q8). Not D3. |
| E-P7-5 | **Two continuations ending on one event** (16.2 / 19.1.6 calls in both slots, then possession is established or the disc comes down). | Each continuing slot gets its own clause's effect in one step (16.2.4.1: awaits "Play on"; 16.2.4.2: `after16242`; 19.1.6: stop). When the clauses give different play statuses (`awaitPlayOn` vs `stopped`), the joint clause has **one result per status** (two results). | D1 and CLAUDE.md conv. 1: both texts apply to their own call and nothing ranks them; picking "stopped wins" would resolve 16.2.4.1 against 16.2.4.2. Candidate N7. Not an AUTO-DECISION. |
| E-P7-6 (AUTO) | **Remedy judgments as call parameters.** | `FoulKind` gains parameters: `strip (wouldBeGoal : Bool)` (17.3.2), `forceOut (g : ForceOutGround)` with `outInstead (wouldBeEZ : Bool) | centralInstead` (17.5.1.1 / 17.5.1.2, 17.5.2, 17.5.3), `blocking (asReceiving : Bool)` (17.4.1 "whichever is applicable"), `dangerous (as : DangerAs)` (17.1.1 "the most relevant foul"; `DangerAs` = the base kinds plus `noneRelevant`), and a new value `simultaneous` (17.9.2). `CallType` 45 → 59 values; events 1,207 → 1,543. Calls ignores the parameters (`calls_ignores_foulParams`, as `calls_ignores_injuryCause`). | Convention 2 (judgments are inputs), then D4 (c): the judgment is a fact about the breach, known when it is called (DEC-027 precedent: the injury cause is on the call). |
| E-P7-7 | **"Returned to the thrower"** (17.2.2, 17.5.3, 18.1.2.1, 18.2.6) and "possession reverts back to the thrower" (10.7.5). | Two readings, both encoded (two Possession clauses each): the current thrower (Def. "Thrower": "the offensive player in possession of the disc") and the passer (Def. "Thrower": "the player who has just thrown the disc"). | D1; precedent B8 (16.2.4.2.1's `_current` / `_passer`). Not AUTO. |
| E-P7-8 | **17.9.1 "the last non-disputed thrower" after an acceptance.** | The acceptance carries no `ThrowerRef`; both values of Q3 are encoded (two Possession clauses). | Q3 fixes the type; D1 for the referent (accepted fouls leave no "disputed" thrower to exclude). Not AUTO. Candidate N16 (weak). |
| E-P7-9 (AUTO for the field) | **"On the same play" (17.9.1)** and how the first acceptance is remembered. | Q9: both calls are tied to the same throw (Calls' `throwInvolved` of both slots is the same non-`none` throw, recorded at the call) and were pending together. Infractions keeps `accFoul : Option Team` (a foul by that team was accepted while the other call was still pending); 17.9.1 fires at the second acceptance. | Q9 standing answer; D4 (a) for the field (a fact about calls' history, which Infractions owns), (b) one `Option Team`. |
| E-P7-10 | **17.5.2 states no acceptance** ("If the receiver would have caught the disc in their attacking end zone, it is a goal"). | Two readings: R-acc (after acceptance, as 17.3.2 "and the foul is accepted") and R-any (also after a contest). Two clauses `r_17_5_2` (`res = accepted`), `r_17_5_2_contested` (`wc = true`, **any** resolution, no exclusion: rev. 2). Under R-any, 17.5.2 and 17.5.3 both fire on a contested force-out (N3), and with 15.11 / 15.9 on a contested-then-retracted or incorrect one (N28). | D1 ("never strengthen 'if' into 'only if'"). Not AUTO. |
| E-P7-11 | **9.5.5.1**: "a call involving the thrower" and "a separate receiving breach". | "Involving the thrower": called by or against the thrower (one reading; "involving" covers both). "Receiving breach": R-narrow (a receiving foul, including blocking / dangerous play treated as one, 17.4.1 / 17.1.1) and R-wide (any breach by or against a receiver: also force-out, strip of a receiver, indirect foul, pick). Two StallCount clauses where they differ. **Both response orders** (E-P7-2): receiving breach answered first → `r_9_5_5_1` / `_wide` (pop without restart); thrower call answered first → StallCount records `thrResolved` (a `Bool`, set by the thrower call's resolution while the receiving-breach snapshot is still pending) and `r_9_5_5_1_after` keeps the count the thrower call set at the receiving breach's resolution, beside 9.5.x (N27). | D1 for "receiving breach" and for the order; D4 (a), (b) for the `thrResolved` field (StallCount owns its snapshots; one `Bool`). Not AUTO for the readings; the field is listed in §10. Candidates N8, N9, N27. |
| E-P7-12 | **18.1.2.1's count**: "must be treated as a violation by the offence". | Two readings: 9.5.2 ("an accepted breach by the offence", maximum nine) and 9.5.5 ("all other calls", maximum six; "treated as" is not "accepted"). Two StallCount clauses. | D1. Not AUTO. Candidate N10. |
| E-P7-13 (AUTO) | **Who records the per-call facts** that 18.1.5, 18.1.2.1, 18.2.6 and 17.9.1 read: a pass attempted with the call pending, the pass completed or incomplete, the travel window, the accepted foul. | Infractions (fields in §3.2), set from Possession's **pre-state** view on `pass`, `possessionEstablished`, `discDown`, `pivotEstablished`. | D4 (a): they are facts about pending calls, whose fine kind Infractions owns; Possession's `pcall` would become a second record of the same calls. (b): 2 × 3 Bools per slot plus three fields. |
| E-P7-14 (AUTO) | **Re-targeting the call snapshots** (P2 E-2, P3 E-P3-7: "At P7, `cls` is removed …", "`pcall`'s receiving part is re-targeted"). | (i) Possession: `PCall.receiving` is removed; `r_13_2_1` reads the top call's fine kind from Infractions' view (`receivingFoulTop`); `fact_callMade` (Possession) fires only for calls that open slot 1 (Calls' pre-state depth 0). (ii) StallCount: `cls` is **kept** (it also holds `stallOut`, `timeOut`, which Infractions does not own) and gains the value `offsetting` (17.9.2 call); a second snapshot `pending2` mirrors `slot2`. (iii) FieldLoc: the 13.7.5 call snapshot also fires on receiving-class fouls (blocking / dangerous treated as receiving); its single `callSnap` is a limitation (listed after the table in §2). | D4 (a): one owner of a call's kind once Infractions stores it; (b): a partial re-target of `cls` would add a view and keep the field, so P2's note is not carried out for `cls` (reported). |
| E-P7-15 (AUTO, shape) | **P6 review note 1** (`wAttemptClose`, StallCount's no-result on 15.9 after a refused attempt). | Classification (ii), a **modelling artefact**: no snapshot is taken for a non-granted attempt (`fact_callMade` needs `isCallEvent`; `fact_timeOut` needs `granted`). The 15.9.3 → 9.5.1 branch needs no number at all; the 9.5.2 branch has a referent under the reading P2 already encodes for time-outs (candidate S9: "prior to the time-out call"). Residue: under 9.6.1's literal "prior to the call" (a time-out is not a "Call", Definitions) the number has no referent: that is S9, now also on 15.9.3, provisional DEC-036. Not GAP-009. Fix: new `Stall.Core.fact_attemptMade` (snapshot, class `other`, on Calls' `made .attempt _ true` when Stoppages did not grant a time-out). The `wAttemptClose` doc comment's GAP-009 citation is corrected. | CLAUDE.md conv. 1 (no rule changes; the snapshot is 9.6.1 / 15.9.3 bookkeeping, a `fact_`); D4 (a) StallCount owns its snapshots. |
| E-P7-16 (AUTO) | **17.2.2's count sentence** ("If, after the check, 14.3 applies, the stall count can not be started until a pivot point is established at the nearest location on the goal line"). | TYPE/CONST `Infr.countBlocked_17_2_2` plus the existing P4 limitation (StallCount reads no FieldLoc field; 9.3.1, 9.3.2, 8.5.2.1 are not linked to the pivot either). | D4 (b); consistency with the P4 limitation (adding one conjunct to `mayCount` for 17.2.2 alone would treat 17.2.2 differently from 9.3.1 / 9.3.2). |
| E-P7-17 | **Locations in remedies.** | 17.2.2 "gains possession at the location of the breach, even if that location is in an end zone" is a pivot location: FieldLoc clause `Loc.r_17_2_2` (label `breachPoint`, zone from FieldLoc's 13.7.5 snapshot and the existing judgment event `turnoverLocationIn z`). 18.2.6 "The thrower must return to the location occupied at the time of the infraction", 17.8.2, 18.3.2, 18.3.3.1 are positional: TYPE/CONST. | Q7 standing; 10.2 precedent; D4 (b). Not AUTO for the TYPE/CONST rows; the new label is D4 (a) (FieldLoc owns locations). |
| E-P7-18 | **Remedies the text does not state**: accepted strip foul that was not a goal (17.3), accepted force-out that was not a goal (17.5), dangerous play with no relevant foul (17.1.1), 2.7 / 8.5.2 / 8.5.3 violations, a travel violation outside 18.2.6's situation. | No clause (D2); Infractions' quiet bookkeeping fires (`fact_resolvedQuiet`); candidates N1, N2, N20, N15, N13. | D2. |
| E-P7-19 (AUTO) | **2.7's caller**: "any obstructed player or thrower in possession may call 'Violation'". | `Calls.entitled` (TYPE/CONST, a Calls touch) gains `violation obstruction`: `.judgment` for any role (whether the player was obstructed is a judgment), so A22's "no consequence for a non-entitled call" is unchanged. | Convention 2; D4 (c). |
| E-P7-20 | **18.1.5 "before, during or after the call"** and "no consequences". | `passAtt` is set at the call if the disc is in the air or caught after the thrower's release, or the timing is `duringThrow`, and later on `pass`. "No consequences" is a `Remedy.noConsequence (incomplete : Bool)`: Possession gets "the turnover stands" when the pass was incomplete; StallCount's 18.1.3 / 9.5.x still fire (no guard), so the overlap is visible (N12) and ranked only by a SpecificText row (§5.4). | D1 (never strengthen), CLAUDE.md (precedence never in a guard). Not AUTO. |

Scope note (not an interpretive item): 12.4–12.10 are added as INPUT rows (§1.5). P3 (§1.6, 12.10) and
P4 (12.5) listed them as "P7 (J of foul calls)"; S1 requires every clause mapped.

---

## 1. Clause list

Legend: **C** = Core constructor (fully-qualified name in §8); **F** = `fact_` constructor; **I** =
INPUT; **T** = TYPE/CONST; **M** = META. "The answered call" = the call a response instance answers:
the later one (`top`) or, with two calls pending, also the earlier one (`under`) (E-P7-2, two
readings). Where a guard below says "top kind" it means "the answered call's kind". `res` / `wc` are
Calls' resolution and `wasContested`; `rem` is the emitted `Remedy` (§3.4). Every Infractions
resolution clause also pops the record of the answered call, at the index Calls' outcome gives
(`resolved` / `resolvedUnder`, §3.4).

### 1.1 Section 15

| # | Rule | Paraphrase | Map | Guard sketch / note |
|---|---|---|---|---|
| 1 | 15.1.1 | Intentionally initiating minor contact is a violation, not a foul. | I `Event.call` | the caller's classification (`violation generic`); no clause |
| 2 | 15.12 | Multiple breaches on the same play or before play stops: resolve latest first. | M `P7Prec.row_15_12` | Textual row (§5.4), only for two pending **breach** calls (`fine? ≠ none`) on the same play or both before play stopped (rev. 3): `top`-answering over `under`-answering instances; breach order = call order (Q8 encoding, E-P7-4). Other two-call pairs: no row (N30). Core keeps both orders |
| — | 15.1, 15.2, 15.3, 15.4–15.6 | (already mapped) | unchanged | 15.6 / 2.7: `entitled` touch (E-P7-19) |

### 1.2 Section 17 (Infractions Core unless stated)

| # | Rule | Paraphrase | Map | Guard sketch |
|---|---|---|---|---|
| 3 | 17.1 | Heading "Dangerous Play". | T `FoulKind.dangerous` | — |
| 4 | 17.1.1 | Dangerous play is a foul; not superseded by other foul rules; accepted → treated as the most relevant foul. | I `Event.call` (`dangerous as`), T `FoulKind.treatedAs`, M Textual row | the remedy clauses read `treatedAs`; "not superseded" → Textual row 17.1.1 over the other foul-remedy clauses (§5.4); `as = noneRelevant`: no remedy (N20) |
| 5 | 17.2 | Heading "Receiving Fouls". | T `FoulKind.receiving` | — |
| 6 | 17.2.1 | Receiving foul: non-minor contact around a play on the disc. | I `Event.call` | — |
| 7 | 17.2.1.1 | Arm / hand contact after the catch is not a foul basis. | I `Event.call` | the caller's judgment |
| 8 | 17.2.2 (accepted) | Accepted receiving foul: the fouled player gains possession at the breach location, check. | C `Infr.Core.r_17_2_2_accepted` | top kind receiving-class (`receiving`, `blocking true`, `dangerous .receiving`), `res = accepted` → `rem := fouledGains (callerTeam)` |
| 9 | 17.2.2 (contested) | "If the foul is contested, the disc is returned to the thrower." | C `Infr.Core.r_17_2_2_contested` | the answered call's kind receiving-class, `wc = true`, **any** resolution (rev. 2: no exclusion, QP1-1) → `rem := toThrower`. Overlaps: #8 when agreed-accepted after a contest (A24, N4); Calls' 1.12 directive on `cannotAgree` (N4); 15.11 on `retract` and 15.9 (`r_15_9_1` "play stands" / `r_15_9_2` last non-disputed thrower) on `incorrect` (N28). No quoted text ranks 17.2.2 against 15.9 / 15.11, so no precedence row |
| 10 | 17.2.2 (count) | "If, after the check, 14.3 applies, the stall count can not be started until …" | T `Infr.countBlocked_17_2_2` | E-P7-16 |
| 11 | 17.3 | Heading "Strip Fouls". | T `FoulKind.strip` | — |
| 12 | 17.3.1 | Strip foul: a foul makes the player drop a caught disc or lose possession. | I `Event.call` | — |
| 13 | 17.3.2 | Would-be goal + accepted → goal awarded. | C `Infr.Core.r_17_3_2` | top kind `strip true` (or `dangerous (.strip true)`), `res = accepted` → `rem := goalAwarded (callerTeam)`; not a goal: no clause (N1) |
| 14 | 17.4 | Heading "Blocking Fouls". | T `FoulKind.blocking` | — |
| 15 | 17.4.1 | Blocking foul, treated as receiving or indirect, whichever applies. | I `Event.call` (`blocking asReceiving`) | E-P7-6 |
| 16 | 17.5 | Heading "Force-out Fouls". | T `FoulKind.forceOut` | — |
| 17 | 17.5.1 | Force-out foul definition. | I `Event.call` | — |
| 18 | 17.5.1.1 | … caught out-of-bounds instead of in-bounds. | I `Event.call` (`forceOut (outInstead _)`) | — |
| 19 | 17.5.1.2 | … caught in the central zone instead of the attacking end zone. | I `Event.call` (`forceOut centralInstead`) | — |
| 20 | 17.5.2 | Would have caught in the attacking end zone → goal. | C `Infr.Core.r_17_5_2`, C `Infr.Core.r_17_5_2_contested` | answered kind `forceOut g` with `g.wouldBeEZ` (`centralInstead` or `outInstead true`); `res = accepted` / `wc = true` with any resolution (E-P7-10) → `goalAwarded (callerTeam)` |
| 21 | 17.5.3 | Contested force-out: OB → returned to thrower; else stays with receiver. | C `Infr.Core.r_17_5_3_out`, C `Infr.Core.r_17_5_3_in` | answered kind `forceOut (outInstead _)` / `forceOut centralInstead`, `wc = true`, any resolution (audited: no exclusion) → `toThrower` / `staysWithReceiver`; overlaps with 15.9 / 15.11 as row 9 (N28) |
| 22 | 17.6 | Heading "Defensive Throwing (Marking) Fouls". | T `FoulKind.defThrowing` | — |
| 23 | 17.6.1 | Definition (two cases). | I `Event.call` | — |
| 24 | 17.6.1.1 | Contact with an illegally positioned defender. | I `Event.call` | — |
| 25 | 17.6.1.2 | Defender initiates contact / both vie for a spot, before release. | I `Event.call` | — |
| — | 17.6.1.3 | (already Calls / StallCount) | unchanged | Infractions: no possession remedy (quiet) |
| 26 | 17.7 | Heading "Offensive Throwing (Thrower) Fouls". | T `FoulKind.offThrowing` | — |
| 27 | 17.7.1 | Definition. | I `Event.call` | — |
| 28 | 17.7.2 | Follow-through contact is not a foul basis. | I `Event.call` | — |
| 29 | 17.8 | Heading "Indirect Fouls". | T `FoulKind.indirect` | — |
| 30 | 17.8.1 | Definition. | I `Event.call` | — |
| 31 | 17.8.1.1 | The call may be delayed up to 2 s. | I `Event.call` | Q8; the out-of-order consequence is N21 |
| 32 | 17.8.2 | Accepted: the fouled player may make up positional disadvantage. | T `Infr.positional` | Q7 (E-P7-17); no state |
| 33 | 17.9 | Heading "Offsetting Fouls". | T `FoulKind.simultaneous` | — |
| 34 | 17.9.1 | Accepted fouls by offence and defence on the same play: offsetting, disc to the last non-disputed thrower. | C `Infr.Core.r_17_9_1` | top kind foul, `res = accepted`, `accFoul = some t` with `t ≠` this caller's team, same play (E-P7-9) → `rem := lastNonDisputed` |
| 35 | 17.9.2 | Simultaneous contact by opposing players: treated as offsetting fouls. | I `Event.call` (`foul simultaneous`), C `Infr.Core.r_17_9_1_simul` | top kind `simultaneous`, `res = accepted` → `lastNonDisputed` (one-call reading; the two-call reading is #34) |
| 36 | 17.9.2.1 | After the catch / no play possible: treated as an indirect foul. | I `Event.call` | the caller's classification |

### 1.3 Section 18

| # | Rule | Paraphrase | Map | Guard sketch |
|---|---|---|---|---|
| 37 | 18.1 | Heading "Marking Infractions". | T `InfractionKind` | — |
| 38 | 18.1.1 | Marking infractions include … | T `InfractionKind.isMarking` | with A26's contact reading (D1): `isMarking` has a contact-included variant; every 18.1 remedy clause gets a `_contactReading` twin only where the text says "marking infraction" (#41, #42) |
| 39 | 18.1.1.1 | "Fast Count". | T `InfractionKind.fastCount` | — |
| 40 | 18.1.1.1.1–5 | The five fast-count grounds. | I `Event.call` (5 rows) | the caller's judgment; 18.1.1.1.1 "starts or continues the stall count illegally" is read with GAP-001 (§6.2) |
| — | 18.1.1.2–18.1.1.6, 18.1.1.5.1, 18.1.1.5.2 | Straddle, disc space, wrapping, double team (with its two exceptions), vision. | I `Event.call` (7 rows) | — |
| 41 | 18.1.2.1 | Completed pass + contested or retracted marking infraction → violation by the offence, disc to the thrower. | C `Infr.Core.r_18_1_2_1`, C `Infr.Core.r_18_1_2_1_contactReading` | answered kind marking (resp. contact), `passRes = completed`, (`wc = true` ∨ `res = retracted`) → `rem := asOffenceViolation` (audited: the text's own condition "a contested or retracted", no further exclusion; with `incorrect` after a contest it overlaps 15.9: N28) |
| 42 | 18.1.5 | Marking infraction / violation + the thrower attempts a pass: no consequences (unless 18.1.2.1); incomplete → turnover stands. | C `Infr.Core.r_18_1_5`, C `Infr.Core.r_18_1_5_contactReading` | top kind marking infraction (resp. contact) or marking violation, `passAtt = true`, any resolution → `rem := noConsequence (passRes = incomplete)`; Textual row 18.1.2.1 over 18.1.5 |
| 43 | 18.2 | Heading "Travel Infractions". | T `InfractionKind.travel` | — |
| — | 18.2.1, 18.2.1.1, 18.2.1.1.1, 18.2.1.1.2, 18.2.2, 18.2.3, 18.2.3.1, 18.2.4, 18.2.4.1–18.2.4.5 | When the thrower travels. | I `Event.call` (14 rows; 18.2.4.1 also `pivotEstablished correct`) | whether a travel occurred is the caller's judgment |
| 44 | 18.2.5.1 | Correct pivot at the location indicated by the caller, without delay. | C `Infr.Core.r_18_2_5_1` | `pivotEstablished true` with `travelOpen` → `travelOpen := false`, `travelCompleted := false`; "without delay": I (Q8) |
| 45 | 18.2.5.3 | The marker need not say "Stalling" before resuming. | T `Infr.fastCountExempt_18_2_5_3` | exception to 18.1.1.1.2 (P2 §1 row 40) |
| 46 | 18.2.6 (remedy) | Completed pass before correction, travel violation: disc returned to the thrower, check. | C `Infr.Core.r_18_2_6` | top kind `violation travel`, `res = accepted`, `travelOpen ∧ travelCompleted` → `rem := toThrower`, `travelOpen := false`; "return to the location occupied at the time of the infraction": T (E-P7-17); outside the situation: no clause (N13) |
| 47 | 18.3 | Heading "Pick Violations". | T `ViolationKind.pick` | — |
| 48 | 18.3.1 | A guarding defender obstructed by another player may call "Pick" (not if both make a play on the disc). | I `Event.call` | entitlement already `entitled` (violation, defence) |
| 49 | 18.3.1.1 | The call may be delayed up to 2 s. | I `Event.call` | Q8; N21 |
| 50 | 18.3.2 | If play has stopped, the obstructed player may move to the agreed position. | T `Infr.positional` | Q7 |
| 51 | 18.3.3 | Players should avoid picks. | EXCLUDED | conduct principle, no state, no consequence |
| 52 | 18.3.3.1 | During a stoppage players may agree to adjust locations. | T `Infr.positional` | Q7 |

### 1.4 2.7, 7.5, 8.5.2 / 8.5.3, 9.5.5.1, 10.7

| # | Rule | Paraphrase | Map | Guard sketch |
|---|---|---|---|---|
| 53 | 2.7 | Surroundings kept clear; an obstructed player or the thrower in possession may call "Violation". | T `Calls.entitled` (touch, E-P7-19) | no remedy stated: `fact_resolvedQuiet`; N15 |
| — | 7.5, 7.5.1, 7.5.2 | (already StartOfPlay / Calls / FieldLoc) | unchanged | Infractions records `falseStart` / `offside` and stays quiet (`infr_quiet_7_5`) |
| — | 8.5.2 | (already Possession; violation part) | note updated | the violation call (`violation delay`) has no stated remedy: N15 |
| 54 | 8.5.3 | The defence must not obstruct taking possession / the pivot. | I `Event.call` (`violation generic`) | a violation by 15.3 with no stated remedy: N15 |
| 55 | 9.5.5.1 | A thrower call plus a separate receiving breach, disc returned to the thrower: the count follows the thrower call. | C `Stall.Core.r_9_5_5_1`, C `Stall.Core.r_9_5_5_1_wide`, C `Stall.Core.r_9_5_5_1_after` | **Receiving breach answered first** (either slot, E-P7-2): its snapshot (R-narrow / R-wide, E-P7-11), the other pending snapshot a call by or against the thrower, and the resolving step returns the disc to the thrower (Infractions' `rem ∈ {toThrower, asOffenceViolation, revertToThrower}` or Calls' directive `returnToLastNonDisputed _`) → `r_9_5_5_1` / `_wide`: pop that snapshot **without** a restart (the thrower call's later resolution sets the count); overlaps 9.5.1 / 9.5.2 / 9.5.5 on the same step (N8). **Thrower call answered first**: its resolution sets the count by 9.5.x as usual and sets `thrResolved`; at the receiving breach's later resolution with the disc returned, `r_9_5_5_1_after` keeps the count (`pending`-snapshot popped, count unchanged: "resumed based on the outcome of the call involving the thrower") beside 9.5.x for the receiving breach: two results, candidate **N27**, witness `wN27` (rev. 2; not a limitation). A return made earlier by 16.2.4.2.1's `claimAffected` is not read at the resolution: stated limitation, with witness `wN27_claim` showing which clauses fire there |
| 56 | 10.7 | A player may call a violation regarding the check if … | I `Event.call` (`violation check`) | — |
| 57 | 10.7.1–10.7.4 | The four grounds. | I `Event.call` (4 rows) | — |
| 58 | 10.7.5 | After this violation any pass does not count; possession reverts to the thrower (unless 16.3). | C `Infr.Core.r_10_7_5` | top kind `violation check`, `res = accepted` → `rem := revertToThrower`; Textual row 16.3 over 10.7.5 |

### 1.5 12.4–12.10 (judgments of foul calls)

12.4, 12.5, 12.5.1, 12.6, 12.6.1, 12.6.2, 12.6.3, 12.7, 12.7.1, 12.7.2, 12.7.3, 12.8, 12.9, 12.10:
I `Event.call` (14 rows). They decide whether contact is a foul and who initiated it, which is the
caller's (and responder's) judgment. 12.6.3's "the result of the play still stands" and 12.8's "not
considered a foul" say that no foul exists: also the caller's judgment, no clause. 12.10 for the
offence overlaps 13.2.6 / 13.2.7 (P3, Possession): noted, no new clause.

### 1.6 Infractions bookkeeping (Core `fact_` constructors) and the reset

| # | Constructor | Fires on | Effect |
|---|---|---|---|
| 59 | `Infr.Core.fact_kindMade` | a call event on which Calls opened a slot (`Stall.opensCall` on the outcome) | push `Rec` (fine kind or `none`, `byThrower`, `passAtt` per E-P7-20, `passRes := none`, `play` per E-P7-9); travel infraction: `travelOpen := true` |
| 60 | `Infr.Core.fact_slotOpenedOther` | `timeOut _` / `discuss` / `equipmentFix _` on which Calls opened a slot | push `Rec` with kind `none` (alignment, §5.2) |
| 61 | `Infr.Core.fact_resolvedQuiet` | Calls' `resolved …` / `resolvedUnder …` with no remedy clause's guard true (the complement of #8–#58's guards, as P3's `fact_callMade`) | pop; `accFoul` per E-P7-9 |
| 62 | `Infr.Core.fact_passAttempted` | `pass` with a record pending | `passAtt := true` on every pending record |
| 63 | `Infr.Core.fact_passResult` | `possessionEstablished` (from `caught offence`: completed; `caught defence`: incomplete), `discDown _` (incomplete) | `passRes` on records with `passAtt`; `travelCompleted := travelOpen` on a completion |
| 64 | `Infr.Core.fact_checkedIn` | Calls' `checkedIn _` | clear the records (Calls' `checkedIn` clears the slots) |
| 65 | `Infr.Core.r_4_5` | `pointStarts` with `newPointDue` | `init` |

`fact_` constructors set the facts their events describe; they are not no-ops (CLAUDE.md).

### 1.7 Consumers that execute the remedy (touches, §4)

| # | Constructor | Remedy read | Effect (sketch) |
|---|---|---|---|
| 66 | `Possession.Core.rem_fouledGains` | `fouledGains t` | `offence := t`, `disc := awarded _` (DEC-004: "gains possession", no act stated), `designated := true`, `checkRequired := true` (17.2.2 "play restarts with a check"); lemma `fouledGains_vs_13_2_1`: equal to `e_r_13_2_1` on the offensive-foul case when Calls' stop already makes the check due, otherwise the pair is logged |
| 67 | `Possession.Core.rem_toThrower_current`, `rem_toThrower_passer` | `toThrower`, `asOffenceViolation` | `returnEff` to the current thrower / the passer (E-P7-7) |
| 68 | `Possession.Core.rem_stays` | `staysWithReceiver` | `e_stands` (17.5.3 "the disc stays with the receiver", a positive statement as `r_16_3_stands`) |
| 69 | `Possession.Core.rem_lastNonDisputed_current`, `_previous` | `lastNonDisputed` | `returnEff` to the Q3 referent (E-P7-8) |
| 70 | `Possession.Core.rem_turnoverStands` | `noConsequence true` | `e_stands` (18.1.5 "the turnover stands") |
| 71 | `Possession.Core.r_10_7_5_current`, `_passer` | `revertToThrower` | `returnEff` ("any pass does not count … possession reverts back to the thrower"), E-P7-7 |
| 72 | `Field.Score.Core.rem_goalAwarded` | `goalAwarded t` | `goal := some t` (17.3.2 "a goal is awarded", 17.5.2 "it is a goal") |
| 73 | `Field.Loc.Core.r_17_2_2` | `fouledGains _` | `pivotLoc := breachPoint`, zone from the 13.7.5 snapshot (E-P7-17) |
| 74 | `Stall.Core.r_18_1_2_1_max9`, `r_18_1_2_1_max6` | `asOffenceViolation` | `restart` at `maxN? 9` / `maxN? 6` of the answered call's snapshot (E-P7-12) |
| 75 | `Stall.Core.fact_attemptMade` | — (Calls' `made .attempt _ true`, `granted = false`) | snapshot, class `other` (E-P7-15) |

(#55's two StallCount clauses are also new.) Total new Core constructors (42):
- Infractions 23: rule clauses `r_17_2_2_accepted`, `r_17_2_2_contested`, `r_17_3_2`, `r_17_5_2`,
  `r_17_5_2_contested`, `r_17_5_3_out`, `r_17_5_3_in`, `r_17_9_1`, `r_17_9_1_simul`, `r_18_1_2_1`,
  `r_18_1_2_1_contactReading`, `r_18_1_5`, `r_18_1_5_contactReading`, `r_18_2_5_1`, `r_18_2_6`,
  `r_10_7_5` (16); `fact_kindMade`, `fact_slotOpenedOther`, `fact_resolvedQuiet`,
  `fact_passAttempted`, `fact_passResult`, `fact_checkedIn`, `r_4_5` (7);
- Possession 9 (#66–#71), Score 1 (#72), FieldLoc 1 (#73);
- StallCount 6: `r_9_5_5_1`, `r_9_5_5_1_wide`, `r_9_5_5_1_after`, `r_18_1_2_1_max9`,
  `r_18_1_2_1_max6`, `fact_attemptMade`;
- Calls 2: `r_16_2_4_joint_stands`, `r_16_2_4_joint_stopped` (§4.2).

---

## 2. Expected new candidates (N-series; none proven, none a gap until witnessed from `start₇`, D7)

| ID | Rules | Type (proposed) | Situation | Provisional on |
|---|---|---|---|---|
| N1 | 17.3, 16.2.4.2.1 | missing case | An accepted strip foul that would not have been a goal: 17.3 gives no remedy; 16.2.4.2.1's return needs `claimAffected` and speaks of "the pass". | E-P7-6 |
| N2 | 17.5, 17.5.2 | missing case | An accepted force-out foul that would not have been a goal (17.5.1.1 caught out of bounds instead of in bounds): no remedy (11.4 already made it a turnover). | E-P7-6 |
| N3 | 17.5.2, 17.5.3 | contradiction (under R-any) / ambiguous wording | A contested force-out whose receiver would have caught in the end zone: "it is a goal" vs "returned to the thrower" / "stays with the receiver". | — (D1) |
| N4 | 17.2.2, 17.5.2, 17.5.3, 18.1.2.1 vs 1.12, 13.3 (A24) | contradiction (old G5) | Contested receiving foul then agreed-accepted: fouled player gains vs returned to the thrower; contested then `cannotAgree`: "the thrower" vs "the last non-disputed thrower" (differ when `t = previous`). | — (QP1-1) |
| N5 | 17.9.1, 17.2.2 | overlap; SpecificText candidate | The second acceptance of offsetting receiving fouls: 17.9.1 (last non-disputed thrower) and 17.2.2 (the fouled player gains). | E-P7-9 |
| N6 | 17.9.1, 9.5.1, 9.5.2, 15.12 | GAP-011 change (re-derived, rev. 2) | Two-call route (receiver's foul, then defender's foul, both in the air): on the **first** response Calls has two results (answer the later or the earlier call, E-P7-2), and the final count differs by order (the last acceptance's 9.5.1 / 9.5.2 restart is the one left). The 15.12 Textual row picks "latest first", but its order rests on the Q8 call-order encoding, and for simultaneous contact (17.9.2) there is no breach order at all: with precedence off two final counts, with Textual one count chosen only by the encoding. | E-P7-2 (shape), E-P7-4 (encoding of the row's order) |
| N7 | 16.2.4.1, 16.2.4.2 | contradiction | Both teams call a foul on the same pass; possession is established: "the play stands" (and may continue on "Play on") vs "play must be stopped". | — (D1, E-P7-5) |
| N8 | 9.5.5.1 vs 9.5.1, 9.5.2, 9.5.5 | ambiguous wording (scope) | 9.5.5.1 sits under 9.5.5's "However:"; an accepted receiving breach returned to the thrower also meets 9.5.1 / 9.5.2. GAP-010 analogue. | — (D1) |
| N9 | 9.5.5.1 | ambiguous wording | "Receiving breach": narrow (receiving foul) or wide (any breach by / against a receiver). | — (D1) |
| N10 | 18.1.2.1, 9.5.2, 9.5.5 | ambiguous wording | "Treated as a violation by the offence": maximum nine or maximum six. | — (D1) |
| N11 | 18.1.5, 16.2.4.2.1 | contradiction, settled by text? | Marking violation, the thrower's pass is incomplete, the team claims possession was affected: "the turnover stands" vs "returned to the thrower". 16.2.4.2.1 "(unless the specific rule says otherwise)" → Textual row; order across events (`claimAffected` before the resolution) may still leave both effects (reported). | E-P7-20 |
| N12 | 18.1.5, 18.1.3, 9.5.1 | overlap | "The call has no consequences" while StallCount's 18.1.3 minus one (or 9.5.1 after a marking-violation stop) still applies. SpecificText candidate (18.1.5's scope is narrower). | E-P7-20 |
| N13 | 18.2.6, A22 | missing case (weak) | A travel violation called without a prior travel infraction, or after the pivot was corrected: no remedy. | E-P7-13 |
| N14 | 10.7.5, 9.5.2, 9.5.5.2 (GAP-010) | GAP-010 extension | An accepted check violation: possession reverts (10.7.5) while the count has two answers (GAP-010); with the pass intercepted, 10.7.5 cancels a turnover that Possession and StallCount (9.4) already made (B18 family). | E-P7-7 |
| N15 | 2.7, 8.5.2, 8.5.3, 15.3 | missing case (weak) | Violations with no stated remedy beyond the stoppage (obstruction, delay, obstructing the pivot); candidate for folding into GAP-015's root. | — |
| N16 | 17.9.1, Q3 | ambiguous wording (weak) | "Last non-disputed thrower" after two acceptances (nothing disputed): current or previous. | — (D1) |
| N17 | 17.2.2, 14.3 | missing case / artefact | The fouled player is given the disc in the attacking end zone: 14.3 fires on a possession event, and "gains possession" is none (`awarded`, DEC-004). | DEC-004, E-P7-17 |
| N18 | Q5, A21 | **limitation only** (E-P7-3 accepted as D4) | A third call while two are pending: no Calls result (two-slot class A21-2). | E-P7-2 |
| N19 | E-P7-3, A21 | **limitation only** (E-P7-3 accepted as D4) | A turnover or goal call while another call is pending (e.g. a stall-out call during a pending fast-count infraction): one-slot class A21. | E-P7-3 |
| N20 | 17.1.1 | missing case | Dangerous play accepted when no other Section 17 foul is relevant (no contact): "treated as the most relevant foul" has nothing to point to. | E-P7-6 |
| N21 | 15.12, 17.8.1.1, 18.3.1.1, 16.2.3 | ambiguous wording / encoding finding | A delayed call of an earlier breach (or a 16.2.3 breach called after a later call): **both orders are in Core**; the Textual 15.12 row, ordering by call time (Q8), ranks the earlier breach's resolution first, the opposite of 15.12's "latest breach first". Witness `wN21` shows both Core results and the row's choice. | E-P7-4 |
| N22 | Def. "Turnover", 9.4, 9.5.x (B18) | persists, new instances | `fouledGains` / returns change the team in possession at a resolution: 9.4's new-marker restart beside 9.5.x. | E-P7-1 |
| N23 | 9.6.1, Def. "Call" (S9) | ambiguous wording (weak) | Note 1's residue: 15.9.3 after a refused attempt, "prior to the call" for a non-call stoppage. | DEC-036, E-P7-15 |
| N24 | 19.1.6, 17.x (GAP-026 (d)) | narrowed | An injury caused by an opponent's foul, the foul not called: no remedy (the foul route needs the call). | DEC-027 |
| N25 | 19.1.6, 17.2.2 | contradiction (via a violated theorem, rev. 2) | Injury (not by a foul) and a receiving foul pending during the same pass: 19.1.6 "the completion or turnover stands" is realised through Stoppages' pre-state (no Possession result of its own), so when the foul's acceptance fires `rem_fouledGains` there is one Possession result, and the clash shows as a violation of the new theorem `stands_19_1_6` (§5.5), reported as a finding with its path. | DEC-027, E-P7-1 |
| N26 | 18.1.2, 18.1.2.1 (GAP-005) | persists, narrowed | A contested marking infraction with no completed pass: 18.1.2.1 covers only "If a pass has been completed". | — |
| N27 | 9.5.5.1, 9.5.1, 9.5.2, 9.5.5, 15.12 | contradiction / ambiguous wording (rev. 2) | The call involving the thrower is answered first (allowed in Core; against 15.12 only if its breach is later), then the receiving breach is resolved with the disc returned: 9.5.5.1 keeps the thrower call's count (`r_9_5_5_1_after`), 9.5.x restarts for the receiving breach. Witness `wN27`. | E-P7-2 |
| N28 | 17.2.2, 17.5.2, 17.5.3, 18.1.2.1 vs 15.9, 15.11 | contradiction (rev. 2) | A contested receiving / force-out foul (or contested marking infraction after a completed pass) is then retracted or judged incorrect: the "contested" remedy (back to the thrower; goal; stays) beside 15.11 ("as if an accepted breach has been caused by that player") or 15.9.1 ("any subsequent play stands") / 15.9.2 (last non-disputed thrower). No quoted text ranks them. | — (QP1-1) |
| N29 | 15.2, 16.1, 16.2, 17.2.2, 18.2.6, P1 §4 status convention | missing case (rev. 2; **provisional, depends on E-P7-2**; goes through the refutation pass) | Two calls pending, the later is resolved first: the resolving clause copies the play status (silent on stopping), which can leave (a) play stopped while the remaining call is an infraction ("Infractions do not stop play", 15.2) whose stop came only from the resolved call, or (b) play continuing / clear while the remaining call stopped play. Check against the restart sentences (rev. 3): 17.2.2 "play restarts with a check", 18.2.6 "Play must restart with a check" (also 14.2, 13.4.3, 16.3.2) put a check after those calls, so for them a `stopped` status after the resolution is text-backed (case (a) weakened for those kinds); none says anything about the call still pending. Residue: resolutions whose clause copies the status, and case (b). Witnesses `wN29a`, `wN29b`. | E-P7-2 |
| N30 | 15.12 (scope), 16.1, 19.1, 19.2, 1.7.4, Def. "Stoppage of play", DEC-036 | missing case (rev. 3) | Two calls pending that are **not** a 15.12 case: one of them is an injury, technical or spirit call, a `discuss`, or the DEC-036 attempt slot (e.g. a foul during a granted time-out, note 3), or both are breaches but on different plays / called after play stopped. Nothing says which is resolved first; both response instances stand under every layer, so every response there has two results (reported, never ranked). Witnesses `wN30_attempt` (note-3 path), `wN30_injury`, `wN30_diffPlay`. | E-P7-2 |

Limitations to be listed in REPORT.md (not candidates): FieldLoc's single 13.7 call snapshot with a
receiving foul in slot 2 over a slot-1 turnover call (E-P7-14 (iii)); 17.2.2's count restriction
(E-P7-16); P2's note on `cls` not carried out (E-P7-14 (ii)).

---

## 3. Types

### 3.1 Call types (`Play/CallTypes.lean`, E-P7-6)

```
inductive ForceOutGround | outInstead (wouldBeEZ : Bool) | centralInstead
inductive DangerAs | receiving | strip (wouldBeGoal : Bool) | forceOut (g : ForceOutGround)
                   | defThrowing | offThrowing | indirect | noneRelevant
inductive FoulKind
  | dangerous (as : DangerAs) | receiving | strip (wouldBeGoal : Bool) | blocking (asReceiving : Bool)
  | forceOut (g : ForceOutGround) | defThrowing | offThrowing | indirect | simultaneous
```
22 foul values (8 before); `CallType` 59 values; `CallType.all`, `mem_all`, `all_length`,
`wfAgainst` (A-wf, "owned by P7", confirmed unchanged for the new values: `simultaneous` free),
`toSlotKind` (unchanged: every foul ↦ `.foul`). Derived, TYPE/CONST: `FoulKind.treatedAs` (17.1.1,
17.4.1), `FoulKind.isReceivingClass`, `InfractionKind.isMarking` (with A26's contact twin),
`StallClass.ofCallType (.foul .simultaneous) = .offsetting`. `FineKind := foul FoulKind | infraction
InfractionKind | violation ViolationKind` with `CallType.fine?` (43 values with `none`).

### 3.2 Infractions slice (`Play/InfrTypes.lean`)

```
inductive PassRes | none | completed | incomplete
structure Rec where
  kind : Option FineKind   -- the fine kind of that Calls slot (none: other call types, attempts, 15.7)
  byThrower : Bool         -- caller role = thrower (9.5.5.1 "involving the thrower", with Calls' againstThrower)
  passAtt : Bool           -- 18.1.5 "the thrower also attempts a pass before, during or after the call"
  passRes : PassRes        -- 18.1.2.1 "If a pass has been completed", 18.1.5 "if the pass is incomplete"
  beforeStop : Bool        -- rev. 3: Calls' status was not `stopped` at the call (15.12 "before play stops", Q8 encoding)
  play : ThrowKind         -- Calls' `throwInvolved` at the call (15.12 / 17.9.1 "same play", Q9)
structure Slice where
  recs : List Rec          -- length ≤ 2, aligned with Calls' slot / slot2 (head = the later call)
  travelOpen : Bool        -- 18.2.6 "after a travel infraction but before correcting the pivot point"
  travelCompleted : Bool   -- 18.2.6 "the thrower throws a completed pass" in that window
  accFoul : Option Team    -- 17.9.1: a foul by this team accepted while the other call was pending
```
Raw size: `Rec` 43 · 2 · 2 · 3 · 2 · 3 = 3,096; `recs` 1 + 3,096 + 3,096² ≈ 9.6·10⁶; × 2 · 2 · 3 ≈ 1.2·10⁸ raw (bounded; env-reachable far fewer). `init`:
no records, all flags false, `accFoul = none`.

### 3.3 View (pre-state, read-only)

`Infr.View`: Calls' slots (`kind`, `callerTeam`, `againstThrower`, `wasContested`, `throwInvolved` of
slot and slot2; owner Calls), `disc` (Possession's `DiscView`), `offence`, `newPointDue`. Infractions
reads Calls' same-event `CallOutcome` as its input (the tier-1 edge).

### 3.4 Output signal

```
inductive Remedy
  | quiet
  | fouledGains (t : Team)        -- 17.2.2
  | toThrower                     -- 17.2.2 contested, 17.5.3 OB, 18.2.6
  | staysWithReceiver             -- 17.5.3
  | goalAwarded (t : Team)        -- 17.3.2, 17.5.2
  | lastNonDisputed               -- 17.9.1
  | asOffenceViolation            -- 18.1.2.1 (Possession: toThrower; StallCount: count)
  | noConsequence (incomplete : Bool)  -- 18.1.5
  | revertToThrower               -- 10.7.5
```
`Quiet Remedy`. Tier-3 inputs gain the remedy: `Possession.Input := CallOutcome × Remedy`,
`Stall.EnvSig.remedy : Remedy := .quiet`, FieldLoc / Score inputs `× Remedy`. Each consumer gets a
lemma `X_quiet_agree`: with `.quiet` its relation is exactly the P6 relation, so every P2–P6 harness
passes `.quiet` and its statements are re-derived, not re-proved (hypotheses of these lemmas: §4.3).

Calls' output gains one constructor (rev. 2): `CallOutcome.resolvedUnder k cs wc res d`, the
resolution of the **earlier** of two pending calls (E-P7-2); `resolved` keeps meaning "the later call,
or the only one". Every consumer reads both through one helper (`resolvedAt? : CallOutcome → Option
(Resolved × SlotIx)`), so its guards are restated once and the index tells it which record / snapshot
to pop. On P1–P6 harness states (one slot) `resolvedUnder` never occurs (`under_needs_two`).

### 3.5 Events

No new event constructor. `call` gains the 14 new `CallType` values (E-P7-6): 1,207 → 1,543 event
values. With two calls pending, `respond r` answers either call (two readings, E-P7-2).

### 3.6 Alphabets

- **Infractions** (`Infr.alphabet`): `call ..`, `discuss`, `timeOut _`, `equipmentFix _`, `respond _`,
  `playOn`, `pass`, `possessionEstablished _ _ _`, `discDown _`, `pivotEstablished _`, `check ..`,
  `pointStarts`. Everything else is outside, in particular `claimAffected` (16.2.4.2.1's return is
  Calls' directive, executed by Possession; Infractions has no clause on it).
- Possession, FieldLoc, Score, StallCount: unchanged alphabets (they read the remedy on events already
  in their alphabets: `respond _`, `playOn`). Score gains `respond _` (17.3.2 / 17.5.2 fire on the
  acceptance): listed in REPORT.md §10.
- Calls: unchanged (the second slot uses existing events).

---

## 4. The second pending-call slot (cross-module touch T-2S, design)

Like DEC-036's touch, this changes approved modules; it is reviewed before it is built, every
restated statement is listed, and every changed verdict is reported as **changes (T-2S)**,
provisional on E-P7-2 / E-P7-3 (D5).

### 4.1 Calls slice

- `CallsSlice.slot2 : Option PendingCall` (the later call). Invariant `Inv_slots`: `slot2 ≠ none →
  slot ≠ none`. Raw size 34,608 → about 34,608 · 1,150 (one more `Option PendingCall`: 16 kinds ·
  3 caller teams · 2 · 2 · 3 throw kinds · 2, plus `none`), about 4·10⁷, as PLAN §3.2 estimated.
- Helpers: `SlotIx := top | under`; `slotAt s j` (`top`: `slot2` if present, else `slot`; `under`:
  `slot` when `slot2` is present, else none), `push s st p` (into `slot` if free, else `slot2`),
  `popAt s j` (clears that call; popping `under` moves `slot2` into `slot`), `depth s : Fin 3`, `admits2 (k : SlotKind)` (`k ∉ {turnover _, goal}`,
  E-P7-3; `discussion` never, 15.7 needs no call).
- `init` unchanged plus `slot2 := none`; `checkedIn` clears both; `checkSlotOk` requires each slot to be
  `none` or `attempt` (10.1; a pending foul in slot 2 blocks the check-in: A13).

### 4.2 Calls Core: restated constructors

1. **Call-opening constructors** (`r_16_1_call`, `r_16_1_attempt`, `r_19_2_1`, `r_15_2`, `r_18_1_4`,
   `r_18_2_6`, `r_19_1_6`, `r_16_2_2`, `r_16_2_3_called`, `r_16_2_3_occurs`, the four `r_16_2_4_*_late*`,
   `r_16_1_attempt_noCall`): guard `s.slot = none` (Q5, artefact A21, "not a rule" by P1's own
   convention) becomes `s.slot = none ∨ (s.slot2 = none ∧ admits2 k)`; effect `push`. The status the
   clause sets is unchanged (each clause sets what its text says; with two calls the later clause's
   status is the step's status, e.g. a foul called while a travel infraction is pending stops play).
   `r_13_3_call`, `r_13_2_stop`, `r_14_2_call` keep `s.slot = none` (E-P7-3). `r_15_7` unchanged.
2. **Response constructors** (`q4_accept`, `r_18_2_5`, `r_17_6_1_3`, `r_15_10`, `r_18_1_2`,
   `r_18_1_2_contactReading`, `r_18_2_8`, `r_13_3_contest`, `r_13_4_2`, `r_14_2_contest`, `r_15_11`,
   `r_14_2_retract`, `r_16_3_1`, `r_16_3_2`, `r_15_9_1`, `r_15_9_2`, `r_1_12`, `r_13_3_unresolved`):
   gain an index argument `(j : SlotIx)`: `hp : s.slot = some p` → `hp : slotAt s j = some p`;
   effects that wrote `slot := none` / `slot := some {p with …}` act on call `j`; the outcome is
   `resolved …` for `j = top` and `resolvedUnder …` for `j = under` (contest outcomes likewise carry
   the index). With two calls pending both instances fire on the same `respond r` (D1, E-P7-2): Calls'
   determinism fails visibly on every such step, and the 15.12 Textual row (§5.4) ranks them. Status
   effects unchanged (e.g. `r_16_3_2` still sets `stopped`); see §4.2a for the status after a pop.
3. **Continuation constructors** (`r_16_2_1`, `r_16_2_4_1`, `r_16_2_4_2`, the `_pull` twins,
   `r_16_2_4_1_playOn`, `r_16_2_4_2_1`, `r_19_1_6_end`, `r_7_5_2_ground`, `r_18_2_7`): stated per slot
   (`hj : slotAt s j = some p`). On a one-slot state they are the P6 constructors.
4. **New**: `Calls.Core.r_16_2_4_joint_stands` and `r_16_2_4_joint_stopped` (E-P7-5): both slots
   continuing (16.2 or 19.1.6 kinds), a possession / ground event ending both; each slot gets its own
   clause's slot effect; status `awaitPlayOn` resp. `stopped`; both fire exactly when the per-slot
   statuses differ (when they agree, one fires with that status). N7.
5. `r_10_*` check-in constructors: `checkSlotOk` over both slots. `r_4_5`: `init`.

### 4.2a The play status after one of two calls is resolved (rev. 2, review item 8)

There is no fold. The status after a resolution is exactly what the resolving clause's own effect
sets: `r_14_2_retract`, `r_16_3_2` set `stopped` (their texts: "restart with a check"); every other
resolution clause copies the status, which by P1's §4 convention means only "this clause is silent on
stopping". When a call remains pending after the step, the copied status may disagree with that
call's own text:
- (a) the later call stopped play (e.g. a foul, 16.1) and is resolved; the earlier call is a travel or
  marking infraction (15.2 "Infractions do not stop play"): the status stays `stopped`, so a check-in
  is due (8.1.3), and `checkSlotOk` blocks it until the infraction is resolved too;
- (b) the later call was an infraction (status copied `clear` or `continuing`) and the earlier call
  stopped play: unchanged, so consistent; but if the later call was resolved through 16.2.4.1's
  "Play on" (`r_16_2_4_1_playOn` sets `clear`) while the earlier call is a stopping call, play is
  `clear` with a stopping call pending.
No rule says what the status is after one of several pending calls is resolved: candidate **N29**,
witnesses `wN29a` (case a) and `wN29b` (case b). Step B also lists every resolution clause whose
status effect differs from the P6 one (expected: none).

Lemma **`calls_oneSlot_agree`**: on states with `slot2 = none`, for every event except a call that
would open slot 2, P7's `Calls.Core` and P6's give the same results (proved by `cases`; the
statement is over the restated constructors, `fire`, `candidates`).

### 4.3 Other modules

- **StallCount** (T-S7): `pending2 : Option PendingSC`, `thrResolved : Bool` (E-P7-11); `snapAt j`,
  `popSnapAt j`; `fact_callMade` writes `pending` when Calls' pre-state depth is 0, `pending2` when it
  is 1 (new view field `callsDepth`); every resolution clause reads the snapshot of the index given by
  `resolvedAt?` and pops it (`restart` restated); `fact_attemptMade` (E-P7-15); `r_9_5_5_1`,
  `r_9_5_5_1_wide`, `r_9_5_5_1_after`, `r_18_1_2_1_max9`, `r_18_1_2_1_max6`; `breachSides` gives both
  sides for class `offsetting`; `EnvSig.remedy`. `thrResolved` is set by the resolution of the call
  involving the thrower while the receiving-breach snapshot is pending, and **reset to `false`** when
  that receiving-breach snapshot is popped (by `r_9_5_5_1_after` or any other clause popping it), at the
  check-in, and by `r_4_5` (rev. 3). `stall_oneSlot_agree` (hypotheses: `pending2 = none`,
  `callsDepth = 0`, `thrResolved = false`, remedy quiet, outcome not `resolvedUnder`).
- **Possession** (T-P5): input `CallOutcome × Remedy`; the 9 remedy constructors (§1.7);
  `PCall.receiving` removed, `r_13_2_1` reads `v.receivingFoulTop` (Infractions' view);
  `fact_callMade` only when `v.callsDepth = 0`; resolution guards read `resolvedAt?`.
  - **`pos_quiet_agree`** (stated with all its hypotheses): for a P6-reachable-shaped input with
    `i.2 = .quiet`, the event in P6's Possession alphabet (the alphabet is unchanged, so this is
    `Possession.alphabet e`), `v.callsDepth = 0`, the outcome not `resolvedUnder`, and the view
    alignment `v.receivingFoulTop = (old pcall = .receiving)` (from `infr_calls_align`, §5.2), P7's
    Possession relation equals P6's under the projection that maps P6's `PCall.receiving` to
    `PCall.none` plus `receivingFoulTop`.
  - **Overlap re-proof (corrected).** The `PCall` and `View` types change and every guard's `i`
    pattern changes, so **all eleven `PossOverlapRows*` files re-elaborate**: the cost is that of
    P3's original proof (about 2.5–3 h CPU, built in batches of four; the round-0 claim that it
    could be avoided was wrong). What is saved is re-stating them: a transfer lemma
    `overlap_transfer` states that for two clauses whose guards are unchanged up to the `i.1`
    projection (every old clause except `r_13_2_1` and `fact_callMade`), and with `i.2 = .quiet`, the
    pair overlaps in P7 iff it did in P6; for `i.2 ≠ quiet` no old clause's guard reads `i.2`, so
    their mutual pairs are unchanged. Counts (rev. 3, from `Possession.Clause.all`: 59 clauses at the
    end of P6, including `r_19_2_3_2_passer`; 68 after P7's 9). **Re-proved from scratch:** the 115
    old–old pairs involving `r_13_2_1` or `fact_callMade` (58 + 57), and the 567 unordered pairs of
    distinct clauses involving at least one new remedy clause (C(68, 2) − C(59, 2) = 2,278 − 1,711),
    plus the 9 new self-pairs, in a new file `PossOverlapRows12.lean`; and every pair under `resolvedUnder` inputs (the old
    rows quantify over P6's outcome type, which lacks it: re-checked in `PossOverlapRows13.lean`).
- **FieldLoc** (T-F3): input `× Remedy`; `Loc.r_17_2_2`; `PivotLoc.breachPoint`; `g_r_13_7_5_call`
  fires on receiving-class fouls. **Score** (T-F4): input `× Remedy`; `rem_goalAwarded`;
  alphabet `+ respond _`.
- **Stoppages** (view projection only): `stview.slotKind` → both slots' kinds (`techPending`,
  `QP6-call` read "any slot"); no Core change; `stop_twoSlot_agree`.
- **StartOfPlay**: guards that read `resolved …` (7.5.1) read `resolvedAt?` instead (restated, same
  meaning on one-slot states; a false start answered as the earlier of two calls now also reaches
  `r_7_5_1_res`). FieldLoc's `g_fact_snapCleared` and Stoppages' resolution reads likewise.

### 4.4 Statements to restate (and re-run)

`CallOutcome` (+ `resolvedUnder`) and every consumer guard that matches `resolved` (Possession,
StallCount, FieldLoc, Score, StartOfPlay, Stoppages: via `resolvedAt?`). Calls: `CallsSlice`, `init`,
`withCall` (→ `push`), `checkedIn`, `checkSlotOk`, `Clause` / `all` /
`all_length` (54 → 56), `Core`, `fire`, `coreCandidates`, `candidates`, `rules_iff`, `core_fire` /
`fire_core`, `core_iff`, `fire_outside`, `alphabet_iff`, `calls_call_factors`, `calls_role_factors`,
`InvG` (+ `Inv_slots`), `core_overlap` / `overlapList` (new joint pairs and every pair that was
excluded only by `slot = none`), `stopped_exits`, `Guarantee`, `CallsEnv.assumeB` / `meaninglessB`
(A21 → "both slots occupied, or slot 1 occupied by a turnover / goal call"), `CallsWitness.tw_A21`
(**changes (T-2S)**: the second call now opens slot 2; new `tw_A21_2`, third call), `coverage`,
`uncovered`, `not_det`, `not_total`, `CallsPrecedence` (`overlapList`, residues), `P6.a21Attempt`
(restated: both slots occupied), `StallEnv.ocShapeB`, `P2`–`P6` harness `cview` (no change;
`slot2` projected away). StallCount: `Slice`, `init`, `restart`, every resolution constructor,
`fact_callMade`, `Stall.not_det`, `not_total`, `coverage_P2`, `StallPrecedence`. Possession: `Input`,
every constructor's `i` pattern, `PCall`, `causeOf_clause`, `core_overlap` (compositional), `possession_G1`,
`PossEnv`, P3–P6 harness `posRel` (`(oc, .quiet)`). FieldLoc / Score: `Input`, `rules_iff`,
harness `locRel` / `scoreRel`. Searches: `calls-search-output.txt` (A21 bucket changes, re-run),
`stall-`, `poss-`, `field-search-output.txt` (expected byte-identical; checked).

### 4.5 Witnesses of the touch (from `start₇ ⟨A, _⟩ n`)

`w_slot2_open` (a foul called while a travel infraction is pending opens slot 2), `w_twoReadings`
(with two calls pending, `respond accept` has two Calls results, one per answered call), `w_15_12_row`
(the Textual row keeps the `top` instance), `wN29a`, `wN29b` (§4.2a), `w_joint` (N7), `tw_A21_2` (third call),
`w_A21_turnover` (N19), `wL13_P7` / `wL35_P7` (note 3, §6.3), `w_checkBlocked2` (check-in blocked by
a foul in slot 2), `oneSlot_agree_runs` (every P6 kernel witness path with at most one pending call
projects unchanged; decided per path).

### 4.6 Overlaps created by the touch (both outcomes shown, logged)

| Overlap | Outcomes | Log |
|---|---|---|
| joint 16.2.4 (N7) | `awaitPlayOn` / `stopped` | candidate |
| a foul called during a granted time-out (attempt slot 1) | slot 2 opens; Stoppages unchanged; every later response has two Calls results (answer the foul or the attempt), not ranked by 15.12 | note 3 (§6.3), N30 |
| 19.1.6 injury + foul in the air | joint end: 19.1.6 stops, 16.2.4.x per the foul | N25 |
| a second foul during 16.2.4.1's `awaitPlayOn` | slot 2 opens (P6: A21) | reported with A33 |

### 4.7 Q5 check: is a third slot needed?

No reading-found case needs three pending calls: 9.5.5.1 needs two, 17.9.1 two, 18.2.6 two (the
travel infraction and the travel violation), 15.12 "multiple" is met by two in every rule-named case.
A third call stays the class A21-2 (N18).

---

## 5. Assume / Guarantee, sync, swap, frames, precedence

### 5.1 `Assume_Infr` (decidable)

AI-oc: Calls' outcome is consistent with the event (a `resolved` only on a resolving event, an
opening outcome only on a call / attempt / `discuss`): Calls' `Guarantee`. AI-view: Calls' view slots
satisfy `Inv_slots`.

### 5.2 Guarantees, edges, sync obligations (proved, or mismatches are findings: DEC-014 / DEC-030 conditions)

- `Guarantee_Infr`: a non-quiet `Remedy` only on a resolving event (`respond _`, `playOn`).
  Edges `Guarantee_Infr ⇒ Assume_Pos` (AP-rem), `⇒ Assume_SC` (AS-rem), `⇒ Assume_Loc`, `⇒ Assume_Score`,
  by `decide`.
- **`infr_calls_align`** (invariant): `recs.length = depth calls` and each record's kind is the fine
  kind of the matching Calls slot. Per-step lemma (both modules read the same event and outcome),
  then by induction over `Reach7`.
- **`stall_calls_align`**: `pending` / `pending2` match Calls' depth, except a time-out snapshot
  taken in dead play (QP1-noAttempt: no Calls slot; existing P6 behaviour, listed).
- **`remedy_sync`**: each non-quiet remedy is executed by its consumer (Possession for possession
  remedies, Score for `goalAwarded`, StallCount for `asOffenceViolation`, FieldLoc for
  `fouledGains`); the one-sided cases (e.g. `toThrower` with no thrower known, B9) are findings with
  paths.
- **`seq_swap_start_infr`, `seq_swap_infr_start`, `seq_swap_stop_infr`, `seq_swap_infr_stop`**
  (`Ignores` both ways): Infractions does not read StartOfPlay's or Stoppages' outputs, and they do not
  read the `Remedy`.
- `infr_quiet_7_5`: on false-start / offside resolutions Infractions is quiet (StartOfPlay's remedy,
  P5).

### 5.3 Frames and named classes (REPORT.md §10)

- Alphabet frames: events outside `Infr.alphabet`.
- Situational classes (never gaps): **QP7-phys** (`pass`, `possessionEstablished`, `discDown`,
  `pivotEstablished` with no record pending and no travel window: nothing to record); **QP7-check**
  (a `check` that Calls does not turn into a check-in); **QP7-notOpened** (a call, attempt or
  discussion event on which Calls opened no slot: A21-2, N19, QP1-noAttempt, or Meaningless).
- QP3-res (Possession, provisional until P7) is **re-examined** (§6.1): confirmed for the kinds whose
  rules state no possession consequence (listed in `Infr.quietKinds`: defThrowing, offThrowing,
  indirect, pick, obstruction, delay, generic violation, marking violation without 18.1.5, injury,
  technical, spirit, attempt, discussion), with the kinds that have a remedy taken out of it.

### 5.4 Precedence (`Play/P7Precedence.lean`; rows never in a guard)

| Layer | Row | Basis |
|---|---|---|
| Textual (rev. 3) | `P7Prec.row_15_12`: on a step with two calls pending, the Calls response instance with index `top` over the instance of the same response with index `under` (precedence over `Clause × SlotIx`), **only when** both records have a breach kind (`CallType.fine? ≠ none`) **and** (same play: both records' `throwInvolved` are the same non-`none` throw, Q9; or both breaches before play stopped: both records have `beforeStop = true`, i.e. Calls' status was not `stopped` when each was called — the Q8 encoding of breach time). Not ranked (N30): any pair with an injury, technical or spirit call, the DEC-036 attempt slot or a `discuss`, and breaches on different plays or called after play stopped | 15.12 "If multiple breaches occur on the same play or before play stops, the outcomes should be resolved in reverse sequence (latest breach first, earliest breach last)". The row's "later breach" is the later call (Q8 encoding, E-P7-4); verdicts resting on it name the layer "Textual (with the Q8 breach-time encoding)"; N6 and N21 are the cases where that encoding decides. |
| Textual | Infractions' 17.2.2 / 17.5.3 / 17.9.1 / 18.1.5 / 18.2.6 / 10.7.5 remedy clauses over Possession's `r_16_2_4_2_1_*` | 16.2.4.2.1 "(unless the specific rule says otherwise)" |
| Textual | 16.3 (`r_16_3_*`, `r_16_3_stands`) over `r_10_7_5` | 10.7.5 "(unless 16.3 applies)"; 16.3 "not superseded by any other rule" |
| Textual | `r_18_1_2_1` over `r_18_1_5` | 18.1.5 "(unless 18.1.2.1 applies)" |
| Textual | 17.1.1 (remedies reached through `dangerous`) over other foul-remedy clauses | 17.1.1 "This rule is not superseded by any other foul rule" (expected empty residue: reported) |
| SpecificText (candidate) | `r_17_9_1` over `r_17_2_2_accepted` (N5); `r_18_1_5` over `Stall.r_18_1_3` (N12) | guard inclusion to be proved; scope quotations: 17.9.1 "by offensive and defensive players", 18.1.5 "and the thrower also attempts a pass" |

No row for N28 (17.2.2 / 17.5.x / 18.1.2.1 contested remedies vs 15.9 / 15.11): no quoted text ranks
them (15.9.2's "unless 16.3 applies" names 16.3 only). `acyclic_*` re-proved for every union with the
P5 / P6 rows (`layers_acyclic₇`; the instance-level 15.12 row is acyclic because it only ranks `top`
over `under`). Every verdict states its weakest layer.

### 5.5 Sibling remedies realised through the pre-state, against Infractions' remedies (rev. 2, review item 7)

The siblings' remedies have no `Remedy` signal (E-P7-1); each is executed by consumer clauses that
read the sibling's pre-state. A clash with an Infractions remedy therefore shows in one of two ways:
**two results** of a consumer on one event, or, where one side has no consumer result of its own (a
"stands" or "unchanged" consequence), a **violated theorem** stating that consequence, reported as a
finding with its path. Every pair below gets a search check and, where reached, a kernel witness.

| Sibling remedy (realised by) | Infractions remedy it can meet | Same event? | Mechanism making the clash visible |
|---|---|---|---|
| 19.1.6 "the completion or turnover stands, and play restarts there after the stoppage" (Calls `r_19_1_6_end`, Stoppages `r_19_1_6`; Possession: no clause of its own, the result simply stays) | `fouledGains`, `toThrower`, `lastNonDisputed`, `revertToThrower`, `goalAwarded` on the foul / violation answered while the injury record exists | yes (the foul's resolution) | new theorem **`stands_19_1_6`**: from the end of a 19.1.6 continuation (cause not by a foul) until the check-in, Possession's `offence`, `disc` holder and Score's `goal` do not change. Violated by the remedy step: finding **N25**, witness `wN25` |
| 19.2.3.1 "the completion or turnover stands, and play restarts there" (Possession `r_19_2_3_1`, Stoppages `r_19_2_3_1`, on `affectsPlay false`) | same list | no (`affectsPlay` vs `respond`) | theorem **`stands_19_2_3_1`** (after `affectsPlay false`, until the check-in, the possession facts do not change) checked in the search on both event orders; a violation is a finding (new candidate if reached; otherwise reported "not reached within depth k") |
| 19.2.3.2 "the disc goes back to the thrower" (Possession `r_19_2_3_2`, `_passer`, on `affectsPlay true`) | `fouledGains`, `goalAwarded`, `staysWithReceiver`, `noConsequence true` | no | order-dependence across events: the search compares the final possession facts of the two orders of `affectsPlay true` and the remedy's `respond`; a difference is reported as an order-dependence finding (CLAUDE.md), with a kernel witness if reached |
| 7.5.1 R-full / R-proc "play restarts … as if a time-out had been called" (StartOfPlay `r_7_5_1_*`, StallCount `r_7_5_1`, `r_7_5_1_check`, `r_20_3_6`) | any remedy of a foul called during the pull (slot 2 over the false-start call), and StallCount's 9.5.x on that foul's resolution | yes for StallCount (two results when 9.5.x and `r_7_5_1` meet on one resolution); no for the check | two StallCount results where they share a step; otherwise theorem **`fs_restart_kept`** (with `fs = restartAsTO`, no count restart other than 20.3.6 / `r_7_5_1_check` before the check-in), violation reported as a finding |
| 7.5.2 "resume play as if a brick has been called" (Calls `r_7_5_2_ground`, FieldLoc `r_7_5_2_brick`) | `fouledGains` (FieldLoc `r_17_2_2`) on a foul during the pull | possibly (FieldLoc) | two FieldLoc results if on one event; else theorem `brick_kept` (the brick label stays until the pivot) |

These theorems are new statements of P7 (not rules): a violation is a finding, never fixed by a guard
(H4). N25 is restated accordingly (§2).

---

## 6. Re-examination of items provisional "until P7"

### 6.1 Gaps and candidates

**How carried verdicts are stated (rev. 2, review item 5).** No carried verdict is asserted in Step A.
For each carried witness the verdict is: **"persists via `run7_proj` if `carried_P7` confirms the side
condition; otherwise it is re-witnessed on G7 and reported as persists or changes"**. The side
condition of `run7_proj` (§7.3) is: at every step of the path at most one call is pending, and every
Infractions remedy on the path is quiet. The verdicts in the table below are **expected** verdicts,
to be confirmed that way.

**Carried witnesses that fail the side condition** (they have a non-quiet resolution or a second call
on the path, so they are re-witnessed on G7, not projected):
- `gap003_P6` (failing step `respond accept` of `foulByMarker`, a receiving foul by the marker: now
  `r_17_2_2_accepted` fires, `fouledGains` to the defence);
- `gap010_P6` / `p010₆` (the receiving foul is contested and then `cannotAgree`: `r_17_2_2_contested`
  fires on the path, `toThrower` beside 1.12's directive (N4); the failing step, the accepted check
  violation, now also fires `r_10_7_5`);
- the P3–P5 witnesses on an accepted offensive receiving foul (13.2.1: B7, B18 and the
  `r_13_2_1` firing witnesses): `rem_fouledGains` now also fires;
- `wL13`, `wL35` (a call during a granted time-out now opens slot 2: note 3) and any P6 witness whose
  path makes a call while another is pending (in P6 a no-result, class A21: `tw_A21`, `P6.a21Attempt`);
- P5 / P6 witnesses with a false-start or offside call (Infractions records the kind; quiet by
  `infr_quiet_7_5`, so they pass the side condition once that lemma is proved).
Step B prints the full list from `carried_P7` (the decided side condition per path); any path not
named above that fails it is added to this list in the Step B report.

**Reclassifications.** The GAP-011 split and the GAP-026 (d) narrowing below are reclassifications of
existing entries: they need a gap-refuter verdict ("refuted" / "weakened" with quoted text) **and**
rules-reviewer APPROVE (D6) before GAPS.md says more than a dated "P7 evidence" line. Until then the
entries keep their classification and history (H5).

| Item | What P7 does | Expected verdict (to be confirmed as above) | Clause / witness |
|---|---|---|---|
| **GAP-011** (offsetting fouls; "deferred to P7, two pending calls") | Real scenario: the pass in the air at "five", the receiver calls a foul (slot 1, 16.2.3), the defender calls a foul (slot 2), possession established (joint 16.2.4, N7), both accepted. Single-call route: `foul simultaneous` (17.9.2). | Single-call route: one acceptance, 9.5.1 and 9.5.2 both fire (StallCount class `offsetting`), the legacy one-event conflict (`gap011_P7_simul`); expected **persists**. Two-call route (re-derived, rev. 2): the first `respond accept` has two Calls results (answer the defender's call or the receiver's call); each order ends at a different count (the last acceptance's 9.5.1 / 9.5.2 restart remains), 17.9.1 settles possession only; with precedence off both counts are reached, the 15.12 Textual row keeps one, chosen by the Q8 call-order encoding (N6); N5 and N7 on the same path (`gap011_P7_two`). Expected **changes** for this route. Split = D6 reclassification (above). | `gap011_P7_simul`, `gap011_P7_two`; the two-call part provisional on E-P7-2 / E-P7-4 |
| **GAP-026 (d)** (L8: injury by an opponent's foul with the disc in the air; "deferred to P7's foul route") | The foul can now be called beside the injury call; its remedy comes from 17.x. | Expected **narrowed** (D6 reclassification, above): with the foul called, 17.2.2 (or 17.5 / 17.3.2 / generic) gives the outcome and 19.1.6's first sentence ends the continuation (`gap026d_P7_foulRoute`; with a not-by-foul cause the `stands_19_1_6` violation N25). Residual: the injury call with cause `byOpponentFoul` and no foul call has no clause (N24, `gap026d_P7_residual`). Provisional DEC-027. | Calls T-2S, `Infr.r_17_2_2_*` |
| **A4** (16.2.4.2 without `claimAffected`: no directive; "provisional until P7") | Kinds with a P7 remedy now have an outcome at resolution. | Expected narrowed: closed for receiving-class, strip-goal, force-out, offsetting, check-violation kinds; remains for the quiet kinds (indirect, pick, generic violations): first kernel witness `wA4_P7` (candidate). | `Infr.*`, `wA4_P7` |
| **A7** (15.11 vs 14.2 for a retracted goal call; "deferred (the remedy clash, P7)") | No Infractions remedy for goal calls (goal calls are not breaches, E-P7-3). | Not P7's: re-witnessed as Calls' `r_15_11` / `r_14_2_retract` overlap on G7 (`wA7_P7`) and classified there; the "P7" mark is answered. | `wA7_P7` |
| **A24** (contested-worded vs agreement-worded remedies) | 17.2.2, 17.5.2, 17.5.3, 18.1.2.1 transcribed, contested guards without exclusions (rev. 2). | Witnessed (N4); the retract / incorrect variants are N28. | `wA24_17_2_2`, `wA24_1_12`, `wN28_retract`, `wN28_incorrect` |
| **QP3-res** (directive-less resolutions, class provisional until P7) | Each kind checked. | Confirmed for `Infr.quietKinds` (§5.3; lemma `qp3res_kinds`), removed for kinds with a remedy, candidates N1, N2, N13, N15, N20 for kinds whose text gives none where one is needed. | §5.3 |
| **13.2.1** (provisional P7: what counts as a receiving foul) | 17.4.1 / 17.1.1 "treated as" included (`isReceivingClass`); `pcall` re-targeted. | Expected confirmed with the wider kind set; changed verdicts reported. | `r_13_2_1`, `rem_fouledGains`, `fouledGains_vs_13_2_1` |
| **B7** | 17.2.2 "gains possession" states no act either. | Expected to persist, extended to `rem_fouledGains` (DEC-004); re-witnessed (fails the side condition). | `wB7_P7` |
| **B18** | New remedies change the team at a resolution. | Expected to persist with new instances (N22); re-witnessed. | `wB18_P7` |
| **GAP-005** | 18.1.2.1 transcribed (completed pass only). | Expected: the stated residue persists via `run7_proj` (quiet path); 18.1.2.1's own case has a clause (`w_18_1_2_1`); N26 is proposed for this entry (D6 if merged). | `gap005_P7` |
| **GAP-010** | 10.7.5 transcribed. | Re-witnessed (fails the side condition): count part expected to persist; possession part adds N14. | `gap010_P7` |
| **GAP-003** | — | Re-witnessed (`gap003_P6`'s failing step now fires `r_17_2_2_accepted`); StallCount's no-result is expected to stay. | `gap003_P7` |
| **GAP-004**, **GAP-008**, **GAP-001** | 18.3, 18.1.1.1.x are judgments; 18.1.3.1 makes the illegal count callable. | Via `run7_proj` if `carried_P7` confirms (paths quiet); GAP-001 gets a reading note. | `carried_P7` |
| **GAP-015**, **GAP-019** | Sections 17 / 18 add no remedy. | Via `run7_proj` if confirmed (false-start paths need `infr_quiet_7_5`); N15 proposed for folding into GAP-015 (D6 if merged). | `carried_P7` |
| **A21** (one-slot artefact) | Second slot. | Changes (T-2S): gone for two calls; A21-2 (N18) and A21 for turnover / goal calls (N19) remain, **reported only as limitations**. | `tw_A21_2`, `w_A21_turnover` |
| **A26**, **A27** | `_contactReading` twins; 18.2.6's remedy. | Expected to persist; re-witnessed where the path resolves a marking infraction after a pass. | `ow_A26_P7` |
| Every other carried GAP (002, 006, 007, 009, 012–014, 016–018, 020–028) | No P7 clause on the failing step. | Via `run7_proj` if `carried_P7` confirms the side condition; otherwise re-witnessed and reported as persists or changes. One dated line each. | `carried_P7` |

### 6.2 Reading notes

- 18.2.5.3 is an exception to 18.1.1.1.2 (TYPE/CONST), so a fast-count call on that ground after a
  travel correction has no basis (reported, no clause).
- 17.6.1.3 and 18.1.3: unchanged (Calls / StallCount); Infractions is quiet on them.

### 6.3 P6 Step B review round 3 notes

1. **Note 1** (`wAttemptClose`, StallCount no-result on 15.9 after a refused attempt): classified
   (ii) artefact with residue S9 (E-P7-15). Step B: `fact_attemptMade`; `wAttemptClose_P7` shows
   `r_15_9_3_off` (the receiver is on offence) firing with the attempt's snapshot; the doc comment's
   GAP-009 citation is replaced by "artefact (no snapshot), residue S9 (N23)". Never counted under
   GAP-009.
2. **Note 2** (QP1-attemptResponse vs `q4_accept` on injury / technical / spirit slots): not changed in
   P7; listed for P10.
3. **Note 3** (A21 with the attempt slot): a granted 20.3 time-out in live play still holds Calls'
   slot 1 (the attempt) until the check-in or a 16.3 agreement. With T-2S an injury or foul call during
   the 75 s **opens slot 2** instead of being blocked. Re-witness: `wL13_P7` (the original L13 path,
   without the 16.3 detour that `wL13` needed: the injury call during the time-out, 19.3 against
   20.3.3; GAP-024 (iv)), `wL35_P7` (the foul call during the 75 s now opens slot 2; the check-in is
   blocked until it is answered, A13). What remains blocked: a second call during the 75 s (A21-2).
   Reported in REPORT.md §13 (new) and in the P10 report list.
   Rev. 3: the attempt slot plus a foul is **not** a 15.12 case (a time-out attempt is not a breach), so
   with both pending every response has two Calls results under every layer (`wN30_attempt`, N30).

---

## 7. Harness, witnesses, searches, refinement

### 7.1 Harness (`Play/P7Harness.lean`)

`G7 := G6 + infr : Infr.Slice` (Calls' and StallCount's slices carry `slot2` / `pending2`);
views `iview`, restated `cview` / `sview` / `pview` / `lview` / `scview` / `stview`;
`pipeline₇ ta := seq callsRel (seq startRel (seq (stopRel ta) (seq infrRel (seq posRel (seq locRel
(seq scoreRel stallRel))))))`; `Step7 ag ta m`; `start₇ c n` (= `start₆` + `Infr.init`);
`Reach7`; `runPath7`; `cands7`; `step7_iff`; `total7_full`; `coverage_P7` (every event, including the
14 new call values, is handled by a Core clause on a kernel path; Calls' `r_16_1_call` covers the new
foul values). Layers as in P6 (`AfterGoal` on, `TOAccounting` on by default; every verdict states
both).

### 7.2 Witnesses (kernel `decide`, from `start₇ ⟨A, _⟩ 1` unless stated)

Remedies (one per clause): `w_17_2_2_def`, `w_17_2_2_off`, `w_17_2_2_contested`, `w_17_3_2`,
`w_17_5_2`, `w_17_5_2_contested`, `w_17_5_3_out`, `w_17_5_3_in`, `w_17_9_1`, `w_17_9_1_simul`,
`w_18_1_2_1`, `w_18_1_5`, `w_18_2_5_1`, `w_18_2_6`, `w_10_7_5`, `w_9_5_5_1`, `w_9_5_5_1_wide`,
`w_17_2_2_loc`, `w_goalAwarded`. Candidates: `wN1` … `wN29` (with `wN27_claim`, `wN28_retract`, `wN28_incorrect`, `wN29a`, `wN29b`), `wN25` as a `stands_19_1_6` violation where the types express them (N17's
artefact risk checked first; N18, N19, N21 are limitation witnesses). Carried: §6.1. Touch: §4.5.
Sync: `remedy_sync` counterexamples if any. Seeds reused from P6 (`catchBase6`, `airPrefix6`,
`counted6`), lifted by `lift67`.

### 7.3 Refinement to earlier phases (`Play/Refinement7.lean`)

- `proj₆ : G7 → G6` (drop `infr`, `slot2`, `pending2`; map the new foul values to their P6 kind by
  `FoulKind.toP6`), `start₇_proj`.
- **R7-1 (soundness, stated as approved):** every `Step7` from a `Reach7` state either projects to a
  `Step6` of the projected event, or lies in a Δ class: Δ-slot2 (a step that opens, uses or closes
  slot 2, including a `resolvedUnder` outcome), Δ-remedy (Infractions' remedy is not quiet), Δ-snap
  (`fact_attemptMade` fired), Δ-kind (a new foul value's parameter changes a clause guard:
  `simultaneous` in StallCount, receiving-class in Possession / FieldLoc). A refuted statement is a
  refinement finding (DEC-003), never patched.
- **R7-2 (completeness, restated in rev. 2):** for every reachable `g` and every `Step6 (proj₆ g) e₆
  g₆'`, **either** some `Step7 g e g'` with `proj₆ g' = g₆'` and `τ₇₆ e = e₆` exists, **or** the G6
  step lies in a named Δ⁻ class, each reported with a witness: Δ⁻-remedy (on G7 the same resolution
  also carries a non-quiet remedy, so the only G7 successors differ from `g₆'` in Possession / Score /
  FieldLoc: e.g. `gap003_P6`'s acceptance), Δ⁻-snap (P6's StallCount no-result after a refused attempt
  is replaced by `r_15_9_3_*`: the G6 step exists under `full` only as a frame, and on G7 the frame
  successor is no longer the only one), Δ⁻-pcall (a P6 `fact_callMade` writing `pcall := .receiving`,
  which G7 does not record), Δ⁻-two (with two Calls results on G7 a G6 step may be matched by only one
  of them: not a failure, noted). The **strict** form (every `Step6` lifts, no Δ⁻) is planned as
  **expected refuted**; `not_R7_2_strict` gives one refuting witness per Δ⁻ class, reported as
  refinement findings (DEC-003), not gaps.
- **Legacy chain:** `alpha₇ := alpha₆ ∘ proj₆`; theorem 2 (`theorem2_P7`) by `start₇_proj`;
  theorems 1 / 3 (ii) / 4 restated through `proj₆` (findings carried, DEC-003 / DEC-024).
- **`run7_proj`:** a path with at most one pending call at every step and quiet remedies runs on G7 to
  a state projecting to its G6 run; `carried_P7` checks the side condition per carried path by
  `decide` and re-derives every carried gap witness.

### 7.4 Searches (executable evidence, not proofs; "within depth k")

- `scripts/InfrSearch.lean` (`lake exe infrsearch`): module search over env-reachable Infractions
  slices (representative views and outcomes under `Assume_Infr`), depth 4: no-result and two-result
  sets, triaged into the §5.3 classes and N-candidates. Expected small (< 10⁵ states).
- `scripts/GlobalSearch7.lean` (`lake exe globalsearch7`): G-pre depth 4 from `start₇ ⟨A/B, _⟩ 1`;
  G-seed depth 3 from five seeds: `air5` (pass in the air at "five"), `held5` (thrower holding at
  "five"), `travelSeed` (travel infraction pending), `toSeed` (granted live time-out), `twoFoulSeed`
  (two fouls in the air). Event set: P6's 80 plus 20 representative P7 call values (≈ 100 per state).
  Checks per state: module triage, `infr_calls_align`, `stall_calls_align`, `remedy_sync`, swap
  lemmas' side conditions, sibling/consumer two-result sets. Estimated ≤ 1.5·10⁶ states per run
  (P6: 0.25 KB per state), so ≤ 0.5 GB.
- **Memory and time:** a state cap (`MAXSTATES = 4·10⁶`, the run stops and reports "cap reached"),
  `ulimit -v 8000000`, `nice`; runs longer than a few minutes are started detached:
  `nohup nice -n 10 lake exe globalsearch7 4 3 1 > scripts/global7-search-output.txt 2>&1 &`, then the
  output file is read when the process exits. `lake build` of the overlap rows in batches of four (as
  in P6; parallel builds of the `PossOverlapRows*` files exhausted memory).
- Re-runs: `calls-search-output.txt` (A21 bucket changes), `stall-`, `poss-`, `field-search-output.txt`
  (expected byte-identical; diff reported), `global6-*` not re-run (P6 regression evidence).

---

## 8. COVERAGE.md entries moved off UNMAPPED in P7 (96 rows)

| Rule(s) | Category | Target |
|---|---|---|
| 2.7 | TYPE/CONST | `UltimateLEAN.Play.Calls.entitled` (note: no remedy, N15) |
| 8.5.3 | INPUT | `UltimateLEAN.Play.Event.call` (note: N15) |
| 9.5.5.1 | TRANSITION | `UltimateLEAN.Play.Stall.Core.r_9_5_5_1`, `UltimateLEAN.Play.Stall.Core.r_9_5_5_1_wide`, `UltimateLEAN.Play.Stall.Core.r_9_5_5_1_after` |
| 10.7, 10.7.1, 10.7.2, 10.7.3, 10.7.4 | INPUT | `UltimateLEAN.Play.Event.call` |
| 10.7.5 | TRANSITION | `UltimateLEAN.Play.Infr.Core.r_10_7_5`, `UltimateLEAN.Play.Possession.Core.r_10_7_5_current`, `UltimateLEAN.Play.Possession.Core.r_10_7_5_passer` |
| 12.4 … 12.10 (14 rows) | INPUT | `UltimateLEAN.Play.Event.call` |
| 15.1.1 | INPUT | `UltimateLEAN.Play.Event.call` |
| 15.12 | META | `UltimateLEAN.Play.P7Prec.row_15_12` (Textual row, only for two breach calls on the same play or before play stopped; Core keeps both orders; other pairs N30) |
| 17.1, 17.2, 17.3, 17.4, 17.5, 17.6, 17.7, 17.8, 17.9 | TYPE/CONST | the `FoulKind` constructor of each heading |
| 17.1.1 | INPUT | `UltimateLEAN.Play.Event.call` (note: `FoulKind.treatedAs`, Textual row) |
| 17.2.1, 17.2.1.1, 17.3.1, 17.4.1, 17.5.1, 17.5.1.1, 17.5.1.2, 17.6.1, 17.6.1.1, 17.6.1.2, 17.7.1, 17.7.2, 17.8.1, 17.8.1.1, 17.9.2, 17.9.2.1 | INPUT | `UltimateLEAN.Play.Event.call` |
| 17.2.2 | TRANSITION | `UltimateLEAN.Play.Infr.Core.r_17_2_2_accepted`, `…r_17_2_2_contested`, `UltimateLEAN.Play.Possession.Core.rem_fouledGains`, `UltimateLEAN.Play.Field.Loc.Core.r_17_2_2` (note: count sentence `Infr.countBlocked_17_2_2`, E-P7-16) |
| 17.3.2 | TRANSITION | `UltimateLEAN.Play.Infr.Core.r_17_3_2`, `UltimateLEAN.Play.Field.Score.Core.rem_goalAwarded` |
| 17.5.2 | TRANSITION | `UltimateLEAN.Play.Infr.Core.r_17_5_2`, `…r_17_5_2_contested`, `UltimateLEAN.Play.Field.Score.Core.rem_goalAwarded` |
| 17.5.3 | TRANSITION | `UltimateLEAN.Play.Infr.Core.r_17_5_3_out`, `…r_17_5_3_in`, `UltimateLEAN.Play.Possession.Core.rem_toThrower_current`, `…rem_toThrower_passer`, `…rem_stays` |
| 17.8.2 | TYPE/CONST | `UltimateLEAN.Play.Infr.positional` |
| 17.9.1 | TRANSITION | `UltimateLEAN.Play.Infr.Core.r_17_9_1`, `…r_17_9_1_simul`, `UltimateLEAN.Play.Possession.Core.rem_lastNonDisputed_current`, `…_previous` |
| 18.1, 18.1.1, 18.1.1.1 | TYPE/CONST | `UltimateLEAN.Play.InfractionKind`, `…InfractionKind.isMarking`, `…InfractionKind.fastCount` |
| 18.1.1.1.1–18.1.1.1.5, 18.1.1.2–18.1.1.6, 18.1.1.5.1, 18.1.1.5.2 (12 rows) | INPUT | `UltimateLEAN.Play.Event.call` |
| 18.1.2.1 | TRANSITION | `UltimateLEAN.Play.Infr.Core.r_18_1_2_1`, `…_contactReading`, `UltimateLEAN.Play.Stall.Core.r_18_1_2_1_max9`, `…_max6`, Possession `rem_toThrower_*` |
| 18.1.5 | TRANSITION | `UltimateLEAN.Play.Infr.Core.r_18_1_5`, `…_contactReading`, `UltimateLEAN.Play.Possession.Core.rem_turnoverStands` |
| 18.2 | TYPE/CONST | `UltimateLEAN.Play.InfractionKind.travel` |
| 18.2.1, 18.2.1.1, 18.2.1.1.1, 18.2.1.1.2, 18.2.2, 18.2.3, 18.2.3.1, 18.2.4, 18.2.4.1–18.2.4.5 (13 rows) | INPUT | `UltimateLEAN.Play.Event.call` (18.2.4.1 also `Event.pivotEstablished`) |
| 18.2.5.1 | TRANSITION | `UltimateLEAN.Play.Infr.Core.r_18_2_5_1` |
| 18.2.5.3 | TYPE/CONST | `UltimateLEAN.Play.Infr.fastCountExempt_18_2_5_3` |
| 18.3 | TYPE/CONST | `UltimateLEAN.Play.ViolationKind.pick` |
| 18.3.1, 18.3.1.1 | INPUT | `UltimateLEAN.Play.Event.call` |
| 18.3.2, 18.3.3.1 | TYPE/CONST | `UltimateLEAN.Play.Infr.positional` |
| 18.3.3 | EXCLUDED | conduct principle ("should take reasonable efforts"), no state and no consequence |

Count: 1 + 1 + 1 + 5 + 1 + 14 + 1 + 1 + 9 + 1 + 16 + 1 + 1 + 1 + 1 + 1 + 1 + 3 + 12 + 1 + 1 + 1 + 13 +
1 + 1 + 1 + 2 + 2 + 1 = 96.

**Rows already mapped whose target or note changes:** 15.6 / 7.5 (`entitled` gains 2.7), 16.1–16.2.4.2
(constructors restated, joint clauses added to 16.2.4), 8.5.2 (note: violation part has no remedy,
N15), 13.2.1 (re-target), 17.6.1.3 (note: Infractions quiet), 18.2.5 (note: 18.2.5.1 / 18.2.5.3
mapped), 18.2.6 (note "partial: remedy P7" → `Infr.Core.r_18_2_6`, Possession `rem_toThrower_*`), 9.6.1
(note: `pending2`, `fact_attemptMade`), `Def:Call` (FoulKind parameters).

`scripts/coverage.sh` must pass (no missing, duplicate or dangling entry); 44 UNMAPPED rows remain.

---

## 9. Regression plan and Step B order

### 9.1 Always

`lake build` (overlap rows in batches of four), `scripts/regress.sh` (legacy hashes, no `sorry` /
`axiom` / `native_decide`, legacy search byte-identical), `scripts/coverage.sh`. No frozen file is
touched (H1); GAPS.md only gets appended dated lines and new entries (H5); README untouched (H6).

### 9.2 Step B order (each step builds before the next)

1. Types (`CallTypes`: FoulKind parameters; `Remedy`; Infractions slice / view) and the
   `calls_ignores_foulParams` / `stall_ignores_foulParams` lemmas; P1–P6 statements re-stated over the
   new event values.
2. T-2S in Calls (§4.1–4.2), `calls_oneSlot_agree`; Calls search re-run.
3. StallCount T-S7 (`pending2`, `fact_attemptMade`, `offsetting`), `stall_oneSlot_agree`.
4. Infractions module (`Infr.lean`, `InfrStage.lean`, `InfrEnv.lean`): Core, `fire`, `rules_iff`,
   alphabet, frames, module Total / Det verdicts.
5. Consumers: Possession T-P5 (with `PossOverlapRows12`), Score, FieldLoc; `*_quiet_agree`.
6. Harness `P7Harness`, sync / swap theorems, `coverage_P7`.
7. Witnesses (§6, §7.2), `P7Precedence`, `Refinement7`.
8. Searches (detached), REPORT.md §10 alphabets and new §13, GAPS.md dated lines and proposed entries,
   COVERAGE.md.

### 9.3 D8 fallbacks (if the budget runs out; commit what builds, log DEFERRED)

In this order: the module search `InfrSearch` (then module verdicts are kernel witnesses only, as P6);
R7-2 (R7-1 and `run7_proj` kept); the SpecificText candidate rows (the Textual rows kept); the §5.5
theorems for the cross-event pairs (19.2.3.x), as search checks only. Never deferred: T-2S, the remedy
clauses, the GAP-011 / GAP-026 (d) / note 1 / note 3 witnesses, coverage, the 15.12 Textual row,
`stands_19_1_6`.

**Rule for D1 pairs (rev. 2, review item 6): never defer one reading of a D1 pair.** Each pair is built
completely or deferred completely (both readings logged as DEFERRED together): 9.5.5.1 narrow / wide
(`r_9_5_5_1`, `r_9_5_5_1_wide`, with `r_9_5_5_1_after`); the `_contactReading` twins of 18.1.2.1 and
18.1.5; every `_current` / `_passer` pair (`rem_toThrower_*`, `r_10_7_5_*`) and
`rem_lastNonDisputed_current` / `_previous`; `r_18_1_2_1_max9` / `_max6`; `r_17_5_2` /
`r_17_5_2_contested`; the two response readings of E-P7-2 (the `top` / `under` instances); the joint
16.2.4 pair.

### 9.4 Expected changes (reported, never patched)

A21 bucket (changes, T-2S); `wL13`, `wL35` (note 3); `wAttemptClose` (note 1); Possession's QP3-res
class narrowed; GAP-011 split into "persists" (single call) and "changes" (two calls); A4 narrowed;
any P2–P6 verdict that read `PCall.receiving` (expected: none changes, `fouledGains_vs_13_2_1`).

---

## 10. For the arbiter to record (AUTO-DECISIONs needing DEC entries before Step B)

Each item is an AUTO-DECISION (D3 / D4). Every witness or verdict that depends on it is marked
"provisional (depends on DEC-NNN)" (D5) once the DEC number is assigned, and is never headlined.

| E-item | Decision to record | Rule | D5: provisional items |
|---|---|---|---|
| E-P7-1 | Remedy signal from Infractions to tier 3; `seq` + swap proofs, no `par` / `Merge`; **departure from PLAN §2.2** recorded; sibling clashes via §5.5 | QP1-6, then D4 (a), (b) | N22, N25, every `remedy_sync` and §5.5 finding |
| E-P7-2 (revised) | Two slots; no new event; `resolvedUnder` outcome; the two response readings are D1 (not AUTO), only the **shape** is AUTO | D4 (a)–(c) for the shape | N6, N18, N21 (shape part), N27, N29, N30, every witness with two calls pending |
| E-P7-3 | Turnover / goal calls never take slot 2 (accepted as a D4 limitation) | D4 (b), (c) | N19 (limitation only) |
| E-P7-4 (revised) | Breach order = call order, as the encoding on which the 15.12 Textual row ranks | D4 (b), (c) (Q8) | N6, N21, every verdict whose weakest layer is "Textual (with the Q8 breach-time encoding)", including the `beforeStop` encoding of "before play stops" |
| E-P7-6 | Remedy judgments as `CallType` parameters (`FoulKind` restructure) | Conv. 2, D4 (c) (DEC-027 precedent) | N1, N2, N20, every witness using a new foul value's parameter |
| E-P7-9 | `accFoul : Option Team` (17.9.1's memory); "same play" by Q9 | Q9, D4 (a), (b) | N5, `gap011_P7_two`, `w_17_9_1` |
| E-P7-11 (field only) | StallCount's `thrResolved : Bool` (9.5.5.1's thrower-first order) | D4 (a), (b) | N27 |
| E-P7-13 | Infractions owns the per-call facts (`passAtt`, `passRes`, `beforeStop`, `play`, travel window) | D4 (a), (b) | N11, N12, N13, `w_18_1_2_1`, `w_18_1_5`, `w_18_2_6` |
| E-P7-14 | `PCall.receiving` re-targeted to Infractions; `cls` kept (P2's plan not carried out); Possession / FieldLoc snapshots for slot-1 calls (FieldLoc 13.7.5 also slot 2) | D4 (a), (b) | Δ⁻-pcall (R7-2), every 13.2.1 witness, the FieldLoc limitation |
| E-P7-15 | Note 1: artefact classification; `Stall.Core.fact_attemptMade` | Conv. 1, D4 (a) | `wAttemptClose_P7`, N23 (also DEC-036) |
| E-P7-16 | 17.2.2's count sentence as TYPE/CONST, with the P4 limitation | D4 (b) | none (no witness rests on it; listed as limitation) |
| E-P7-19 | 2.7's caller in `Calls.entitled` (`.judgment`) | Conv. 2, D4 (c) | N15 (the 2.7 part) |

Not AUTO (D1 or standing answers; listed so the arbiter can confirm nothing else is needed): E-P7-5,
E-P7-7, E-P7-8, E-P7-10, E-P7-11 (readings), E-P7-12, E-P7-17, E-P7-18, E-P7-20, and the D1 part of
E-P7-2.

**QUESTIONS.md**: unchanged and empty. Rev. 0's D3 use for 15.12 is withdrawn (15.12 is now a Textual
row over a D1 pair in Core), so nothing remains that the policy does not settle.

