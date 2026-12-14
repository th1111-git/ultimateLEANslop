# P5 StartOfPlay and the global start: Step B report

Implements `proposals/P5-stepA.md` (revision 2, approved) with the reviewer's rulings: the K7 (ii)
Textual row is a candidate row with the narrowed guard (a 7.5 call pending, `r_8_1` firing only
through `dead_8_1_3`); `t2_readingL` is labelled "one step proved by decide; general claim from
search evidence, depth k" (DEFERRED-004 proposed); `tau5_proj3` failing at an anchor is recorded as
a refinement finding (escalated as Q-P5-2, decided by DEC-024); every P4 verdict that reads Score's goal was re-run after
`goal : Option Team`. No `sorry`, `axiom` or `native_decide`. Nothing committed. After the rules-reviewer's
round 1 (CHANGES), the reviewer's family map is entered in GAPS.md as GAP-014 to GAP-021 (section
"GAPs entered"); quotations were checked word for word against `pdftotext -layout` of the PDF.

Build status: see "Checks" at the end.

## Files

New (all under `UltimateLEAN/Play/`, imported from `UltimateLEAN.lean`):
- `StartTypes.lean` (slice `fs`, `readyO`, `readyD`, `offTouched`; view; `pointStage`, `lineupBinds`,
  `breach_7_7`, `pivotDone`, `fsAccepted`, `checkedInB`), `Start.lean` (Core, 8 constructors, rule text
  quoted; `core_iff`, `core_det`), `StartStage.lean` (`alphabet`, `stage`, `candidates`, `rules_iff`,
  `step_cases`, `total_full`, `det` for every mode), `StartEnv.lean` (`assumeB`, `meaninglessB`,
  `not_total`, `pullPrep_noCore`, `pullPrep_noResult`).
- `P5Defs.lean`: `Teams.maxOnField`, `minOnField`, `Representative` (S4), `gameGoesOn` (DEC-018
  stub), `InitialChoice`, `pointOver`, `inPlay`, `newPointDueOf`, `defends_after_4_5`,
  `zones_4_5_2`.
- `P5Harness.lean`: `G5`, `proj₄`, the views, the pipeline
  `seq Calls (seq Start (seq Env5 (seq Possession (seq FieldLoc (seq Score Stall)))))`,
  `AfterGoal` (`Step5 ag`, `afterGoal_mono`, `qp5AfterGoal`), `start₅` (alias `start`), `startA/B`,
  `Reach5`, `cands5`, `step5_iff`, `runPath5`, `reach_of_run5`, `reach5_mono`, `total5_full`,
  `newPoint_sync`, `newPoint_goal`, `newPoint_iff`, `pivotDone_agree`, `fs_sync_a`, `fs_sync_b`,
  `meaninglessG`, `meaningless_agree`.
- `P5Prefix.lean`: `airPrefix`, `landPrefix`, `catchPrefix`, `oobPrefix`, `wit5`, `prefixes_run`,
  `landPrefix_readingR`, `prefix_air`, `prefix_land`, `prefix_P3`, `start₂_view`, `posStart_reach`,
  `locStart_reach`, `goalPathO`, `goalPathD`, `goalSeeds₅`, `goalSeeds_goal`.
- `Refinement5.lean`: `alpha₅`, `theorem2_land`, `theorem2_pickUp`, `theorem2_B`, `t2_readingL`,
  `t1_families_P5`, `not_theorem1₅`, `tau₅`, `tauRuns5`, `Corr₅`, `thm3B₅` / `thm3bB₅` / `thm4B₅` with
  soundness lemmas.
- `Refine5Defs.lean`, `Refine5Anchors.lean`, `Refine5Proj.lean`: DEFERRED-003 item 2 (below).
- `PlayGaps5.lean`: `gap001_P5` … `gap012_P5`.
- `StallAsView5.lean`: `asViewP5`, `assumeBP5`, `reachableEnv_P2_P5` (DEC-021).
- `P5Witness.lean`: the K witnesses (`wK1` … `wK20`), `fs_sync_b_converse_fails`,
  `possession_G1_pointStarts`, `w_r_7_8_out`.
- `P5Precedence.lean`: `Possession.r_7_8_disjoint`, the P5 layers (`Possession.P5Prec`,
  `Field.Prec.specificText5`), `layers_acyclic₅` (both modules), `K14_prec`, `K14_oob_prec`,
  `K15_resolved_off` (K15 after DEC-025; `K15_prec` withdrawn), `K7ii_prec`, `K11_prec`.
- `P5Coverage.lean`: `coverage_P5`, `uncovered₅`, `uncovered₅_start`.
- `P5Candidates.lean` (round 2): the A / S verdict rows (`wA1` … `wS13`), the G3 / Inv-P violation
  witnesses (`wG3_asView`, `wG3_pAT`, `wG3_warn`, `wInvP_award`, `wInvP_snap`) and the triage residue
  witnesses (`wRes_pos`, `wRes_start`).
- `PossOverlapRows10.lean`: rows for the new Possession clauses.
- `scripts/GlobalSearch.lean` (`lake exe globalsearch [d] [ds] [dg] [dl]`, output
  `scripts/global-search-output.txt`, round-3 run), `scripts/Rewitness.lean` (`lake exe rewitness`, output
  `scripts/rewitness-output.txt`); lakefile entries.

Touched (T-E1, T-C1, T-S1, T-P1, T-F1, T-H): `Event.lean` (`signalReady`, `pullReleased`,
`pointStarts`, `LimitKind.pullPrep`), `Calls*.lean` (`VioCat.falseStart`, `CallsView.newPointDue`,
`r_4_5`, `entitled … offTouched`), `Stall*.lean`, `Poss*.lean`, `PossOverlap*.lean`, `Field*.lean`
(Score `goal : Option Team`), `P4Harness.lean`, `Refinement4.lean`, the witness files, and
`scripts/FieldSearch.lean`.

## Constructors

- `Start.Core` (8): `r_4_5`, `r_5_3`, `r_7_2_signal`, `r_7_2_pull`, `fact_offTouched`,
  `r_7_5_1_res`, `r_7_5_1_pivot`, `r_7_5_1_restart`.
- `Calls.Core` (+1, 53): `r_4_5`.
- `Possession.Core` (+5, 55): `r_4_5`, `r_7_1`, `r_7_8`, `r_7_10_land`, `r_7_12_land` (round 4: `r_7_8_oob`, 7.8's
  reading R-b, removed by DEC-025).
- `Field.Loc.Core` (+2, 35): `r_4_5`, `r_7_5_2_brick`. `Field.Score.Core` (+1, 2): `r_4_5`.
- `Stall.Core` (+3, 36): `r_4_5`, `r_7_5_1`, `r_7_5_1_check`.

## Theorems and verdicts

### Module level

| | StartOfPlay | Calls / Possession / FieldLoc / Score / StallCount (re-run) |
|---|---|---|
| `core_iff`, `rules_iff` (every mode), `alphabet_sound`, `mono`, `out_quiet`, `total_full` | yes | yes (all rebuild) |
| not total, `coreOnly` / `alphabet` | `Start.not_total` (K3: the pull before readiness); K4 `pullPrep_noResult` | unchanged witnesses |
| deterministic | **yes, every mode** (`Start.det`; `core_det`: no two clauses share an event) | Possession: no (overlap list grows by 3 pairs after DEC-025, below); FieldLoc: no (unchanged + K11); Score: yes (re-proved); StallCount: no (unchanged) |

**Conditional label (DEC-023).** StallCount's verdicts quantified over env-reachable slices under
`Assume_SC` (P2, widened by DEC-021: `StallAsView5.assumeB_P5`, `reachableEnv_P2_P5`) and
Possession's verdicts stated under Inv-P (P3) are **conditional on G3 / Inv-P (search evidence,
G-pre depth 5, G-seed / G-goal depth 4; kernel proof DEFERRED-005)**; the violations found are listed in the search section.

`Possession.core_overlap` re-proved with 55 clauses (round 4, after DEC-025) (10 row files). New pairs:
`(r_13_4_3_afterContest, r_7_10_land)`, `(r_13_4_3_afterContest, r_7_12_land)` (both symbolic only),
`(r_7_8, r_13_1_3)` (R-a on `discOut`: 7.8's "effect as 13.1.4" leaves the disc on the ground, 13.1.3
puts it out; at the global witness `w_r_7_8_out` the two results coincide, so this is symbolic only,
an encoding artefact of "effect as 13.1.4" to be reviewed). Proposed pairs from Step A that are present:
`r_7_10_land`/`r_13_1_1`, `r_7_12_land`/`r_13_1_3`, `r_7_8`/`r_8_1` (`r_7_8_oob`/`r_11_4` withdrawn with
`r_7_8_oob`, DEC-025).

### Harness and global

| Theorem | Status |
|---|---|
| `step5_iff`, `runPath5`, `reach_of_run5`, `reach5_mono`, `total5_full` (layer off, `full`) | proved |
| `newPoint_sync` (the six `r_4_5` guards equal), `newPoint_goal` (Score's `r_4_5` sets `goal := none`), `zones_4_5_2` | proved |
| `fs_sync_a` (StallCount's 7.5.1 snapshot ⇔ StartOfPlay's resolution with the pivot done, or its pivot step) | proved |
| `fs_sync_b` (StallCount's 7.5.1 restart ⇒ StartOfPlay's restart) | proved, **one direction**; the converse fails (`fs_sync_b_converse_fails`, K9) |
| `meaningless_agree` (the `pointStarts` Meaningless tests agree across modules) | proved |
| `aGoal_P5` | **not a theorem**: checked by the global search only (observation "A-goal violated"; deviation) |
| `coverage_P5` | proved for the P5 events; `uncovered₅ = [limitExceeded pullPrep]` (K4); P1–P4 events: search coverage list |
| `not_total5` / `not_det5` | by the global witnesses below (alphabet: `wK3`; determinism: `wK14`, `wK7ii`, `wK11`; `wK15` is now single-result) |
| `possession_G1` | restated with `e ≠ pointStarts`; `possession_G1_pointStarts` is the finding (below) |

### Prefixes and refinement (DEFERRED-001, DEFERRED-003 item 2)

- `prefix_air : proj₄ (wit5 .A airPrefix) = P4.start₄air` and `prefix_land : proj₄ (wit5 .A landPrefix)
  = P4.start₄` hold (the latter **via K14 reading R**, the landing successor at index 2), and through
  `prefix_P3`, `posStart_reach`, `locStart_reach`, `start₂_view` the P2/P3 stand-in starts are
  (projections of) states reachable from `start₅`.
- **Theorem 2** (DEFERRED-001): `theorem2_land`, `theorem2_pickUp`, `theorem2_B` hold via the
  reading-R landing. **Correction to Step A** ("both hold only via K14 reading R"): `alpha₅` forgets
  which team holds the disc, so the reading-L landings also abstract to `Legacy.start`, and a pick-up
  from them does too (`theorem2_readingL`). What rests on reading R is `prefix_land` (the projection
  `start₄` / `posStart`, i.e. every P2–P4 result stated from the stand-in starts).
  `t2_readingL`: the landing has three successors; the two reading-L ones give the disc to the
  pulling team and do not project to `start₄`. **One step proved by decide; general claim from search
  evidence, depth 4** (G-L: 285,400 states, no `posStart`; "not reached within depth 4").
  DEFERRED-004 added for the inductive invariant (time evidence there).
- **Theorem 1**: all six P2 families persist from the global start (`t1_families_P5`,
  `not_theorem1₅`).
- **DEFERRED-003 item 2** (closed by DEC-024): theorems 3 (ii) and 3b hold at all seven anchors on
  the P5 harness (`anchors₅_ok`). **Theorem 4 on the P5 harness is refuted** (a result, not
  deferred): it holds at `sTen` and fails at six anchors (`thm4_fails₅`: in plain terms, the legacy
  "nothing happens" step for a check-in or a pivot is matched only by global runs in which a rule of a
  newer module fires, e.g. Possession records the check-in, FieldLoc records the pivot location).
  `tau5_proj3` holds at six anchors, so P3's theorem 3 (ii) is derived there (`thm3_P3_anchors`).
  **P3's theorem 3 (ii) at the start anchor: not derived (projection refuted)** (`tau5_proj3_start`:
  at the landed pull, the global pick-up has a second result, Possession's `r_8_1_2_noCarry_pickUp`
  (B6 reading I2, through FieldLoc's `discAtPivot`), which the P3 harness cannot produce). Both are
  refinement findings, not gaps.
- **DEFERRED-003 item 5** (closed by DEC-023): G3 / Inv-P are checked on every reached state of the
  global search (section "G3 / Inv-P" below); each violated statement has a global witness and is a
  finding; the kernel proofs of the statements not violated within the search bound are DEFERRED-005.
  Module verdicts stated under Assume_SC (widened) or Inv-P are **conditional on G3 / Inv-P (search
  evidence, depth k; kernel proof DEFERRED-005)**.

### Precedence (`P5Precedence.lean`)

| Row | Layer | Verdict (weakest layer) |
|---|---|---|
| K14: `r_7_10_land` / `r_7_12_land` over `r_13_1_1` / `r_13_1_3` | SpecificText | stands with precedence off; resolved under SpecificText (`K14_prec`, `K14_oob_prec`) |
| K15 (= F25): withdrawn (DEC-025) | — | only `r_11_4` fires; nothing stands even with precedence off (`K15_resolved_off`) |
| K11: `FL.r_7_5_2_brick` over `FL.r_7_10`, `FL.r_7_12_options` | SpecificText | stands with precedence off; resolved only with both SpecificText rows (FieldLoc K11 and Possession K14) on: with the FieldLoc row alone, `r_13_9` (13.9 turnover location, on K14's reading-L input) and the brick still differ (`K11_prec`) |
| `SP.r_7_5_1_*` over Calls' 16.2.4.2.1 return | Textual (documentary) | vacuous on the encoding (different modules) |
| K7 (ii): `r_7_8` over `r_8_1`, guard `k7Sit` | Textual, **approved** (`textualK7`, rules-reviewer P5 round 2: 7.5 "(7.8 still applies)") | resolved under Textual; stands with precedence off (`K7ii_prec`); GAP-017 (ii) settled by the text |

`layers_acyclic₅` (Possession and FieldLoc, every union, by a rank function).

## Re-witnessing from the global start (§6)

### Carried GAPs (`PlayGaps5.lean`; dated D6 lines appended in GAPS.md)

All paths start at `start₅ ⟨A, _⟩` with `catchBase` (pull caught, possession established, pivot
established): **no reading of K14 is used**. Layer on and off.

| GAP | Verdict | Theorem |
|---|---|---|
| 001, 002, 004, 005, 006, 008 (a, b), 009 (live, dead), 010 | persists | `gapNNN_P5` |
| 003 | persists (same changed form as P3 / P4: one input no result, one 9.4); new 7.5.1 instance (K9) | `gap003_P5`, `gap003_injury_P5`, `wK9` |
| 007 | persists (contested and accepted variants; no 9.4 result) | `gap007_P5`, `gap007_accepted_P5` |
| 011 | not re-witnessed (P7) | — |
| 012 | persists, provisional P6 (`injuryChoiceTO`) | `gap012_P5` |
| 013 | not re-witnessed (P6) | — |

### P3 / P4 witnesses (method 1, `scripts/rewitness-output.txt`)

Executable evidence (`lake exe rewitness`); "old" is the signature on the P4 harness re-run with
the P5 modules. Every lifted path runs (no index changes were needed). Start:noRes entries are the
named StartOfPlay frame classes (QP5-respond / QP5-touch: an event in StartOfPlay's alphabet that
is not about the pull or a false start), not findings.

| Witness | Path from `start₅` | Verdict | K14-free variant (`catchPrefix`) |
|---|---|---|---|
| B1, B3, B3_atTen / B21, B8, B9, B16, B17, B22 | `landPrefix` (via K14 reading R) | persists | B3, B3_atTen, B8, B22: persists |
| B2 | `landPrefix` | persists (+ Start:noRes) | persists |
| B4 / K14, B5, F6_catch, F6_catchAttackEZ, F7, F10 | `airPrefix` (no K14 reading) | persists | — |
| F25 / K15 | `airPrefix` | no failure in either harness after DEC-025 (`rewitness` prints `[]` for both; its "persists" means "unchanged") | — |
| B10 | `landPrefix` | persists | **changes**: the Possession overlap does not occur on the catch variant (the path was written for a picked-up disc; not analysed further); the landPrefix witness stands |
| B14 | `landPrefix` | persists | **changes**: Possession has no result instead of two (the path was written for a picked-up disc; not analysed further); the landPrefix witness stands |
| B20 | `landPrefix` | persists | persists |
| B6_intercept, B6_pickUp | `landPrefix` | persists | persists |
| F1, F8, F19, F22, F24, F26, F6_pickUp | `landPrefix` | persists | F22, F24, F26: persists |
| F4, F4_besideEZ, F4_besideAttackEZ, F5 | `landPrefix` | persists | persists |
| GAP-001 … GAP-010, GAP-012 (P4 paths) | `landPrefix` | persists | persists (and kernel-proved via `catchBase` in `PlayGaps5`) |


### P3 / P4 kernel witnesses whose value changed (re-run, not patched)

- `w_B4` (P3): `posClauses = [r_13_1_1, r_7_10_land]`, offences `[B, A]` (the landing now has the
  reading-R alternative).
- `w_B4_field` (P4): FieldLoc clauses `[[r_7_10, r_13_9], [r_7_10]]` (one per Possession output).
- `w_F25` (P4): round 2 Possession `[[r_11_4, r_7_8_oob]]`, FieldLoc `[[r_13_8], [r_11_6]]`; after DEC-025 back to
  the P4 values `[[r_11_4]]`, `[[r_13_8]]`.
- P4 goal readers after `goal : Option Team`: `w_F12` restated with `goal.isSome`; same verdict
  (layer on: no successor on `pass`; layer off: one). A-goal and the masked list: see the search
  section.
- `possession_G1`: gains `e ≠ pointStarts` (finding below).
- StallCount's alphabet gains `check` (for `r_7_5_1_check`): an alphabet-mode change for P2–P4
  StallCount verdicts on `check`; re-run by the searches.

### K candidates (`P5Witness.lean`, every path from `start₅ ⟨A, _⟩`, layer on and off)

| ID | Verdict | Theorem | Provisional |
|---|---|---|---|
| K1 | witnessed: contested goal call discarded by `pointStarts` (Calls `r_4_5` → `init`) | `wK1` | DEC-012, DEC-019 |
| K2 | **changes** (DEC-020): no wrong receiver; `score.goal` stays `some A` after `cannotAgree previous`; filed under K1 | `wK2` | DEC-012, DEC-020 |
| K3 | witnessed: pull before readiness, StartOfPlay no result; no global successor under `alphabet` | `wK3` | — |
| K4 | witnessed: `limitExceeded pullPrep` no result; no Core clause anywhere (uncovered) | `wK4` | — |
| K5 | witnessed: thrower time-out after both signals, StallCount no result | `wK5` | P6 |
| K6 | witnessed: (a) substitution after the offence signalled; (b) before the first point: StartOfPlay no result | `wK6` | — |
| K7 (i) | witnessed: pull released while Calls is stopped; dead pull, no restart | `wK7i` | — |
| K7 (ii) | witnessed: `[r_13_1_1, r_13_1_4, r_8_1, r_7_8]`, two results; precedence open (candidate row) | `wK7ii`, `K7ii_prec` | — (the call is made before the release; DEC-001 not used) |
| K8 | witnessed, **changed form**: after the dropped-pull turnover the accepted false start is resolved with the caller on the side now in offence, so StartOfPlay's 7.5.1 does not fire; StartOfPlay and Possession have no result under `alphabet` | `wK8` | DEC-014 |
| K9 | witnessed: 7.5.1 snapshot `restartAt 1`; at the check StartOfPlay restarts, StallCount has no result | `wK9`, `fs_sync_b_converse_fails` | DEC-014, DEC-017 |
| K10 | witnessed: offside, then the catch: ordinary catch, call still pending, no consequence | `wK10` | DEC-001 |
| K11 | witnessed: `[r_7_10, r_13_9, r_7_5_2_brick]` / `[r_7_10, r_7_5_2_brick]`, two results; the FieldLoc SpecificText row leaves `r_13_9` vs the brick on the reading-L input, so K11 is resolved only with the K14 SpecificText row on too | `wK11`, `K11_prec` | — |
| K12 | witnessed: defender catches the pull: StartOfPlay no result on the catch; Possession no result on the defender's possession | `wK12` | — |
| K13 | observation, no Lean failure | — | — |
| K14 (= B4) | witnessed: `[r_13_1_1, r_7_10_land]` (and out: `[r_13_1_3, r_7_12_land]`); SpecificText resolves | `wK14`, `K14_prec` | — |
| K15 (= F25) | after DEC-025: the single result `[r_11_4]` (round 2: `[r_11_4, r_7_8_oob]`) | `wK15`, `K15_resolved_off` | DEC-009, DEC-025 |
| K16 | witnessed (state): after the drop the offence is B and `offTouched` stays | `wK16` | — |
| K17, K18 | limitations | — | — |
| **K19** (Step B) | `possession_G1` fails at `pointStarts`: a turnover signal with cause `returned` on an event outside `turnoverEvent₃` | `possession_G1_pointStarts` | DEC-012 |
| **K20** (Step B, new) | false start called and accepted **before the release**: `fs := awaitPivot` with the disc not in play (Inv-SP violated); Possession and StallCount no result | `wK20` | DEC-014 |

### A / S / B / F candidates

| Series | Re-witnessed from `start₅` | Not re-witnessed in this round (status unchanged: candidate) |
|---|---|---|
| B (P3) | B1, B2, B3, B3_atTen / B21, B4 (= K14), B5, B6, B8, B9, B10, B14, B16, B17, B20, B22 (method 1, all persist; B10 / B14 only via K14 reading R) | B7, B11–B13 (B13 → K12, witnessed), B15, B18, B19, B23, B24 |
| F (P4) | F1, F4 (three spots), F5, F6 (catch, catch in the attacking EZ, pick-up), F7, F8, F10, F19, F22, F24, F25 (= K15), F26 (method 1, all persist); F12 → K1 (`wK1`, `wK2`) | F2, F9, F11, F14, F18, F21, F23 (P4 kernel witnesses rebuild on the P4 harness; not lifted) |
| A (P1), S (P2) | one by one, see the verdict table below (`P5Candidates.lean`) | A4, A7, A12, A16–A18, A20, A24, A30, S2, S4, S9, S10, S12 (reasons in the table) |
| P2 R1 / R2, P4 R2 / R3 | — | all (reading notes; R3 ↔ F2 / B18 family) |

The B and F rows not lifted stay candidates (D7), with the reason "not attempted in this round",
not "not found".

### A / S verdict rows (`P5Candidates.lean`, every path from `start₅ ⟨A, _⟩`, kernel `decide`)

`catchBase` = the pull caught, possession and the pivot established (no K14 reading needed);
`counted5 n` = `catchBase` and n utterances. "persists" = the P1 / P2 module failure occurs on the
global model with the P5 views; "changes" = the global value differs (stated).

| ID | Global path (after the prefix) | Verdict | Theorem |
|---|---|---|---|
| A1 | `catchBase`, marker calls a foul with the disc held, then `pass` | persists: `[r_16_2_1]`, status `continuing` | `wA1` |
| A2 | `pass`, receiver's foul, then `discDown` | persists: no Calls clause | `wA2` |
| A3 / A3b | receiver's late foul (`breachInAir`), then `playOnWindow` / `pass` | persists: no Calls clause | `wA3` |
| A4 | — | not witnessed: provisional until P7 (reading, no Total / Det failure) | — |
| A5 | `airPrefix`, receiver's foul while the pull is in the air | **changes form**: the call itself gives `[r_16_1_call, r_16_2_3_called]` (two successors); on the 16.2.3 branch, catching the pull and possession give `[r_16_2_4_1_pull]` alone (reading R2, DEC-001) | `wA5` |
| A6 | thrower's infraction call, then `noEffect` | persists: status `clear` → `stopped` | `wA6` |
| A7 | — | not witnessed: deferred (the remedy clash, P7) | — |
| A8, A11, A25 | `discuss` then `retract`; injury / Spirit call then `contest` | persist: no Calls clause | `wA8_A11_A25` |
| A12, A17, A18 | — | reading / observation (no state witness possible) | — |
| A13, A21 | pending foul, then a check / a second call | persist: no Calls clause (A21 stays an artefact) | `wA13_A21` |
| A14, A34 | foul accepted (stopped, awaiting check), then `pass` / unwarned "Disc In" | persist: no Calls clause (A34 stays an artefact) | `wA14_A34` |
| A15 | `landPrefix` (K14 reading R), foul accepted, `check defenderTouch` with the disc on the ground | persists: no Calls clause | `wA15` |
| A16 | — | function-level fact (`CallsProps`), unchanged | — |
| A19 (a) | `pass`, injury called with the disc in the air | persists: `[r_16_1_attempt, r_19_1_6]`, two successors | `wA19a` |
| A19 (b) | `airPrefix`, offside called, the pull lands | persists: `[r_7_5_2_ground]`, status `clear` | `wA19b` |
| A20, A24, A30 | — | not witnessed: P6 / P7 / reading | — |
| A22 | receiver claims a fast count | persists: `[r_15_2]` | `wA22` |
| A23 | infraction, then `cannotAgree` | persists: `[r_1_12]`, status `clear` | `wA23` |
| A26 | contact infraction contested | persists: `[r_15_10, r_18_1_2_contactReading]` | `wA26` |
| A27 | `pass`, egregious marking / travel violation in the air | persists: `[r_16_1_call, r_18_1_4, r_16_2_3_called]` / `[r_16_1_call, r_18_2_6, r_16_2_3_called]` | `wA27` |
| A31 | foul accepted, `pass` anyway (`full` frame), receiver's foul | persists: `[r_16_1_call, r_16_2_3_called]` | `wA31` |
| A32 | foul accepted, delay warning, unstationary "Disc In" | persists: no Calls clause | `wA32` |
| A33 | late foul retracted, then `playOn` | persists: no Calls clause | `wA33` |
| A35 | `pass`, receiver's foul accepted, then catch + possession | persists: no Calls clause | `wA35` |
| (A9, A10, A28, A29) | — | IDs retired in P1 (closed or merged into A24, A19, A11) | — |
| S1 | `counted5 3`, infraction call, `utter` | persists: `[r_9_1]` (the count goes on) | `wS1` |
| S2 | — | not witnessed: both orders give `restartAt 1` on the paths tried (no difference observed; candidate kept) | — |
| S3 | `counted5 3`, `pass`, receiver's foul, interception + possession, `accept` | persists: two StallCount results (provisional, DEC-002) | `wS3` |
| S4, S10, S12 | — | reading / refinement / P6 (no state witness) | — |
| S5 | `counted5 3`, `pass`, `utter` | persists (observation): `[r_9_1]` | `wS5` |
| S6 (= B18) | `counted5 4`, completion, receiving foul by another defender, `accept` | persists: two results (9.5.2 vs 9.4) | `wS6` |
| S7 | late foul, `playOn` | persists: no StallCount clause | `wS7` |
| S8 | `counted5 3`, travel called, contested, then `accept` | **changes**: only `r_18_2_5_2` fires, one successor (the 9.5.2 alternative of the P2 module witness does not occur on this global path; other paths not searched one by one) | `wS8` |
| S9 | — | not witnessed one by one (P6 time-out; the search shows `fact_timeOut` with some inputs giving no result) | — |
| S11 | travel accepted (count paused), `pivotEstablished false` | persists: no StallCount result | `wS11` |
| S13 | dropped pass, pick-up, `utter` / `pivotEstablished true`, then `utter` | persists (reading R-a visible): no count before the pivot; after it `r_9_1` fires and `r_9_1_pivotAfterTurnover` never does. The `pivotEstablished` step itself has no StallCount Core clause (the P2 situational frame `frame_pivot`) | `wS13` |

## Global search (`scripts/global-search-output.txt`)

Round 3 run (after reviewer round 1): `lake exe globalsearch 5 4 4 4 0`, with the fixed
synchronisation check (below), the G3 / Inv-P checks and the triage: 14,737 s wall (4 h 6 min),
949 MB maximum resident memory, one thread. Executable evidence, not a proof; every bound is
reported as "not reached / not violated within depth k". The fifth argument skips G-pre's
layer-off run: the `AfterGoal` layer restricts steps only in states with a goal, and the
layer-on run reports 0 "goal scored" observations within depth 5 (a goal needs at least six events
from the start), so the layer-off run reaches the same states with the same steps.

| Run | States (depth) | Module no-result classes | Module two-result sets | Global no successor (alphabet) | Global two successors (full) | Sync | Inv-SP | G3 / Inv-P | Triage buckets |
|---|---|---|---|---|---|---|---|---|---|
| G-L (reading L only) | 285,400 (4) | — | — | — | — | — | no state with Possession slice `posStart` | — | — |
| G-pre, layer on (= off) | 2,903,346 (5) | 4,403 | 113 | 880 | 554 | 1 (`fs_sync` (b) converse) | 1 class (K20) | 5 classes | 32 |
| G-seed, layer on | 1,908,910 (4) | 4,523 | 114 | 797 | 581 | 1 (`fs_sync` (b) converse) | 0 | 4 classes | 28 |
| G-seed, layer off | 1,909,184 (4) | 4,523 | 114 | 797 | 581 | 1 (`fs_sync` (b) converse) | 0 | 4 classes | 28 |
| G-goal, layer on | 32,204 (4) | 1,243 | 40 | 530 | 127 | 0 | 1 class (K20 after `pointStarts`) | 2 classes | 27 |
| G-goal, layer off | 525,750 (4) | 3,694 | 80 | 787 | 455 | 1 (`fs_sync` (b) converse) | 1 class | 4 classes | 31 |

Regenerated after DEC-025 (round 4): every count change is the removed `[r_11_4, r_7_8_oob]` set and its `discOut | caught` global rows; no class appears or disappears otherwise.

**Depths (D8).** Step A's budget: G-pre 6, G-seed 4, G-goal 4. G-seed, G-goal and G-L reach it (4);
G-pre reaches 5 (about 1 h 45 min; peak about 0.71 GB). Measured growth per level 8.8× (329,804 states
at depth 4, 2,903,346 at depth 5), so depth 6 is about 25 million states: about 15 hours and about
6 GB per layer setting, and at depth 6 a goal is reachable, so both settings are needed (about
30 hours). That is DEFERRED-006 (time is the bound, not memory). This replaces the round-2
estimates ("about 20 h and well over 15 GB", "about 15 h and 15 GB per setting"): both scaled
linearly from small runs (0.54 KB per state including a fixed overhead) and assumed tenfold growth;
the depth-5 run measures 0.25 KB per state and 8.8×.

### Synchronisation (corrected)

- **Search check fixed.** The round-2 check for `fs_sync` (a) ("the pending snapshot did not
  change") was a proxy that does not test what the theorem states; it misfired when the 7.5.1
  snapshot equals a time-out snapshot already pending. It is replaced by (1) the statement of
  `fs_sync_a` itself, the guard equality, evaluated on every StallCount input of every reached
  state, and (2) a firing check: whenever StartOfPlay moves to `restartAsTO`, StallCount's
  `r_7_5_1` is among its Core clauses on that step. Neither is violated in any run.
  `wFsSyncA_timeOut` (`Play/P5Candidates.lean`) is the kernel witness for the depth-4 instance of
  round 2: after `catchPrefix`, a false start called by the marker and accepted, and a time-out by
  the thrower, the pivot step gives StallCount `[r_7_5_1, r_7_5_1]` and a successor with
  `restartAsTO` whose snapshot equals the pending time-out snapshot. The situation (a time-out
  inside the 7.5.1 procedure) is logged as a candidate in the GAP-015 (d) / P6 family.
- **Correction:** round 2 said "`newPoint_sync` and `fs_sync` (a) / (b) are never violated with the
  layer on". That was true only within depth 3. With the layer on, `fs_sync` (b)'s **converse** is
  violated (G-pre depth 5, G-seed depth 4): StartOfPlay's 7.5.1 restart fires and StallCount has no
  clause. In G-seed the case is K9 (a landed or out-of-bounds pull, the false start accepted, a
  pivot, a check: StallCount's snapshot is `restartAt 1`, so 20.3.6 has no number;
  `fs_sync_b_converse_fails`, GAP-003's 7.5.1 instance). In G-pre the same converse occurs in a
  K20 state (a false start accepted before the release, GAP-018). `fs_sync_b` (one direction) is a
  theorem and is not violated; `newPoint_sync` is never violated.

### G3 / Inv-P (DEC-023 steps 1–2)

Checked on every reached state of every run. Violations (each with a kernel witness from
`start₅ ⟨A, _⟩` in `P5Candidates.lean`; findings about the module assumptions, not rule gaps; no
new statement violated at depth 5):

| ID | Statement violated | Situation | Witness |
|---|---|---|---|
| G3-1 | Possession's StallCount view satisfies `asViewP5` | before the pull, the thrower calls a handover turnover (13.2.3): Calls opens the call, Possession's `r_13_2_3` fires with the disc not in play, so StallCount sees "pivot required" and no disc | `wG3_asView` |
| G3-2 | `pivotAfterTurnover` → no pivot requirement | the same pre-pull call, a pivot, then the pull lands: the landing sets the pull's pivot requirement while 9.3.1's "after a turnover" flag stays set | `wG3_pAT` |
| G3-3 | `retrievalWarned` → a pivot requirement | the pull lands, the defence warns for slow retrieval (8.5.2), and the pick-up takes the B6 reading-I2 successor (`r_8_1_2_noCarry_pickUp`): the pivot requirement ends but the warning flag stays (in real play) | `wG3_warn` |
| Inv-P-1 | awarded disc → turnover pivot requirement | the pull is caught, the disc goes out (awarded), the pivot is set at an incorrect location: `r_8_1_2_end` / `r_8_1_2_wrongLocation` end the requirement while the disc stays "awarded" (in real play) | `wInvP_award` |
| Inv-P-2 | a 13.2 call snapshot only with Calls' slot pending | the pre-pull handover call answered "incorrect" (or retracted): Calls closes the slot, Possession has no clause and the `full` frame keeps the snapshot | `wInvP_snap` |

Not violated within the bound (G-pre depth 5, G-seed and G-goal depth 4): `pcall = atTen →
awarded`, `firstPossessor → held, or designated and loose`, `checkRequired → dead` (kernel proofs:
DEFERRED-005). G3-1, G3-2 and Inv-P-2 occur only after a turnover call made before the pull (Calls
admits 13.2 calls with the disc not in play; GAP-017's family, calls before the release); G3-3 and
Inv-P-1 occur in ordinary play. Every module verdict that assumes G3 / Inv-P is labelled
**conditional** (Module level section; REPORT.md section 11).

### Triage of the module no-result classes

Every class is put in a bucket (`startTriage`, `posTriage`, `locTriage`; counts in the output,
section "triage buckets"). G-pre (depth 5): 32 buckets; the one new against depth 4 is the named
class "DEC-007: accept of a 13.4.1 claim".
- Named classes: FieldLoc `Field.QP4_move`, `QP4-act` (two), `QP4-lateSignal`, `QP4-noTurnover`;
  Possession `QP3-callNotOpened`, `QP3-checkNotIn`, `QP3-contest`, `QP3-pivot`, `QP3-res`,
  `QP3-transfer`, `QP3-utter`, B9 (no thrower to return to), DEC-007; StartOfPlay `QP5-noFS`,
  `QP5-sub`, `QP5-touch`.
- Gaps and candidates: GAP-015 (K3, K4, K6 (a), K6 (b)), GAP-018 (K8 on both sides, K20), GAP-019
  (K12 on both sides), F19 / F2 (two), "a defence delay warning outside 8.5.2's situation",
  "retraction after a reading-(a) transfer".
- **Residue** (two classes, the same in every run and depth; witnesses in `P5Candidates.lean`):
  - R1 (Possession): a defender catches the untouched pull, or a pass, and the disc then goes out of
    bounds before possession is established: no Calls or Possession clause (`wRes_pos`); entered
    under GAP-019.
  - R2 (StartOfPlay): after K20, a further "accept" with no call pending: no Calls clause and no
    StartOfPlay result (`wRes_start`); entered under GAP-018.

### Other findings and checks
- **Inv-SP** "fs ≠ none → disc ≠ notInPlay" is violated (K20, GAP-018; also in the second point
  after `pointStarts`). The other two Inv-SP statements are not violated within the bound.
- **K2 check** (G-goal): after a goal, a goal call and `respond (incorrect previous)` change the
  offence while `score.goal` is kept; `pointStarts` still gives the pull to `scorer.other`
  (DEC-020). Filed under GAP-014.
- **A-goal** (Calls' assumption): no violation with the layer on in any run; with the layer off the
  G-goal masked list has the expected A-goal entries (QP5-afterGoal).
- **Coverage from the global start** (events with no Core step in any run, layer on):
  `check (defenderTouch) false`, `check (throwerGroundTouch) true`, `check (warnedDiscIn false) _`
  (A15 / A32), `limitExceeded playOnWindow` (A3), `limitExceeded pullPrep` (K4, GAP-015),
  `requestContactPoint defence` (not reached within the bounds; P4's witness needs a landed pull plus
  two steps), `injuryChoiceTO` (P6 stand-in). This matches Step A's expected `uncovered₅` list plus
  `requestContactPoint defence`.
- **Module determinism sets**: FieldLoc sets combining `r_7_5_2_brick` with `r_13_8`, `r_13_10`,
  `r_13_11` (K11 family), the P4 F-family sets, and the Possession K-sets. Every Possession set is
  within `overlapList` (checked by `core_overlap`).

## GAPs entered in GAPS.md (reviewer round 1)

The reviewer's family map, entered in the CLAUDE.md format with exact quotations, a witness from
`start₅`, the refuter's verdict, provisional marks and the weakest precedence layer.

| GAP | Type (after the reviewer's D6 rulings, round 2) | Title | From | Witnesses | Provisional | Weakest layer |
|---|---|---|---|---|---|---|
| GAP-014 | ambiguous wording, weak | Contested goal call: what is "disputed" (1.12), and does 4.5 wait for the dispute? | K1, K2 | `wK1`, `wK2` (re-proved with the offence calling, the defence contesting; verdict unchanged) | DEC-012, DEC-019, DEC-020 | none |
| GAP-015 | missing case; (c) weak | Breaches before the pull (7.2, 7.1.1, 5.3) are violations (15.3) with no stated remedy; (d) merged from GAP-016 | K3, K4, K6, K5 | `wK3`, `wK4`, `wK6`, `wK5` | P6 for (d) | none |
| GAP-016 | Status: merged into GAP-015; pending P6 | No time-out rule covers the time between both readiness signals and the pull | K5 | `wK5` | P6 | none |
| GAP-017 | (i) missing case (absorbs GAP-018 (a)); (ii) settled by the text, Textual | A call made before the release: 16.1's "play stops" during dead play (8.1.1), 7.8 vs 8.1.3, and 10.2.1 / 15.9 | K7 (i), K7 (ii), K20, residue R2 | `wK7i`, `wK7ii`, `K7ii_prec`, `wK20`, `wRes_start` | DEC-014 (K20 part) | (ii) approved Textual `textualK7`; stands with precedence off |
| GAP-018 | missing case (narrowed to (b)) | 7.5.1's remedy when none of 7.9–7.12 can apply (narrowed: the false start resolved after a dropped pull) | K8, K16 | `wK8`, `wK16` | DEC-014 | none |
| GAP-019 | missing case, (a)/(b) weakened; (c) artefact | Touching the pull against 7.5.2 or 7.7: the 16.2 remedies speak of "the pass" and "the thrower" | K10, K12 | `wK10`, `wK12` (`wRes_pos`: encoding omission, REPORT.md) | DEC-001 (K10) | none |
| GAP-020 | contradiction (fully literal, precedence off only), weak | Untouched pull lands: 13.1.1 turnover vs 7.10 / 7.12 retention | K14 (= B4) | `wK14`, `K14_prec` | — | SpecificText |
| GAP-021 | ambiguous wording, weak | A pull caught out of bounds: where to restart (7.9 vs 13.8) | K15 (= F25) | `wK15` (single result `[r_11_4]`) | DEC-009, DEC-025 | none needed |

Not entered: K11 (precedence only), K19 (refinement finding), K9 (GAP-003's 7.5.1 instance, dated
line). Candidate logged, not entered: a time-out called inside the 7.5.1 procedure
(`wFsSyncA_timeOut`, GAP-015 (d) / P6 family). Lean GAP comments carry these IDs.

## Deviations

1. `VioCat.falseStart` and `CallsView.newPointDue` added to Calls (needed for 7.5 / 7.3 and the
   `pointStarts` Meaningless test).
2. StallCount's alphabet adds `check` (`r_7_5_1_check`); P2–P4 alphabet-mode verdicts on `check` change.
3. Overlap pair `(r_7_8, r_13_1_3)` (encoding of "effect as 13.1.4"); symbolic only.
4. `possession_G1` restricted to `e ≠ pointStarts` (K19).
5. `P5.start` is an alias of `start₅` (COVERAGE.md's name regex rejects subscripts).
6. `aGoal_P5` is search evidence only, not a theorem.
7. Non-kernel rows of the re-witnessing table are executable evidence (`scripts/rewitness-output.txt`).
8. P3 / P4 witnesses `w_B4`, `w_B4_field`, `w_F25` changed value (listed above).
9. K8's form differs from Step A's (the call side flips after the turnover, so the remedy never fires).
10. `coverage_P5` covers the P5 events by theorem; P1–P4 events from the global start by search only.
11. `FieldPrecedence.F25_no_competitor` (P4) is false on the P5 model and is replaced by
    `F25_competitor_P5` (re-run, not patched). Round 4: DEC-025 removed `r_7_8_oob`; `F25_competitor_P5`
    and `K15_prec` are withdrawn and `F25_no_competitor` holds again (REPORT.md's F25 line updated).
12. Theorem 2 does not depend on K14's reading (`theorem2_readingL`); Step A said it does.
13. K11 is resolved only with both SpecificText rows on (Step A expected the FieldLoc row alone).
14. (Closed in round 2.) A / S candidates are re-witnessed one by one (`P5Candidates.lean`); the
    global search classes are triaged (search section). B / F rows listed as not lifted remain.
15. G-pre's depth is 5, not Step A's 6 (D8, DEFERRED-006, measured cost in the search section);
    G-seed, G-goal and G-L reach depth 4. G-pre's layer-off run is skipped as identical (0 goals).
16. Q-P5-1 and Q-P5-2 were decided by DEC-023 / DEC-024; DEFERRED-004 (t2_readingL's invariant)
    and DEFERRED-005 (G3 / Inv-P kernel proofs) record the deferred proofs.

## Checks

- `lake build`: passes (254 jobs, round 2, after `P5Candidates.lean`). Note: on this machine parallel `clang` steps for the `Main`
  executable intermittently fail with "resource exhausted (error code 12)" while a large `decide`
  file elaborates; a re-run completes (not a code issue).
- `scripts/regress.sh`: OK (legacy hashes, no `sorry` / `axiom` / `native_decide`, legacy search
  byte-identical).
- `lake build`, `scripts/regress.sh` and `scripts/coverage.sh` re-run after reviewer round 1 (round 3:
  quotation fixes, GAP IDs in Lean comments, `wFsSyncA_timeOut`, the fixed search check): OK.
- `scripts/coverage.sh`: OK (163 UNMAPPED rows remain, none in Sections 4–7 except 4.x / 5.x / 6.x
  rows outside the P5 list).
- Searches re-run: `stall-search-output.txt` (+180 no-result classes, all `check` events: StallCount's
  alphabet now has `check`, class QP5-noFS; nothing else changes), `poss-search-output.txt` (new
  determinism sets: the K14 / K15 / K7 (ii) sets, `[r_13_1_1, r_8_1, r_7_10_land]`,
  `[r_13_1_3, r_8_1, r_7_12_land]`, `[r_13_1_3, r_8_1, r_7_8]`, `[r_8_1, r_16_2_4_2_1_passer]`; no new
  no-result class; counts grow with the landing alternative), `field-search-output.txt` (same new
  Possession sets; new rows only in named classes QP4-*; Score's goal printed as `some A`; every
  goal-reading verdict unchanged: A-goal holds with the layer on and is violated with it off as in
  P4, the post-goal masked list (A-goal, F12, F18) is identical, and `w_F12` keeps its verdict),
  `calls-search-output.txt` (47 min; identical classes and counts; the only textual change is the
  printed view field `newPointDue := false`. The P1 search enumerates views with `newPointDue = false`
  and its representative events do not include `pointStarts`, so the expected `pointStarts` classes
  do not appear there; Calls' `r_4_5` is exercised by `wK1` and `newPoint_sync`). Search times:
  StallCount 4.4 min, Possession 7.6 min, Field 18 min.
