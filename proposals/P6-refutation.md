# P6 Stoppages: refutation report

Two fresh gap-refuter runs, independent of the builder. Their verdicts are recorded here
and are **not applied**: reclassifications need reviewer APPROVE (D6).

## Pass 1: proposed GAP-022 to GAP-028

**Scope limit.** The refuter read only `refs/` and `GAPS.md`. It did **not** inspect the
Lean witnesses (`wL*`). Any verdict saying an item is an artefact is inferred from the
GAPS.md wording and must be checked against the Lean.

All quotations in GAP-022 to 028 match the PDF word for word (only line-wrap hyphenation
differs).

### GAP-022: time-out allotment and accounting

| Item | Verdict | Key reason |
|---|---|---|
| L1/L31 (allotment, consumption) | STANDS, slightly weaker | Not stated in this edition. The Introduction defers variations to appendices, which are out of scope (S7). 20.4's "no remaining time-outs" implies time-outs are used up. |
| L3 (20.2 with none left) | STANDS | 20.4 needs "the thrower" and live play; neither holds before the pull (8.1.1, Def. Play). |
| L24 (dead play after the pull, none left) | STANDS | 20.4's "while play is live" excludes dead play. Duplicates GAP-009's dead-play part; merge or cross-reference. |
| L25 (time-out during a time-out) | WEAKER (not independent) | 20.3 settles the timing; the rest reduces to L1. |
| L21 (7.5.1 "as if a time-out") | WEAKER (reading note) | "As if" describes the restart procedure. Charging a time-out would be a penalty, which 1.2 argues against. |

### GAP-023: time-out without possession

| Item | Verdict | Key reason |
|---|---|---|
| (a) pass in the air, time-outs left | REFUTED / WEAKER | 20.3 does not permit the call. 16.1 and 15.9 ("initiates a stoppage incorrectly") give the consequence. A time-out is a stoppage by definition. At most this is ambiguous wording (15.9 says "stoppage", and the definition of "Call" does not list time-out). |
| (b) receiver or defender after the pull | REFUTED / WEAKER | Same, plus 15.3. |
| Search variant (disc on the ground) | WEAKER | 15.9 applies. There is no "thrower", so 20.4 does not apply. |

If 15.9 is not encoded for unpermitted time-outs, the no-result is a coverage omission,
not a rule gap.

### GAP-024: what 19.3 covers

| Item | Verdict | Key reason |
|---|---|---|
| (i) is a wound an "injury" | STANDS (ambiguous wording) | 19.2.1 treats wounds as technical, not 19.1. |
| (ii) can a 19.3 sub start a new 19.3 right | STANDS, weak | The text does not exclude it. |
| (iii) sub with no right | WEAKER | 5.3 permits; if this is a breach, 15.3 makes it a violation. |
| (iv) 20.3.1 vs 20.3.3 | STANDS, weak; possibly WEAKER | 19.3.1 (the sub takes on "full state … possession") makes the two compatible in substance. |

### GAP-025: 19.2.3.1 vs 8.1, and "the thrower" after landing

| Item | Verdict | Key reason |
|---|---|---|
| (a) the turnover "stands" vs 8.1 | WEAKER: a Textual layer resolves it | 16.3: "This rule is not superseded by any other rule", and Technical is a "Call". SpecificText also applies (19.2.3's scope is inside 8.1.3's). The entry's claim that no layer resolves it is wrong as far as the text goes. Residual: ambiguous wording, weak. |
| (b) "the thrower" after the result (L39) | REFUTED in effect / likely ARTEFACT | 10.2.2.1 and 16.2.4.2.1 use "the thrower" for the passer after the result. The model already has a "previous thrower". |

### GAP-026: injured player's choice vs restart / next point

| Item | Verdict | Key reason |
|---|---|---|
| (a) choice vs the check | WEAKER | 10.4 requires team-mates to be "ready" before the check, so the order is implied. |
| (b) goal before the choice (L34 a) | WEAKER / likely ARTEFACT | The choice fits the pre-pull window (5.3, 20.2). Keeping the stoppage open across the goal is an encoding choice. |
| (c) 19.1.3 offers no time-out | REFUTED | A closed choice between two options. |
| (d) 19.1.6 silent on an opponent's foul | REFUTED / WEAKER | The foul route covers it: 15.4, 16.2.3, 16.2.4. |

### GAP-027: check-in during a time-out or before the 19.2.3 judgment

| Item | Verdict | Key reason |
|---|---|---|
| (a) check during a running time-out | WEAKER | 10.1 already says the check comes "at the completion of a time-out". |
| (b) check before the 19.2.3 judgment | WEAKER / likely ARTEFACT | 10.1 allows delay for discussion. 10.4 and 10.2.2 need the judgment. 10.7.4 gives the consequence. |
| (c) "accept" the technical, then judge (L40) | ARTEFACT (inferred) | Accept and contest (15.10) cover fouls, infractions and violations. A technical has nothing to accept. |

### GAP-028: 10.3 and 19.2.1.2 outside their stoppage

| Item | Verdict | Key reason |
|---|---|---|
| (a) "equipment" called in live play | REFUTED / WEAKER | 10.3 says "active play may not be stopped"; 15.9 gives the remedy. |
| (b) "equipment" before the pull | WEAKER / ARTEFACT | There is no time limit to extend before the pull, and 8.1.5 applies. This is a frame-default situation. |
| (c) wound during a foul stoppage (L12) | WEAKER / likely ARTEFACT | 19.2.1.2's wording is unconditional. If the Lean guard requires an active technical stoppage, that guard causes the no-result. The real residue is when the 70 s start. |

### Refuter's suggestions (not verdicts)

1. The definition of "Stoppage of play" does not list a technical stoppage, so 10.3's "extend a stoppage of play" may not literally cover one (8.1.3's "or any other stoppage" does).
2. 20.4 with the pass in the air (n = 0): nothing says where the disc goes. Check whether `gap009_P6_air` covers this.
3. Check whether the model routes unpermitted time-outs and equipment stoppages through 15.9. If it does not, GAP-023 and GAP-028 (a) are coverage findings.
4. L24 duplicates GAP-009's dead-play part, and the 19.1.2/19.2.1.2 charge with none left overlaps GAP-013.

## Pass 2: changed gaps, plus L36, L20 and R-P6-1

**Scope limit.** The refuter read only `refs/` and `GAPS.md`. It did not inspect the Lean
witnesses or read DECISIONS.md, so remarks about witnesses rest on the GAPS.md
descriptions only. All quotations in GAP-003, 009, 012, 013, 015, 016, 021, 022 and 023
match the PDF word for word.

| Item | Verdict | Short reason |
|---|---|---|
| GAP-003 P6 line (`gap003_P6`, `gap003_injury_P6`) | STANDS | No text defines x when nothing was said |
| GAP-003 K9 continuation (`wK9_P6`, `timeOutEnds` with no Stoppages result) | ARTEFACT (likely) | Comes from reading R-full of 7.5.1 (QP6-fsTO). 7.5.1 says "as soon as possible", so the imagined time-out never runs. |
| GAP-003 L20 instance (`wL20`) | STANDS (same root as GAP-003) | |
| GAP-009 held-disc live part (`gap009_P6`, n = 0) | STANDS | The no-result on `r_20_4`'s branch stands without the L36 overlap |
| GAP-009 `gap009_P6_n1` | STANDS (provisional, as stated) | |
| GAP-009 `gap009_P6_air` | STANDS, stronger | Also exposes a related gap (suggestion 2) |
| GAP-009 dead-play part moves to GAP-022 (L24) | STANDS as bookkeeping | Weak |
| GAP-012 `gap012c_P6` (wound, cause-free) | STANDS (ambiguous wording, moderate) | Check that the witness role is the thrower |
| GAP-012 `gap012_receiver_P6` / L5 fold-in | WEAKER | The P2 refuter already weakened the receiver version through 20.3. Make the thrower witness primary. |
| GAP-013 `gap013w_P6`, `playerChoice chargeTO` | STANDS (weak) | "Not provisional" overstates it slightly: n = 0 rests on the allotment parameter |
| GAP-013 `gap013w_P6`, `playerChoice stay` | WEAKER / ARTEFACT candidate | 19.2.1.2 offers no "stay" at any n, so this half is not GAP-013 |
| GAP-015 (d) / GAP-016 (`wL2`) | STANDS as a missing case; fit under GAP-015 is WEAKER | A time-out in this window is not shown to be a breach |
| GAP-021 P6 line (resolution (b) superseded by DEC-025) | Bookkeeping correct | |
| GAP-021, remaining "7.9 vs 13.8" question | REFUTED | 11.4 ("no catch is deemed to have occurred") negates 7.9's premise; 7.8 and 11.4 agree on a turnover; 13.8 gives the restart |
| L36 (`r_20_3` vs `r_20_4`, disc held, live, 0 left) | REFUTED by the Introduction | On the intersection, 20.4 is 20.3's situation plus "while play is live" and "no remaining time-outs". The Introduction's "specific situations … override the general case" fits. Supports a SpecificText row limited to the intersection. Caveat: "specific" is not defined. This does not rescue GAP-009. |
| L20 (which time-out `timeOutEnds` ends) | WEAKER / ARTEFACT of R-full | Disappears if 7.5.1 imports only "After such a time-out:". The 20.3.6 stall-count half stands under GAP-003. |
| R-P6-1 | WEAKER | The first half folds into GAP-026 (a). A second choice is an ARTEFACT of a repeatable `playerChoice` event ("must choose either … or" implies one choice). |

### Suggested related gaps (not verdicts)

1. 9.6.1's x is "the last agreed number fully uttered prior to the call", but a time-out is not a "Call" under the Definitions. So 9.6 is ill-formed for 20.3.6.
2. When 20.4 or 16.1 stops play because of a time-out attempt, nothing says what happens to the pass in the air, or whose count "they would have restarted play on" refers to.
3. In light of 16.1 ("a player attempts to stop play in any way, play stops"), GAP-023 (a) moves from "no rule applies" to "no outcome stated".
4. 19.2.1.2 has no "stay" option, independent of n.
5. Before the pull, no player meets the "Thrower" definition. This bears on `wL2` quantifying over every role.

## Cross-pass agreement

- Both passes find that GAP-023 (a) is weakened by 16.1 and 15.9.
- Both find GAP-009's dead-play part duplicated by GAP-022 L24.
- Pass 1 finds GAP-025 (a) resolved by a Textual layer (16.3) and SpecificText. Pass 2 finds L36 resolvable by an intersection-limited SpecificText row. Both are reviewer matters under D6 and the precedence rules; neither is applied here.
