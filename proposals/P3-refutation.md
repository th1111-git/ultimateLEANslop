# P3 (Possession): refutation pass

P3 Step B added no GAP IDs to `GAPS.md` and changed none. All findings are module or harness
candidates (D7) in `proposals/P3-stepB-report.md`, so this phase needed no gap-refuter run.
Candidates are refuted when they are promoted to gaps with a witness from the global start.

## Addendum: P3 notes on GAP-003 and GAP-007

After DEC-006 and PlayGaps3, P3 appended dated notes to GAP-003 and GAP-007. A fresh
gap-refuter (which saw only `refs/` and `GAPS.md`) reviewed both. Its verdicts are **not applied** (D6).

| Gap | Verdict | Summary of the strongest counter-argument |
|---|---|---|
| GAP-007 | **stands** (still weakened at the contested witness); **the P3 note does not follow from the text** | 13.4.1 deals with this exact case: "If the thrower still has possession of the disc". Both options keep the disc with that thrower (9.5.3 "restarts at 'Stalling eight (8)'"). 13.2.2 makes a stall-out a turnover by the fact "the thrower has not released the pass before the marker first starts to say the word 'ten'", not by an acceptance. Accepting the fast count concedes there was no valid stall-out, so there is no transfer and no new marker under 9.4. The either/or (9.5.1 vs 9.5.3) stays open. Quotations match. |
| GAP-003 | **stands** (on `gap003_injury` and the time-out case); **the P3 note is partly right** | The transfer is supported: 13.2.1 "there is an accepted offensive receiving foul", 17.2.2 "the fouled player gains possession". The 8.1 reading (8.1.3) is weak against the specific 13.2.1. But "9.4 gives one" is shaky: 9.1 "counting from one (1)" and 17.2.2 "the stall count can not be started" ground it better. 9.5.2 still applies literally after a transfer, and nothing ranks it against 9.4. Counter to the gap itself: 9.6.1 "resumes" presupposes a count. Quotations match; 7.5.1 has a fair ellipsis that drops "at that location". |

**Consequence for review:** under one reading, the GAP-007 P3 note derives a transfer from the
13.2 (b) "accepted" reading. The refuter argues that 13.4.1 keeps possession with the thrower. If
the reviewer agrees, the 9.4 result in `gap007_accepted_P3` comes from the encoding (13.2 (b) firing
on an accepted fast-count claim) and is not a reading of the text.
