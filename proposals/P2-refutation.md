# P2 (StallCount port): refutation pass

Fresh gap-refuter, which saw only `refs/` and `GAPS.md`. It covered the entries changed in P2:
GAP-001 to GAP-010 and GAP-012. These verdicts are **not applied**. Under D6, any reclassification also needs
rules-reviewer APPROVE.

**Quotations:** all quotations in the 11 entries match the PDF word for word. Shortened
quotes (9.4, 7.5.1, 20.1, Def. "Stoppage of play") are marked with "..." or truncated
without changing their meaning.

| Gap | Verdict | Strongest counter-argument (summary; quotes verified by the refuter) |
|---|---|---|
| GAP-006 | **stands** | 19.3.1 "Substitute players take on the full state (location, possession, stall count etc)" vs 20.3.6 "if the marker has been switched, the stall count restarts at “Stalling one (1)”". The substitute is plainly a different player. The scopes cross (any role vs any cause), so "every layer" is textually sound. |
| GAP-010 | **stands** (moderate) | 9.5.5.2 covers any "violation called related to The Check" (no "accepted"), so it is narrower than 9.5.2. But it sits under 9.5.5 "However:", and 9.6 lists only "9.5.2, 9.5.5, or 20.3.6". Side note: in the P2 path, a receiving foul by the marker at "seven" is barely plausible under 17.2.1. |
| GAP-007 | **weakened at the P2 witness** | The P2 path has the fast-count claim contested and then no agreement. This is the case 15.10 settles ("a contested stall-out (9.5.3)", i.e. eight); 1.12 settles only possession. Better witness: the defence accepts the fast-count claim (9.5.1, one), disputed against 9.5.3. |
| GAP-012 | **weakened at the P2 witness** | P2 injures a receiver, but 20.3 says "After the pull only a thrower with possession of the disc may call a time-out", so 20.3.6 is out of reach and only 9.5.5 applies. The ambiguity survives only for an injured thrower. |
| GAP-003 | **stands; P2 witness weakened** | In the witness, the marker claims a receiving foul (15.4 "Only the player fouled may claim a foul"). Acceptance makes it an offensive receiving foul, a turnover with stoppage (13.2.1, 17.2.2), so 9.4 (new marker: one) applies, not 9.5.2. Better witnesses: a time-out with no number uttered (20.3.6), or a false start (7.5.1). |
| GAP-008 | **stands** | (a) 18.1.3 "resume the stall count" presupposes a running count, and 18.1.4.2 treats a missing count separately; but this is not stated. (b) No counter: "one" minus one is zero, and 9.1 counts "from one (1)". |
| GAP-009 | **stands**; dead-play part weak | The attempt could be read as an offensive breach, so 9.5.2 (max nine) applies, but no text says so. For `gap009_dead`: 20.4 applies only "while play is live", so the attempt plausibly has no effect. Weak at best. |
| GAP-005 | **stands** (weak) | 15.2 "Infractions do not stop play" and 9.5 apply only "After a stoppage in play", so after a retracted travel the count continues. This leaves 15.11 "as if an accepted breach" with nothing to do for infractions, as the entry says. |
| GAP-002 | **stands** (weak); omitted counter | 9.4: a marker who "moves beyond the appropriate three (3) metre radius" restarts at one. Following the disc almost always leaves the radius; only a short pass with the marker inside both radii escapes. The entry should cite this. |
| GAP-001 | **stands** (observation) | In the P2 path, `markerLeaves` already triggers 9.4. Under `full`, the frame's "count unchanged" differs from the reviewer's "uttered numbers count" reading (18.1.3 "number last fully uttered"; 13.2.2). |
| GAP-004 | **stands** (weak observation) | "After all other calls" in 9.5.5 may mean calls not covered by 9.5.1–9.5.4. A retracted pick resumes "as if an accepted breach" (15.11), so 9.5.1 applies. A marker calling a pick (18.3.1) is odd but possible. |

**Related candidates suggested by the refuter (not logged as gaps):**
1. 13.2.1/17.2.2 vs 9.5.2 vs 9.4: after an accepted offensive receiving foul (turnover with
   stoppage), 9.5.2 says "maximum nine" while 9.4 (new marker) says one. Surfaced by the
   GAP-003 P2 witness.
2. GAP-012 / GAP-013 scope: 20.3 limits time-outs after the pull to "a thrower with
   possession", which bears on charging an injured non-thrower.
