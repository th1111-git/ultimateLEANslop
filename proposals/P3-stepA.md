# P3 Step A: Possession (proposal, no Lean), revision 2

Revision 2 applies rules-reviewer round 1 and the arbiter's DEC-004 and DEC-005. Summary:

| # | Change | Where |
|---|---|---|
| A | DEC-004: new disc state `awarded (pull)`. `transfer` maps `held p ↦ awarded p`; `r_13_1_2` and `r_1_12_disc` keep `held`; `pickUp` accepts `awarded`; `throwerTeam current = none` on `awarded`. P1 touch: `Calls.DiscView.awarded`; P1 and P2 verdicts are re-run. B7 is provisional (DEC-004). | §0, §2, §3, §4, §5, §7 |
| B | DEC-005: 13.4.2 → Calls `r_13_4_2`; 13.4.3 → Possession `r_13_4_3_afterContest` / `_afterPass` (both orders). `PCall.stallOutStands` never blocks `r_1_12_disc`; the 13.4.3 / 13.3 clash is candidate B23 (provisional). COVERAGE plan updated. | §1, §2, §3, §4, §7, §8 |
| 1 | E-P3-2 gains reading (a0): the stall-out transfers at `utter` when "ten" starts while the disc is held. `utter` joins the alphabet; `pcall` keeps (a0), (a) and (b) consistent on one path. | §0.2, §1.2, §3, §4 |
| 2 | 13.12: both readings of "accepted turnover" (explicit acceptance only, or an uncalled 13.1 turnover counts too). New field `uncalledTurnover`, constructor `r_13_12_uncalled`; B17 revised. | §1.2, §2, §3, §4 |
| 3 | T-S2: StallCount's `fact_callMade` is guarded by `¬(turnoverEvent e ∧ i.2.turnover)`; `stall_P2inputs_unchanged` covers both constructors. | §7.2 |
| 4 | Reading (b) and "the turnover stands": expressible (`stallOutStands`); the meaning shift is candidate B22. | §2 |
| 5 | B1: determinism for an interception in dead play holds only because of the types, and is not a result. | §2, §6.2 |
| n | §6.3: `r_13_2_1` over `r_8_1` keeps SpecificText only with the quoted 13.2 head; the other inclusions over `r_8_1` are SpecificEncoding. | §6.3 |

Scope (PLAN.md §2.3 "Possession", §6 row P3): 12.1–12.3, 13.1, 13.2, 13.5, 13.6, 13.12, 8.1.2,
8.1.4, 8.3–8.5; Definitions "Possession of the disc", "Thrower", "Throw" (and, as needed by those
clauses, "Catch", "Interception", "Turnover", "Pre-stall"). Possession is the first tier-3 stage
(PLAN §2.2): it reads Calls' `CallOutcome` (tier 1) and the pre-state of every module, and passes
a turnover signal to StallCount. It replaces the P3-owned facts of the P2 stand-in
(`P2Harness.lean`, `EnvSlice`), and it is re-checked against P1 and P2 (§7).

All quotations were checked against a fresh `pdftotext -layout` extraction of
`refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`. Every rule number cited exists in that file.

**No QUESTIONS.md entry.** Every choice is settled by a standing answer, by D1–D4 (§0), or by
DEC-004 / DEC-005. E-P3-2 applies D1 then D4 in the way DEC-002 did; it is put to the reviewer. If
the reviewer disputes it, it goes to the arbiter, and the gaps that depend on it become
provisional (D5).

---

## 0. Standing answers applied, and encoding choices

### 0.1 Standing answers

| Item | Rule | Effect here |
|---|---|---|
| Last non-disputed thrower | Q3 | `ThrowerRef = current \| previous`. Possession keeps the **team** of the last and the previous thrower (`lastThrower`, `prevThrower : Option Team`). It applies Calls' `returnToLastNonDisputed t` directive. If the referenced thrower does not exist, no clause applies (candidate B9). |
| Roles, not players | Q13 | "That player becomes the thrower" (12.2) means the catcher's team is in possession and holds the disc. "The interceptor", "the fouled player" and "the same player" (13.5, 13.6) are an event parameter `pickUp (designated : Bool)` (E-P3-5). |
| Zones relative to the offence | Q6 | Possession ignores the `Zone` of `discDown z`. Swapping the offence relabels zones; that is P4's job (`Zone.ofAbs_other`). |
| Time limits are inputs | Q8 | 8.5.1's 10 s / 20 s limits are **not** events. A breach of 8.5 / 8.5.1 is the warning giver's judgment, carried by `delayWarning` (§1.3, E-P3-6). |
| Catch and possession are two states | Q10 | `caught` sits between `inAir` and `held` in the disc state. |
| Unknowing continuation | Q17 (a) | A new event `unknowingContinuation`, used only by 13.12. |
| Acceptance is explicit; contest/resolution | Q4, QP1-1 | Possession reacts to `CallOutcome.resolved … accepted …`. A contest has no possession effect except under 13.4.3 (DEC-005). `respond contest` is in the alphabet because `r_13_4_3_afterPass` fires on it (§3.6, deviation accepted in round 2); elsewhere it is the named class QP3-contest. |
| Ordinary physical events | QP1-5 | Physical events with no possession change in the current situation form named situational-frame classes (§5.4). They are listed, never gaps. |
| DEC-001 | DECISIONS.md | The disc state keeps the pull flag on `held`, `caught` and `onGround`. The view projection gives exactly P1's `DiscView`. 13.1.1.1 ("a receiver catches **a pass**") gets both readings of the pull (`r_13_1_1_1` R1 = pass only; `r_13_1_1_1_pull` R2), provisional (D5, DEC-001). |
| DEC-002 | DECISIONS.md | 13.2.1 "offensive receiving foul": the offender's side is computed under both readings. R2 uses the caller side from `resolved` (current offence); R1 uses StallCount's snapshot `offenceAtCall`, which Possession reads from StallCount's pre-state, so no new field is added. Witnesses that exist only through R1 are provisional (D5, DEC-002). |
| DEC-004 | DECISIONS.md | After a transfer, a held disc becomes `awarded (pull)`: possession has passed to the team, but no player of it has yet picked up the disc or been given it. Only `pickUp` leaves this state. Gaps whose witness passes through `awarded` are provisional (D5, DEC-004). |
| DEC-005 | DECISIONS.md | 13.4.2 belongs to Calls (`r_13_4_2`, a P1 touch made in P3). 13.4.3 belongs to Possession, with both orders of contest and pass encoded (D1). `PCall.stallOutStands` records "the turnover stands" and is never a guard. The 13.4.3 / 13.3 clash is candidate B23 (provisional, D5, DEC-004 / DEC-005). |
| DEFERRED-001 | DECISIONS.md | There is still no StartOfPlay (P5). The P3 harness has two stand-in starts (§3.7). Every P3 failure stays a **candidate** (D7) until P5 provides the global `start`. |
| DEFERRED-002 | DECISIONS.md | Revisited at P3 (§7.4): the anchors are re-run on the P3 harness. The universal kernel proofs stay deferred to P10 unless the Step B budget allows them (D8). |
| Provisional remedies | PLAN §6 | Directive-less resolutions (no possession consequence stated outside 17/18) are a named class, **provisional until P7**. 13.2.1 is provisional until P7 (17.2.2, 17.4.1 and 17.1.1 decide what counts as a receiving foul). |

### 0.2 Encoding choices put to the reviewer (no DEC entry unless disputed)

- **E-P3-1. Possession owns the disc state and the team in possession.** It owns `offence`, the
  full disc state (including `notInPlay` and the pull in flight) and "the offence touched the
  pull". PLAN §2.3 lists "pull touched by offence" under StartOfPlay. 13.1.4, owned by
  Possession, reads that fact, and a catch of the pull (Possession's event) sets it. Under D4 (a)
  (one owner per field), the field goes to Possession. P5 will send "offence touched the pull"
  (7.8, a contact with no catch) to Possession as a tier-2 signal, rather than writing the field
  itself.

- **E-P3-2. When does a 13.2 turnover transfer possession? Three readings (D1), with a
  snapshot to keep each path consistent (D4).**
  - **Reading (a0), at the act, for the stall-out only.** 13.2.2: the turnover occurs when "the
    thrower has not released the pass before the marker first starts to say the word “ten”".
    That act is a model event: `utter` taken while the count is at nine (StallCount's `r_9_1`
    takes the count to `uttered 10`). `r_13_2_2_atTen` transfers on that `utter` when the disc is
    `held`, and sets `pcall := atTen`. `utter` therefore joins Possession's alphabet. The same
    `utter` also gets `r_13_2_2_notAtUtter`, which encodes readings (a) and (b) on that event: no
    transfer yet, slice unchanged. It is a named reading clause, so it is not a frame. The
    `utter` event models a number being said, from its start; P2 made the same choice for
    9.6.1's "fully uttered". This is noted, not changed.
  - **Reading (a), at the call.** 13.2 says the turnover "occurs when: … the thrower has not
    released the pass before the marker first starts to say “ten” …" (13.2.2), and likewise for
    13.2.3–13.2.7. 8.1 adds that no turnover is possible in dead play, and play is dead once the
    call has stopped it. For 13.2.3–13.2.7 no model event represents the act itself, so the call,
    the act's immediate report (13.3 "must make the appropriate call immediately"), is the first
    event at which the transfer can occur. For the stall-out the act does have an event (the
    "ten" `utter`, reading a0); reading (a) is the alternative that the turnover takes effect at
    the call even so.
  - **Reading (b), at acceptance.** 13.12 speaks of "an accepted turnover"; 13.2.1 is defined
    by acceptance; 9.5 resumes the count "after an accepted breach"; and P2's stand-in contract
    put the swap at the resolution.
  - Both readings are encoded as overlapping clauses. On the call, `r_13_2_2` … `r_13_2_7`
    (reading a: transfer now) and `r_13_2_deferred` (reading b: record only) both fire.
  - So that a path does not mix readings, the snapshot `pcall` records which reading was taken:
    - `atTen`: (a0) has transferred;
    - `called13_2 (stallOut : Bool) (effected : Bool)`: the call was made; `effected = true`
      means (a) or (a0) has transferred;
    - `stallOutIncomplete (effected)`: the stalled thrower's pass after the call was incomplete
      (DEC-005, for `r_13_4_3_afterPass`);
    - `stallOutStands`: 13.4.3 has applied.

    On a stall-out call with `pcall = atTen`, neither `r_13_2_2` nor `r_13_2_deferred` fires.
    `fact_callMade` sets `pcall := called13_2 true true`, so the transfer is never repeated.
    (a0) can only fire at the `utter` that starts "ten", and that `utter` comes before any
    stall-out call; on the path where `r_13_2_2_notAtUtter` was taken, the call then takes
    (a) or (b) as usual. `r_13_2_accepted` transfers only if `effected = false`.
  - D4: (a) one owner, Possession; (b) the least state that keeps each path consistent: a single
    field `pcall` that also carries the receiving-foul snapshot and DEC-005's
    `stallOutStands`, 10 values in all; (c) the call type and the `utter` are the literal
    records of the act.
  - Turnovers under 13.1 have no reading (b) in the text, which never says they are "accepted".
    They happen on the physical event, and a 13.1-kind call only reports them (E-P3-3).

- **E-P3-3. 13.1 turnovers happen on the physical event; 8.1 is its own clause.**
  - 13.1.1–13.1.4 fire on `discDown`, `possessionEstablished` (disc caught by the defence) and
    `discOut`, and are guarded only by their own text.
  - 8.1 "Play is “dead”, and no turnover is possible" is the constructor `r_8_1`. In dead play it
    fires on the same events with the same physical effect but **without** the transfer.
  - The overlap is reported (B1, B2). Putting `live` into the 13.1 guards would choose 8.1 over
    13.1 inside Core, which CLAUDE.md forbids. Layers resolve the overlap where the text allows
    (§6.3).
  - 8.1 cannot be expressed for an interception in dead play. The types have no "a defender
    holds the disc, the team in possession is unchanged" (B1).

- **E-P3-4. The disc after a transfer: decided by DEC-004 (D2 then D4).**
  - `transfer` maps `held p ↦ awarded p` and leaves every other disc state physical.
  - `r_13_1_2` (the interceptor's own possession) and `r_1_12_disc` ("returned to the last
    non-disputed thrower") put the disc in a player's hands, so they keep `held`.
  - `pickUp` (Def. "picked up, or is given to them") leaves `awarded`.
  - B7 stays a missing case, provisional (D5, DEC-004).

- **E-P3-5. `pickUp (designated : Bool)`**, a P1 touch like P2's E-1. `designated = true` means
  that the player whom 13.5.1 / 13.5.2 / 13.6 names picks up (or is given) the disc. Calls ignores
  the flag (lemma `calls_ignores_pickUpFlag`). Without the parameter, 13.5.2 / 13.6 could not be
  checked at all.

- **E-P3-6. `DelayKind` gains `retrieval` (8.5.2 "Delay of Game") and `preStall` (8.5.2 "using a
  pre-stall for breaches of 8.5.1").** These replace P2's stand-in event `warn85`. They are
  outside the Calls alphabet. "The defence may give a warning", so the event with an offensive
  giver is `Meaningless_Pos`.

- **E-P3-7. Possession keeps its own call snapshot `pcall`, as StallCount does (P2 E-2).**
  Calls' `SlotKind` merges a receiving foul into `foul`, and `respond` carries no kind.
  `fact_callMade` writes `pcall` on every `call` / `discuss` for which no 13.2 clause fires, so the
  snapshot is never stale. Its guard is the complement of the 13.2 guards. It is a `fact_`, not a
  rule, so this is not a precedence choice. At P7, `pcall`'s receiving part is re-targeted to
  Infractions' fine kind.

---

## 1. Clause list

Legend:
- **C** = Core constructor in `Play.Possession` (name given);
- **F** = `fact_`;
- **S** = type / constant / derived predicate;
- **J** = judgment (event parameter);
- **D(Pn)** = owned by phase n;
- **X** = excluded.

### 1.1 Section 12 (catch and possession)

| # | Rule | Paraphrase (checked against the PDF) | Class |
|---|---|---|---|
| 1 | 12.1 | A catch is a non-spinning disc trapped between at least two body parts; a catch can enable a player to establish possession. | **C `r_12_1`** (`catch c`: `inAir f` → `caught c f`); "trapped" is J (the event) |
| 2 | 12.1.1 | If the player fails to maintain the catch because of ground contact related to it, or catch-related contact with a team-mate or a legitimately positioned opponent, possession is deemed not to have occurred. | **C `r_12_1_1`** (`catchLost`: `caught c f` → `inAir f'`); the cause is J (P7 needs it for 17.3) |
| 3 | 12.2 | After establishing possession, that player becomes the thrower. | **C `r_12_2`** (`possessionEstablished`, catcher on the offence; includes Def. "Possession" first paragraph) |
| 4 | 12.3 | If offensive and defensive players catch simultaneously, the offence retains possession. | **C `r_12_3`** (`possessionEstablished` from `caught both`) |

### 1.2 Section 13 (turnovers, owned parts)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 5 | 13.1 (head) | A turnover that transfers possession from one team to the other occurs when 13.1.1–13.1.4. | S `Possession.transfer` (the shared effect: `offence := other` + entry into the after-turnover state, §3.4) |
| 6 | 13.1.1 | The disc contacts the ground while not in the possession of an offensive player ("down"). | **C `r_13_1_1`** (`discDown`, disc `inAir _` or `caught _ _`) |
| 7 | 13.1.1.1 | However, it is not "down" if a receiver catches a pass before the disc touches the ground and keeps the catch while the disc touches the ground. | **C `r_13_1_1_1`** (pass; DEC-001 R1), **C `r_13_1_1_1_pull`** (pull; R2, provisional DEC-001). Result: unchanged. Textual over `r_13_1_1` ("however") |
| 8 | 13.1.2 | A defensive player establishes possession of a pass ("interception"). | **C `r_13_1_2`** (`possessionEstablished` from `caught defence pass`; includes 12.2 and Def. "Interception") |
| 9 | 13.1.3 | The disc becomes out-of-bounds ("out"). | **C `r_13_1_3`** (new event `discOut`, disc `inAir _` or `onGround _`); 11.6 "becomes out-of-bounds" is J (P4 owns 11.x) |
| 10 | 13.1.4 | During the pull, the offence touches the disc before it hits the ground and then fails to establish possession ("dropped pull"). | **C `r_13_1_4`** (`discDown`, `inAir (pull true)`) |
| 11 | 13.2 (head) | A turnover that transfers possession and results in a stoppage occurs when 13.2.1–13.2.7. | stop: Calls `r_13_2_stop` (P1); transfer: C below |
| 12 | 13.2.1 | An accepted offensive receiving foul. | **C `r_13_2_1`** (resolution `accepted`, `pcall = receiving`, breach side offence under DEC-002's two readings); provisional P7 |
| 13 | 13.2.2 | The thrower has not released the pass before the marker first starts to say "ten" ("stall-out"). | **C `r_13_2_2_atTen`** (reading a0, on `utter` with the count at nine and the disc `held`), **C `r_13_2_2_notAtUtter`** (readings a/b on that `utter`: unchanged), **C `r_13_2_2`** (reading a, at the call), **C `r_13_2_deferred`** (reading b, call part), **C `r_13_2_accepted`** (reading b, acceptance). Call guard: (StallCount pre-state count = `uttered 10` and disc `held`, or `lastThrowLate`) and `pcall ≠ atTen` |
| 13a | 13.4.2 | If the thrower made a completed pass, they can contest a stall-out if they believe it was not one, or that there was a fast count just before it. | DEC-005: **Calls `r_13_4_2`** (P1 touch; `respond contest`; guard: the slot is a stall-out and the view bit `completedPass`; same effect as `r_13_3_contest`). The belief is J (the contest itself) |
| 13b | 13.4.3 | If the thrower contests a stall-out but also attempts a pass, and the pass is incomplete, the turnover stands and play restarts with a check. | DEC-005: **C `r_13_4_3_afterContest`** (incomplete-pass events while the view's `stallOutContested` holds), **C `r_13_4_3_afterPass`** (`respond contest` while `pcall = stallOutIncomplete _`). Path (a)/(a0): `offence` unchanged; path (b): `transfer`. Both set `checkRequired := true` and `pcall := stallOutStands` |
| 14 | 13.2.3 | The disc is intentionally transferred between offensive players without ever being completely untouched by both ("handover"). | **C `r_13_2_3`** (a) + `r_13_2_deferred` / `r_13_2_accepted` (b); "intentionally" J (the call type) |
| 15 | 13.2.4 | The thrower intentionally deflects a pass to themselves off another player ("deflection"). | **C `r_13_2_4`** (a) + (b) as above |
| 16 | 13.2.5 | Attempting a pass, the thrower catches the disc after release before another player touches it ("self-catch"). | **C `r_13_2_5`** (a) + (b) |
| 17 | 13.2.6 | An offensive player intentionally assists a team-mate's movement to catch a pass. | **C `r_13_2_6`** (a) + (b) |
| 18 | 13.2.7 | An offensive player uses equipment or an object to assist in catching a pass. | **C `r_13_2_7`** (a) + (b) |
| 19 | 13.5 | Any offensive player may establish possession after a turnover, except 13.5.1 / 13.5.2. | **C `r_13_5`** (`pickUp _` after a turnover); same result as `def_pickUp` |
| 20 | 13.5.1 | After an interception, the interceptor must maintain possession. | S `Slice.designated` (set by `r_13_1_2`) + S `breach_13_5` (no consequence stated, B14; transfers fall under 13.6) |
| 21 | 13.5.2 | After an accepted offensive receiving foul, the fouled player must establish possession. | S `Slice.designated` (set by `r_13_2_1`) + S `breach_13_5` (`pickUp false` while designated: no consequence stated, B14) |
| 22 | 13.6 | If the player in possession after a turnover, or after a grounded pull, intentionally drops or places the disc or transfers possession, they must re-establish possession and restart with a check. | **C `r_13_6_drop`** (`intentionalDrop _`), **C `r_13_6_transfer`** (`handover`), **C `r_13_6_pass`** (reading T1: the transfer is a pass, B10) |
| 23 | 13.12 | If, after an accepted turnover, play has continued unknowingly, play stops, the disc returns to the turnover location, players resume their positions at the time of the turnover, and play restarts with a check. | Two readings of "accepted turnover" (D1, B17). **C `r_13_12`** (reading R-acc: explicitly accepted; guard `acceptedTurnover`) and **C `r_13_12_uncalled`** (reading R-unc: an uncalled 13.1 turnover that nobody contested counts as accepted; guard `uncalledTurnover`). Both: event `unknowingContinuation`, `checkRequired := true`, both flags cleared. Location and positions: D(P4) |

### 1.3 Section 8 (owned parts)

| # | Rule | Paraphrase | Class |
|---|---|---|---|
| 24 | 8.1 (head) | Play is "dead", and no turnover is possible, in 8.1.1–8.1.4. | S `Play.dead` (unchanged) + **C `r_8_1`** ("no turnover is possible": the event's physical effect without the transfer, E-P3-3) |
| 25 | 8.1.2 | Dead when the disc must be carried to the pivot location after the pull or a turnover, until a pivot point is established. | S `dead_8_1_2` (now reads `Possession.pivotReq ≠ none`); **C `r_8_1_2_end`** (`pivotEstablished _`, reading (i): any pivot ends it), **C `r_8_1_2_wrongLocation`** (`pivotEstablished false`, reading (ii): not at the pivot location, unchanged); B20. Entry is part of `transfer` / `r_12_2` (pull caught) |
| 26 | 8.1.4 | Dead after the disc hits the ground until the appropriate team establishes possession. | S `dead_8_1_4` (now reads `Possession.disc = onGround _`) |
| 27 | 8.3 | The thrower may not transfer possession during dead play to another player. | S `breach_8_3` (decidable predicate on pre-state and event: completion, handover or 13.6 transfer while `dead`). No constructor: no consequence is stated except 13.6 and 10.7.1 (B12; A1's 8.3 clash) |
| 28 | 8.5 | After a turnover and after the pull, an offensive player must move at walking pace or faster to retrieve the disc and establish a pivot. | J of `delayWarning retrieval` (the breach judgment); the window `pivotReq ≠ none` guards `r_8_5_2_warning` |
| 29 | 8.5.1 | After a turnover, unless the disc went out-of-bounds, the thrower must establish a pivot within 10 s (central zone) / 20 s (end zone) of the disc coming to rest. | J of `delayWarning preStall` / `retrieval` (Q8; the zone and "did not become out-of-bounds" are the giver's judgment, P4 for the zone) |
| 30 | 8.5.1.1 | Central zone: 10 s. | J (as 29) |
| 31 | 8.5.1.2 | End zone: 20 s. | J (as 29) |
| 32 | 8.5.2 | On a breach of 8.5 / 8.5.1 the defence may give a warning ("Delay of Game", or a pre-stall for 8.5.1) or call a "Violation". | **C `r_8_5_2_warning`** (`delayWarning retrieval defence`, `pivotReq ≠ none`), **C `r_8_5_2_preStall`** (`delayWarning preStall defence`, `pivotReq = afterTurnover`). Violation: Calls (`call (violation delay)`), remedy D(P7) |
| — | 8.5.2.1 | (already mapped, StallCount `r_9_1` guard) | re-target only: `retrievalWarned` is now Possession's; "continues to breach" ends at the pivot (`r_8_1_2_end` clears it) |
| — | 8.1.3 | (already mapped) | re-target only: "any other stoppage" now includes `Possession.checkRequired` (13.6, 13.12); **C `r_8_1_3_checkIn`** clears it on Calls' `checkedIn` |

### 1.4 Definitions used as clauses

| # | Term | Text used | Class |
|---|---|---|---|
| 33 | Throw | "A disc in flight following any throwing motion, including after a fake attempt and an intentionally dropped disc, that results in loss of contact between the thrower and the disc. A pass is the equivalent of a throw." | **C `def_throw`** (`pass`, `intentionalDrop false`: `held p` → `inAir pass`). A fake that releases the disc is a `pass` (J) |
| 34 | Catch | "If a player initially catches a pass and then, prior to establishing possession, they do not maintain the catch …, that initial catch is deemed to have ended." | **C `def_catch_end`** (same result as `r_12_1_1`) |
| 35 | Possession of the disc | (1) catch kept "for more than one noticeable instant" and through ground contact → J (the `possessionEstablished` event). (2) "A player can also establish possession when a disc that has already hit the ground is picked up, or is given to them, after a turnover, pull, or stoppage." (3) "The team whose player is in possession or whose players may pick up the disc is considered the team in possession." | (1) inside `r_12_2` / `r_12_3` / `r_13_1_2`; (2) **C `def_pickUp`**; (3) S `Slice.offence` |
| 36 | Thrower | "The offensive player in possession of the disc, or the player who has just thrown the disc prior to when the result of the throw has been determined." | S `throwerTeam : ThrowerRef → Option Team` (derived, §3.4) |
| 37 | Interception | "When a player on the defensive team establishes possession of a throw by a player on the offensive team." | guard of `r_13_1_2` (excludes the pull, thrown by the defence) |
| 38 | Turnover | "Any event resulting in a change of the team in possession. A turnover is not considered a violation." | S `PosOut.turnover` (computed as `offence' ≠ offence`, on every constructor). Second sentence: P1 (`SlotKind.turnover` is not `isFV`) |
| 39 | Pre-stall | Warnings at 20, 10 and 5 s. | S `DelayKind.preStall` (one event per warning, B15) |

**Count:** 46 Possession constructors (plus Calls' `r_13_4_2`, DEC-005):
- `def_throw`, `r_12_1`, `r_12_1_1`, `def_catch_end`, `r_12_2`, `r_12_3`;
- `r_13_1_1`, `r_13_1_1_1`, `r_13_1_1_1_pull`, `r_13_1_2`, `r_13_1_3`, `r_13_1_4`, `r_8_1`;
- `r_13_2_1`, `r_13_2_2_atTen`, `r_13_2_2_notAtUtter`, `r_13_2_2` … `r_13_2_7` (6),
  `r_13_2_deferred`, `r_13_2_accepted`;
- `r_13_4_3_afterContest`, `r_13_4_3_afterPass`;
- `def_pickUp`, `r_13_5`;
- `r_13_6_drop`, `r_13_6_transfer`, `r_13_6_pass`, `r_13_12`, `r_13_12_uncalled`;
- `r_8_1_2_end`, `r_8_1_2_wrongLocation`, `r_8_1_3_checkIn`, `r_8_5_2_warning`, `r_8_5_2_preStall`;
- `fact_callMade`, `fact_turnoverAccepted`;
- directive clauses (§1.5): `r_1_12_disc`, `r_16_2_4_2_1_current`, `r_16_2_4_2_1_passer`,
  `r_16_2_4_1_stands`, `r_15_9_1_stands`, `r_16_3_stands`.

### 1.5 Shared clauses: the possession half of Calls' directives (†, owner Calls)

Calls already transcribes these clauses and outputs a `Directive`. Possession writes the team in
possession, which Calls cannot do.

| Calls clause(s) | Directive | Possession constructor | Effect |
|---|---|---|---|
| 1.12, 13.3 (unresolved), 15.9.2 | `returnToLastNonDisputed t` | `r_1_12_disc` | `offence := throwerTeam t`, `disc := held _`; if the team changes, Def. "Turnover" (§3.4); `throwerTeam t = none` → no clause (B9) |
| 16.2.4.2.1 | `returnToThrower` | `r_16_2_4_2_1_current` / `r_16_2_4_2_1_passer` | two readings of "the thrower" (B8) |
| 16.2.4.1 (`playOn`) | `playStands` | `r_16_2_4_1_stands` | "the play stands": unchanged (`pcall := none`) |
| 15.9.1 | `playStands` | `r_15_9_1_stands` | "any subsequent play stands": unchanged |
| 16.3.1 / 16.3.2 | `goalStands` / `playStands` | `r_16_3_stands` | "the play stands": unchanged |

### 1.6 PDF hits for possession terms outside P3's clauses (why excluded or left for later)

A grep of the extraction for possess / turnover / thrower / throw / catch / intercept / pick /
dead / live hits these clauses outside §1.1–1.5:

| Clause(s) | Term | Owner / reason |
|---|---|---|
| 1.12.2 | "occurred in a play" | P1 (`respond (cannotAgree t)`) |
| 2.7 | "thrower in possession may call 'Violation'" | P7 (caller entitlement; reads Possession's `held`) |
| 6.1.1 | "throw the initial pull" | P5 / P9 (input) |
| 7.1, 7.5.1, 7.8, 7.10–7.12 | pull, "thrower must establish a pivot" | P5 (pull) / P4 (pivot location). 7.8 duplicates 13.1.4 for the turnover (B4) |
| 8.1.5 | "move during dead play" | stays UNMAPPED → P4 (positions; "unless specified otherwise" = 7.3, 10.2.3) |
| 8.4, 8.4.1 | stopping a rolling disc; pivot at the contact location | stay UNMAPPED → P4. No possession effect (the defence stopping the disc does not establish possession); the effect is on "where the disc stops" (Def.) and the pivot location |
| 8.5.3 | defence obstructs taking possession | stays UNMAPPED → P7 (a violation) |
| 8.5.4 | midpoint of pivot locations | P4 |
| 9.1–9.3.1, 9.5.5 | thrower, stall count | P2 (done) |
| 10.1, 10.2.x, 10.6.1, 10.7.5 | "pass is thrown", "thrower has the disc", "possession reverts back to the thrower" | P1 (10.x) / P7 (10.7.5 remedy, which will be one more Possession directive) |
| 11.3.2, 11.3.3, 11.4, 11.4.2, 11.5, 11.6, 11.9 | caught disc in/out of bounds, thrower out of bounds | P4. `discOut` is introduced here for 13.1.3; 11.4 "no catch is deemed to have occurred" is P4 |
| 12.10 | assist / equipment to contact the disc | P7 (for the defence a violation; for the offence it overlaps 13.2.6 / 13.2.7, noted for P7) |
| 13.3 | call, contest, last non-disputed thrower | P1 (possession half: `r_1_12_disc`) |
| 13.4.1 | "still has possession" | P2 (done). 13.4.2 and 13.4.3 are now in §1.2 (DEC-005) |
| 13.7–13.11 | turnover location, pivot | P4 |
| 14.1–14.4 | "catches a legal pass", "player in possession" | P4 |
| 15.5, 15.9.1/2 | thrower may claim; "gains or retains possession" | P1 / P7 |
| 16.1–16.2.4 | "no turnover is possible", "possession has been established" | P1 (16.1's "no turnover is possible" is read by B1's layer analysis, §6.3) |
| 17.2.2, 17.3.1, 17.5.x, 17.6.1.x, 17.7, 17.9.1 | possession consequences of fouls | P7 (remedies) |
| 18.1.1.x, 18.1.2.1, 18.1.5, 18.2.x, 18.3 | thrower, completed / incomplete pass | P7 |
| 19.1.4, 19.1.6, 19.2.2, 19.2.3.1, 19.3.1 | "retains possession", "completion or turnover stands" | P6. 19.1.4 needs `discDown` from `held` (a drop that is not a throw), which P3 does not introduce (B19) |
| 20.3, 20.3.3, 20.4 | "thrower with possession", stall-out | P6 |

---

## 2. Flagged ambiguities and candidates

None is a gap (D7: there is no global `start` before P5). "Types?" says whether the proposed
types can express every reading.

| ID | Rules | Classification | Situation | Types? |
|---|---|---|---|---|
| **B1** | 8.1 vs 13.1.1 / 13.1.3 (13.8, 16.1) | contradiction (candidate) | A disc that is down rolls out of bounds. 13.1.3 makes it a second turnover; 8.1 / 8.1.4 say no turnover is possible. 13.8 ("touched an out-of-bounds area after the turnover occurred") assumes there is no second turnover, but it ranks nothing. Also: a pass thrown in dead play (A14) that comes down. | yes (`r_8_1` vs `r_13_1_x`). **Not expressible** for an interception in dead play: there is no state "a defender holds the disc, the offence is unchanged", so only `r_13_1_2` fires. **There, determinism holds only because of the types and must not be read as a result.** Step B states this next to every determinism verdict that covers the case (lemma `interception_dead_typeOnly`: `r_8_1` has no interception case, so no overlap can arise) |
| **B2** | 8.1 vs 13.2.1, 13.2 reading (b), 1.12 / 16.2.4.2.1 returns (Def. "Turnover") | contradiction (candidate) | These transfers happen at a resolution, and play is always dead then (stopped by the call). 8.1: "no turnover is possible". SpecificText candidate: each of these guards lies inside "dead". | yes |
| **B3** | 13.2 / 13.2.2–13.2.7, 13.12, 9.5, 8.1 | ambiguous wording, D1 (E-P3-2), provisional if the arbiter logs it | The transfer happens at the act (a0: the `utter` that starts "ten", stall-out only), at the call (a), or at the acceptance (b). This gives two results on the "ten" `utter` and two on every 13.2 call. Under (a0) and (a), S6 / R1 show up as 9.4 at that event being overwritten by 9.5 at the resolution (an overwrite across events, reported so it is not hidden). Under (b) they are an overlap at one event. | yes (`pcall`) |
| **B21** | 13.2.2, 9.1, 9.4 | contradiction (candidate; only under reading a0) | On the `utter` that starts "ten", StallCount's `r_9_1` takes the count to "ten" while Possession's turnover signal makes `r_9_4_turnover` restart it at one for the new marker. Two count results on one event. | yes |
| **B22** | 13.4.3, 13.2.2, E-P3-2 (b) | ambiguous wording (candidate; provisional DEC-005) | 13.4.3 "the turnover stands" presupposes a turnover that has already happened. Under reading (b) no transfer has happened yet (the stall-out is contested, not accepted), so `r_13_4_3_*` must perform it: "stands" becomes "takes effect". This is expressible (`transfer` + `pcall := stallOutStands`; a later `r_13_2_accepted` cannot repeat it, since `pcall ≠ called13_2 _ false`), but the meaning of "stands" differs between readings. | yes |
| **B22a** | 13.4.3, DEC-004, E-P3-2 (a0)/(a) | **limitation of the types, not a finding** | On paths (a0)/(a) the stalled thrower's disc becomes `awarded` at the transfer, and `pass` requires `held`. So 13.4.3's "contests a stall-out but also attempts a pass" is expressible on those paths only if the pass was released before the transfer (`lastThrowLate`, the late-release pass already in the air). A pass attempted after the call cannot be modelled there. The Step B report must state this and must not present the absence of `r_13_4_3_*` firings on those paths as a gap. | partly (only via `lastThrowLate`) |
| **B24** | 13.2.2, 13.1.2, E-P3-2 (a), DEC-004 | ambiguous wording (candidate; only under reading a; provisional DEC-004) | Under reading (a), a late pass still in the air when the stall-out call transfers possession is caught by a receiver of the stalled team. That team is now the defence, so `r_13_1_2` (interception) fires and gives possession back to it. This follows from the reading, not from any rule addressing the case; the witness `w_B24_lateCatch` makes it visible. | yes |
| **B23** | 13.4.3 vs 13.3, 1.12 | contradiction (candidate; provisional DEC-004 / DEC-005) | After 13.4.3 ("the turnover stands"), the contest goes on to `cannotAgree`. 13.3 / 1.12 return the disc to the last non-disputed thrower, which can reverse the turnover. `stallOutStands` never blocks `r_1_12_disc` (that would be a precedence choice in Core). The predicate `clash_13_4_3_13_3` and a reachable witness make the reversal visible. | yes |
| **B4** | 13.1.1, 13.1.3 vs 7.8, 13.1.4, 7.10–7.12 | contradiction (candidate, provisional P5) | An **untouched** pull lands in bounds (13.1.1 "the disc contacts the ground while it is not in the possession of an offensive player") or goes out (13.1.3). Literally this is a turnover to the pulling team. 7.8 / 13.1.4 name only the touched pull; 7.10–7.12 give the receiving team the pivot. From `start₃air`, no Core clause keeps the disc with the receiving team. | yes |
| **B5** | 13.1.1.1, Def. "Pull", DEC-001 | ambiguous wording, provisional (DEC-001) | A pull caught by the offence, still trapped when the disc touches the ground. R1 (the pull is not "a pass"): down (13.1.1). R2: not down. | yes |
| **B6** | 8.1.2 ("must be carried") after an interception, or after a pick-up at the spot | ambiguous wording, **partly provisional P4** | I1 (literal "after the pull or a turnover"): dead until the pivot. I2: only when carrying is needed. Under I2 the interceptor may pass at once (18.2.1.1) and the marker may count. P3 encodes I1; I2 needs P4's location ("is the holder at the pivot location?") and is added in P4 as an overlapping clause. | not in P3 (needs P4's location) |
| **B7** | 13.2 / 13.2.1 vs Def. "Possession of the disc" | missing case (observation) | After a called transfer, the disc is still with the team that lost it. No act gives it to the new offence ("given to them" is never sequenced). DEC-004: the disc becomes `awarded` and only `pickUp` leaves it. Missing case, **provisional (D5, DEC-004)**. | yes (`awarded`) |
| **B8** | 16.2.4.2.1, Def. "Thrower" | ambiguous wording, D1 | "Returned to the thrower" after possession is established. Def. "Thrower": the current holder (result determined), so after an interception the disc stays with the interceptor. Alternatively, the thrower of the pass. | yes (`_current` / `_passer`) |
| **B9** | 1.12, 13.3, 15.9.2, Def. "Thrower", 7.1 | missing case + ambiguous | (i) "current" thrower while the disc is on the ground after the result is determined: there is none. (ii) "previous" thrower right after the pull: the puller. Def. "Thrower" includes "the player who has just thrown the disc", and 7.1 calls the pull "a throw by the defence", so returning gives the disc to the defence. | yes (`Option Team`) |
| **B10** | 13.6, Def. "Throw", 13.1.1, 13.2.3 | ambiguous wording | 13.6's "the player in possession after a turnover" has no end. In live play (after the pivot), an intentional drop is also a throw (Def.) that comes down (13.1.1), and a handover is also 13.2.3. Reading T1: "transfers possession" includes a pass, so 13.6 fires on the first pass after every turnover. | yes (`r_13_6_pass` vs `def_throw`; `r_13_6_drop` vs `def_throw`) |
| **B11** | 13.2.2, 8.5.2.1, 9.1 | missing case | The marker reaches "ten" under 8.5.2.1 while nobody holds the disc. 13.2.2 needs "the thrower has not released the pass", but there is no thrower, so there is no stall-out (no Possession clause). This makes the "noted while reading" 8.5.2.1 / 13.2.2 item and P2's S5 checkable. | yes |
| **B12** | 8.3, 16.1, 16.2.1, 10.7.1 (A1, A14) | missing case | A completion, handover or transfer in dead play: 8.3 forbids it, but only 13.6 (after a turnover or grounded pull) and 10.7.1 (a check violation, P7) give a consequence. A1's clash: 16.1 stops play at the call, 16.2.1 lets the thrower pass, and the completion is a `breach_8_3`. P3 provides the harness witness for A1 (`w_A1_breach83`). | yes (`breach_8_3`) |
| **B13** | 12.3, Def. "Possession", 7.7 | observation | 12.3 "retains possession" at a simultaneous catch, before any possession is established; and a simultaneous catch of the pull (7.7, P5). | yes |
| **B14** | 13.5.1, 13.5.2, 13.6 | missing case | A non-designated player picks up (`pickUp false` while `designated`): no consequence is stated. | yes (`breach_13_5`) |
| **B15** | 8.5.2, Def. "Pre-stall" | ambiguous wording (weak) | The pre-stall is "warnings at twenty, ten and five seconds", given **before** the 8.5.1 limit, but 8.5.2 allows it "for breaches of 8.5.1". It is also unclear which pre-stall warning counts as "a warning" for 8.5.2.1. | partly (no clock, Q8: one event per warning; the order relative to the limit is not expressible) |
| **B16** | 8.5, 8.5.1, 8.5.2 | observation | After the pull only 8.5 applies (8.5.1 says "after a turnover"), so a pre-stall after the pull is not provided for. `r_8_5_2_preStall` requires `afterTurnover`; a pre-stall after the pull has no clause. | yes |
| **B17** | 13.12, 13.1, 13.3 | ambiguous wording, D1 | "After an accepted turnover". 13.1 turnovers need no call or acceptance. R-acc: only a turnover call resolved `accepted` counts (`acceptedTurnover`, `r_13_12`). R-unc: a 13.1 turnover that happened and was never called or contested also counts (`uncalledTurnover`, set by the 13.1 clauses; `r_13_12_uncalled`). This covers the case of an unnoticed `discOut` followed by continued play. Where only R-unc's flag is set, only `r_13_12_uncalled` fires, so under R-acc that input has no result. The split is visible by clause name, as with DEC-001's A5. The play inside the continuation is one abstract event (Q17). | partly (the play inside the continuation is abstracted) |
| **B18** | Def. "Turnover", 9.4, 9.5.x, 8.1.2 (P2: S6, R1) | contradiction (candidate) | **Decides S6 and R1 for P3.** Every change of team in possession is a turnover (Def.), including returns to the other team (1.12, 16.2.4.2.1) and 13.2.1. Possession's turnover signal makes StallCount's 9.4 (new marker: one) fire alongside 9.5.x at the same resolution (R1: 13.2.1 → 9.5.2 "maximum nine" vs 9.4 "one"). The same event also triggers 8.1.2 (pivot required after a return). | yes |
| **B19** | 13.1.1, 19.1.4, Def. "Throw" | deferred (P6) | The holder loses the disc without a throwing motion (a fumble that is not a throw). 13.1.1 makes it a down; 19.1.4 keeps possession for an injured player. P3 does not introduce `discDown` from `held` (Assume); P6 adds it together with 19.1.4. | yes (later) |
| **B20** | 8.1.2, 18.2.4.1 (P2: S11) | ambiguous wording, D1 | "until a pivot point is established": any pivot point (i), or one at the pivot location (ii). `pivotEstablished false` gets both. This closes P2's D2 coverage finding for `pivotEstablished false`; StallCount's S11 (paused count) is unchanged. | yes |

Carried candidates whose status P3 changes:
- **A1** (P1): the 8.3 half now has a witness on the P3 harness (B12). It stays ambiguous
  wording (candidate) until P5.
- **A14**: a pass while stopped. `def_throw` fires (physical); `breach_8_3` at the completion.
  Calls still has no clause, so the class remains.
- **S5 / "noted while reading"**: becomes B11.
- **S6, R1**: become B18 (and B3's overwrite case).
- **S11**: coverage part closed (B20).
- **S13**: `pivotAfterTurnover` becomes a real Possession fact.
- **`w_inv_after16242`** (P1 realism caveat): `discDown` from `caught defence` is now 13.1.1, a
  turnover. The P1 observation is re-classified on the P3 harness.

---

## 3. Types

### 3.1 Slice `Possession.Slice`

```
inductive Flight   | pass | pull (touchedByOffence : Bool)                       -- 3
inductive Catcher  | offence | defence | both                                     -- 3 (12.3)
inductive DiscState
  | notInPlay                      -- 8.1.1 (P5 drives it; Possession owns it, E-P3-1)
  | held (pull : Bool)             -- DEC-001: last throw was the pull
  | inAir (f : Flight)
  | caught (by_ : Catcher) (f : Flight)
  | onGround (pull : Bool)
  | awarded (pull : Bool)          -- DEC-004: possession passed to the team, disc not yet picked up / given
                                                                                 -- 1+2+3+9+2+2 = 19
inductive PivotReq | none | afterPull | afterTurnover                            -- 8.1.2, 9.3.1
inductive PCall                                                                  -- E-P3-2, E-P3-7, DEC-005
  | none | receiving | atTen
  | called13_2 (stallOut : Bool) (effected : Bool)
  | stallOutIncomplete (effected : Bool)
  | stallOutStands                                                               -- 10

structure Slice where
  offence           : Team          -- Def. "Possession" (team in possession), 13.1/13.2
  disc              : DiscState
  lastThrower       : Option Team   -- Def. "Thrower", Q3
  prevThrower       : Option Team   -- Q3
  lastThrowLate     : Bool          -- 13.2.2: last pass released after "ten" began
  firstPossessor    : Bool          -- 13.6: holder is "the player in possession after a turnover / grounded pull"
  pivotReq          : PivotReq      -- 8.1.2
  pivotAfterTurnover: Bool          -- 9.3.1 second disjunct (P2 view)
  retrievalWarned   : Bool          -- 8.5.2 / 8.5.2.1 (P2 view)
  designated        : Bool          -- 13.5.1, 13.5.2, 13.6
  checkRequired     : Bool          -- 13.6, 13.12 ("restart with a check")
  acceptedTurnover  : Bool          -- 13.12 reading R-acc
  uncalledTurnover  : Bool          -- 13.12 reading R-unc (a 13.1 turnover not yet called)
  pcall             : PCall
```

- Raw size: 2 · 19 · 3 · 3 · 2 · 2 · 3 · 2 · 2 · 2 · 2 · 2 · 2 · 10 = **2,626,560**. The
  increase over revision 0 (470,016) comes from DEC-004 (`awarded`), DEC-005 and reading (a0)
  (`pcall`: 4 → 10 values), and B17 (`uncalledTurnover`). Env-reachable
  slices are expected to be far fewer, because of the invariants in §5.2. Step B reports the
  number, as P1 did.
- Size could be cut by deriving `lastThrower` from `offence` + `disc`. That is not proposed,
  because the derivation fails right after a return (§1.5). A compressed encoding needs a proved
  equivalence first (Step B option, reviewer's call).
- Fields moved from the P2 stand-in: `disc`, `offence`, `pivotRequired` (→ `pivotReq`), its
  helper `pivotFromTurnover` (→ `pivotReq = afterTurnover`), `retrievalWarned`,
  `pivotAfterTurnover`.

### 3.2 View `Possession.View` (read-only, pre-state)

| Field | Owner | Used by |
|---|---|---|
| `callsStatus : Calls.PlayStatus` | Calls | `dead` (8.1.3) for `r_8_1` / `breach_8_3` |
| `otherStoppage : Bool` | P6 (stand-in) | `dead` (8.1.3) |
| `countAt : other \| nine \| ten` | StallCount (`count = uttered 9` / `uttered 10`) | `ten`: 13.2.2 at the call, `lastThrowLate` at `pass`; `nine`: reading (a0) on `utter` |
| `offenceAtCall : Option Team` | StallCount (`pending.offenceAtCall`, DEC-002) | 13.2.1 reading R1 |
| `stallOutContested : Bool` | Calls (`slot.kind = turnover stallOut ∧ wasContested`, DEC-005) | `r_13_4_3_afterContest` |

4 · 2 · 3 · 3 · 2 = 144 views. `dead` for Possession is the same `Play.dead`,
built from a shared record (§7.2 touch T-L1): 8.1.1 = `disc = notInPlay`; 8.1.2 = `pivotReq ≠
none`; 8.1.3 = `callsStatus = stopped ∨ otherStoppage ∨ checkRequired`; 8.1.4 = `disc = onGround _`.
`awarded` is not in 8.1.4: the disc has not hit the ground. Play after a called transfer is
dead through 8.1.3 (the stoppage) and 8.1.2.

### 3.3 Signals

- **In:** Calls' `CallOutcome` (tier 1) and the tier-2 `Remedy`, which is quiet in P3 (its
  siblings arrive in P5–P7, PLAN §6). Possession reads `resolved k side wc res d`, `directive d`
  and `checkedIn _`, and ignores the rest.
- **Out:** `PosOut := { turnover : Bool }` (Def. "Turnover": `offence' ≠ offence`). The output is
  computed from the pre- and post-slice by one function for every constructor. Two clauses with
  the same post-slice therefore never differ in output (for example `r_13_1_1` / `r_13_1_4`).
  P4 will add the turnover cause and "catch in zone" (PLAN §2.3); that is a P4 touch.
- StallCount keeps `Stall.Input` unchanged. The P3 harness assembles `EnvSig := ⟨pos.turnover,
  env.timeOutAvailable⟩`, so `EnvSig.turnover` is now Possession's signal.

### 3.4 Helpers (definitions, no rules)

- `transfer s` (13.1 head, 8.1.2, 13.5, 8.5) sets:
  - `offence := other`;
  - `pivotReq := afterTurnover` (8.1.2, reading I1);
  - `retrievalWarned := false` (a new 8.5 window);
  - `designated := false` (13.5 head; `r_13_1_2` and `r_13_2_1` then set it to `true` for 13.5.1 /
    13.5.2);
  - disc: `held p ↦ awarded p` (DEC-004); every other disc state is unchanged;
  - `firstPossessor := false` (it becomes `true` at the pick-up; `r_13_1_2` sets it `true`
    itself, since the interceptor holds the disc);
  - `uncalledTurnover := true` when the caller is a 13.1 clause (B17, R-unc), else unchanged;
  - `prevThrower := lastThrower`; `lastThrower := none` while the disc is loose.

  Every constructor that changes the team in possession uses `transfer`. This is why 8.1.2 /
  13.5 are not separate constructors on those events; otherwise compatible clauses would show as
  overlaps (P2's S6 lesson).
- `throwerTeam : ThrowerRef → Option Team` (Def. "Thrower"):
  - `held`: current = `offence`, previous = `lastThrower`;
  - `inAir` / `caught`: current = `lastThrower`, previous = `prevThrower`;
  - `onGround`, `awarded`: current = `none` (B9; DEC-004), previous = `lastThrower`;
  - `notInPlay`: none / none.
- `view : Slice → Calls.DiscView`: `caught both f` projects to `caught offence (isPull f)` (12.3;
  Calls uses the catcher only at `possessionEstablished`); `awarded p` projects to the new
  `Calls.DiscView.awarded p` (DEC-004, P1 touch T-C2); everything else projects literally.
- `completedPass` (Calls view bit, DEC-005): "the thrower made a completed pass", derived from
  `lastThrowLate`, `disc ∈ {held false, awarded false}` and `lastThrower` (the pass came from the
  stalled team and was not intercepted). If Step B finds that it cannot be derived from these
  fields, it goes back to the reviewer; no field is added silently (DEC-005).
  Lemma `view_assumeCalls`: each physical precondition of `Assume_Calls` (A-pass, A-poss, A-pick,
  A-down) holds of the projection whenever it holds of the Possession state.

### 3.5 Events (additions and changes to `Play.Event`)

| Event | Parameters | Note |
|---|---|---|
| `catch (c : Catcher)` | 3 | 12.1, 12.3; replaces P2's stand-in `EnvEvt.catch` |
| `catchLost` | — | 12.1.1, Def. "Catch" |
| `discOut` | — | 13.1.3 (11.6 judgment; P4 adds its location effects) |
| `intentionalDrop (placed : Bool)` | 2 | 13.6 ("drops" / "places"); `false` is a throw (Def. "Throw") |
| `handover` | — | 13.6 "transfers possession" without a throw (13.2.3 is reached through the call) |
| `unknowingContinuation` | — | 13.12, Q17 (a) |
| **changed:** `pickUp (designated : Bool)` | 2 | E-P3-5; allowed from `onGround` or `awarded` (DEC-004) |
| **changed:** `DelayKind` + `retrieval`, `preStall` | +4 events | E-P3-6 |

That is 14 new event values, so `Event` grows from 1,084 to 1,098. Not introduced: `fake` (P4,
13.11.1), touching the pull without catching it (P5), stopping a rolling disc (P4, 8.4).

### 3.6 Alphabet

- **Possession alphabet:** `pass`, `intentionalDrop _`, `handover`, `catch _`, `catchLost`,
  `possessionEstablished _`, `pickUp _`, `discDown _`, `discOut`, `pivotEstablished _`,
  `delayWarning retrieval _`, `delayWarning preStall _`, `call ..`, `discuss`, `respond _`,
  `claimAffected`, `playOn`, `check ..`, `unknowingContinuation`, `utter`.
  - `utter` is new in revision 2, for reading (a0).
  - `respond contest` is new too: `r_13_4_3_afterPass` fires on it, and `alphabet_sound` needs
    every Core event inside the alphabet. DEC-005 says that reading the outcome
    `contestOpened` "does not put `respond` in Possession's alphabet". The clause still fires on
    the `respond contest` **event**, so the event must be in the alphabet. This point is
    flagged for the reviewer. The effect on DEC-005's intent is nil: contests that are not
    13.4.3 go to the named class QP3-contest (§5.4).
- **Outside:** `markerLeaves`, `markerReturns`, `markerSwitch`, `substitute _`,
  `positioning _`, `claimFastCount`, `timeOut _`, `timeOutEnds`, `verify _`,
  `delayWarning check _`, `limitExceeded _`.
- REPORT.md lists the alphabet in Step B.

### 3.7 The P3 harness (`Play/P3Harness.lean`)

- **Pipeline:** `seq Calls (seq Env3 (seq Possession Stall))`.
- **`Env3`**, the reduced stand-in (no rules), keeps only the facts owned by P4–P6:
  - `goalScored` (P4);
  - `otherStoppage`, `injuryChargedTO`, `markerSwitchedInTO`, `timeOutAvailable` (P6), with
    P2's contract rows for `timeOut`, `markerSwitch`, `substitute marker`, `timeOutEnds`,
    `check`, `call injury`;
  - the stand-in event `injuryChoiceTO`.

  Gone from the stand-in: `catch` (now a real event), `warn85` (now `delayWarning`), and every
  P3-owned row.
- **Views:**
  - `CallsView.disc` = `view pos`; `offence` = `pos.offence`;
  - `checkPendingElsewhere` = `env.otherStoppage ∨ pos.checkRequired`;
  - `Stall.View`'s P3 fields come from Possession (`pivotRequired := pivotReq ≠ none`);
  - `Stall.View.otherStoppage` = `env.otherStoppage ∨ pos.checkRequired`.
- **Starts** (stand-ins for P5, DEFERRED-001):
  - `start₃`: the pull has landed. `onGround true`, offence A, `pivotReq = afterPull`,
    `lastThrower = some B`, the rest false / none. Its projection equals P2's `start₂`
    (`start₃_proj`).
  - `start₃air`: the pull is in the air, untouched (`inAir (pull false)`), `pivotReq = none`.
    It is needed for B4 / B5 / 13.1.4.

  `Reach3 m g` means reachable from either start.

---

## 4. Constructor guards and effects (summary; Step B quotes each rule above its constructor)

Unmentioned fields are copied.
- `T` = `transfer` (§3.4).
- `isPull f` = the flight is the pull.
- `live` / `dead` = `Play.dead` on the pre-state (§3.2).
- `N` = `notePass`: on the incomplete-pass events, `pcall = called13_2 true e ↦
  stallOutIncomplete e` (DEC-005). Applied by `r_13_1_1`, `r_13_1_2`, `r_13_1_3`, `r_13_1_4`
  and `r_8_1`.
- `tenStarted` = `countAt = ten`.
- In revision 2, `T` turns a held disc into `awarded` (DEC-004). `r_13_1_2` and `r_1_12_disc` set
  `held` explicitly.

| Constructor | Event | Guard | Effect |
|---|---|---|---|
| `def_throw` | `pass`, `intentionalDrop false` | `disc = held _` | `inAir pass`; `lastThrowLate := tenStarted`; `prevThrower := lastThrower`; `lastThrower := some offence`; `firstPossessor := false`; `pivotAfterTurnover := false`; `designated := false`; `uncalledTurnover := false` (play has gone on knowingly) |
| `r_12_1` | `catch c` | `disc = inAir f` | `caught c f'`, with `f' = pull true` if `f` is the pull and `c ≠ defence`, else `f` |
| `r_12_1_1`, `def_catch_end` | `catchLost` | `disc = caught c f` | `inAir f` (the touch was already recorded at the catch) |
| `r_12_2` | `possessionEstablished _` | `disc = caught offence f` | `held (isPull f)`; if `isPull f`: `pivotReq := afterPull` (8.1.2 "after the pull") |
| `r_12_3` | `possessionEstablished _` | `disc = caught both f` | as `r_12_2` (the offence retains) |
| `r_13_1_2` | `possessionEstablished _` | `disc = caught defence pass` | `T`, `N`, `held false`, `designated := true` (13.5.1), `firstPossessor := true` |
| `r_13_1_1` | `discDown _` | `disc ∈ {inAir f, caught c f}` | `T`, `N`; `inAir f` → `onGround (isPull f)`; `caught defence f` → `caught offence f` (the trapping player's team now holds it) |
| `r_13_1_1_1` (`_pull`) | `discDown _` | `disc = caught (offence\|both) pass` (resp. `pull _`) | unchanged ("it is not down") |
| `r_13_1_3` | `discOut` | `disc ∈ {inAir _, onGround _}` | `T`, `N`, `onGround _` |
| `r_13_1_4` | `discDown _` | `disc = inAir (pull true)` | as `r_13_1_1` |
| `r_8_1` | `discDown _`, `discOut`, `call` (13.2 a), `respond` / `claimAffected` (13.2.1, 13.2 b, returns) | `dead` and some transferring clause's guard holds | that clause's effect **without** `T`, still with `N` (Step B: one helper `noTransfer`). No interception case (B1) |
| `r_13_2_1` | `respond accept` | resolution `accepted`, `pcall = receiving`, breach side offence (R2 current / R1 `offenceAtCall`) | `T`, `designated := true` (13.5.2), `pcall := none`, `acceptedTurnover := true` |
| `r_13_2_2_atTen` | `utter` | reading (a0): `countAt = nine`, `disc = held _`, `pcall = none` | `T`, `pcall := atTen` |
| `r_13_2_2_notAtUtter` | `utter` | readings (a) / (b): the same guard | unchanged |
| `r_13_2_2` | `call (turnover stallOut) ..` | `((tenStarted ∧ disc = held _) ∨ lastThrowLate) ∧ pcall ≠ atTen` | `T`, `pcall := called13_2 true true` |
| `r_13_2_3` … `_7` | `call (turnover k) ..`, k ∈ handover, deflection, selfCatch, assist, objectAssist | the call type (J) | `T`, `pcall := called13_2 false true` |
| `r_13_2_deferred` | the calls of `r_13_2_2` … `_7` | their guards | `pcall := called13_2 (k = stallOut) false` |
| `r_13_2_accepted` | `respond accept` | resolution `accepted` of a `turnover` kind, `pcall ∈ {called13_2 _ false, stallOutIncomplete false}` | `T`, `pcall := none`, `acceptedTurnover := true`, `uncalledTurnover := false` |
| `fact_turnoverAccepted` | `respond accept` | resolution `accepted` of a `turnover` kind, the `r_13_2_accepted` guard fails | `acceptedTurnover := true`, `uncalledTurnover := false`, `pcall := none` (kept if `stallOutStands`) |
| `r_13_4_3_afterContest` | `discDown _`, `discOut`, `possessionEstablished _` (interception) | view `stallOutContested`, `pcall ∈ {called13_2 true e}` | path `e = true`: `offence` unchanged; `e = false`: `T`. Both: `checkRequired := true`, `pcall := stallOutStands`, and the event's physical disc effect. Overlaps with the 13.1 clauses / `r_8_1` are reported (DEC-005) |
| `r_13_4_3_afterPass` | `respond contest` | outcome `contestOpened (turnover true) _`, `pcall = stallOutIncomplete e` | as `r_13_4_3_afterContest` with `e` |
| `fact_callMade` | `call ..`, `discuss` | no `r_13_2_k` guard holds | `pcall := receiving` if the type is `foul receiving`; `called13_2 true true` if the type is `turnover stallOut` and `pcall = atTen`; else `none`. A 13.1-kind turnover call clears `uncalledTurnover` |
| `def_pickUp`, `r_13_5` | `pickUp d` | `disc ∈ {onGround p, awarded p}` (`r_13_5`: also `pivotReq = afterTurnover`) | `held p` (the picker becomes the current thrower; `lastThrower` stays the previous one); `firstPossessor := (pivotReq = afterTurnover ∨ p ∨ designated)`; `designated := false` |
| `r_13_6_drop` | `intentionalDrop _` | `firstPossessor`, `disc = held p` | `onGround p`, `checkRequired := true`, `designated := true` |
| `r_13_6_transfer` | `handover` | `firstPossessor` | `checkRequired := true`, `designated := true` |
| `r_13_6_pass` | `pass` | `firstPossessor`, `disc = held _` | `def_throw`'s effect + `checkRequired := true` (reading T1, B10) |
| `r_13_12` | `unknowingContinuation` | `acceptedTurnover` (R-acc) | `checkRequired := true`, both 13.12 flags `false` |
| `r_13_12_uncalled` | `unknowingContinuation` | `uncalledTurnover` (R-unc) | as `r_13_12` |
| `r_8_1_2_end` | `pivotEstablished c` | `pivotReq ≠ none` | `pivotReq := none`, `pivotAfterTurnover := (pivotReq = afterTurnover)`, `retrievalWarned := false` |
| `r_8_1_2_wrongLocation` | `pivotEstablished false` | `pivotReq ≠ none` | unchanged |
| `r_8_1_3_checkIn` | `check ..` | Calls outcome `checkedIn _` | `checkRequired := false`, `acceptedTurnover := false`, `uncalledTurnover := false` |
| `r_8_5_2_warning` | `delayWarning retrieval defence` | `pivotReq ≠ none` | `retrievalWarned := true` |
| `r_8_5_2_preStall` | `delayWarning preStall defence` | `pivotReq = afterTurnover` | `retrievalWarned := true` |
| `r_1_12_disc` | `respond (cannotAgree t \| incorrect t)` | directive `returnToLastNonDisputed t`, `throwerTeam t = some x` | `offence := x`, `held (pull flag kept)`; if `x ≠ offence`: `T`'s entry effects (Def. "Turnover"); `prevThrower := none`; `pcall := none` |
| `r_16_2_4_2_1_current` / `_passer` | `claimAffected` | directive `returnToThrower`; `throwerTeam current` / `lastThrower` = `some x` | as `r_1_12_disc` with that `x` |
| `r_16_2_4_1_stands`, `r_15_9_1_stands`, `r_16_3_stands` | `playOn` / `respond (incorrect _)` / `respond noEffect` | the matching `resolved … playStands \| goalStands` | `pcall := none` |

Expected Core overlaps with **different** results:
- `r_8_1` vs every transferring clause in dead play (B1, B2);
- `r_13_2_k` vs `r_13_2_deferred`, and `r_13_2_2_atTen` vs `r_13_2_2_notAtUtter` (B3);
- `r_13_4_3_afterContest` vs `r_13_1_x` / `r_8_1` on the same incomplete-pass event (DEC-005,
  reported);
- `r_13_12` vs `r_13_12_uncalled` (same result; where only one flag is set, only one fires: the
  reading split of B17);
- `r_13_1_1` vs `r_13_1_1_1` (Textual, "however");
- `r_13_1_1` vs `r_13_1_1_1_pull` (B5);
- `r_16_2_4_2_1_current` vs `_passer` (B8, after an interception);
- `def_throw` vs `r_13_6_drop` / `r_13_6_pass` (B10; SpecificText for the drop);
- `r_8_1_2_end` vs `r_8_1_2_wrongLocation` (B20).

The rest have the same result: `r_12_1_1` / `def_catch_end`, `r_13_1_1` / `r_13_1_4`,
`def_pickUp` / `r_13_5`. Step B proves the exact list (`core_overlap`), as P1 did.

---

## 5. Assume / Guarantee, invariants, frames

### 5.1 `Assume_Pos` (decidable, on view, slice, event, input)

- **AP-oc:** Calls' outcome has a shape Calls can give on that event (`Stall.ocShapeB`, extended
  with the new events, on which Calls is quiet). The edge `Guarantee_Calls ⇒ AP-oc` is
  `calls_outcome_shape`.
- **AP-phys:**
  - `pass`, `intentionalDrop`, `handover`, `pivotEstablished` → `held`;
  - `catch` → `inAir`;
  - `catchLost`, `possessionEstablished` → `caught`;
  - `pickUp` → `onGround ∨ awarded` (DEC-004);
  - `discDown` → `inAir ∨ caught` (B19: not from `held`);
  - `discOut` → `inAir ∨ onGround`;
  - `possessionEstablished false` not from `caught defence` (P2's AS-int).
- **AP-view:** `tenStarted` and `offenceAtCall` are free (StallCount's pre-state); `otherStoppage`
  is free (P6).

`Meaningless_Pos` (its own class, never a gap):
- `delayWarning (retrieval | preStall) offence`;
- `pickUp true` with `designated = false`;
- `unknowingContinuation` with `acceptedTurnover = false` and `uncalledTurnover = false` (the event presupposes a
  turnover; this is the A34 type of reasoning).

### 5.2 `Guarantee_Pos` and invariants (Step B, proved over env-reachable slices)

- **G1:** `turnover` is set only on `discDown`, `discOut`, `possessionEstablished`, `call`
  (13.2 kinds), `respond` (including `contest`, for `r_13_4_3_afterPass` on path (b)),
  `claimAffected` and `utter` (reading a0). This is `turnoverEvent₃`.
- **G2 (projection):** after every step, the projected view satisfies P1's precondition shape
  for the events that Possession then allows (`view_assumeCalls`).
- **G3 (StallCount's AS-view):**
  - `pivotReq ≠ none → disc ∈ {held, onGround, caught, awarded}`. P2 required `held ∨
    onGround`. `caught` appears after `r_13_1_1` from `caught defence`, and `awarded` appears
    after DEC-004, so T-S3 below widens AS-view;
  - `retrievalWarned → pivotReq ≠ none`;
  - `pivotAfterTurnover → pivotReq = none`.
- **Inv-P (candidate invariants, checked by search, not assumed):**
  - `disc = notInPlay ↔ lastThrower = none ∧ …` (start-dependent);
  - `pcall ∈ {called13_2 _ _, stallOutIncomplete _} → ` a Calls slot is pending;
  - `pcall = atTen → disc = awarded _`;
  - `firstPossessor → disc = held _`;
  - `disc = awarded _ → pivotReq = afterTurnover` (DEC-004);
  - `checkRequired → dead`.

  A failing invariant is reported with its path (as P1's `Inv_Calls`).

### 5.3 Edges re-proved

`Guarantee_Calls ⇒ Assume_Pos` (AP-oc), and `Guarantee_Pos ⇒ Assume_SC` (AS-turn with
`turnoverEvent₃`, AS-view widened; §7.2).

### 5.4 Frames

- **Alphabet frames:** the events of §3.6 "outside".
- **Situational, named classes** (listed in REPORT.md, never gaps):
  - QP3-pivot: `pivotEstablished` with `pivotReq = none` (an ordinary pivot);
  - QP3-transfer: `handover` / `intentionalDrop true` outside 13.6 (a transfer between
    team-mates; no change of role; 13.2.3 is reached by the call);
  - QP3-res: a resolution or `claimAffected` with no possession consequence (directive `none`;
    provisional until P7);
  - QP3-report: a 13.1-kind turnover call (`fact_callMade` covers the call itself), and the
    acceptance of an already effected 13.2 reading-(a) turnover (`fact_turnoverAccepted`
    covers it);
  - QP3-stallOut: a stall-out call whose 13.2.2 guard fails (no "ten" before release; B11 when
    nobody holds the disc);
  - QP3-utter: `utter` outside the (a0) situation (an ordinary count);
  - QP3-contest: `respond contest` outside 13.4.3.
- Everything else without a clause is a totality candidate:
  - `pickUp` while `designated` by a non-designated player: `def_pickUp` fires, so this is a
    `breach_13_5` observation, not a no-result;
  - `discOut` of a caught disc: P4;
  - `possessionEstablished` from `caught defence (pull _)`: 7.7, P5;
  - `r_1_12_disc` / `_current` with `throwerTeam = none` (B9).

---

## 6. Theorems planned (Step B)

### 6.1 Module level (as in P1 / P2)

- `Possession.core_iff`, `rules_iff` (every `FrameMode`), `alphabet_sound`, `mono`.
- `total_full`; `not_total` under `coreOnly` / `alphabet` on env-reachable, non-meaningless
  inputs (one NoResult witness per class).
- `not_det` with `core_overlap` (the exact list of §4).
- `possession_guarantee` (G1–G3); `view_assumeCalls`; `transfer_turnover` (`PosOut.turnover ↔
  offence' ≠ offence`).
- `coverage_P3`: every new or changed event is handled by a Possession Core clause in a state of
  `Reach3 full`, except the expected `uncoveredP3`: `delayWarning (retrieval | preStall)
  offence` (meaningless: the defence gives the warning). P2's `pivotEstablished false` leaves
  `uncoveredP2`.
- Exhaustive per-module search `scripts/PossSearch.lean` (`lake exe posssearch`), output
  `scripts/poss-search-output.txt`, the same format as `CallsSearch`.

### 6.2 Harness and candidates (`Play/P3Harness.lean`, `Play/PossWitness.lean`)

- `step3_iff`, `runPath3`, `reach_of_run3`.
- One witness per candidate B1–B24 that the types can express (B22a is a stated limitation, no witness):
  - each is a `runPath3` from `start₃` or `start₃air`, under `full`;
  - the failing step is shown on the Possession stage under `alphabet`, as P2 did (option (a)
    of P2 round 1).
- `w_A1_breach83` (B12 / A1); `w_S6_B18` (R1 at a 13.2.1 acceptance; 9.4 and 9.5.2 both fire);
  `w_B17_discOut` (an unnoticed `discOut`, then `unknowingContinuation`: only
  `r_13_12_uncalled` fires); `w_B23_clash` (`clash_13_4_3_13_3`); `w_B24_lateCatch` (reading a: late pass, call, catch by
  the stalled team's receiver, `r_13_1_2`).
- **B1 caveat, also in the Step B report.** For an interception in dead play, `r_13_1_2` is the
  only clause, and determinism holds there only because 8.1 has no expressible "no transfer"
  result (`interception_dead_typeOnly`). Every determinism statement that includes such a state
  carries that caveat. It is not a result.

### 6.3 Precedence (`Play/PossPrecedence.lean`, local layers as `CallsPrecedence`)

- **Textual:** `r_13_1_1_1` (and `_pull`) over `r_13_1_1` ("however it is not “down”").
- **SpecificText:**
  - `r_13_6_drop` over `def_throw`: proved guard inclusion, plus 13.6's "intentionally drops the
    disc" in the narrower situation "after a turnover, or after a pull that has already hit the
    ground";
  - `r_13_2_1` over `r_8_1`: guard inclusion (13.2.1 fires only at an acceptance, which always
    happens in stopped play) **plus** the quotation that gives 13.2's turnovers a scope narrower
    than "a turnover in dead play": 13.2 "A turnover that transfers possession of the disc from
    one team to the other, **and results in a stoppage of play**, occurs when: 13.2.1. there is
    an accepted offensive receiving foul". If the reviewer does not accept that this quotation
    shows the narrower scope, the pair is downgraded to SpecificEncoding.
- **SpecificEncoding:** `r_13_2_accepted`, `r_13_4_3_*` (path b), `r_1_12_disc`,
  `r_16_2_4_2_1_*` over `r_8_1`. Their guard inclusion in `dead` holds only because resolutions
  are encoded as events in stopped play; no quotation narrows their scope relative to 8.1.
- **Not resolved by any layer (expected):**
  - `r_8_1` vs `r_13_1_3` / `r_13_1_1` (B1, the guards cross);
  - `r_13_2_k` vs `r_13_2_deferred`, `r_13_2_2_atTen` vs `_notAtUtter` (B3, D1 readings);
  - `r_13_4_3_afterContest` vs `r_13_1_x` / `r_8_1` (DEC-005, reported);
  - B5, B8, B10's `r_13_6_pass`, B20.
- `layers_acyclic` by `decide`, for every union.

---

## 7. Regression plan (how P1 / P2 are re-checked)

### 7.1 Always

- `scripts/regress.sh`: legacy hashes, no sorry / axiom / native_decide, legacy search
  byte-identical.
- `lake build`.
- `scripts/coverage.sh`: the rows of §8 resolve to existing names.

### 7.2 Touches to approved modules (mechanical unless stated; each listed in the Step B report)

| ID | File(s) | Change | Check |
|---|---|---|---|
| T-E1 | `Event.lean` | §3.5 events; `pickUp _`; `DelayKind` values | builds |
| T-C1 | `Calls.lean`, `CallsStage.lean`, `CallsEnv.lean`, `CallsProps.lean`, `CallsWitness.lean`, `scripts/CallsSearch.lean` | Patterns `.pickUp` → `.pickUp _`. `alphabet` / `isP1Event` / `meaninglessB` restricted to `delayWarning check`; new events false. New lemmas `calls_ignores_pickUpFlag` and `new_events_outside_calls`. | all P1 theorems rebuild |
| T-C2 | the same files | **Not mechanical** (DEC-004, DEC-005). (i) `DiscView.awarded (pull)`: `isHeld` is false on it; A-pick allows `pickUp` from it; `establishingTeam pickUp` is unchanged (the current offence). (ii) `CallsView.completedPass : Bool`. (iii) new `Core.r_13_4_2` (guard: the slot is a stall-out, `completedPass`; effect as `r_13_3_contest`); `Clause` 51 → 52. Views: 88 → 208 (13 disc values × 2 × 2 × 2 × 2). | P1 verdicts **re-run, not patched**: `rules_iff`, `core_overlap` (new pairs with `r_13_3_contest` / `r_15_10` on a stall-out contest are expected and listed), `total_full`, `not_total`, `not_det`, `coverage`, the layer residues. `scripts/calls-search-output.txt` is regenerated and the diff is reported class by class; any change other than the new view values and `r_13_4_2` is a regression finding |
| T-L1 | `Live.lean` | `dead_8_1_x` defined on a shared `DeadFacts` record built from `Stall.View` and from Possession's view + slice (same formulas, re-targeted sources) | `Stall` proofs rebuild; lemma `dead_stallView_eq` |
| T-S1 | `Stall.lean`, `StallStage.lean` | `turnoverEvent` widened to `turnoverEvent₃` (adds `discOut`, `call` of 13.2 kinds, `claimAffected`, `utter`, `respond contest`); alphabet gains `discOut`, `claimAffected` and `respond contest` (`utter` is already in it). On `utter` with a turnover (reading a0), `r_9_1` and `r_9_4_turnover` both fire: B21, reported | `Stall.rules_iff`, `alphabet_sound`, `total_full`, `not_total`, `not_det` re-proved |
| T-S2 | `Stall.lean` | Approved in principle by the reviewer (not an H4 change). `r_9_4_turnover` on a call event also takes `fact_callMade`'s snapshot, and `fact_callMade`'s guard gains `¬(turnoverEvent e ∧ i.2.turnover)`, so the two no longer overlap. Both changes touch only inputs that P2's AS-turn excluded | lemma `stall_P2inputs_unchanged`: on every input satisfying P2's `assumeB`, **both** `fact_callMade` and `r_9_4_turnover` (and so the whole Stall step) give exactly the old results |
| T-S3 | `StallEnv.lean` | AS-turn uses `turnoverEvent₃`; AS-view allows `caught` and `awarded` under `pivotRequired`; AS-phys gains `pickUp` from `awarded` | `calls_outcome_shape` re-proved for the new outcome shapes; module verdicts re-run |
| T-S4 | `Stall*.lean` | `DiscView.awarded` (T-C2): StallCount's `held` guards (`claimFastCount` 13.4.1, the 20.3 "thrower with possession" reading) are false on it | StallCount verdicts re-run, not patched; changes reported |
| T-H2 | `P2Harness.lean` and the P2 files that use it | patterns only (`pickUp _`); the stand-in contract is **not** changed | P2 theorems rebuild |

### 7.3 Re-running P2 results

- **StallCount module** (`scripts/StallSearch.lean`, P2 harness, unchanged stand-in). Re-run.
  The search needs the T-H2 / T-C2 pattern updates; the stand-in never produces `awarded`.
  Expected deltas:
  - the alphabet-mode classes that T-S1 adds: `claimAffected`, `discOut` and `respond contest`
    with no turnover from the P2 stand-in. These become a named class;
  - the new alphabet-mode no-result class for `respond contest`, listed in the Step B report for
    both modules: in Possession (QP3-contest: `respond contest` outside 13.4.3) and in
    StallCount (T-S1: `respond contest` with no turnover signal). These are listed classes, not
    gaps;
  - the views that now include `awarded` and `completedPass`, if the search enumerates views.

  `scripts/stall-search-output.txt` is regenerated and every difference is listed. Any other
  change is a regression failure to be explained in the Step B report.
- **P1 and P2 verdicts re-run** (DEC-004: "any changed verdict is reported, not patched"):
  - P1: `total_full`, `not_total` (all 18 classes), `not_det` (26 pairs plus the `r_13_4_2`
    pairs), `coverage`, the residues of every layer, and the search;
  - P2: `Stall.total_full` / `not_total` / `not_det`, `coverage_P2`, `total2_full`,
    `not_total2_alphabet`, `not_det2_*`, and all carried-gap theorems.

  The Step B report has one table: theorem, verdict before, verdict after, reason.
- **Carried gaps on the P3 harness** (`Play/PlayGaps3.lean`). Every P2 witness (`gap001` …
  `gap012`, `gap009_dead`, `gap003_injury`, `gap007_accepted`, `gap012_thrower`,
  `art_after_ten_gone`) is translated: `EnvEvt.catch` → `catch`; `warn85` → `delayWarning
  retrieval defence`; candidate indices re-chosen. Each is re-run with `runPath3` from `start₃`
  and reported as **persists / changes (reason) / gone (reason)**. Expected deltas, caused by the
  stand-in rows that P3 now decides:

  | P2 stand-in row | P3 behaviour | Affected |
  |---|---|---|
  | `possessionEstablished` during 16.2: nondeterministic | Deterministic. Calls is `continuing`, so play is live and `r_13_1_2` fires. | witnesses that chose the no-turnover branch |
  | `discDown` during 16.2: nondeterministic | Deterministic `r_13_1_1` (live) | as above |
  | `discDown` from `caught _`: no turnover | `r_13_1_1_1` (offence: unchanged) / `r_13_1_1` (defence: turnover) | P1 `w_inv_after16242` realism |
  | interception: no `pivotRequired` | `pivotReq := afterTurnover` (8.1.2 I1, B6) | counting after an interception (9.3.1); refinement anchors |
  | `respond` on a turnover-kind call: optional swap | E-P3-2: swap at the "ten" `utter` (a0), at the call (a) or at acceptance (b); the held disc becomes `awarded` (DEC-004) | GAP-007 / S6 / R1 witnesses; `claimFastCount` ("still has possession") after an (a0)/(a) stall-out: `awarded` is not `held` (T-S4) |
  | `pivotEstablished false`: optional | `r_8_1_2_end` / `r_8_1_2_wrongLocation` | S11 |
  | (absent) | `checkRequired` (13.6, 13.12) feeds 8.1.3 | — |

- **Refinement** (`Play/Refinement3.lean`):
  - `alpha₃` is P2's `alpha` composed with the P3 views; `alpha₃ start₃ = alpha start₂`.
  - The executable checks `thm3_of` / `thm3b_of` / `thm4_of` are re-run on the P3 harness at the
    seven anchors (`thm3_anchors₃` …).
  - `not_theorem1` / `not_thm3` are re-checked: each family is reported as still refuted, or as
    changed.
  - No `Theorem1R` / `Theorem3iiR` unless the rules-reviewer has approved the DEC-003 revision.

### 7.4 DEFERRED-002

The universal kernel proofs of 3b / 4 are attempted only if `PossSearch` and the anchors leave
budget. Otherwise DEFERRED-002 is re-dated to P10 in the Step B report (D8). The build never
depends on them.

---

## 8. COVERAGE.md entries moved off UNMAPPED in P3

Only rows that are UNMAPPED today. Names are fully qualified in COVERAGE.md; the prefix
`UltimateLEAN.Play.Possession.` is written `Pos.` here and `UltimateLEAN.Play.Event.` is
written `Ev.`.

| Rule | Category | Intended Lean name | Note |
|---|---|---|---|
| 8.3 | TYPE/CONST | `Pos.breach_8_3` | no consequence stated (B12) |
| 8.5 | INPUT | `Ev.delayWarning` | breach judgment; window guard of `r_8_5_2_warning` |
| 8.5.1 | INPUT | `Ev.delayWarning` | time limit as a judgment (Q8); `DelayKind.preStall` |
| 8.5.1.1 | INPUT | `Ev.delayWarning` | as 8.5.1 |
| 8.5.1.2 | INPUT | `Ev.delayWarning` | as 8.5.1 |
| 8.5.2 | TRANSITION | `Pos.Core.r_8_5_2_warning`, `Pos.Core.r_8_5_2_preStall` | violation part: Calls call, remedy P7 |
| 12.1 | TRANSITION | `Pos.Core.r_12_1` | |
| 12.1.1 | TRANSITION | `Pos.Core.r_12_1_1` | |
| 12.2 | TRANSITION | `Pos.Core.r_12_2` | |
| 12.3 | TRANSITION | `Pos.Core.r_12_3` | B13 |
| 13.1 | TYPE/CONST | `Pos.transfer` | head |
| 13.1.1 | TRANSITION | `Pos.Core.r_13_1_1` | B1, B4 |
| 13.1.1.1 | TRANSITION | `Pos.Core.r_13_1_1_1`, `Pos.Core.r_13_1_1_1_pull` | B5, DEC-001 |
| 13.1.2 | TRANSITION | `Pos.Core.r_13_1_2` | |
| 13.1.3 | TRANSITION | `Pos.Core.r_13_1_3` | B1, B4 |
| 13.1.4 | TRANSITION | `Pos.Core.r_13_1_4` | |
| 13.2.1 | TRANSITION | `Pos.Core.r_13_2_1` | provisional P7; DEC-002 |
| 13.2.2 | TRANSITION | `Pos.Core.r_13_2_2_atTen`, `Pos.Core.r_13_2_2_notAtUtter`, `Pos.Core.r_13_2_2`, `Pos.Core.r_13_2_deferred`, `Pos.Core.r_13_2_accepted` | B3, B11, B21 |
| 13.2.3 | TRANSITION | `Pos.Core.r_13_2_3`, `Pos.Core.r_13_2_deferred`, `Pos.Core.r_13_2_accepted` | B3 |
| 13.2.4 | TRANSITION | `Pos.Core.r_13_2_4`, `Pos.Core.r_13_2_deferred`, `Pos.Core.r_13_2_accepted` | B3 |
| 13.2.5 | TRANSITION | `Pos.Core.r_13_2_5`, `Pos.Core.r_13_2_deferred`, `Pos.Core.r_13_2_accepted` | B3 |
| 13.2.6 | TRANSITION | `Pos.Core.r_13_2_6`, `Pos.Core.r_13_2_deferred`, `Pos.Core.r_13_2_accepted` | B3 |
| 13.2.7 | TRANSITION | `Pos.Core.r_13_2_7`, `Pos.Core.r_13_2_deferred`, `Pos.Core.r_13_2_accepted` | B3 |
| 13.5 | TRANSITION | `Pos.Core.r_13_5` | |
| 13.5.1 | TYPE/CONST | `Pos.Slice.designated`, `Pos.breach_13_5` | set by `r_13_1_2`; B14 |
| 13.5.2 | TYPE/CONST | `Pos.Slice.designated`, `Pos.breach_13_5` | set by `r_13_2_1`; B14 |
| 13.6 | TRANSITION | `Pos.Core.r_13_6_drop`, `Pos.Core.r_13_6_transfer`, `Pos.Core.r_13_6_pass` | B10 |
| 13.12 | TRANSITION | `Pos.Core.r_13_12`, `Pos.Core.r_13_12_uncalled` | Q17; B17 (two readings) |
| 13.4.2 | TRANSITION | `UltimateLEAN.Play.Calls.Core.r_13_4_2` | DEC-005; P1 touch T-C2 |
| 13.4.3 | TRANSITION | `Pos.Core.r_13_4_3_afterContest`, `Pos.Core.r_13_4_3_afterPass` | DEC-005; B22, B23 (provisional) |

**Stay UNMAPPED** (with owner): 8.1.5 (P4), 8.4 (P4), 8.4.1 (P4), 8.5.3 (P7), 8.5.4 (P4). Section 8 thus keeps 5 UNMAPPED rows; P3 moves 30 rows (28 + 13.4.2, 13.4.3).

**Re-targets** (rows already mapped; the target list grows or its source changes):

| Rule | Now | After P3 |
|---|---|---|
| 8.1 | TYPE/CONST `Play.dead` | TRANSITION `Pos.Core.r_8_1`, `UltimateLEAN.Play.dead` ("no turnover is possible") |
| 8.1.2 | TYPE/CONST `Play.dead_8_1_2` (stand-in) | TRANSITION `Pos.Core.r_8_1_2_end`, `Pos.Core.r_8_1_2_wrongLocation`, `UltimateLEAN.Play.dead_8_1_2` (source `Pos.Slice.pivotReq`) |
| 8.1.3 | TYPE/CONST `Play.dead_8_1_3` | same, note: "other stoppage" includes `Pos.Slice.checkRequired`; add `Pos.Core.r_8_1_3_checkIn` (TRANSITION) |
| 8.1.4 | TYPE/CONST `Play.dead_8_1_4` (stand-in) | same name, source `Pos.Slice.disc` |
| 8.5.2.1 | TRANSITION `Stall.Core.r_9_1` | + `Pos.Core.r_8_1_2_end` ("continues to breach" ends at the pivot); note: `retrievalWarned` is Possession's |
| 13.2 | TRANSITION `Calls.Core.r_13_2_stop` | + `Pos.Core.r_13_2_deferred`, `Pos.Core.r_13_2_accepted` (transfer part) |
| 1.12, 13.3, 15.9.2 | TRANSITION (Calls) | + `Pos.Core.r_1_12_disc` |
| 15.9.1 | TRANSITION `Calls.Core.r_15_9_1` | + `Pos.Core.r_15_9_1_stands` |
| 16.2.4.1 | TRANSITION (Calls) | + `Pos.Core.r_16_2_4_1_stands` |
| 16.2.4.2.1 | TRANSITION `Calls.Core.r_16_2_4_2_1` | + `Pos.Core.r_16_2_4_2_1_current`, `Pos.Core.r_16_2_4_2_1_passer` |
| 16.3, 16.3.1, 16.3.2 | TRANSITION (Calls) | + `Pos.Core.r_16_3_stands` |

**Optional `Def:` rows added:**
- `Def:Possession of the disc`: TRANSITION `Pos.Core.def_pickUp`, `Pos.Core.r_12_2`.
- `Def:Thrower`: TYPE/CONST `Pos.throwerTeam`.
- `Def:Throw`: TRANSITION `Pos.Core.def_throw`.
- `Def:Catch`: TRANSITION `Pos.Core.def_catch_end`.
- `Def:Interception`: TRANSITION `Pos.Core.r_13_1_2`.
- `Def:Turnover`: TYPE/CONST `Pos.PosOut.turnover`.
- `Def:Pre-stall`: TYPE/CONST `UltimateLEAN.Play.DelayKind.preStall`.
- `Def:Offensive player` / `Def:Defensive player`: TYPE/CONST `Pos.Slice.offence`.
