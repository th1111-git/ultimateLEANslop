# ultimateLEAN

A machine-checked reading of the **stall count** in the WFDF Rules of Ultimate 2025-2028
(`refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`). The rules about the count (Section 9) and the
calls that interact with it are transcribed clause by clause into Lean 4, a proof assistant.
Lean then checks two properties over every situation a game can reach. **Total:** the text
always says what the count becomes. **Deterministic:** it never gives two different answers.
Where either property fails, the tool produces a concrete game situation. That situation
goes into [`GAPS.md`](GAPS.md) with the rule text quoted, and an independent reviewer then
tries to refute it from the rulebook alone. The aim is not to "fix" the rules. It is to find
the places where the text does not determine the outcome, and to say precisely why.

## Headline result

**GAP-011 (offsetting fouls) survives every configuration of the model.** Suppose a pass is
in the air, a receiver and their defender call fouls on each other, both fouls are
accepted, and the disc goes back to the thrower. 9.5.1 says the count restarts at "Stalling
one" and 9.5.2 says "maximum nine". 17.9.1 decides who gets the disc, but not the count. The
conflict remains with or without the "nothing changes" defaults (frames), and under every
combination of the three precedence layers that encode "specific rules override the general
case" (Introduction). Lean checks this as `not_deterministicP` in
`UltimateLEAN/Precedence.lean`.

The specificity principle resolves only one gap, GAP-006, and only because of how
substitution happens to be encoded. With an equally faithful alternative encoding, it
resolves nothing (`UltimateLEAN/Robustness.lean`). See [`REPORT.md`](REPORT.md).

## Gaps found (Section 9 fragment)

11 gaps and 2 observations. Strength reflects an independent adversarial review against the
rule text: **strong** means no textual counter-argument succeeds; **moderate** means a
plausible reading resolves it, but the text does not state that reading; **weak** means a
narrow residue, or a sensible default the text nearly states.

| ID | Type | Strength | Rules | Situation |
|---|---|---|---|---|
| GAP-006 | conflict (three-way) | strong | 9.4, 19.3.1, 9.5.5 | At "five" the marker is injured and substituted: restart at "one", keep the count, or "max six"? |
| GAP-011 | conflict | strong | 17.9.1, 9.5.1, 9.5.2 | Offsetting fouls on a pass, disc back to the thrower: "one" or "max nine"? |
| GAP-010 | conflict | moderate | 9.5.5.2, 9.5.1, 9.5.2 | An accepted check violation after a restart: "same count as before" or "max nine"? |
| GAP-007 | ambiguous wording | moderate | 13.4.1, 9.5.1, 9.5.3 | Stall-out after a count too fast to call: "one" or "eight", with no stated criterion |
| GAP-012 | ambiguous wording | moderate | 19.1.2, 20.3.6, 9.5.5 | Injury "charged" as a time-out: injury call ("max six") or time-out ("max nine")? |
| GAP-003 | missing case | strong | 9.6.1, 9.5.2, 9.5.5, 20.3.6 | A call before the marker has said "one": "maximum n" needs a last number, and there is none |
| GAP-008 | missing case | strong | 18.1.3 | Marking infraction at "one": "minus one" gives "zero"; before any number it is undefined |
| GAP-009 | missing case | strong | 20.4 | Time-out with none remaining: "the stall count they would have restarted play on" is undefined |
| GAP-005 | missing case | weak | 15.11, 15.2, 18.1.2.1 | Retracting a travel or contact call: "as if an accepted breach", but play never stopped |
| GAP-013 | missing case (reading only) | weak | 19.1.2, 20.4 | Injured player must "choose" a time-out the team no longer has |
| GAP-002 | unstated assumption | weak | 9.1, 9.4 | Completed pass, and the same defender marks the new thrower: no rule restarts the count |
| GAP-001 | observation | — | 9.3 | The marker counts illegally; the text treats the spoken number as the count |
| GAP-004 | observation | — | 9.5.5, 18.3 | Pick is covered by 9.5.5 "including pick"; no rule says whose breach a pick is |

Every gap except GAP-013 has a Lean witness: a concrete game situation, proved reachable from
the start of play, with no successor state or with two different ones. GAP-013 was found by
reading; the model does not track how many time-outs a team has left.

## Build and reproduce

Requires [elan](https://github.com/leanprover/elan). The Lean version is pinned in
`lean-toolchain` (v4.36.0). The only dependency is Plausible.

```sh
lake build                          # checks every definition and proof (no sorry, no axiom)
lake build search                   # compiles the exhaustive search
./.lake/build/bin/search            # about 40 s; compare with scripts/search-output.txt
./scripts/regress.sh                # legacy freeze: hashes, build, search re-run and diff
```

If `lake build` succeeds, every theorem in the repository has been checked, including all
the gap witnesses and the two "key theorems fail" results. The search enumerates all 1,056
model states and 167 events. It finds the 456 states reachable from the start of play,
classifies every failure into a named family, and reports how each family fares under each
precedence configuration.

## Repository layout

| Path | Contents |
|---|---|
| `refs/` | The rulebook PDF (CC BY 4.0, WFDF). The only source of truth. |
| `UltimateLEAN/Basic.lean` | Bounded types: game state, events, calls, resolutions. |
| `UltimateLEAN/StallCount.lean` | `Core` (one constructor per rule clause, rule text in comments), switchable `Frame` defaults, `rules_iff`, `Reachable`, the gap witnesses, `not_total`, `not_deterministic`. |
| `UltimateLEAN/Precedence.lean` | Clauses, the three precedence layers, acyclicity, `RulesP`, per-gap verdicts, `not_deterministicP`. |
| `UltimateLEAN/Robustness.lean` | GAP-006 under an alternative substitution encoding. |
| `scripts/Search.lean` | Exhaustive search (built as the `search` executable); output in `scripts/search-output.txt`. |
| `GAPS.md` | Every gap: rules, quoted text, Lean evidence, reviewer's strongest counter-argument, possible resolutions. |
| `REPORT.md` | Method, results and limitations, for readers who play ultimate and for readers who use Lean. |
| `CLAUDE.md` | Project conventions (transcribe literally, judgment calls are inputs, log gaps rather than fix rules). |

## Scope

Only Section 9 and the calls that interact with it are modelled. What happens while a pass
is in flight (16.2), simultaneous calls (9.5.5.1), player positions and possession are not
modelled. A gap here means the text of this edition does not determine the outcome in the
stated situation. It does not mean the rule is wrong, and it says nothing about how games
are actually played.
