# ultimateLEAN

Formalisation of the WFDF Rules of Ultimate in Lean 4. The goal is not just to
encode the rules but to **find gaps and contradictions** in them by proving (or
failing to prove) that the rules are total and deterministic.

## Source of truth

- Rules text: `refs/WFDF-Rules-of-Ultimate-2025-2028.pdf`
- Always cite rule numbers from THIS edition. Never rely on remembered wording
  from older WFDF or USA Ultimate rules. If you can't find a rule in the PDF,
  say so; don't invent it.

## Architecture

- `State`: the game situation (offence, stall count, disc live/dead, etc.).
  Keep every field bounded (`Fin n`, `Bool`, small inductives) so the state
  space stays finite and `decide` can check fragments exhaustively.
- `Event`: things that happen (count, completion, turnover, calls, ...).
- `Rules : State → Event → State → Prop`: an inductive relation with
  **one constructor per rule clause**, named by rule number, e.g. `r_15_3_2`.
  Put the rule text being transcribed in a comment above each constructor.
- Later: an executable `step` function, proven to agree with `Rules`.

Organise by rulebook section, one file per section under the library folder
(e.g. `StallCount.lean`, `Fouls.lean`), plus `Basic.lean` for shared types.

## Core conventions

1. **Transcribe literally. Never silently resolve ambiguity.** If a rule is
   unclear, incomplete, or conflicts with another rule, encode only what the
   text actually says, add a `-- GAP:` comment at that spot, and log it in
   `GAPS.md`. Finding these is the whole point of the project.
2. **Judgment calls are inputs, not decisions.** Anything decided "in the
   opinion of" a player (was it a foul, was the defender in the way) is an
   explicit parameter of the event, never something the model decides.
3. Do not model more than the current task asks for. Small, honest fragments
   beat a big model with hidden assumptions.
4. No `sorry` and no `axiom` on the main branch. Work in progress goes on a
   branch, or behind a clearly marked `-- TODO` with a failing theorem
   commented out.

## Core rules vs frame defaults

- `Core : State → Event → State → Prop` holds the transcribed clauses only.
- `Frame : State → Event → State → Prop` holds "no rule mentions this, so nothing
  changes" defaults. These are silent defaults, so they are never mixed into `Core`.
- `Rules (frames : Bool) s e s' := Core s e s' ∨ (frames = true ∧ Frame s e s')`.
- Provide `candidates frames s e : List State` and prove
  `rules_iff : Rules frames s e s' ↔ s' ∈ candidates frames s e`.
- `fact_` constructors (setting the fact an event describes, e.g. "marker returns within
  3 m") may live in `Core`; they are not no-ops.
- Precedence ("specific overrides general", Introduction) is a separate switchable layer
  (`Precedence.lean`): `Textual` (the text ranks two clauses; quote it), `SpecificText`
  (proved guard inclusion + a quotation showing the narrower scope), `SpecificEncoding`
  (guard inclusion that only holds because of the event encoding). Never put a precedence
  choice into a `Core` guard. Report every verdict with the weakest layer it depends on,
  and keep every union of layers provably acyclic.

## Full play model (`UltimateLEAN/Play/`, see PLAN.md)

- **Legacy freeze.** `Basic.lean`, `StallCount.lean`, `Precedence.lean`, `Robustness.lean`
  and `scripts/search-output.txt` are frozen. `scripts/regress.sh` checks their hashes and
  re-runs the legacy search. Never edit them; the new model is linked to them by
  refinement theorems.
- **Modules** are pipeline stages (`Play/Framework.lean`): each owns a state slice, reads
  the pre-state, and passes bounded signals downstream. Order: Calls → {StartOfPlay,
  Infractions, Stoppages} → Possession → Field → StallCount.
- **Frames have three modes** (`FrameMode`): `coreOnly`; `alphabet`, where an event outside
  a module's declared alphabet leaves its slice unchanged; and `full`, which adds
  situational frames (an event in the alphabet but no clause applies). "Frames off" in
  reports means `alphabet`. List every module's alphabet in REPORT.md.
- **Coverage.** Every event must be handled by some module's Core clause in some reachable
  state. An event without such a witness is a finding.
- **Sibling merge never resolves conflicts.** Two non-quiet tier-2 remedies for the same
  event give both outcomes (determinism fails visibly), and the case is logged. Any
  order-dependence between modules that could be reordered is a finding.
- A module failure is only a candidate gap until it has a witness path from the global
  `start`.
- Standing decisions (PLAN.md §8):
  - time-out allotment is a parameter n ∈ {0,1,2}, logged as a missing case;
  - roles, not players;
  - zones relative to the offence, with a swap lemma;
  - locations are labels;
  - time limits are input events (no clock);
  - acceptance is an explicit response;
  - "last non-disputed thrower" ∈ {current, previous};
  - substitution is its own event;
  - 1.2.1 is the switchable `CaptainsOverride` layer, off by default, never in Core (S3);
  - Spirit Stoppage (1.7.4) is mapped as TRANSITION or INPUT; its missing procedure is a
    logged missing case (S5);
  - the Game layer (4.2, 4.3, 6.3) is in scope as P9 (S2);
  - Sections 2, 3, 5 are types/constants (S4); division-specific rules are a switchable
    layer (S6);
  - appendices are absent from `refs/` and out of scope (S7).
- Standing P1 answers QP1-1..6 are in PLAN.md §8.

## Whole-rulebook coverage (DECISION_POLICY.md S1)

- Every numbered clause of the PDF has exactly one entry in `COVERAGE.md`: TRANSITION,
  TYPE/CONST, INPUT, META (each naming a Lean declaration) or EXCLUDED (one-line
  justification, last resort). `scripts/coverage.sh` checks this and exits non-zero on a
  missing, duplicate or dangling entry.
- Interpretive questions are settled by the arbiter under `DECISION_POLICY.md`, recorded in
  `DECISIONS.md`. Precedence: CLAUDE.md > DECISION_POLICY.md > PLAN.md defaults.

## The two key theorems (per fragment)

Quantify over **reachable** states only (reachable from the fragment's `start` through
`Rules`), and state them for both settings of the frame switch:

```lean
inductive Reachable (frames : Bool) : State → Prop
  | start : Reachable frames start
  | step  : Reachable frames s → Rules frames s e s' → Reachable frames s'

def Total (frames : Bool) : Prop :=
  ∀ s, Reachable frames s → ∀ e, ∃ s', Rules frames s e s'
def Deterministic (frames : Bool) : Prop :=
  ∀ s, Reachable frames s → ∀ e s₁ s₂,
    Rules frames s e s₁ → Rules frames s e s₂ → s₁ = s₂
```

- A failure that occurs only in unreachable states is a modelling artefact, not a gap.
- Report totality both with and without frames, and say which failures the frame
  defaults cover up.
- Counterexample witnesses must be proved reachable (explicit path, e.g. `runPath`).
- Try `decide` first on finite fragments; use Plausible or an exhaustive search script
  (`scripts/`) to find counterexamples before attempting a manual proof.
- Report gaps as a count of distinct gaps with one minimal counterexample each, never as
  raw state × event counts.
- When a proof fails, do NOT "fix" the rules to make it pass. Extract the
  concrete counterexample (state + event) and write it up in `GAPS.md`.

## GAPS.md format

Each entry:

```
## GAP-NNN: <short title>
- Rules involved: <rule numbers>
- Type: missing case | contradiction | ambiguous wording
- Situation: <concrete state + event, in plain ultimate terms>
- What the text says: <short paraphrase with rule numbers>
- Lean evidence: <failing theorem / counterexample found>
- Possible resolutions: <options; do not pick one unless asked>
```

## Commands

- Build: `lake build` (run after every change; the build must pass)
- Update deps: `lake update`
- Dependencies: core Lean + Plausible only. Do not add Mathlib without asking.

## Working style

- Before writing a new section, list the rule clauses you plan to transcribe
  and wait for confirmation.
- Keep commits small, one rule section or one theorem per commit.
- Explain proof failures in plain ultimate language, not just Lean errors.
