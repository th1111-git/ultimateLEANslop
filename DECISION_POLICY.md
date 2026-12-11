# Decision policy (ultimateLEAN autopilot)

This file replaces the human for interpretive decisions. The arbiter subagent
applies it; every decision is logged in DECISIONS.md. Put this file in the repo
root and commit it. Precedence: CLAUDE.md > this file > PLAN.md defaults.

## Hard rules (never violated, never need a decision)

H1. Never edit frozen legacy files or scripts/legacy.sha256, except a cosmetic
    regeneration already proven byte-irrelevant by a normalised diff, logged.
H2. Never add a dependency or external tool. Core Lean + Plausible only.
H3. Never use sorry, axiom (beyond Lean's standard ones), native_decide or
    bv_decide in UltimateLEAN/.
H4. Never change a transcribed rule's meaning to make a proof pass.
H5. Never delete a gap. Gaps may be reclassified only per D6.
H6. Never edit README.md headline claims before the final docs phase (P8).

## Decision rules (apply in order; the first that applies wins)

D1. Multiple readings → encode all of them as overlapping clauses. Never pick
    one. Never strengthen "if" into "only if". Resulting determinism failures
    are logged as gaps.
D2. The text is silent → transcribe nothing and log a missing case. Never
    invent a rule, including a "sensible default" in Core. Defaults go only in
    switchable frame layers, listed by name.
D3. D1 is impossible because the readings need incompatible types → pick the
    type that can express the most readings (the more general one), even if
    larger, provided the state stays bounded. Log as AUTO-DECISION.
D4. Still undecided (e.g. bounded vs unbounded, module ownership) → choose the
    option that (a) keeps one owner per state field, (b) adds the least state,
    (c) is closest to the literal text, in that priority. Log as AUTO-DECISION.
D5. Any gap whose witness depends on an AUTO-DECISION (D3/D4) is marked
    "provisional (depends on DEC-NNN)" and never headlined.
D6. Reclassifying or downgrading a gap requires BOTH a gap-refuter verdict of
    "refuted" or "weakened" with quoted rule text AND rules-reviewer APPROVE.
    The old classification stays in the entry's history.
D7. A module-level failure with no global witness is a candidate, never a gap.
D8. Scope: if a phase cannot finish within its budget, commit what builds,
    log the unfinished clauses in DECISIONS.md as DEFERRED, and move on.
    Never leave the build broken.

## Standing answers already decided by the human

- PLAN.md §8 (Q1–Q17, D1, D2) as recorded.
- QP1-1: (c); a contest sets wasContested and opens discussion; resolution is
  agree-accept / agree-retract / cannot-agree; a remedy applies once, at
  resolution; overlaps between "contested"-worded and agreement-worded rules
  produce both outcomes (logged; old G5).
- QP1-2: (c), the clause fires on the playOn event.
- QP1-3: (a), no clause; missing case A3.
- QP1-4: literal; reviewer and refuter must check 16.1/16.2.1 for exceptions
  before the clash with 8.3 counts.
- QP1-5: accepted; ordinary passes are a named frame class, listed in REPORT.md.
- QP1-6: Calls transcribes stop/continue rules that depend on call type, with
  call type as a parameter of the call event; Infractions owns only remedies.

## DECISIONS.md entry format

## DEC-NNN: <short title>
- Phase: P<N>    Rule applied: D<k>
- Question: <as raised>
- Options considered: <list>
- Decision: <chosen option>
- Why: <one or two sentences tied to the rule>
- Affects: <types / clauses / gaps marked provisional>

## Whole-rulebook scope (overrides earlier scope decisions)

S1. Target: EVERY numbered clause in refs/ is accounted for in COVERAGE.md,
    mapped to exactly one of:
    - TRANSITION: a Lean constructor (give the name);
    - TYPE/CONST: a Lean type, field or constant (give the name);
    - INPUT: a judgment encoded as an event parameter (give the event);
    - META: used by the precedence/frames machinery (give the definition);
    - EXCLUDED: with a one-line justification citing why it cannot be a
      transition, type, input or meta rule (e.g. pure conduct principle).
    EXCLUDED is a last resort; prefer the other categories.
S2. Q16 is reversed: the Game layer (4.2, 4.3, 6.3: score, half time, game end)
    is in scope as phase P9.
S3. Q12 (1.2.1 captains' override) is modelled as its own switchable layer
    "CaptainsOverride", off by default, never in Core. Results are reported
    with it off; one row reports the effect of turning it on.
S4. Sections 2, 3 and 5 (field, equipment, teams) are formalised as types and
    constants wherever any rule refers to them; dimensions that no rule uses
    are still recorded as constants (TYPE/CONST), not excluded.
S5. Spirit of the Game (Section 1): each clause is mapped; behavioural
    principles are EXCLUDED with justification, but any clause with an
    observable consequence (1.12, 1.7.4, 1.10–1.11, 1.3.10) is TRANSITION or
    INPUT.
S6. Mixed-division and other division-specific rules present in the PDF are
    in scope as a switchable layer if they affect play.
S7. Appendices not in refs/ remain out of scope; COVERAGE.md says so.
