import UltimateLEAN
/-! Re-witnessing from the global start (proposal P5 §6.2 step 1). Run: `lake exe rewitness`
(output kept in `scripts/rewitness-output.txt`).

For every harness witness of P3 / P4 (`PossWitness`, `FieldWitness`, `PlayGaps4`) the path is
replayed from `start₅ ⟨A, _⟩`:
* air witnesses (from `start₄air` / `start₃air`): `airPrefix ++ path`;
* landed witnesses (from `start₄` / `start₃`): `landPrefix ++ path` (**via K14 reading R**), and,
  where the path starts with the pick-up of the landed pull, also the preferred
  `catchPrefix ++ path.tail` (no reading of K14).
At each step the successor index is recomputed: the candidate whose P4 projection equals the old
step's successor (for `landPrefix` / `airPrefix` lifts); otherwise the old index.
At the end state the failure signature of the witness event is computed on `Step5`'s own stage
candidates (P5 views and inputs), and compared with the signature on the old harness:
* per module: `noRes` (some produced input has no result under `alphabet`) and `two[clauses]`
  (some produced input has two different Core results);
* verdict `persists` (old signature ⊆ new), `changes` (some old item missing; reason printed).
Executable evidence, not a kernel proof. -/
open UltimateLEAN.Play UltimateLEAN.Play.Calls

def r1 {α : Type} [Repr α] (x : α) : String :=
  ((repr x).pretty 100000).replace "UltimateLEAN.Play." "" |>.replace "UltimateLEAN." ""

def two {α β : Type} [Repr α] [BEq β] (l : List (α × β)) : Option String :=
  if (l.map (·.2)).eraseDups.length ≥ 2 then some s!"{(l.map fun (c, _) => r1 c).eraseDups}"
  else none

/-- Failure signature on the P4 harness. -/
def sig4 (g : P4.G4) (e : Event) : List String := Id.run do
  let mut out : List String := []
  for (_, oc, _) in (P4.callsC .full g (.inl e)).eraseDups do
    if (Calls.candidates .alphabet (P4.cview g, g.calls) e).isEmpty then out := out ++ ["Calls:noRes"]
    if (Possession.candidates .alphabet (P4.pview g, g.pos) e oc).isEmpty then out := out ++ ["Pos:noRes"]
    match two (Possession.coreCandidates (P4.pview g) g.pos e oc) with
    | some s => out := out ++ [s!"Pos:two{s}"]
    | none => pure ()
    for (_, po, _) in (P4.posC .full g (.inl e) oc).eraseDups do
      let i : Field.Loc.Input := (oc, po)
      if (Field.Loc.candidates .alphabet (P4.lview g, g.loc) e i).isEmpty then out := out ++ ["Loc:noRes"]
      match two (Field.Loc.coreCandidates (P4.lview g) g.loc e i) with
      | some s => out := out ++ [s!"Loc:two{s}"]
      | none => pure ()
      for (_, to) in P4.envCands g (.inl e) oc do
        let si : Stall.Input := (((), oc), ⟨po.turnover, to⟩)
        if (Stall.candidates .alphabet (P4.sview g, g.stall) e si).isEmpty then out := out ++ ["Stall:noRes"]
        match two (Stall.coreCandidates (P4.sview g) g.stall e si) with
        | some s => out := out ++ [s!"Stall:two{s}"]
        | none => pure ()
  return out.eraseDups

/-- Failure signature on the global model (`Step5`'s own stage candidates). -/
def sig5 (g : P5.G5) (e : Event) : List String := Id.run do
  let mut out : List String := []
  for (_, oc, _) in (P5.callsC .full g (.inl e)).eraseDups do
    if (Calls.candidates .alphabet (P5.cview g, g.calls) e).isEmpty then out := out ++ ["Calls:noRes"]
    if Start.alphabet e && (Start.candidates .alphabet (P5.spview g, g.sop) e oc).isEmpty then
      out := out ++ ["Start:noRes"]
    if (Possession.candidates .alphabet (P5.pview g, g.pos) e oc).isEmpty then out := out ++ ["Pos:noRes"]
    match two (Possession.coreCandidates (P5.pview g) g.pos e oc) with
    | some s => out := out ++ [s!"Pos:two{s}"]
    | none => pure ()
    for (_, po, _) in (P5.posC .full g (.inl e) oc).eraseDups do
      let i : Field.Loc.Input := (oc, po)
      if (Field.Loc.candidates .alphabet (P5.lview g, g.loc) e i).isEmpty then out := out ++ ["Loc:noRes"]
      match two (Field.Loc.coreCandidates (P5.lview g) g.loc e i) with
      | some s => out := out ++ [s!"Loc:two{s}"]
      | none => pure ()
      for (_, to) in P5.envCands g (.inl e) oc do
        let si : Stall.Input := (((), oc), ⟨po.turnover, to⟩)
        if (Stall.candidates .alphabet (P5.sview g, g.stall) e si).isEmpty then out := out ++ ["Stall:noRes"]
        match two (Stall.coreCandidates (P5.sview g) g.stall e si) with
        | some s => out := out ++ [s!"Stall:two{s}"]
        | none => pure ()
  return out.eraseDups

def e3to4 : P3.E3 → P4.E4
  | .inl e => .inl e
  | .inr .injuryChoiceTO => .inr .injuryChoiceTO

def p3to4 (p : List (P3.E3 × Nat)) : List (P4.E4 × Nat) := p.map fun (e, k) => (e3to4 e, k)

/-- Replay the P4 path `p` from `g5` in parallel with the P4 run from `g4`, choosing at each step
the P5 candidate whose projection is the P4 successor (else the old index). -/
def replay (g5 : P5.G5) (g4 : P4.G4) : List (P4.E4 × Nat) → Option (P5.G5 × P4.G4 × List String)
  | [] => some (g5, g4, [])
  | (e, k) :: rest =>
    match (P4.cands4 true .full g4 e)[k]? with
    | none => none
    | some g4' =>
      let cs := P5.cands5 true .full g5 e
      let idx := cs.findIdx? (fun c => P5.proj₄ c == g4')
      let (k', note) := match idx with
        | some j => (j, if j == k then [] else [s!"index {k}→{j}"])
        | none => (k, ["no candidate projects to the old successor (old index kept)"])
      match cs[k']? with
      | none => none
      | some g5' =>
        (replay g5' g4' rest).map fun (a, b, n) => (a, b, note ++ n)

/-- Replay with old indices only (for the catch variant, which has no P4 counterpart). -/
def replayIdx (g5 : P5.G5) : List (P4.E4 × Nat) → Option P5.G5
  | [] => some g5
  | (e, k) :: rest =>
    match (P5.cands5 true .full g5 e)[k]? with
    | none => none
    | some g' => replayIdx g' rest

inductive From | land | air

structure Wit where
  id : String
  src : From
  path : List (P4.E4 × Nat)
  ev : Event

def wits : List Wit :=
  let ev := P4.ev
  [ ⟨"B1", .land, [], .discOut⟩,
    ⟨"B2", .land, p3to4 P3.pB2, .respond .accept⟩,
    ⟨"B3", .land, p3to4 P3.pB3, .call (.turnover .handover) .marker false .plain⟩,
    ⟨"B3_atTen/B21", .land, p3to4 (P3.counted 9), .utter⟩,
    ⟨"B4/K14", .air, [], .discDown .central⟩,
    ⟨"B5", .air, [ev (.catchDisc .offence)], .discDown .central⟩,
    ⟨"B8", .land, p3to4 P3.pB8, .claimAffected⟩,
    ⟨"B9", .land, p3to4 P3.pB9, .respond (.cannotAgree .current)⟩,
    ⟨"B10", .land, p3to4 P3.base, .pass⟩,
    ⟨"B14", .land, p3to4 P3.pB14, .pickUp false⟩,
    ⟨"B16", .land, [], .delayWarning .preStall .defence⟩,
    ⟨"B17", .land, p3to4 P3.pB17, .unknowingContinuation⟩,
    ⟨"B20", .land, [ev (.pickUp false)], .pivotEstablished false⟩,
    ⟨"B22", .land, p3to4 P3.pB22, .discDown .central⟩,
    ⟨"F1", .land, P4.pF1, .discRolls .attackEZ⟩,
    ⟨"F4", .land, P4.pF4, .possessionEstablished false (.outside .central) false⟩,
    ⟨"F4_besideEZ", .land, P4.pF4, .possessionEstablished false (.outside .attackEZ) false⟩,
    ⟨"F4_besideAttackEZ", .land, P4.pF4, .possessionEstablished false (.outside .defendEZ) false⟩,
    ⟨"F5", .land, P4.pF5, .possessionEstablished true (.outside .attackEZ) false⟩,
    ⟨"F6_catch", .air, [ev (.catchDisc .offence)], .possessionEstablished true (.outside .central) false⟩,
    ⟨"F6_catchAttackEZ", .air, [ev (.catchDisc .offence)], .possessionEstablished true (.field .attackEZ) false⟩,
    ⟨"F6_pickUp", .land, P4.pF6, .pickUp false⟩,
    ⟨"F7", .air, [ev .discOut], .pickUp false⟩,
    ⟨"F8", .land, P4.pF8, .requestContactPoint .offence⟩,
    ⟨"F10", .air, P4.pF10, .discDown .central⟩,
    ⟨"F19", .land, P4.pF19, .unknowingContinuation⟩,
    ⟨"F22", .land, P4.pF22, .discOut⟩,
    ⟨"F24", .land, P4.pStay, .discOut⟩,
    ⟨"F25/K15", .air, [ev (.catchDisc .offence)], .discOut⟩,
    ⟨"F26", .land, P4.pF4, .discOut⟩,
    ⟨"B6_intercept", .land, P4.pB6i, .possessionEstablished false (.field .central) false⟩,
    ⟨"B6_pickUp", .land, P4.pB6p, .pickUp false⟩,
    ⟨"GAP-001", .land, P4.base ++ [ev .markerLeaves], .utter⟩,
    ⟨"GAP-002", .land, P4.counted 5 ++ [ev .pass, ev (.catchDisc .offence)], .possessionEstablished false .rep false⟩,
    ⟨"GAP-003", .land, P4.base ++ [ev P3.foulByMarker], .respond .accept⟩,
    ⟨"GAP-004", .land, P4.counted 7 ++ [ev P3.pickByMarker], .respond .retract⟩,
    ⟨"GAP-005", .land, P4.counted 5 ++ [ev P3.travelByMarker], .respond .retract⟩,
    ⟨"GAP-006", .land, P4.counted 5 ++ [ev P3.injuryByMarker, ev (.respond .accept)], .substitute .marker false⟩,
    ⟨"GAP-007", .land, P4.p007 ++ [ev .claimFastCount, ev (.respond .contest)], .respond (.cannotAgree .current)⟩,
    ⟨"GAP-008a", .land, P4.base ++ [ev P3.straddleByThrower], .respond .accept⟩,
    ⟨"GAP-009", .land, P4.counted 5, .timeOut .thrower⟩,
    ⟨"GAP-010", .land, P4.p010 ++ [ev P3.checkVioByMarker], .respond .accept⟩,
    ⟨"GAP-012", .land, P4.counted 7 ++ [ev P3.injuryByReceiver, (.inr .injuryChoiceTO, 0)], .respond .accept⟩ ]

def startsWithPickUp : List (P4.E4 × Nat) → Bool
  | (.inl (.pickUp false), _) :: _ => true
  | _ => false

def main : IO Unit := do
  IO.println "=== Re-witnessing from start₅ ⟨A, _⟩ (layer on, full)"
  for w in wits do
    let (pre, g4₀) := match w.src with
      | .land => (P5.landPrefix, P4.start₄)
      | .air => (P5.airPrefix, P4.start₄air)
    let g5₀ := P5.wit5 .A pre
    let s4 := match (P4.runPath4 true .full g4₀ w.path) with
      | some g4 => sig4 g4 w.ev
      | none => ["(old path fails)"]
    IO.println s!"--- {w.id}: event {r1 w.ev}"
    IO.println s!"    old (P4 harness): {s4}"
    match replay g5₀ g4₀ w.path with
    | none => IO.println "    lifted path FAILS"
    | some (g5, _, notes) =>
      let s5 := sig5 g5 w.ev
      let lost := s4.filter (fun x => !s5.contains x)
      let verdict := if lost.isEmpty then "persists" else s!"changes (missing {lost})"
      let lbl := match w.src with | .land => "landPrefix (via K14 reading R)" | .air => "airPrefix"
      IO.println s!"    {lbl}: {s5}  => {verdict}  notes={notes}"
    if startsWithPickUp w.path then
      match replayIdx (P5.wit5 .A P5.catchPrefix) (w.path.drop 1) with
      | none => IO.println "    catchPrefix variant: path fails"
      | some g5 =>
        let s5 := sig5 g5 w.ev
        let lost := s4.filter (fun x => !s5.contains x)
        let verdict := if lost.isEmpty then "persists" else s!"changes (missing {lost})"
        IO.println s!"    catchPrefix variant (no K14 reading): {s5}  => {verdict}"
