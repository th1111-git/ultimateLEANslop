import UltimateLEAN
import Std.Data.HashMap
/-! Exhaustive per-module search for the Calls module (phase P1).
Run: `lake env lean --run scripts/CallsSearch.lean`

BFS over the env-reachable Calls slices (`ReachableEnv`), every view satisfying
`Assume_Calls`, and the representative events (`repEvents`, justified by
`calls_call_factors`). It reports
* totality failures under `coreOnly` (= `alphabet` in P1), by class, with a shortest path;
* determinism failures (two different Core results), by clause pair, with a shortest path;
* the `Meaningless_Calls` class (no Core clause may fire there);
* the candidate invariant `Inv_Calls` of proposal §5 and the exits from `stopped`. -/
open UltimateLEAN.Play UltimateLEAN.Play.Calls

deriving instance Hashable for Team, InfCat, VioCat, SlotKind, ThrowKind, PendingCall, PlayStatus, CallsSlice

/-- P2 (§3.8): the search uses the single value `possessionEstablished false`, justified by
`calls_ignores_newMarker`. It is printed as in P1 (the flag is not Calls'), so that
`scripts/calls-search-output.txt` stays byte-identical. P3 (T-C1): likewise `pickUp false`,
justified by `calls_ignores_pickUpFlag`, printed as in P1. -/
def evReprP1 : Event → Nat → Std.Format
  | .possessionEstablished _ _ _, _ => "UltimateLEAN.Play.Event.possessionEstablished"
  | .pickUp _, _ => "UltimateLEAN.Play.Event.pickUp"
  | e, p => UltimateLEAN.Play.instReprEvent.reprPrec e p

instance (priority := high) : Repr Event := ⟨evReprP1⟩

abbrev Path := List (CallsView × Event × Clause)
abbrev Parents := Std.HashMap CallsSlice (Option (CallsSlice × CallsView × Event × Clause))

partial def pathTo (seen : Parents) (s : CallsSlice) : Path :=
  match seen.getD s none with
  | none => []
  | some (p, v, e, c) => pathTo seen p ++ [(v, e, c)]

/-- An example input: slice, view, event (the path to the slice is rebuilt when printing). -/
abbrev Ex := CallsSlice × Option (CallsView × Event × Option Clause)

/-- Record one occurrence of `key`; the first occurrence (BFS order) has a shortest path. -/
def bump (m : Std.HashMap String (Nat × Ex)) (key : String) (ex : Ex) :
    Std.HashMap String (Nat × Ex) :=
  match m.get? key with
  | some (n, e) => m.insert key (n+1, e)
  | none => m.insert key (1, ex)

def evTag : Event → String
  | .call t r a tm => s!"call {repr t.toSlotKind} {repr r} {a} {repr tm}"
  | e => (reprStr e)

def slotTag (s : CallsSlice) : String :=
  match s.slot with
  | none => "noSlot"
  | some p => s!"{repr p.kind} wc={p.wasContested} ct={p.callerTeam.isSome} at={p.againstThrower} ti={reprStr p.throwInvolved} a16={p.after16242}"

def isPhysical : Event → Bool
  | .pass | .possessionEstablished _ _ _ | .pickUp _ | .discDown _ => true
  | _ => false

def isPossession : Event → Bool
  | .possessionEstablished _ _ _ | .pickUp _ => true
  | _ => false

/-- The failure class of a no-Core-clause input (not meaningless), by the candidate IDs of the
proposal and the Step B report. -/
def totClass (v : CallsView) (s : CallsSlice) (e : Event) : String :=
  let k := s.slot.map (·.kind)
  match e with
  | .limitExceeded _ => "A3: the play-on window elapses (no clause, QP1-3)"
  | .call .. | .discuss =>
      if s.slot.isSome then "A21: a new call while one is pending (one slot, Q5; artefact)"
      else "UNCLASSIFIED"
  | .respond .contest =>
      if k == some .discussion then "A11: contest of a discussion stoppage"
      else if k == some .goal then "UNCLASSIFIED"
      else "A11: contest of an injury / technical / Spirit call"
  | .respond .retract | .respond (.incorrect _) =>
      if k == some .discussion then "A8: retract / incorrect for a discussion (no caller)"
      else "UNCLASSIFIED"
  | .playOn => "A33: awaitPlayOn with no pending call (call resolved before Play on)"
  | .check act _ =>
      if s.slot.isSome then "A13: check while a call is pending or under discussion"
      else match act with
        | .warnedDiscIn false => "A32: warned Disc In, team not stationary and positioned (10.5 only if)"
        | .warnedDiscIn true => "A34: Disc In under 10.5 with no warning given (artefact, A12 family)"
        | _ => "A15: check by a method 10.6 does not give for this disc / reach"
  | _ =>
    if isPhysical e then
      match s.status with
      | .clear => "QP1-5: physical event, no Calls situation (frame class)"
      | .stopped => "A14: physical play while stopped (no check)"
      | .awaitPlayOn => "A3b: physical play after 16.2.4.1, before any Play on"
      | .continuing =>
        match s.slot with
        | none => "A35: continuation with no pending call (call resolved during 16.2 / 19.1.6)"
        | some p =>
          if p.kind.isFV then
            if isPossession e && p.throwInvolved != .pass && p.throwInvolved != .pull then "A5': 16.2.4 with no throw recorded"
            else match e with
              | .discDown _ => "A2: 16.2 continuation, disc hits the ground (no possession yet)"
              | .pass => "QP1-5b: the throw completes during a 16.2 continuation (frame class)"
              | _ => "UNCLASSIFIED"
          else if p.kind == .injury then
            match e with
            | .pass => "QP1-5b: a pass during a 19.1.6 continuation (frame class)"
            | .pickUp _ => "ART: pick-up during a 19.1.6 continuation without the disc having hit the ground first (env sequencing, P3)"
            | _ => "UNCLASSIFIED"
          else "A35: continuation with no pending call (call resolved during 16.2 / 19.1.6)"
    else "UNCLASSIFIED"

structure SearchAcc where
  seen : Parents
  tot : Std.HashMap String (Nat × Ex) := {}
  det : Std.HashMap String (Nat × Ex) := {}
  inv : Std.HashMap String (Nat × Ex) := {}
  exits : Std.HashMap String (Nat × Ex) := {}
  reading : Std.HashMap String (Nat × Ex) := {}
  mean : Nat := 0
  meanBad : Nat := 0
  depth : Nat := 0

def clauseIdx (c : Clause) : Nat := Clause.all.idxOf c

/-- One pass: BFS over env-reachable slices; each slice is analysed when it is expanded. -/
def run : IO SearchAcc := do
  let mut a : SearchAcc := { seen := ({} : Parents).insert init none }
  let mut frontier : Array CallsSlice := #[init]
  while !frontier.isEmpty do
    let mut next : Array CallsSlice := #[]
    for s in frontier do
      if s.status == .awaitPlayOn && s.slot.isNone then
        a := { a with inv := bump a.inv "awaitPlayOn without a call" (s, none) }
      if s.slot.any (·.after16242) && s.status != .stopped then
        a := { a with inv := bump a.inv "after16242 without stopped" (s, none) }
      if s.slot.any (fun q => q.kind == .discussion && q.callerTeam.isSome) then
        a := { a with inv := bump a.inv "discussion with a caller" (s, none) }
      if s.slot.any (fun q => q.kind == .goal) && s.status != .stopped then
        a := { a with inv := bump a.inv "goal call without stopped (InvG)" (s, none) }
      for v in CallsView.all do
        for e in repEvents do
          if assumeB v e then
            let cs := coreCandidates v s e
            for (c, s', _) in cs do
              if !a.seen.contains s' then
                a := { a with seen := a.seen.insert s' (some (s, v, e, c)) }
                next := next.push s'
              if s'.status == .clear && !v.checkPendingElsewhere && s.status != .clear &&
                  (s'.verifiedO || s'.verifiedD || s'.warnedBy.isSome) then
                a := { a with inv := bump a.inv "flags not reset on entering clear" (s, some (v, e, some c)) }
              if s.status == .stopped && s'.status != .stopped then
                a := { a with exits := bump a.exits (reprStr c) (s, some (v, e, some c)) }
            for (c, _, _) in cs do
              if c == .r_16_2_4_1_pull || c == .r_16_2_4_2_pull then
                let others := cs.filter (fun x => x.1 != .r_16_2_4_1_pull && x.1 != .r_16_2_4_2_pull)
                let key := s!"{reprStr c} (other clauses firing: {others.length})"
                a := { a with reading := bump a.reading key (s, some (v, e, some c)) }
            if meaninglessB v s e then
              a := { a with mean := a.mean + 1, meanBad := a.meanBad + if cs.isEmpty then 0 else 1 }
            else if cs.isEmpty then
              let cl := totClass v s e
              let key := if cl == "UNCLASSIFIED" then
                s!"UNCLASSIFIED {evTag e} | {reprStr s.status} | {slotTag s} | {reprStr v.disc}" else cl
              a := { a with tot := bump a.tot key (s, some (v, e, none)) }
            else
              for (c1, r1) in cs.map (fun x => (x.1, x.2)) do
                for (c2, r2) in cs.map (fun x => (x.1, x.2)) do
                  if r1 != r2 && clauseIdx c1 < clauseIdx c2 then
                    a := { a with det := bump a.det s!"{reprStr c1} / {reprStr c2}" (s, some (v, e, none)) }
    frontier := next
    a := { a with depth := a.depth + 1 }
    IO.eprintln s!"depth {a.depth}: {a.seen.size} slices, frontier {frontier.size}"
  return a

def printMap (seen : Parents) (m : Std.HashMap String (Nat × Ex)) : IO Unit := do
  for (k, (n, (s, x))) in m.toList.mergeSort (fun a b => a.1 ≤ b.1) do
    IO.println s!"  {n}\t{k}"
    IO.println s!"      path={reprStr (pathTo seen s)}"
    match x with
    | some (v, e, c) => IO.println s!"      view={reprStr v}\n      event={reprStr e}{match c with | some c => s!"  clause={reprStr c}" | none => ""}"
    | none => pure ()

def main : IO Unit := do
  let a ← run
  IO.println s!"env-reachable slices: {a.seen.size} of 51888 (BFS depth {a.depth})"
  IO.println s!"inputs checked: every env-reachable slice x {CallsView.all.length} views x {repEvents.length} representative events, under Assume_Calls"
  IO.println s!"meaningless inputs: {a.mean} (with a Core result: {a.meanBad})"
  IO.println s!"--- totality failures under coreOnly (= alphabet in P1); all covered by full frames"
  IO.println s!"    classes: {a.tot.size}  [count = (slice, view, event) triples; first = shortest path]"
  printMap a.seen a.tot
  IO.println s!"--- determinism failures (two different Core results), clause pairs: {a.det.size}"
  printMap a.seen a.det
  IO.println s!"--- candidate invariant Inv_Calls (proposal §5): violations"
  printMap a.seen a.inv
  IO.println s!"--- exits from stopped, by clause"
  printMap a.seen a.exits
  IO.println s!"--- A5 / DEC-001: inputs where a reading-R2 clause fires (with no other clause, reading R1 has no result)"
  printMap a.seen a.reading
