import UltimateLEAN
import Std.Data.HashMap
/-! Exhaustive search for `total` / `deterministic` counterexamples.
Run: `lake env lean --run scripts/Search.lean` -/
open UltimateLEAN

def bools : List Bool := [false, true]
def sides : List Side := [.offence, .defence]
def fins : List (Fin 11) := List.finRange 11
def counts : List StallCount := fins.map .restartAt ++ fins.map .uttered
def allStates : List State := Id.run do
  let mut out := []
  for p in [Phase.live, .stopped, .awaitingPivot] do
    for c in counts do
      for a in bools do for b in bools do for d in bools do for w in bools do
        out := ⟨p, c, a, b, d, w⟩ :: out
  return out.reverse
def allCalls : List Call :=
  ([MarkingKind.fastCount, .straddle, .discSpace, .wrapping, .doubleTeam, .vision].map .marking) ++
  [.markingViolation, .contact, .travel] ++ sides.map .pick ++ bools.map .stallOut ++
  sides.map .checkViolation ++ sides.map .foul ++ sides.map .violation ++ sides.map .turnover ++
  sides.map .goal ++ (sides.flatMap fun c => bools.map (.injury c)) ++ sides.map .technical ++
  [.offsettingFouls]
def allRes : List Resolution := [.accepted, .contested, .retracted, .noEffect, .incorrect]
def allEvents : List Event :=
  [.utter, .markerLeaves, .markerReturns] ++ bools.map .markerSwitch ++ bools.map .positioning ++
  [.pivotEstablished, .delayWarning, .pass .completeNewMarker, .pass .completeSameMarker,
   .pass .incomplete] ++
  (allCalls.flatMap fun c => allRes.map (.call c)) ++ [.check] ++
  (bools.flatMap fun a => bools.map (.timeOut a))

def dedup (l : List State) : List State := l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Abstract a state to the features that decide which family a counterexample is in. -/
def countTag : StallCount → String
  | .restartAt _ => "restartAt _"
  | .uttered x => if x.val = 0 then "uttered 0" else if x.val = 10 then "uttered 10" else
      if x.val ≥ 6 then "uttered 6..9" else "uttered 1..5"

def isRestart : StallCount → Bool
  | .restartAt _ => true
  | _ => false

/-- Which family a totality failure (under `Core` only) belongs to. -/
def totFamily (s : State) : Event → String
  | .utter => if s.count == .uttered 10 && mayCount s then "ART-after-ten" else "GAP-001"
  | .pass _ => "GAP-002"
  | .timeOut false _ => "GAP-009"
  | .pivotEstablished => "FRAME-pivot"
  | .delayWarning => "FRAME-delayWarning"
  | .check => "FRAME-check"
  | .call c r =>
      if c == .offsettingFouls && (r == .retracted || r == .incorrect) then "ART-offsetting-one-event"
      else if c.isInfraction && (r == .retracted || r == .incorrect) then "GAP-005"
      else if c.isMarking && r == .accepted then "GAP-008"
      else if isRestart s.count then "GAP-003" else "UNCLASSIFIED"
  | .timeOut true false => if isRestart s.count then "GAP-003" else "UNCLASSIFIED"
  | _ => "UNCLASSIFIED"

def detFamily : Event → String
  | .markerSwitch true => "GAP-006"
  | .call (.pick _) _ => "GAP-004-obs"
  | .call .offsettingFouls _ => "GAP-011"
  | .call (.injury _ true) _ => "GAP-012"
  | .call (.stallOut true) _ => "GAP-007"
  | .call (.checkViolation _) _ => "GAP-010"
  | _ => "UNCLASSIFIED"

/-- Breadth-first search from `start`; returns reachable states with a shortest path. -/
def bfsWith (cands : State → Event → List State) : Array (State × List Event) := Id.run do
  let mut seen : Array (State × List Event) := #[(start, [])]
  let mut i := 0
  while i < seen.size do
    let (s, path) := seen.getD i (start, [])
    for e in allEvents do
      for s' in cands s e do
        unless seen.any (·.1 == s') do
          seen := seen.push (s', path ++ [e])
    i := i + 1
  return seen

def bfs (frames : Bool) : Array (State × List Event) := bfsWith (candidates frames)

structure Hit where
  fam : String
  kind : String  -- "T" totality, "D" determinism
  s : State
  path : List Event
  e : Event

/-- First (= shortest-path) failure per family. -/
def failures (frames : Bool) (sts : Array (State × List Event)) : List Hit := Id.run do
  let mut out : List Hit := []
  for (s, path) in sts do
    for e in allEvents do
      let cs := dedup (candidates frames s e)
      if cs.isEmpty then
        let f := totFamily s e
        unless out.any (fun h => h.fam == f) do out := out ++ [⟨f, "T", s, path, e⟩]
      if cs.length ≥ 2 then
        let f := detFamily e
        unless out.any (fun h => h.fam == f) do out := out ++ [⟨f, "D", s, path, e⟩]
  return out

/-- Families of determinism failures under a precedence configuration (frames off). -/
def detFamsP (L : Layers) : List String := Id.run do
  let reach := bfsWith (resolvedCands L false)
  let mut out : List String := []
  for (s, _) in reach do
    for e in allEvents do
      let cs := dedup (resolvedCands L false s e)
      if cs.length ≥ 2 then
        let tag := match e with
          | .call c r => s!"{repr c} {repr r}"
          | e => s!"{repr e}"
        let f := detFamily e ++ " [" ++ tag ++ "]"
        unless out.contains f do out := out ++ [f]
      if cs.isEmpty then
        let f := "T:" ++ totFamily s e
        unless out.contains f do out := out ++ [f]
  return out.mergeSort (· ≤ ·)

/-- Clause pairs that apply together with different results in a reachable state.
Only (state, event) pairs with two or more distinct successors are inspected. -/
def overlaps (reach : Array (State × List Event)) : List (Clause × Clause) := Id.run do
  let mut acc : List (Clause × Clause) := []
  for (s, _) in reach do
    for e in allEvents do
      if (dedup (coreCandidates s e)).length ≥ 2 then
        let live := allClauses.filterMap fun c =>
          if appl c s e then (UltimateLEAN.out c s e).map (c, ·) else none
        for (c1, a) in live do
          for (c2, b) in live do
            if allClauses.idxOf c1 < allClauses.idxOf c2 && a != b && !(acc.contains (c1, c2)) then
              acc := acc ++ [(c1, c2)]
  return acc

def includes (hi lo : Clause) : Bool :=
  allStates.all fun s => allEvents.all fun e => !appl hi s e || appl lo s e

def fams (l : List Hit) : List String := (l.map (·.fam)).mergeSort (· ≤ ·)

def main : IO Unit := do
  let reach := bfs false
  let reachF := bfs true
  IO.println s!"reachable states: {reach.size} of {allStates.length} (frames on: {reachF.size})"
  let everything : Array (State × List Event) := allStates.toArray.map (·, [])
  IO.println s!"families over ALL states, frames off: {fams (failures false everything)}"
  IO.println s!"families over ALL states, frames on : {fams (failures true everything)}"
  IO.println s!"families over REACHABLE, frames off : {fams (failures false reach)}"
  IO.println s!"families over REACHABLE, frames on  : {fams (failures true reach)}"
  IO.println "--- overlapping clause pairs (reachable, different results) and guard inclusion ---"
  for (a, b) in overlaps reach do
    IO.println s!"  {repr a} / {repr b}: {repr a} ⊆ {repr b}: {includes a b}, {repr b} ⊆ {repr a}: {includes b a}"
  IO.println "--- families (determinism; T: = totality) over states reachable under each config ---"
  for (n, L) in [("none", cNone), ("Textual", cT), ("+SpecificText", cTS), ("+SpecificEncoding", cTSE)] do
    IO.println s!"  {n}:"
    for f in detFamsP L do IO.println s!"    {f}"
  IO.println "--- minimal reachable counterexample per family (frames off) ---"
  for h in (failures false reach).mergeSort (fun a b => a.fam ≤ b.fam) do
    IO.println s!"{h.fam} [{h.kind}] path={repr h.path}\n    state={repr h.s}\n    event={repr h.e}\n    successors={repr (dedup (candidates false h.s h.e))}"
