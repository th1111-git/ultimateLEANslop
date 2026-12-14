import UltimateLEAN
import Std.Data.HashMap
/-! Search for phase P2 (StallCount). Run: `lake exe stallsearch`
(output kept in `scripts/stall-search-output.txt`).

Part A (complete, finite): **theorem 3 closure.** Starting from `start₂`, for every legacy state
reached through non-excluded legacy steps (frames on) one representative composite state `g`
(`Reach2 full`, `dom`, canonical, `alpha g = s`) is kept. For every non-excluded legacy step
`s —e₀→ s₁` a τ run from `g` to a canonical `g'` with `alpha g' = s₁` is searched (theorem 3 (ii));
3b (a StallCount Core clause fires on it, Core steps other than `moved3b`) and theorem 4 (no
Core clause fires, Frame steps) are checked on the same runs. The legacy state space is
finite, so this closure is exhaustive; it is executable evidence, not a kernel proof
(DEFERRED-002).

Part B (bounded BFS over `Reach2 full`, depth `maxDepth`, events `evs`):
* StallCount-stage totality failures under `alphabet` (`noResB`), by class;
* StallCount-stage determinism failures (two different Core results), by clause set;
* composite determinism failures under `full` that differ in the Calls or StallCount slice
  (stand-in alternatives, differing only in `EnvSlice`, are a named class);
* theorem 1: steps from `dom` states that are no stutter, no legacy step and no Δ step;
* per Δ class, the steps that really lack a legacy match. -/
open UltimateLEAN.Play UltimateLEAN.Play.Calls UltimateLEAN.Play.P2

deriving instance Hashable for Side, Team, InfCat, VioCat, SlotKind, ThrowKind, PendingCall,
  PlayStatus, CallsSlice, DiscView, EnvSlice, UltimateLEAN.StallCount, Stall.StallClass,
  Stall.PendingSC, Stall.Slice, G2, UltimateLEAN.Phase, UltimateLEAN.State

def maxDepth : Nat := 5

def stallReps : List CallType :=
  [.foul .receiving, .infraction .fastCount, .infraction .travel, .infraction .contact,
   .infraction .straddle, .violation (.marking none), .violation .pick, .violation .check,
   .violation .generic, .turnover .stallOut, .turnover .handover, .injury .notByOpponent, .technical]

def stallEvents : List Event :=
  [.utter, .markerLeaves, .markerReturns, .markerSwitch, .substitute .marker false,
   .substitute .thrower false, .positioning false, .positioning true, .pivotEstablished false,
   .pivotEstablished true, .claimFastCount, .timeOut .thrower, .timeOut .marker, .timeOutEnds,
   .possessionEstablished true .rep false]

/-- Events of part B: the Stall-relevant call types by the thrower and the marker, Calls' other
events, the new P2 events and the stand-in events. -/
def evs : List E2 :=
  ((stallReps.flatMap fun t => [Role.thrower, .marker].flatMap fun r =>
      bools.map fun a => Event.call t r a .plain) ++
    otherEvents ++ stallEvents).map .inl ++
  [.inr (.catch .offence), .inr (.catch .defence), .inr .warn85, .inr .injuryChoiceTO]

/-- One-line `repr`, without namespace prefixes. -/
def r1 {α : Type} [Repr α] (x : α) : String :=
  ((repr x).pretty 100000).replace "UltimateLEAN.Play." "" |>.replace "UltimateLEAN." ""

/-- P3 (T-H2): `pickUp false` is printed as in P2 (`Calls.calls_ignores_pickUpFlag`; the P2
stand-in ignores the flag), so the output diff shows only substantive changes. -/
def evTag : E2 → String
  | .inl (.call t r a tm) => s!"call ({r1 t}) {r1 r} {a} {r1 tm}"
  | .inl (.pickUp _) => "Event.pickUp"
  | .inl e => r1 e
  | .inr e => s!"inr ({r1 e})"

def stTag (s : UltimateLEAN.State) : String :=
  s!"{r1 s.phase} {r1 s.count} paused={s.paused} inRange={s.markerInRange} legal={s.defenceLegal} warned={s.delayWarned}"

def bump (m : Std.HashMap String (Nat × String)) (key ex : String) :
    Std.HashMap String (Nat × String) :=
  match m.get? key with
  | some (n, e) => m.insert key (n+1, e)
  | none => m.insert key (1, ex)

def printMap (m : Std.HashMap String (Nat × String)) : IO Unit := do
  let l := m.toList.mergeSort (fun x y => x.1 ≤ y.1)
  for (k, (n, ex)) in l do
    IO.println s!"  [{n}] {k}"
    IO.println s!"      {ex}"

/-! ## Part A -/

structure AAcc where
  reps : Std.HashMap UltimateLEAN.State (G2 × List E2) := {}
  thm3 : Std.HashMap String (Nat × String) := {}
  thm3b : Std.HashMap String (Nat × String) := {}
  thm4 : Std.HashMap String (Nat × String) := {}
  steps : Nat := 0
  excludedSteps : Std.HashMap String (Nat × String) := {}

def partA : AAcc := Id.run do
  let mut a : AAcc := { reps := ({} : Std.HashMap _ _).insert (alpha start₂) (start₂, []) }
  let mut work : Array UltimateLEAN.State := #[alpha start₂]
  while !work.isEmpty do
    let s := work.back?.getD (alpha start₂)
    work := work.pop
    let (g, path) := a.reps.getD s (start₂, [])
    for e₀ in legacyEvents do
      let succ := UltimateLEAN.candidates true s e₀
      if succ.isEmpty then continue
      if excluded g e₀ then
        a := { a with excludedSteps := bump a.excludedSteps s!"{r1 e₀}" s!"from {stTag s}" }
        continue
      let core := UltimateLEAN.coreCandidates s e₀
      let fr := UltimateLEAN.frameCandidates s e₀
      let l := (tau g e₀).getD []
      let runs := tauRuns g l
      for s₁ in succ.eraseDups do
        a := { a with steps := a.steps + 1 }
        let ok := runs.filter fun (h, _, _) => alpha h == s₁ && canonB h && domB h
        let ex := s!"from {stTag s} by {r1 e₀} to {stTag s₁}; path to g: {path.map evTag}; τ = {l.map evTag}"
        match ok.head? with
        | none => a := { a with thm3 := bump a.thm3 s!"{r1 e₀} | {r1 s.phase}" ex }
        | some (h, _, _) =>
          if !a.reps.contains s₁ then
            a := { a with reps := a.reps.insert s₁ (h, path ++ l) }
            work := work.push s₁
          if core.contains s₁ && !moved3b s e₀ && !ok.any (fun (_, _, b) => b) then
            a := { a with thm3b := bump a.thm3b s!"{r1 e₀} | {r1 s.phase}" ex }
          if fr.contains s₁ && !core.contains s₁ && !ok.any (fun (_, c, _) => !c) then
            a := { a with thm4 := bump a.thm4 s!"{r1 e₀} | {r1 s.phase}" ex }
  return a

/-! ## Part B -/

abbrev Parents := Std.HashMap G2 (Option (G2 × E2))

partial def pathTo (seen : Parents) (g : G2) : List E2 :=
  match seen.getD g none with
  | none => []
  | some (p, e) => pathTo seen p ++ [e]

def viewTag (g : G2) : String :=
  let v := sview g
  s!"status={r1 v.callsStatus} disc={r1 v.disc} pivReq={v.pivotRequired} warned={v.retrievalWarned} other={v.otherStoppage} pendingCls={r1 (g.stall.pending.map (·.cls))} paused={g.stall.paused}"

structure BAcc where
  seen : Parents := {}
  legacy : Std.HashMap UltimateLEAN.State (List UltimateLEAN.State) := {}
  noRes : Std.HashMap String (Nat × String) := {}
  stageDet : Std.HashMap String (Nat × String) := {}
  compDet : Std.HashMap String (Nat × String) := {}
  standIn : Nat := 0
  thm1 : Std.HashMap String (Nat × String) := {}
  delta : Std.HashMap String (Nat × String) := {}
  depth : Nat := 0
  edges : Nat := 0

def deltaTags (g : G2) (e : E2) : List String :=
  (if deltaTen g e then ["ten"] else []) ++ (if deltaSnapshot g e then ["snapshot"] else []) ++
  (if deltaContinuation g e then ["continuation"] else []) ++
  (if deltaCheckPivot g e then ["checkPivot"] else []) ++
  (if deltaDeadCount g e then ["deadCount"] else []) ++
  (if deltaDeadTransfer g e then ["deadTransfer"] else [])

def legacySucc (a : BAcc) (s : UltimateLEAN.State) : BAcc × List UltimateLEAN.State :=
  match a.legacy.get? s with
  | some l => (a, l)
  | none =>
    let l := (legacyEvents.flatMap fun e₀ => UltimateLEAN.candidates true s e₀).eraseDups
    ({ a with legacy := a.legacy.insert s l }, l)

def visit (a : BAcc) (g : G2) (e : E2) (next : Array G2) : BAcc × Array G2 := Id.run do
  let mut a := a
  let mut next := next
  let cs := (cands2 .full g e).eraseDups
  let ex := s!"path: {(pathTo a.seen g).map evTag} then {evTag e}"
  match e with
  | .inl ev =>
    if Stall.alphabet ev then
      if noResB .alphabet g ev then
        a := { a with noRes := bump a.noRes s!"{evTag e} | status={r1 g.calls.status} pendingCls={r1 (g.stall.pending.map (·.cls))}" s!"{ex}  [view: {viewTag g}]" }
      for i in stageInputs g ev do
        let cc := Stall.coreCandidates (sview g) g.stall ev i
        if (cc.map (·.2)).eraseDups.length ≥ 2 then
          a := { a with stageDet := bump a.stageDet s!"{evTag e} | {(cc.map fun (c, _) => r1 c).eraseDups}" ex }
  | .inr _ => pure ()
  if (cs.map fun g' => (g'.calls, g'.stall)).eraseDups.length ≥ 2 then
    a := { a with compDet := bump a.compDet (evTag e) ex }
  else if cs.length ≥ 2 then
    a := { a with standIn := a.standIn + 1 }
  if domB g then
    let (a', ls) := legacySucc a (alpha g)
    a := a'
    for g' in cs do
      if alpha g' != alpha g && !ls.contains (alpha g') then
        if deltaB g e then
          for t in deltaTags g e do
            a := { a with delta := bump a.delta s!"{t} | {evTag e} | {r1 (alpha g).phase}" ex }
        else
          a := { a with thm1 := bump a.thm1 s!"{evTag e} | {stTag (alpha g)} -> {stTag (alpha g')}" ex }
  for g' in cs do
    a := { a with edges := a.edges + 1 }
    if !a.seen.contains g' then
      a := { a with seen := a.seen.insert g' (some (g, e)) }
      next := next.push g'
  return (a, next)

def partB : BAcc := Id.run do
  let mut a : BAcc := { seen := ({} : Parents).insert start₂ none }
  let mut frontier : Array G2 := #[start₂]
  for d in [0:maxDepth] do
    if frontier.isEmpty then break
    let mut next : Array G2 := #[]
    for g in frontier do
      for e in evs do
        (a, next) := visit a g e next
    a := { a with depth := d + 1 }
    frontier := next
  return a

def main : IO Unit := do
  let a := partA
  IO.println "=== Part A: theorem 3 closure (complete over the legacy states reached through non-excluded steps)"
  IO.println s!"legacy states with a canonical representative: {a.reps.size}; legacy steps checked: {a.steps}"
  IO.println s!"--- excluded legacy steps (by event): {a.excludedSteps.size}"
  printMap a.excludedSteps
  IO.println s!"--- theorem 3 (ii) failures (no τ run to a canonical state with the legacy successor): {a.thm3.size}"
  printMap a.thm3
  IO.println s!"--- theorem 3b failures (legacy Core step, no StallCount Core clause on any matching τ run): {a.thm3b.size}"
  printMap a.thm3b
  IO.println s!"--- theorem 4 failures (legacy Frame-only step, every matching τ run fires a Core clause): {a.thm4.size}"
  printMap a.thm4
  let b := partB
  IO.println s!"=== Part B: bounded BFS over Reach2 full: {b.seen.size} states (depth {b.depth}), {b.edges} edges, {evs.length} events per state"
  IO.println s!"--- StallCount stage, alphabet: no result (class = event | Calls status | pending class; first example with its full view): {b.noRes.size}"
  printMap b.noRes
  IO.println s!"--- StallCount stage: two different Core results, by clause set: {b.stageDet.size}"
  printMap b.stageDet
  IO.println s!"--- composite full: results differing in the Calls or StallCount slice, by event: {b.compDet.size}"
  printMap b.compDet
  IO.println s!"--- stand-in alternatives only (named class, not a candidate): {b.standIn} (state, event) pairs"
  IO.println s!"--- theorem 1: steps with no stutter, no legacy step and no Δ class: {b.thm1.size}"
  printMap b.thm1
  IO.println s!"--- Δ steps without a legacy match, by class | event | phase: {b.delta.size}"
  printMap b.delta
