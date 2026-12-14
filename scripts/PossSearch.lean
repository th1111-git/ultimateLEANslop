import UltimateLEAN
import Std.Data.HashMap
/-! Search for phase P3 (Possession). Run: `lake exe posssearch`
(output kept in `scripts/poss-search-output.txt`).

Bounded BFS over the P3 harness (`Reach3 full` restricted to env-reachable edges: Assume_Pos on
some produced input and Calls' Assume; from `start₃` and `start₃air`), depth
`maxDepth`, events `evs`. Executable evidence, not a kernel proof. Reported:
* Possession-stage totality failures under `alphabet` (no result on a produced input), by class,
  each triaged (`triage`) into a named class QP3-* (proposal §5.4), a candidate, the DEC-007
  frame-covered case (QP3-checkNotIn / QP3-callNotOpened named in P3 Step B round 2);
* Possession-stage determinism failures (two different Core results), by clause set: the
  empirical overlap list (the symbolic `core_overlap` is DEFERRED-003);
* Guarantee G2 (`view_assumeCalls`): for every state and event where `Assume_Pos` holds on the
  produced inputs, P1's `Assume_Calls` holds on the projected view;
* Guarantee G3 (StallCount's AS-view) and the Inv-P candidate invariants of proposal §5.2, as
  violations with their first path (Inv-P `firstPossessor` restated after review: 13.6 "they
  must re-establish possession"). -/
open UltimateLEAN.Play UltimateLEAN.Play.Calls UltimateLEAN.Play.P3

deriving instance Hashable for Side, Team, InfCat, VioCat, SlotKind, ThrowKind, PendingCall,
  PlayStatus, CallsSlice, UltimateLEAN.StallCount, Stall.StallClass, Stall.PendingSC,
  Stall.Slice, Catcher, Possession.Flight, Possession.DiscState, Possession.PivotReq,
  Possession.PCall, Possession.Slice, Env3Slice, G3

def maxDepth : Nat := 5

def callReps : List CallType :=
  [.foul .receiving, .foul .dangerous, .infraction .fastCount, .infraction .travel,
   .violation .pick, .turnover .stallOut, .turnover .handover, .turnover .down, .injury .notByOpponent]

def possEvents : List Event :=
  [.utter, .markerLeaves, .markerSwitch, .pivotEstablished false, .pivotEstablished true,
   .claimFastCount, .timeOut .thrower, .possessionEstablished true .rep false, .catchDisc .offence,
   .catchDisc .defence, .catchDisc .both, .catchLost, .discOut, .intentionalDrop false,
   .intentionalDrop true, .handover, .unknowingContinuation, .pickUp true,
   .delayWarning .retrieval .defence, .delayWarning .preStall .defence]

def evs : List E3 :=
  ((callReps.flatMap fun t => [Role.thrower, .marker, .receiver].map fun r =>
      Event.call t r (t == .infraction .travel) .plain) ++
    otherEvents ++ possEvents).map .inl ++ [.inr .injuryChoiceTO]

def r1 {α : Type} [Repr α] (x : α) : String :=
  ((repr x).pretty 100000).replace "UltimateLEAN.Play." "" |>.replace "UltimateLEAN." ""

def evTag : E3 → String
  | .inl (.call t r a tm) => s!"call ({r1 t}) {r1 r} {a} {r1 tm}"
  | .inl e => r1 e
  | .inr e => s!"inr ({r1 e})"

def evHead : E3 → String
  | .inl (.call t _ _ _) => s!"call ({r1 t})"
  | e => evTag e

def discTag : Possession.DiscState → String
  | .notInPlay => "notInPlay" | .held _ => "held" | .inAir _ => "inAir"
  | .caught c _ => s!"caught {r1 c}" | .onGround _ => "onGround" | .awarded _ => "awarded"

def bump (m : Std.HashMap String (Nat × String)) (key ex : String) :
    Std.HashMap String (Nat × String) :=
  match m.get? key with
  | some (n, e) => m.insert key (n + 1, e)
  | none => m.insert key (1, ex)

def printMap (m : Std.HashMap String (Nat × String)) : IO Unit := do
  let l := m.toList.toArray.qsort (fun a b => a.1 < b.1)
  for (k, (n, ex)) in l do
    IO.println s!"  [{n}] {k}"
    IO.println s!"      {ex}"

abbrev Parents := Std.HashMap G3 (Option (G3 × E3))

partial def pathTo (seen : Parents) (g : G3) : List E3 :=
  match seen.getD g none with
  | none => []
  | some (p, e) => pathTo seen p ++ [e]

/-- Guarantee G3 and Inv-P (proposal §5.2): the names of the invariants `g` violates. -/
def invViolations (g : G3) : List String :=
  let s := g.pos
  let piv := s.pivotReq != .none
  (if piv && !(s.disc.isHeld || s.disc.isOnGround || s.disc.isCaught || s.disc.isLoose) then
    ["G3: pivotReq -> held/onGround/caught/awarded"] else []) ++
  (if s.retrievalWarned && !piv then ["G3: retrievalWarned -> pivotReq"] else []) ++
  (if s.pivotAfterTurnover && piv then ["G3: pivotAfterTurnover -> no pivotReq"] else []) ++
  (if s.pcall == .atTen && !(match s.disc with | .awarded _ => true | _ => false) then
    ["Inv-P: pcall = atTen -> awarded"] else []) ++
  (if s.firstPossessor && !(s.disc.isHeld || (s.designated && s.disc.isLoose)) then
    ["Inv-P (restated, 13.6 \"must re-establish possession\"): firstPossessor -> held, or designated and loose"]
   else []) ++
  (if (match s.disc with | .awarded _ => true | _ => false) && s.pivotReq != .afterTurnover then
    ["Inv-P: awarded -> pivotReq = afterTurnover"] else []) ++
  (if s.checkRequired && !Possession.dead (pview g) s then ["Inv-P: checkRequired -> dead"]
   else []) ++
  (if (match s.pcall with | .called13_2 _ _ | .stallOutIncomplete _ => true | _ => false) &&
      g.calls.slot.isNone then ["Inv-P: pcall call snapshot -> Calls slot pending"] else [])

/-- Triage of a Possession no-result (class predicates of proposal §5.4 and the candidates). -/
def triage (g : G3) (e : Event) (i : CallOutcome) : String :=
  let s := g.pos
  let v := pview g
  match e with
  | .pivotEstablished _ => if s.pivotReq == .none then "QP3-pivot" else "residue"
  | .handover | .intentionalDrop true => if !s.firstPossessor then "QP3-transfer" else "residue"
  | .utter => if !Possession.g_r_13_2_2_atTen v s e then "QP3-utter" else "residue"
  | .respond .contest => "QP3-contest"
  | .call (.turnover k) _ _ _ =>
    if !Stall.opensCall i then "QP3-callNotOpened"
    else if k == .stallOut && !Possession.stallOutGuard v s then "QP3-stallOut"
    else if !k.is13_2 then "QP3-report"
    else "residue"
  | .call .. => if !Stall.opensCall i then "QP3-callNotOpened" else "residue"
  | .respond .retract =>
    match s.pcall with
    | .called13_2 _ true | .stallOutIncomplete true =>
      "candidate: retraction after a reading-(a) transfer (15.11 does not say whether it is undone)"
    | _ => "QP3-res"
  | .respond .accept =>
    if v.fastClaimPending then "DEC-007: accept of a 13.4.1 claim (no clause, D2; frame under full)"
    else match i with
      | .resolved _ _ _ _ (.returnToLastNonDisputed t) =>
        if (Possession.throwerTeam s t).isNone then "B9 (no thrower to return to)" else "QP3-res"
      | _ => "QP3-res"
  | .respond _ | .claimAffected | .playOn | .discuss =>
    match i with
    | .resolved _ _ _ _ (.returnToLastNonDisputed t) | .directive (.returnToLastNonDisputed t) =>
      if (Possession.throwerTeam s t).isNone then "B9 (no thrower to return to)" else "QP3-res"
    | _ => "QP3-res"
  | .possessionEstablished _ _ _ =>
    match s.disc with
    | .caught .defence (.pull _) => "candidate (§5.4): the pulling team catches the pull (7.7, P5)"
    | _ => "residue"
  | .check .. => "QP3-checkNotIn"
  | .delayWarning .. => "candidate: a defence delay warning outside 8.5.2's situation (no pivot pending)"
  | _ => "residue"

structure PAcc where
  seen : Parents := {}
  noRes : Std.HashMap String (Nat × String) := {}
  buckets : Std.HashMap String (Nat × String) := {}
  det : Std.HashMap String (Nat × String) := {}
  g2 : Std.HashMap String (Nat × String) := {}
  inv : Std.HashMap String (Nat × String) := {}
  depth : Nat := 0
  edges : Nat := 0

def visit (a : PAcc) (g : G3) (e : E3) (next : Array G3) : PAcc × Array G3 := Id.run do
  let mut a := a
  let mut next := next
  let ex := s!"path: {(pathTo a.seen g).map evTag} then {evTag e}"
  match e with
  | .inl ev =>
    let ins := (posInputs g ev).eraseDups
    if Possession.alphabet ev && !Possession.meaninglessB g.pos ev then
      for i in ins do
        if Possession.assumeB g.pos ev i then
          if (Possession.candidates .alphabet (posAt g) ev i).isEmpty then
            let key := s!"{evHead e} | disc={discTag g.pos.disc} pcall={r1 g.pos.pcall}"
            let b := triage g ev i
            a := { a with noRes := bump a.noRes s!"[{b}] {key}" ex, buckets := bump a.buckets b ex }
          let cc := Possession.coreCandidates (pview g) g.pos ev i
          if (cc.map (·.2)).eraseDups.length ≥ 2 then
            a := { a with det := bump a.det s!"{(cc.map fun (c, _) => r1 c).eraseDups}" ex }
    if ins.any (fun i => Possession.assumeB g.pos ev i) && !Calls.assumeB (cview g) ev then
      a := { a with g2 := bump a.g2 s!"{evTag e} | disc={discTag g.pos.disc}" ex }
  | .inr _ => pure ()
  -- Env-reachability (proposal §5.2: invariants are over env-reachable slices): an edge is
  -- followed only if Assume_Pos holds on some produced input and Calls' Assume holds.
  let envOk := match e with
    | .inl ev => (posInputs g ev).any (fun i => Possession.assumeB g.pos ev i) && Calls.assumeB (cview g) ev
    | .inr _ => true
  let cs := if envOk then (cands3 .full g e).eraseDups else []
  for g' in cs do
    a := { a with edges := a.edges + 1 }
    if !a.seen.contains g' then
      a := { a with seen := a.seen.insert g' (some (g, e)) }
      for v in invViolations g' do
        a := { a with inv := bump a.inv v s!"path: {(pathTo a.seen g).map evTag} then {evTag e}" }
      next := next.push g'
  return (a, next)

def search : PAcc := Id.run do
  let mut a : PAcc := { seen := ((({} : Parents).insert start₃ none).insert start₃air none) }
  let mut frontier : Array G3 := #[start₃, start₃air]
  for d in [0:maxDepth] do
    if frontier.isEmpty then break
    let mut next : Array G3 := #[]
    for g in frontier do
      for e in evs do
        (a, next) := visit a g e next
    a := { a with depth := d + 1 }
    frontier := next
  return a

def main : IO Unit := do
  let a := search
  IO.println s!"=== P3 bounded BFS over Reach3 full (start₃, start₃air): {a.seen.size} states (depth {a.depth}), {a.edges} edges, {evs.length} events per state"
  IO.println s!"--- Possession stage, alphabet: no result on an input with Assume_Pos, non-meaningless: triage buckets (named classes QP3-*, candidates, residue): {a.buckets.size}"
  printMap a.buckets
  IO.println s!"--- the same, by [bucket] event (call: type only) | disc | pcall: {a.noRes.size}"
  printMap a.noRes
  IO.println s!"--- Possession stage: two different Core results, by clause set (empirical overlap list): {a.det.size}"
  printMap a.det
  IO.println s!"--- G2 (view_assumeCalls) violations: Assume_Pos holds but Assume_Calls fails on the projected view: {a.g2.size}"
  printMap a.g2
  IO.println s!"--- G3 / Inv-P violations (first path): {a.inv.size}"
  printMap a.inv
