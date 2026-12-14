import UltimateLEAN
import Std.Data.HashMap
/-! Search for phase P4 (Field). Run: `lake exe fieldsearch [depth]`
(output kept in `scripts/field-search-output.txt`).

Bounded BFS over the P4 harness (`Reach4 ag full`, restricted to env-reachable edges: Calls'
Assume, Assume_Pos and Assume_Field on some produced input; from `start₄` and `start₄air`), run
twice: with the switchable layer `AfterGoal` on (`ag = true`) and off. Executable evidence, not a
kernel proof. Reported per run:
* FieldLoc no-results under `alphabet` (non-meaningless, Assume_Field), triaged into the named
  classes QP4-* / `Field.QP4_move` / candidates / residue;
* FieldLoc determinism failures (two different Core results), by clause set (the empirical
  overlap list; the symbolic sufficient list is `Field.Loc.core_overlap`);
* Possession determinism failures on the P4 harness (the B6 pairs read `discAtPivot`);
* Possession no-results on the P4 harness, by event head and disc (not triaged here; the P3
  triage is `scripts/PossSearch.lean`);
* candidate observations (F2, F12, F18, pick-up with a pending location, Calls' A-goal);
* Inv-F violations (proposal §4.2), first path.
Failures present only with the layer off are listed as "masked pending P5". -/
open UltimateLEAN.Play UltimateLEAN.Play.Calls UltimateLEAN.Play.P4

deriving instance Hashable for Side, Team, InfCat, VioCat, SlotKind, ThrowKind, PendingCall,
  PlayStatus, CallsSlice, UltimateLEAN.StallCount, Stall.StallClass, Stall.PendingSC,
  Stall.Slice, Catcher, Possession.Flight, Possession.DiscState, Possession.PivotReq,
  Possession.PCall, Possession.Slice, Zone, Field.TLKind, Field.PivotLoc, Field.PullHist,
  Field.CallSnap, Field.Loc.Slice, Field.Score.Slice, Env4Slice, G4

def callReps : List CallType :=
  [.foul .receiving, .foul .dangerous, .infraction .fastCount, .infraction .travel,
   .violation .pick, .turnover .stallOut, .turnover .handover, .turnover .down,
   .turnover .assist, .goal, .injury .notByOpponent]

def spots : List (Spot × Bool) :=
  [(.field .central, false), (.field .attackEZ, false), (.field .attackEZ, true),
   (.field .defendEZ, false), (.outside .central, false), (.outside .attackEZ, false)]

def possEvents : List Event :=
  [.utter, .markerLeaves, .markerSwitch, .pivotEstablished false, .pivotEstablished true,
   .claimFastCount, .timeOut .thrower, .catchDisc .offence, .catchDisc .defence,
   .catchDisc .both, .catchLost, .discOut, .intentionalDrop false, .intentionalDrop true,
   .handover, .unknowingContinuation, .pickUp true, .delayWarning .retrieval .defence,
   .delayWarning .preStall .defence] ++
  spots.map (fun (sp, gc) => .possessionEstablished true sp gc)

def fieldEvents : List Event :=
  [.discDown .attackEZ, .discDown .defendEZ, .discDown .out, .discRolls .central,
   .discRolls .attackEZ, .discRolls .defendEZ, .discContact .offence false,
   .discContact .defence true, .requestContactPoint .offence, .requestContactPoint .defence,
   .pivotDispute, .signalBrick, .signalGoalLine, .fake, .stayOrMove false, .stayOrMove true,
   .turnoverLocationIn .central, .turnoverLocationIn .attackEZ, .turnoverLocationIn .defendEZ,
   .turnoverLocationIn .out]

def evs : List E4 :=
  ((callReps.flatMap fun t => [Role.thrower, .marker, .receiver].map fun r =>
      Event.call t r (t == .infraction .travel) .plain) ++
    otherEvents ++ possEvents ++ fieldEvents).eraseDups.map .inl ++ [.inr .injuryChoiceTO]

def r1 {α : Type} [Repr α] (x : α) : String :=
  ((repr x).pretty 100000).replace "UltimateLEAN.Play." "" |>.replace "UltimateLEAN." ""

def evTag : E4 → String
  | .inl (.call t r a tm) => s!"call ({r1 t}) {r1 r} {a} {r1 tm}"
  | .inl e => r1 e
  | .inr e => s!"inr ({r1 e})"

def evHead : E4 → String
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

def printMasked (on off : Std.HashMap String (Nat × String)) : IO Unit := do
  let l := off.toList.toArray.qsort (fun a b => a.1 < b.1)
  for (k, (n, ex)) in l do
    if !on.contains k then
      IO.println s!"  [{n}] {k}"
      IO.println s!"      {ex}"

abbrev Parents := Std.HashMap G4 (Option (G4 × E4))

partial def pathTo (seen : Parents) (g : G4) : List E4 :=
  match seen.getD g none with
  | none => []
  | some (p, e) => pathTo seen p ++ [e]

def deadB (g : G4) : Bool := Possession.dead (pview g) g.pos

/-- Inv-F (proposal §4.2), candidate invariants. -/
def invViolations (g : G4) : List String :=
  let l := g.loc
  (if l.tlKind.isSome && !(g.pos.pivotReq == .afterTurnover || l.pivotLoc == .established) then
    ["Inv-F: tlKind ≠ none → pivotReq = afterTurnover ∨ pivotLoc = established"] else []) ++
  (if (l.pivotLoc == .choice13_11 || l.pivotLoc == .choice7_12) && l.determined then
    ["Inv-F: pivotLoc ∈ {choice13_11, choice7_12} → ¬determined"] else []) ++
  (if l.touchedOB && l.tlKind.isNone then ["Inv-F: touchedOB → tlKind ≠ none"] else []) ++
  (if l.pull != .none && !g.pos.disc.pullFlag then ["Inv-F: pull ≠ none → disc.pullFlag"]
   else [])

/-- Triage of a FieldLoc no-result (proposal §4.5). -/
def triage (g : G4) (e : Event) (po : Possession.PosOut) : String :=
  let l := g.loc
  match e with
  | .fake => "QP4-act (fake outside a pending 13.11 choice)"
  | .stayOrMove _ =>
    if deadB g then "Field.QP4_move (8.1.5: stayOrMove in dead play, no pending 13.11 choice)"
    else "QP4-act (stayOrMove in live play, no pending 13.11 choice)"
  | .signalBrick | .signalGoalLine => "QP4-lateSignal"
  | .call .. | .respond _ | .claimAffected | .utter =>
    if !po.turnover then "QP4-noTurnover" else "residue"
  | .unknowingContinuation =>
    let v := lview g
    if v.acceptedTurnover || v.uncalledTurnover then
      (if l.tlKind.isNone then "candidate F19/F2: 13.12 after a turnover with no 13.7 case"
       else "candidate F19: 13.12 with no turnover-location candidate")
    else "QP4-noTurnover"
  | _ => "residue"

structure FAcc where
  seen : Parents := {}
  noRes : Std.HashMap String (Nat × String) := {}
  buckets : Std.HashMap String (Nat × String) := {}
  det : Std.HashMap String (Nat × String) := {}
  posDet : Std.HashMap String (Nat × String) := {}
  posNoRes : Std.HashMap String (Nat × String) := {}
  obs : Std.HashMap String (Nat × String) := {}
  inv : Std.HashMap String (Nat × String) := {}
  depth : Nat := 0
  edges : Nat := 0

def visit (ag : Bool) (a : FAcc) (g : G4) (e : E4) (next : Array G4) : FAcc × Array G4 := Id.run do
  let mut a := a
  let mut next := next
  if !gate ag g e then return (a, next)
  let ex := s!"path: {(pathTo a.seen g).map evTag} then {evTag e}"
  let mut envOk := true
  match e with
  | .inl ev =>
    let cOk := Calls.assumeB (cview g) ev
    let mut anyPos := false
    let mut anyLoc := false
    if g.score.goal.isSome && !afterGoalAdmits e then
      a := { a with obs := bump a.obs "A-goal (Calls' Assume) violated: an event outside AfterGoal's list after a goal" ex }
    for (_, oc, _) in (callsC .full g e).eraseDups do
      let pa := Possession.assumeB g.pos ev oc
      if pa then anyPos := true
      if pa && Possession.alphabet ev && !Possession.meaninglessB g.pos ev then
        if (Possession.candidates .alphabet (pview g, g.pos) ev oc).isEmpty then
          a := { a with posNoRes := bump a.posNoRes s!"{evHead e} | disc={discTag g.pos.disc} pcall={r1 g.pos.pcall}" ex }
        let pc := Possession.coreCandidates (pview g) g.pos ev oc
        if (pc.map (·.2)).eraseDups.length ≥ 2 then
          a := { a with posDet := bump a.posDet s!"{(pc.map fun (c, _) => r1 c).eraseDups}" ex }
      if pa then
        for (_, po, _) in (posC .full g e oc).eraseDups do
          let i : Field.Loc.Input := (oc, po)
          let v := lview g
          if Field.Loc.assumeB v ev i then
            anyLoc := true
            if po.cause == some .returned then
              a := { a with obs := bump a.obs "F2: a turnover with cause `returned` (no 13.7 case)" ex }
            if Field.Loc.alphabet ev && !Field.Loc.meaninglessB v g.loc ev then
              let cc := Field.Loc.coreCandidates v g.loc ev i
              if cc.isEmpty then
                let b := triage g ev po
                a := { a with buckets := bump a.buckets b ex,
                              noRes := bump a.noRes s!"[{b}] {evHead e} | disc={discTag g.pos.disc} pivotLoc={r1 g.loc.pivotLoc} tlKind={r1 g.loc.tlKind}" ex }
              if (cc.map (·.2)).eraseDups.length ≥ 2 then
                a := { a with det := bump a.det s!"{(cc.map fun (c, _) => r1 c).eraseDups}" ex }
    envOk := cOk && anyPos && anyLoc
  | .inr _ => pure ()
  let cs := if envOk then (cands4 ag .full g e).eraseDups else []
  for g' in cs do
    a := { a with edges := a.edges + 1 }
    if !a.seen.contains g' then
      a := { a with seen := a.seen.insert g' (some (g, e)) }
      let ex' := s!"path: {(pathTo a.seen g).map evTag} then {evTag e}"
      for v in invViolations g' do
        a := { a with inv := bump a.inv v ex' }
      if g'.loc.tlKind == some .thrower && g'.loc.tlZone.isNone then
        a := { a with obs := bump a.obs "F18: a 13.7.3 turnover whose thrower location is not yet known" ex' }
      if g'.score.goal.isSome && !g.score.goal.isSome then
        a := { a with obs := bump a.obs s!"goal scored (14.1) on {evHead e}, pivotLoc={r1 g'.loc.pivotLoc}" ex' }
      if g'.score.goal.isSome && g'.calls.slot.isNone && g'.calls.status == .clear &&
          (match e with | .inl (.check _ _) => true | _ => false) then
        a := { a with obs := bump a.obs "F12: goal = true still set after a check-in with no call pending" ex' }
      if (Field.tlCandidates g'.loc false).length ≥ 2 then
        a := { a with obs := bump a.obs "F1: two turnover-location candidates" ex' }
      next := next.push g'
  return (a, next)

def search (ag : Bool) (maxDepth : Nat) (seeds : Array G4 := #[start₄, start₄air]) : FAcc := Id.run do
  let mut a : FAcc := { seen := seeds.foldl (fun m g => m.insert g none) ({} : Parents) }
  let mut frontier : Array G4 := seeds
  for d in [0:maxDepth] do
    if frontier.isEmpty then break
    let mut next : Array G4 := #[]
    for g in frontier do
      for e in evs do
        (a, next) := visit ag a g e next
    a := { a with depth := d + 1 }
    frontier := next
  return a

def report (ag : Bool) (a : FAcc) (from_ : String := "start₄, start₄air") : IO Unit := do
  IO.println s!"=== P4 bounded BFS over Reach4 {ag} full ({from_}), AfterGoal {if ag then "on" else "off"}: {a.seen.size} states (depth {a.depth}), {a.edges} edges, {evs.length} events per state"
  IO.println s!"--- FieldLoc, alphabet: no result (Assume_Field, non-meaningless): triage buckets: {a.buckets.size}"
  printMap a.buckets
  IO.println s!"--- the same, by [bucket] event | disc | pivotLoc | tlKind: {a.noRes.size}"
  printMap a.noRes
  IO.println s!"--- FieldLoc: two different Core results, by clause set (empirical overlap list): {a.det.size}"
  printMap a.det
  IO.println s!"--- Possession (P4 harness): two different Core results, by clause set: {a.posDet.size}"
  printMap a.posDet
  IO.println s!"--- Possession (P4 harness), alphabet: no result, by event | disc | pcall: {a.posNoRes.size}"
  printMap a.posNoRes
  IO.println s!"--- candidate observations (first path): {a.obs.size}"
  printMap a.obs
  IO.println s!"--- Inv-F violations (first path): {a.inv.size}"
  printMap a.inv

def maskedReport (on off : FAcc) : IO Unit := do
  IO.println "=== masked pending P5: present with AfterGoal off, absent with it on"
  IO.println "--- FieldLoc no-result buckets"
  printMasked on.noRes off.noRes
  IO.println "--- FieldLoc determinism sets"
  printMasked on.det off.det
  IO.println "--- Possession determinism sets"
  printMasked on.posDet off.posDet
  IO.println "--- Possession no-results"
  printMasked on.posNoRes off.posNoRes
  IO.println "--- candidate observations"
  printMasked on.obs off.obs
  IO.println "--- Inv-F"
  printMasked on.inv off.inv

/-- Goal states reached by the kernel-checked paths of `FieldWitness.lean` (a goal needs five
steps from `start₄`, beyond the main depth): the receiver's goal of `pF12` and the Callahan goal
`pF23`. The post-goal run explores from them (the paths themselves are `w_F12`, `w_F23`). -/
def goalSeeds : Array G4 :=
  #[wit (pF5 ++ [ev (.possessionEstablished true (.field .attackEZ) true)]), wit pF23,
    -- third seed (rules-reviewer, P4 Step B round 1): F12's contested-goal state
    wit pF12]

def main (args : List String) : IO Unit := do
  let d := (args.head? >>= String.toNat?).getD 4
  let dg := ((args.drop 1).head? >>= String.toNat?).getD 3
  let on := search true d
  report true on
  let off := search false d
  report false off
  maskedReport on off
  IO.println s!"##### post-goal run: from the three goal states of `goalSeeds` (goal = {goalSeeds.toList.map (fun g => repr g.score.goal)}), depth {dg}"
  let gon := search true dg goalSeeds
  report true gon "goalSeeds"
  let goff := search false dg goalSeeds
  report false goff "goalSeeds"
  maskedReport gon goff
