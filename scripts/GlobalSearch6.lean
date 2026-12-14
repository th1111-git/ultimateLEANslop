import UltimateLEAN
import Std.Data.HashMap
/-! Global search for phase P6 (Stoppages). Run:
`lake exe globalsearch6 [depthPre] [depthSeed] [ta]` (output kept in
`scripts/global6-search-output.txt`).

Bounded BFS over the P6 global model (`Reach6 ag ta full n`) from `start₆ ⟨A, _⟩ n` and
`start₆ ⟨B, _⟩ n` (run G-pre) and from the prefix seeds `airPrefix6`, `catchPrefix6`,
`catchBase6` for both receivers (run G-seed), for n ∈ {0, 1, 2}, `AfterGoal` on, `TOAccounting`
`ta` (default on). Executable evidence, not a kernel proof. Reported per run:
* per module, no result under `alphabet` (for an input the upstream modules produce, not
  Meaningless for the module), with Stoppages' triage (named classes QP6-*, L candidates,
  residue);
* per module, two different Core results on one input (by clause set);
* global: no successor under `alphabet`, two different successors under `full`;
* synchronisation: `granted_sync`, `tech_sync` (both clauses), `newPoint_sync` (with Stoppages);
* Inv-ST candidate invariants; the unequal counter pairs `(toLeftA, toLeftB)` reached (DEC-033);
* events with no Core step (coverage). -/
open UltimateLEAN.Play UltimateLEAN.Play.Calls UltimateLEAN.Play.P6

abbrev PEv := UltimateLEAN.Play.Event

deriving instance Hashable for Side, Team, InfCat, VioCat, SlotKind, ThrowKind, PendingCall,
  PlayStatus, CallsSlice, UltimateLEAN.StallCount, Stall.StallClass, Stall.PendingSC,
  Stall.Slice, Catcher, Possession.Flight, Possession.DiscState, Possession.PivotReq,
  Possession.PCall, Possession.Slice, Zone, Field.TLKind, Field.PivotLoc, Field.PullHist,
  Field.CallSnap, Field.Loc.Slice, Field.Score.Slice, Start.FSState, Start.Slice, InjuryCause,
  Stop.TOPhase, Stop.InjKind, Stop.InjStatus, Stop.InjRec, Stop.Slice, G6

def callReps : List CallType :=
  [.foul .receiving, .infraction .fastCount, .infraction .travel, .violation .pick,
   .violation .falseStart, .turnover .stallOut, .turnover .down, .goal, .injury .notByOpponent,
   .injury .byOpponent, .injury .byOpponentFoul, .technical]

def spots : List (Spot × Bool) :=
  [(.field .central, false), (.field .attackEZ, true), (.outside .central, false)]

def evsA : List PEv :=
  [.respond .accept, .respond .contest, .respond .retract, .respond (.cannotAgree .current),
   .check .defenderTouch true, .pass, .pickUp true, .discDown .central, .discDown .out,
   .utter, .markerSwitch, .pivotEstablished true, .catchDisc .offence, .catchDisc .defence,
   .catchLost, .discOut, .unknowingContinuation]

def evsB : List PEv :=
  [.signalReady .offence, .signalReady .defence, .pullReleased, .pointStarts,
   .timeOut .thrower, .timeOut .receiver, .timeOut .marker, .timeOutEnds]

def evsC : List PEv :=
  [.substitute .thrower false, .substitute .marker false, .substitute .receiver false,
   .substitute .receiver true, .substitute .marker true]

def evsD : List PEv :=
  [.playerChoice .stay, .playerChoice .sub, .playerChoice .chargeTO,
   .affectsPlay false, .affectsPlay true, .injuryDrop, .equipmentFix .thrower, .equipmentFix .marker,
   .limitExceeded (.wound .thrower), .limitExceeded (.wound .marker)]

def evs : List PEv :=
  ((callReps.flatMap fun t => [Role.thrower, .marker, .receiver].map fun r =>
      UltimateLEAN.Play.Event.call t r (t == CallType.infraction .travel) .plain) ++
    evsA ++ evsB ++ evsC ++ evsD ++
    spots.map (fun (sp, gc) => UltimateLEAN.Play.Event.possessionEstablished true sp gc) ++
    [UltimateLEAN.Play.Event.possessionEstablished false (.field .central) false]).eraseDups

def r1 {α : Type} [Repr α] (x : α) : String :=
  ((repr x).pretty 100000).replace "UltimateLEAN.Play." "" |>.replace "UltimateLEAN." ""

def evTag : PEv → String
  | .call t r a tm => s!"call ({r1 t}) {r1 r} {a} {r1 tm}"
  | e => r1 e

def evHead : PEv → String
  | .call t _ _ _ => s!"call ({r1 t})"
  | e => evTag e

def discTag : Possession.DiscState → String
  | .notInPlay => "notInPlay" | .held _ => "held" | .inAir (.pull t) => s!"inAir pull {t}"
  | .inAir _ => "inAir pass" | .caught c _ => s!"caught {r1 c}" | .onGround _ => "onGround"
  | .awarded _ => "awarded"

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

abbrev Parents := Std.HashMap G6 (Option (G6 × PEv))

partial def pathTo (seen : Parents) (g : G6) : List PEv :=
  match seen.getD g none with
  | none => []
  | some (p, e) => pathTo seen p ++ [e]

/-- Stoppages' triage of a no-result (§4.3: named classes, L candidates, residue). -/
def stopTriage (g : G6) (e : PEv) (oc : CallOutcome) : String :=
  let s := g.stop
  let v := stview g
  if (match oc with | .made .attempt _ _ => true | _ => false) then
    "QP6-attempt (Calls stops play on a 16.1 attempt; DEC-036)"
  else
  match e with
  | .call (.injury _) .. =>
    if !Stop.injuryOpened oc then "QP6-call (Calls did not open the call)"
    else if s.inj.isSome then "L33 (limitation: a second injury while a record is open)"
    else "residue"
  | .call .technical .. => if !Stop.technicalOpened oc then "QP6-call" else "residue"
  | .check .. =>
    if !Stop.checkedInB oc then "QP6-check (no check-in)"
    else if Stop.choiceOrSubPending s then "L27 (a) (check-in with a choice or chosen substitution pending)"
    else if s.techAfter then "L27 (b) (check-in before the 19.2.3 judgment)"
    else if s.phase == .pre || s.phase == .running then "L35 (check-in during a time-out)"
    else "residue"
  | .markerSwitch => "QP6-switch"
  | .unknowingContinuation => "QP6-cont"
  | .possessionEstablished .. | .discDown _ =>
    if !Stop.injuryContinuationEnded oc then "QP6-phys"
    else match s.inj with
      | some { kind := .injury .byOpponentFoul, .. } => "L8 (19.1.6 with a foul by an opponent)"
      | _ => "residue"
  | .timeOutEnds =>
    if v.fsRestart then "QP6-fsTO (the end of 7.5.1's R-full time-out)" else "residue"
  | .timeOut r =>
    if v.disc == .notInPlay && v.readyBoth then "L2 = GAP-015 (d) (between both signals and the pull)"
    else if r != .thrower then "L4 (a non-thrower's time-out after the pull)"
    else if v.disc.isOnGround || v.disc.isAwarded then
      "L4 (no player in possession after the pull: the disc is loose)"
    else if v.disc.isInAir || v.disc.isCaught then "L37 (the thrower, pass in the air, time-outs left)"
    else if v.goal then "residue (after a goal)"
    else "residue"
  | .playerChoice c =>
    if Stop.qp6Option s e then "QP6-option (a choice the applicable clause does not offer, or a second choice)"
    else match s.inj with
    | some q =>
      if q.status == .continuing then "GAP-026 (a) (a choice while 19.1.6's play continues)"
      else match q.kind, c with
        | .injury .notByOpponent, .chargeTO => "L6 / GAP-013 (charge with none left)"
        | .wound, .chargeTO => "L6 / GAP-013 (wound: charge with none left)"
        | _, _ => if g.calls.status == .continuing then "residue (Calls continuing)" else "residue"
    | none => "residue"
  | .substitute _ _ => "L19 (a substitution with no 19.3 right, record or equipment)"
  | .equipmentFix _ =>
    if v.live then "L17 (equipment in live play, attempt slot occupied)" else "L38 (equipment in dead play without a stoppage)"
  | .limitExceeded (.wound _) =>
    if s.inj.isSome then "L33 (limitation)" else "residue (wound limit, no stoppage: Meaningless)"
  | .pointStarts =>
    if Stop.choicePending s then "L34 (a) (choice pending at the next point)" else "residue"
  | _ => "residue"

/-- Inv-ST (§4.2), candidate invariants. -/
def invViolations (n : Fin 3) (g : G6) : List String :=
  let s := g.stop
  (if s.toLeftA > n || s.toLeftB > n then ["Inv-ST: toLeft ≤ n"] else []) ++
  (if s.phase == .running && !(g.stall.pending.any (·.cls == .timeOut)) then
    ["Inv-ST: phase = running → StallCount pending snapshot of class timeOut (expected to fail: L30)"]
   else []) ++
  (if s.techAfter && !(g.calls.slot.any (·.kind == .technical)) then
    ["Inv-ST: techAfter → a technical slot pending in Calls"] else [])

def diffTag (a b : G6) : String :=
  let l := (if a.calls != b.calls then ["Calls"] else []) ++
    (if a.sop != b.sop then ["Start"] else []) ++ (if a.stop != b.stop then ["Stop"] else []) ++
    (if a.pos != b.pos then ["Pos"] else []) ++ (if a.loc != b.loc then ["Loc"] else []) ++
    (if a.score != b.score then ["Score"] else []) ++
    (if a.stall != b.stall then ["Stall"] else [])
  s!"{l}"

structure SAcc where
  seen : Parents := {}
  modNoRes : Std.HashMap String (Nat × String) := {}
  modDet : Std.HashMap String (Nat × String) := {}
  globNoRes : Std.HashMap String (Nat × String) := {}
  globDet : Std.HashMap String (Nat × String) := {}
  sync : Std.HashMap String (Nat × String) := {}
  inv : Std.HashMap String (Nat × String) := {}
  buckets : Std.HashMap String (Nat × String) := {}
  pairs : Std.HashMap String (Nat × String) := {}
  covered : Std.HashMap String Unit := {}
  depth : Nat := 0
  edges : Nat := 0

def clauseSet {α β : Type} [Repr α] [BEq β] (l : List (α × β)) : Option String :=
  if (l.map (·.2)).eraseDups.length ≥ 2 then some s!"{(l.map fun (c, _) => r1 c).eraseDups}"
  else none

/-- A Possession / StallCount no-result row is reported here only if it is P6-relevant: a P6 event,
or a state in which Stoppages' slice is not at rest (the other rows were reported in P5). -/
def p6Relevant (g : G6) (e : PEv) : Bool :=
  (match e with
   | .playerChoice _ | .affectsPlay _ | .injuryDrop | .equipmentFix _ | .limitExceeded (.wound _)
   | .timeOut _ | .timeOutEnds | .substitute _ _ => true
   | _ => false) ||
  g.stop.phase != .none || g.stop.inj.isSome || g.stop.techAfter || g.stop.oppMay.isSome

/-- Possession's no-result on a P6 event outside its situation (the proposal's §4.1 Meaningless
items, now Possession's since `injuryDrop` left Stoppages' alphabet). -/
def posMeaningless (g : G6) (e : PEv) : Bool :=
  match e with
  | .affectsPlay _ => !g.stop.techAfter
  | .injuryDrop => !(injuredHolder g.stop g.pos.offence && g.pos.disc.isHeld)
  | _ => false

def visit (ta : Bool) (n : Fin 3) (a : SAcc) (g : G6) (e : PEv) (next : Array G6) :
    SAcc × Array G6 := Id.run do
  let mut a := a
  let mut next := next
  if !gate true g e then return (a, next)
  let ex := s!"path: {(pathTo a.seen g).map evTag} then {evTag e}"
  let key := s!"{evHead e} | disc={discTag g.pos.disc}"
  for (_, oc, _) in (callsC .full g e).eraseDups do
    -- Stoppages
    let v := stview g
    if Stop.assumeB v e oc && Stop.alphabet e && !Stop.meaninglessB v g.stop e then
      if (Stop.candidates .alphabet (v, g.stop) e oc).isEmpty then
        a := { a with modNoRes := bump a.modNoRes s!"Stop | {key} phase={r1 g.stop.phase}" ex }
        a := { a with buckets := bump a.buckets s!"Stop | {stopTriage g e oc}" ex }
      match clauseSet (Stop.coreCandidates v g.stop e oc) with
      | some s => a := { a with modDet := bump a.modDet s!"Stop {s}" ex }
      | none => pure ()
    -- Possession
    if Possession.assumeB g.pos e oc && Possession.alphabet e &&
        !Possession.meaninglessB g.pos e (newPointDue g) && !posMeaningless g e then
      if (Possession.candidates .alphabet (pview g, g.pos) e oc).isEmpty && p6Relevant g e then
        a := { a with modNoRes := bump a.modNoRes s!"Pos | {key}" ex }
      match clauseSet (Possession.coreCandidates (pview g) g.pos e oc) with
      | some s => a := { a with modDet := bump a.modDet s!"Pos {s}" ex }
      | none => pure ()
    -- Calls on the DEC-036 attempt events
    if Calls.isAttemptEvent e && (Calls.candidates .alphabet (cview g, g.calls) e).isEmpty then
      let cls := if qp1NoAttempt g e then "QP1-noAttempt (play not live)"
        else if a21Attempt g e then "A21 (live, slot occupied)" else "residue"
      a := { a with buckets := bump a.buckets s!"Calls | {cls}" ex }
    -- StartOfPlay
    if Start.assumeB (spview g) e oc && Start.alphabet e &&
        (Start.candidates .alphabet (spview g, g.sop) e oc).isEmpty then
      a := { a with modNoRes := bump a.modNoRes s!"Start | {key}" ex }
    -- tech_sync on every Calls outcome
    let st1 := Stop.guard .r_19_2_3_1 v g.stop e oc
    let ps1 := Possession.guard .r_19_2_3_1 (pview g) g.pos e oc
    if st1 != ps1 then a := { a with sync := bump a.sync "tech_sync (19.2.3.1) broken" ex }
    let st2 := Stop.guard .r_19_2_3_2 v g.stop e oc
    let ps2 := Possession.guard .r_19_2_3_2 (pview g) g.pos e oc
    if st2 != ps2 then
      a := { a with sync := bump a.sync s!"tech_sync (19.2.3.2) one-sided: Stop {st2}, Pos {ps2} (L39: transferring-branch artefact if the disc is on the ground; weak candidate before the pull) disc={discTag g.pos.disc}" ex }
  -- StallCount (on its produced inputs)
  for i in (stallInputs ta g e).eraseDups do
    if (Stall.candidates .alphabet (sview g, g.stall) e i).isEmpty && Stall.alphabet e &&
        p6Relevant g e then
      a := { a with modNoRes := bump a.modNoRes s!"Stall | {key} phase={r1 g.stop.phase}" ex }
    match clauseSet ((Stall.coreCandidates (sview g) g.stall e i).map fun (c, s) => (c, s)) with
    | some s => a := { a with modDet := bump a.modDet s!"Stall {s}" ex }
    | none => pure ()
  -- newPoint_sync with Stoppages
  if e == .pointStarts then
    if Start.g_r_4_5 (spview g) e && !Stop.g_r_4_5 (stview g) g.stop e then
      a := { a with sync := bump a.sync "newPoint_sync: Stoppages' r_4_5 does not fire (L34 (a))" ex }
  if !a.covered.contains (evTag e) && (cands6C ta .full g e).any (·.2) then
    a := { a with covered := a.covered.insert (evTag e) () }
  let cs := (cands6 true ta .full g e).eraseDups
  if (cands6 true ta .alphabet g e).isEmpty && p6Relevant g e && !posMeaningless g e &&
      !Stop.meaninglessB (stview g) g.stop e then
    a := { a with globNoRes := bump a.globNoRes key ex }
  if cs.length ≥ 2 then
    let d := match cs with | c :: rest => rest.map (diffTag c) | [] => []
    a := { a with globDet := bump a.globDet s!"{key} differ: {d.eraseDups}" ex }
  for g' in cs do
    a := { a with edges := a.edges + 1 }
    -- granted_sync: a granted time-out starts StallCount's snapshot only with r_20_3's result
    if g'.stop.phase == .running && g.stop.phase != .running && e == .timeOut .thrower &&
        !(g'.stall.pending.any (·.cls == .timeOut)) then
      a := { a with sync := bump a.sync "granted_sync: 20.3 granted but no StallCount snapshot" ex }
    if !a.seen.contains g' then
      a := { a with seen := a.seen.insert g' (some (g, e)) }
      let ex' := s!"path: {(pathTo a.seen g).map evTag} then {evTag e}"
      for vio in invViolations n g' do
        a := { a with inv := bump a.inv vio ex' }
      if g'.stop.toLeftA != g'.stop.toLeftB then
        a := { a with pairs := bump a.pairs s!"(toLeftA, toLeftB) = ({g'.stop.toLeftA}, {g'.stop.toLeftB})" ex' }
      next := next.push g'
  return (a, next)

def search (ta : Bool) (n : Fin 3) (maxDepth : Nat) (seeds : Array G6) : SAcc := Id.run do
  let mut a : SAcc := { seen := seeds.foldl (fun m g => m.insert g none) ({} : Parents) }
  let mut frontier : Array G6 := seeds
  for d in [0:maxDepth] do
    if frontier.isEmpty then break
    let mut next : Array G6 := #[]
    for g in frontier do
      for e in evs do
        (a, next) := visit ta n a g e next
    a := { a with depth := d + 1 }
    frontier := next
  return a

def report (name : String) (a : SAcc) : IO Unit := do
  IO.println s!"=== {name}: {a.seen.size} states (depth {a.depth}), {a.edges} edges, {evs.length} events per state"
  IO.println s!"--- Stoppages no-result triage (named classes, L candidates, residue): {a.buckets.size}"
  printMap a.buckets
  IO.println s!"--- per module, alphabet: no result (module | event | disc ...; Possession / StallCount rows only if P6-relevant): {a.modNoRes.size}"
  printMap a.modNoRes
  IO.println s!"--- per module: two different Core results (clause set): {a.modDet.size}"
  printMap a.modDet
  IO.println s!"--- global, alphabet: no successor (event | disc; P6-relevant, not Meaningless): {a.globNoRes.size}"
  printMap a.globNoRes
  IO.println s!"--- global, full: two different successors (event | disc, differing slices): {a.globDet.size}"
  printMap a.globDet
  IO.println s!"--- synchronisation (granted_sync, tech_sync, newPoint_sync): {a.sync.size}"
  printMap a.sync
  IO.println s!"--- Inv-ST violations (first path): {a.inv.size}"
  printMap a.inv
  IO.println s!"--- unequal counter pairs reached (DEC-033): {a.pairs.size}"
  printMap a.pairs
  let unc := evs.filter fun e => !a.covered.contains (evTag e)
  IO.println s!"--- coverage: events with no Core step in this run: {unc.length}"
  for e in unc do IO.println s!"  {evTag e}"

def main (args : List String) : IO Unit := do
  let d := (args.head? >>= String.toNat?).getD 3
  let ds := ((args.drop 1).head? >>= String.toNat?).getD 3
  let ta := ((args.drop 2).head? >>= String.toNat?).getD 1 != 0
  IO.println s!"P6 global search: AfterGoal on, TOAccounting {if ta then "on" else "off"}; G-pre depth {d}, G-seed depth {ds}"
  for n in [(0 : Fin 3), 1, 2] do
    let pre := search ta n d #[start₆ ⟨.A, .e1⟩ n, start₆ ⟨.B, .e1⟩ n]
    report s!"G-pre n = {n} (start₆ A, start₆ B)" pre
    let seeds : Array G6 := #[airPrefix6, catchPrefix6, catchBase6].flatMap fun p =>
      #[wit6 true ta n .A p, wit6 true ta n .B p]
    let sd := search ta n ds seeds
    report s!"G-seed n = {n} (airPrefix6, catchPrefix6, catchBase6 × 2 receivers)" sd
