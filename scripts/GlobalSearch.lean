import UltimateLEAN
import Std.Data.HashMap
/-! Global search for phase P5 (StartOfPlay and the global start). Run:
`lake exe globalsearch [depth] [seedDepth]` (output kept in `scripts/global-search-output.txt`).

Bounded BFS over the P5 global model (`Reach5 ag full`), from the global starts `start₅ ⟨A, _⟩`
and `start₅ ⟨B, _⟩` (run G-pre), and from the prefix seeds `airPrefix`, `landPrefix`,
`catchPrefix`, `oobPrefix` for both receivers (run G-seed), and from goal seeds reached from the
global start (run G-goal). Each run is done with the switchable layer `AfterGoal` on and off.
Executable evidence, not a kernel proof. Reported per run:
* per module, no result under `alphabet` (for an input the upstream modules produce, and not
  Meaningless for the module's `pointStarts` test), by module | event head | disc;
* per module, two different Core results on one input (by clause set);
* global: no successor under `alphabet` (by event head | disc), and two different global
  successors under `full` (by the set of modules whose slice differs);
* synchronisation checks (`newPoint_sync`, `fs_sync` (a) / (b)), Calls' A-goal, Inv-SP;
* QP5-afterGoal triage of the layer-off entries absent with the layer on. -/
open UltimateLEAN.Play UltimateLEAN.Play.Calls UltimateLEAN.Play.P5
open UltimateLEAN.Play.P4 (Env4Slice Env4Evt)

deriving instance Hashable for Side, Team, InfCat, VioCat, SlotKind, ThrowKind, PendingCall,
  PlayStatus, CallsSlice, UltimateLEAN.StallCount, Stall.StallClass, Stall.PendingSC,
  Stall.Slice, Catcher, Possession.Flight, Possession.DiscState, Possession.PivotReq,
  Possession.PCall, Possession.Slice, Zone, Field.TLKind, Field.PivotLoc, Field.PullHist,
  Field.CallSnap, Field.Loc.Slice, Field.Score.Slice, Env4Slice, Start.FSState, Start.Slice, G5

def callReps : List CallType :=
  [.foul .receiving, .foul .dangerous, .infraction .fastCount, .infraction .travel,
   .violation .pick, .violation .falseStart, .violation .offside, .turnover .stallOut,
   .turnover .handover, .turnover .down, .turnover .assist, .goal, .injury .notByOpponent]

def spots : List (Spot × Bool) :=
  [(.field .central, false), (.field .attackEZ, false), (.field .attackEZ, true),
   (.field .defendEZ, false), (.outside .central, false), (.outside .attackEZ, false)]

def possEvents : List Event :=
  [.utter, .markerLeaves, .markerSwitch, .pivotEstablished false, .pivotEstablished true,
   .claimFastCount, .timeOut .thrower, .catchDisc .offence, .catchDisc .defence,
   .catchDisc .both, .catchLost, .discOut, .intentionalDrop false, .intentionalDrop true,
   .handover, .unknowingContinuation, .pickUp true, .delayWarning .retrieval .defence,
   .delayWarning .preStall .defence] ++
  spots.map (fun (sp, gc) => .possessionEstablished true sp gc) ++
  [.possessionEstablished false (.field .central) false]

def fieldEvents : List Event :=
  [.discDown .attackEZ, .discDown .defendEZ, .discDown .out, .discRolls .central,
   .discRolls .attackEZ, .discRolls .defendEZ, .discContact .offence false,
   .discContact .defence true, .requestContactPoint .offence, .requestContactPoint .defence,
   .pivotDispute, .signalBrick, .signalGoalLine, .fake, .stayOrMove false, .stayOrMove true,
   .turnoverLocationIn .central, .turnoverLocationIn .attackEZ, .turnoverLocationIn .defendEZ,
   .turnoverLocationIn .out]

def startEvents : List Event :=
  [.signalReady .offence, .signalReady .defence, .pullReleased, .pointStarts,
   .limitExceeded .pullPrep, .substitute .thrower false, .substitute .marker false, .substitute .receiver false]

def evs : List E5 :=
  ((callReps.flatMap fun t => [Role.thrower, .marker, .receiver].map fun r =>
      Event.call t r (t == .infraction .travel) .plain) ++
    otherEvents ++ possEvents ++ fieldEvents ++ startEvents).eraseDups.map .inl ++
  [.inr .injuryChoiceTO]

def r1 {α : Type} [Repr α] (x : α) : String :=
  ((repr x).pretty 100000).replace "UltimateLEAN.Play." "" |>.replace "UltimateLEAN." ""

def evTag : E5 → String
  | .inl (.call t r a tm) => s!"call ({r1 t}) {r1 r} {a} {r1 tm}"
  | .inl e => r1 e
  | .inr e => s!"inr ({r1 e})"

def evHead : E5 → String
  | .inl (.call t _ _ _) => s!"call ({r1 t})"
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

abbrev Parents := Std.HashMap G5 (Option (G5 × E5))

partial def pathTo (seen : Parents) (g : G5) : List E5 :=
  match seen.getD g none with
  | none => []
  | some (p, e) => pathTo seen p ++ [e]

/-- Inv-SP (proposal §4.2), candidate invariants. -/
def invViolations (g : G5) : List String :=
  (if g.sop.offTouched && g.pos.disc == .notInPlay then ["Inv-SP: offTouched → disc ≠ notInPlay"]
   else []) ++
  (if g.sop.fs != .none && g.pos.disc == .notInPlay then ["Inv-SP: fs ≠ none → disc ≠ notInPlay"]
   else []) ++
  (if (g.sop.readyO || g.sop.readyD) && g.pos.disc == .notInPlay && g.score.goal.isSome then
    ["Inv-SP: (readyO ∨ readyD) ∧ disc = notInPlay → ¬goal"] else [])

/-- G3 and Inv-P (DEC-023): Possession's produced StallCount view satisfies the widened AS-view
(`Stall.asViewP5`, DEC-021), the two other G3 lines of `PossSearch.invViolations`, and the Inv-P
statements as restated in P3 round 3, checked on every reached state. -/
def g3InvViolations (g : G5) : List String :=
  let s := g.pos
  let piv := s.pivotReq != .none
  (if !Stall.asViewP5 (sview g) then ["G3: sview satisfies Stall.asViewP5"] else []) ++
  (if s.retrievalWarned && !piv then ["G3: retrievalWarned -> pivotReq"] else []) ++
  (if s.pivotAfterTurnover && piv then ["G3: pivotAfterTurnover -> no pivotReq"] else []) ++
  (if s.pcall == .atTen && !(match s.disc with | .awarded _ => true | _ => false) then
    ["Inv-P: pcall = atTen -> awarded"] else []) ++
  (if s.firstPossessor && !(s.disc.isHeld || (s.designated && s.disc.isLoose)) then
    ["Inv-P (restated): firstPossessor -> held, or designated and loose"] else []) ++
  (if (match s.disc with | .awarded _ => true | _ => false) && s.pivotReq != .afterTurnover then
    ["Inv-P: awarded -> pivotReq = afterTurnover"] else []) ++
  (if s.checkRequired && !Possession.dead (pview g) s then ["Inv-P: checkRequired -> dead"]
   else []) ++
  (if (match s.pcall with | .called13_2 _ _ | .stallOutIncomplete _ => true | _ => false) &&
      g.calls.slot.isNone then ["Inv-P: pcall call snapshot -> Calls slot pending"] else [])

/-! ## Triage of module no-result classes (named classes, candidates, residue)

StartOfPlay: the QP5-* classes of REPORT.md and the K candidates; Possession: P3's triage
(`PossSearch.triage`) plus the K12 / K8 / K20 candidates; FieldLoc: P4's triage
(`FieldSearch.triage`). Anything else is "residue" (reported). -/

def isFalseStartSlot (g : G5) : Bool :=
  g.calls.slot.any fun p => p.kind == .violation .falseStart || p.kind == .violation .offside

def startTriage (g : G5) (e : Event) (oc : CallOutcome) : String :=
  let s := g.sop
  let d := g.pos.disc
  match e with
  | .signalReady _ => if d != .notInPlay then "QP5-ready" else "residue"
  | .pullReleased =>
    if d != .notInPlay then "QP5-ready (pull already released)"
    else if !(s.readyO && s.readyD) then "GAP-015, K3 (pull before both signals)" else "residue"
  | .limitExceeded .pullPrep => "GAP-015, K4 (7.1.1, no consequence)"
  | .substitute _ _ =>
    if d != .notInPlay then "QP5-sub"
    else if s.readyO || s.readyD then "GAP-015, K6 (a) (substitution after a readiness signal)"
    else if !g.score.goal.isSome then "GAP-015, K6 (b) (substitution with no goal scored)"
    else "residue"
  | .respond _ =>
    if Start.fsAccepted oc then "residue"
    else if (match oc with
        | .resolved (.violation .falseStart) _ _ .accepted _ => true | _ => false) then
      "GAP-018, K8 (accepted false start, caller side now offence)"
    else if s.fs == .none then "QP5-noFS" else "residue"
  | .check .. | .pivotEstablished _ => if s.fs == .none then "QP5-noFS" else "residue"
  | .catchDisc .defence =>
    match d with
    | .inAir (.pull _) => "GAP-019, K12 (a defender catches the pull)"
    | _ => "QP5-touch"
  | .catchDisc _ | .discContact _ _ | .pickUp _ | .possessionEstablished _ _ _ =>
    if s.offTouched || !Start.offTouch (spview g) e then "QP5-touch" else "residue"
  | _ => "residue"

def posTriage (g : G5) (e : Event) (i : CallOutcome) : String :=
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
    else if s.disc == .notInPlay && isFalseStartSlot g then
      "GAP-017 (i), K20 (false start accepted before the release)"
    else if (match i with
        | .resolved (.violation .falseStart) _ _ .accepted _ => true | _ => false) then
      "GAP-018, K8 (accepted false start after the dropped-pull turnover)"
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
    | .caught .defence (.pull _) => "GAP-019, K12 (the pulling team catches the pull)"
    | _ => "residue"
  | .check .. => "QP3-checkNotIn"
  | .delayWarning .. => "candidate: a defence delay warning outside 8.5.2's situation (no pivot pending)"
  | _ => "residue"

def locTriage (g : G5) (e : Event) (po : Possession.PosOut) : String :=
  let l := g.loc
  match e with
  | .fake => "QP4-act (fake outside a pending 13.11 choice)"
  | .stayOrMove _ =>
    if Possession.dead (pview g) g.pos then "Field.QP4_move (8.1.5: stayOrMove in dead play)"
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

/-- Which module slices differ between two successors. -/
def diffTag (a b : G5) : String :=
  let l := (if a.calls != b.calls then ["Calls"] else []) ++
    (if a.sop != b.sop then ["Start"] else []) ++ (if a.env != b.env then ["Env"] else []) ++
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
  obs : Std.HashMap String (Nat × String) := {}
  inv : Std.HashMap String (Nat × String) := {}
  g3 : Std.HashMap String (Nat × String) := {}
  buckets : Std.HashMap String (Nat × String) := {}
  covered : Std.HashMap String Unit := {}
  depth : Nat := 0
  edges : Nat := 0

def clauseSet {α β : Type} [Repr α] [BEq β] (l : List (α × β)) : Option String :=
  if (l.map (·.2)).eraseDups.length ≥ 2 then some s!"{(l.map fun (c, _) => r1 c).eraseDups}"
  else none

def isPS : E5 → Bool
  | .inl .pointStarts => true
  | _ => false

def visit (ag : Bool) (a : SAcc) (g : G5) (e : E5) (next : Array G5) : SAcc × Array G5 := Id.run do
  let mut a := a
  let mut next := next
  if !gate ag g e then return (a, next)
  let ex := s!"path: {(pathTo a.seen g).map evTag} then {evTag e}"
  let key := s!"{evHead e} | disc={discTag g.pos.disc}"
  let meaningless := meaninglessG g e
  if qp5AfterGoal g e then
    a := { a with obs := bump a.obs "QP5-afterGoal (layer off only): a play event after a goal" ex }
  match e with
  | .inl ev =>
    if !meaningless then
      for (_, oc, _) in (callsC .full g e).eraseDups do
        -- StartOfPlay
        if Start.assumeB (spview g) ev oc && Start.alphabet ev then
          if (Start.candidates .alphabet (spview g, g.sop) ev oc).isEmpty then
            a := { a with modNoRes := bump a.modNoRes s!"Start | {key}" ex }
            a := { a with buckets := bump a.buckets s!"Start | {startTriage g ev oc}" ex }
        -- Possession
        if Possession.assumeB g.pos ev oc && Possession.alphabet ev &&
            !Possession.meaninglessB g.pos ev (newPointDue g) then
          if (Possession.candidates .alphabet (pview g, g.pos) ev oc).isEmpty then
            a := { a with modNoRes := bump a.modNoRes s!"Pos | {key} pcall={r1 g.pos.pcall}" ex }
            a := { a with buckets := bump a.buckets s!"Pos | {posTriage g ev oc}" ex }
          match clauseSet (Possession.coreCandidates (pview g) g.pos ev oc) with
          | some s => a := { a with modDet := bump a.modDet s!"Pos {s}" ex }
          | none => pure ()
        for (_, po, _) in (posC .full g e oc).eraseDups do
          let i : Field.Loc.Input := (oc, po)
          if Field.Loc.assumeB (lview g) ev i && Field.Loc.alphabet ev &&
              !Field.Loc.meaninglessB (lview g) g.loc ev then
            if (Field.Loc.coreCandidates (lview g) g.loc ev i).isEmpty then
              a := { a with modNoRes := bump a.modNoRes s!"Loc | {key} pivotLoc={r1 g.loc.pivotLoc}" ex }
              a := { a with buckets := bump a.buckets s!"Loc | {locTriage g ev po}" ex }
            match clauseSet (Field.Loc.coreCandidates (lview g) g.loc ev i) with
            | some s => a := { a with modDet := bump a.modDet s!"Loc {s}" ex }
            | none => pure ()
      -- fs_sync (a), the statement of `fs_sync_a` (guard equality), on every StallCount input
      for i in stallInputs5 g ev do
        if Stall.g_r_7_5_1 (sview g) ev i !=
            ((Start.g_r_7_5_1_res ev i.1.2 && Start.pivotDone (spview g)) ||
              Start.g_r_7_5_1_pivot g.sop ev) then
          a := { a with sync := bump a.sync "fs_sync (a): guard equality of fs_sync_a broken" ex }
      -- synchronisation (newPoint_sync): every module's r_4_5 guard on the same pre-state
      if isPS e then
        let gs := [Calls.fire_r_4_5 (cview g) g.calls ev |>.isSome,
          Start.g_r_4_5 (spview g) ev, Possession.g_r_4_5 (pview g) ev,
          Field.Loc.g_r_4_5 (lview g) ev, Field.Score.g_r_4_5 (scview g) ev,
          Stall.g_r_4_5 (sview g) ev]
        if gs.any id && !gs.all id then
          a := { a with sync := bump a.sync s!"newPoint_sync broken: {gs}" ex }
  | .inr _ => pure ()
  -- global
  if !a.covered.contains (evTag e) && (cands5C .full g e).any (·.2) then
    a := { a with covered := a.covered.insert (evTag e) () }
  let cs := (cands5 ag .full g e).eraseDups
  if !meaningless && (cands5 ag .alphabet g e).isEmpty && gate ag g e then
    a := { a with globNoRes := bump a.globNoRes key ex }
  if cs.length ≥ 2 then
    let d := match cs with | c :: rest => rest.map (diffTag c) | [] => []
    a := { a with globDet := bump a.globDet s!"{key} differ: {d.eraseDups}" ex }
  for g' in cs do
    a := { a with edges := a.edges + 1 }
    -- fs_sync (b): StartOfPlay clears restartAsTO iff StallCount restarts by r_7_5_1_check
    if g.sop.fs == .restartAsTO && g'.sop.fs == .none &&
        !(g'.stall != g.stall) then
      a := { a with sync := bump a.sync "fs_sync (b): Start's 7.5.1 restart without a StallCount change" ex }
    -- fs_sync (a), round 2 (reviewer): Start moves to `restartAsTO` on this step but StallCount's
    -- `r_7_5_1` is not among its Core clauses (the firing check; the old proxy "the pending
    -- snapshot changed" misfired when the 7.5.1 snapshot equals a pending time-out snapshot)
    if g.sop.fs != .restartAsTO && g'.sop.fs == .restartAsTO &&
        (match e with | .inl ev => !(stallClauses5 g ev).contains .r_7_5_1 | .inr _ => true) then
      a := { a with sync := bump a.sync "fs_sync (a): Start's restartAsTO without StallCount's r_7_5_1" ex }
    if !a.seen.contains g' then
      a := { a with seen := a.seen.insert g' (some (g, e)) }
      let ex' := s!"path: {(pathTo a.seen g).map evTag} then {evTag e}"
      for v in invViolations g' do
        a := { a with inv := bump a.inv v ex' }
      for v in g3InvViolations g' do
        a := { a with g3 := bump a.g3 v ex' }
      if g'.score.goal.isSome && !g.score.goal.isSome then
        a := { a with obs := bump a.obs s!"goal scored (14.1) on {evHead e} by {r1 g'.score.goal}" ex' }
      if g.score.goal.isSome && !g'.score.goal.isSome && !isPS e then
        a := { a with obs := bump a.obs s!"goal cleared without pointStarts on {evHead e}" ex' }
      if g.score.goal.isSome && g'.score.goal.isSome && g'.pos.offence != g.pos.offence then
        a := { a with obs := bump a.obs s!"K2 check: offence changed after the goal on {evHead e} (score.goal kept)" ex' }
      if g'.score.goal.isSome && g'.pos.disc.view.isInAir then
        a := { a with obs := bump a.obs s!"A-goal violated: a goal recorded and the disc in the air (after {evHead e})" ex' }
      if isPS e && g.score.goal.isSome && some g'.pos.offence == g.score.goal then
        a := { a with obs := bump a.obs "4.5.3 broken: the scorer receives the next pull" ex' }
      next := next.push g'
  return (a, next)

def search (ag : Bool) (maxDepth : Nat) (seeds : Array G5) : SAcc := Id.run do
  let mut a : SAcc := { seen := seeds.foldl (fun m g => m.insert g none) ({} : Parents) }
  let mut frontier : Array G5 := seeds
  for d in [0:maxDepth] do
    if frontier.isEmpty then break
    let mut next : Array G5 := #[]
    for g in frontier do
      for e in evs do
        (a, next) := visit ag a g e next
    a := { a with depth := d + 1 }
    frontier := next
  return a

def report (name : String) (ag : Bool) (a : SAcc) : IO Unit := do
  IO.println s!"=== {name}: bounded BFS over Reach5 {ag} full, AfterGoal {if ag then "on" else "off"}: {a.seen.size} states (depth {a.depth}), {a.edges} edges, {evs.length} events per state"
  IO.println s!"--- per module, alphabet: no result, triage buckets (named classes, candidates, residue): {a.buckets.size}"
  printMap a.buckets
  IO.println s!"--- per module, alphabet: no result (module | event | disc ...): {a.modNoRes.size}"
  printMap a.modNoRes
  IO.println s!"--- per module: two different Core results (clause set): {a.modDet.size}"
  printMap a.modDet
  IO.println s!"--- global, alphabet: no successor (event | disc): {a.globNoRes.size}"
  printMap a.globNoRes
  IO.println s!"--- global, full: two different successors (event | disc, differing slices): {a.globDet.size}"
  printMap a.globDet
  IO.println s!"--- synchronisation (newPoint_sync, fs_sync): {a.sync.size}"
  printMap a.sync
  IO.println s!"--- observations (first path): {a.obs.size}"
  printMap a.obs
  IO.println s!"--- Inv-SP violations (first path): {a.inv.size}"
  printMap a.inv
  IO.println s!"--- G3 / Inv-P violations (first path): {a.g3.size}"
  printMap a.g3
  let unc := evs.filter fun e => !a.covered.contains (evTag e)
  IO.println s!"--- coverage: events with no Core step in this run: {unc.length}"
  for e in unc do IO.println s!"  {evTag e}"

def masked (on off : SAcc) : IO Unit := do
  IO.println "=== present with AfterGoal off, absent with it on (triage: QP5-afterGoal unless listed otherwise)"
  for (nm, mOn, mOff) in [("module no-result buckets", on.buckets, off.buckets), ("module no-result", on.modNoRes, off.modNoRes),
      ("module determinism", on.modDet, off.modDet), ("global no-result", on.globNoRes, off.globNoRes),
      ("global determinism", on.globDet, off.globDet), ("sync", on.sync, off.sync),
      ("observations", on.obs, off.obs), ("Inv-SP", on.inv, off.inv), ("G3 / Inv-P", on.g3, off.g3)] do
    IO.println s!"--- {nm}"
    let l := mOff.toList.toArray.qsort (fun a b => a.1 < b.1)
    for (k, (n, ex)) in l do
      if !mOn.contains k then
        IO.println s!"  [{n}] {k}"
        IO.println s!"      {ex}"

def runBoth (name : String) (d : Nat) (seeds : Array G5) (withOff : Bool := true) : IO Unit := do
  let on := search true d seeds
  report name true on
  if withOff then
    let off := search false d seeds
    report name false off
    masked on off
  else
    -- The `AfterGoal` layer restricts steps only in states with `score.goal = some _`. When the
    -- layer-on run reports no "goal scored" observation, no reached state has a goal, so the
    -- layer-off run reaches the same states with the same steps (skipped to save time).
    let goals := on.obs.fold (fun n k v => if k.startsWith "goal scored" then n + v.1 else n) 0
    IO.println s!"=== {name}: AfterGoal-off run skipped; goal-scored observations in the layer-on run: {goals} (0 means the layer-off run is identical)"

/-- Reading L only (`t2_readingL`, DEFERRED-004): `Step5` with the reading-R landings
(`r_7_10_land` / `r_7_12_land`: an untouched pull lands and the receiving team keeps the disc)
removed, a filter outside Core. Reports whether a state with Possession's slice `posStart`
(the landed pull, the receivers to pick it up), or with abstraction `Legacy.start` and the pull
landed untouched (`landedUntouched`), is reached. (Pre-pull states also abstract to
`Legacy.start`, which is why the landing condition is part of the test.) -/
def isReadingR (g g' : G5) (e : E5) : Bool :=
  match g.pos.disc, e with
  | .inAir (.pull false), .inl (.discDown _) => g'.pos.offence == g.pos.offence
  | .inAir (.pull false), .inl .discOut => g'.pos.offence == g.pos.offence
  | _, _ => false

def searchL (maxDepth : Nat) (seeds : Array G5) : IO Unit := do
  let mut seen : Parents := seeds.foldl (fun m g => m.insert g none) ({} : Parents)
  let mut frontier := seeds
  let mut hits : Nat := 0
  let mut first : Option String := none
  let mut alphaHits : Nat := 0
  let mut firstA : Option String := none
  let mut depth := 0
  for d in [0:maxDepth] do
    if frontier.isEmpty then break
    let mut next : Array G5 := #[]
    for g in frontier do
      for e in evs do
        for g' in (cands5 true .full g e).eraseDups do
          if isReadingR g g' e then continue
          if !seen.contains g' then
            seen := seen.insert g' (some (g, e))
            if (proj₄ g').pos == Possession.posStart then
              hits := hits + 1
              if first.isNone then first := some s!"{(pathTo seen g').map evTag}"
            if alpha₅ g' == UltimateLEAN.start && g'.pos.disc == .onGround true then
              alphaHits := alphaHits + 1
              if firstA.isNone then firstA := some s!"{(pathTo seen g').map evTag}"
            next := next.push g'
    depth := d + 1
    frontier := next
  IO.println s!"=== G-L (reading L only, AfterGoal on, full): {seen.size} states (depth {depth}); states with Possession slice = posStart: {hits}"
  match first with
  | some p => IO.println s!"  first: {p}"
  | none => IO.println "  none reached within the bound (not reached within depth k; not a proof)"
  IO.println s!"  states with alpha = Legacy.start and the disc on the ground after the pull (onGround true): {alphaHits} (alpha forgets the team)"
  match firstA with
  | some p => IO.println s!"  first: {p}"
  | none => pure ()

def main (args : List String) : IO Unit := do
  let d := (args.head? >>= String.toNat?).getD 5
  let ds := ((args.drop 1).head? >>= String.toNat?).getD 3
  let dg := ((args.drop 2).head? >>= String.toNat?).getD 3
  let dl := ((args.drop 3).head? >>= String.toNat?).getD 5
  searchL dl #[startA, startB]
  let preOff := ((args.drop 4).head? >>= String.toNat?).getD 1
  runBoth "G-pre (start₅ A, start₅ B)" d #[startA, startB] (preOff != 0)
  let seeds : Array G5 := #[airPrefix, landPrefix, catchPrefix, oobPrefix].flatMap fun p =>
    #[witFrom startA p, witFrom startB p]
  runBoth "G-seed (the four prefixes × 2 receivers)" ds seeds
  runBoth "G-goal (goal seeds from the global start)" dg goalSeeds₅
