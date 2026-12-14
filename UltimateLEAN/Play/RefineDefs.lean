import UltimateLEAN.Play.Alpha

/-!
# Refinement: definitions (proposal P2 §6.2)

* `legacyEvents`: every legacy event (178), with `mem_legacyEvents`;
* `legacyMatchB s s'`: some legacy step (frames on) leads from `s` to `s'`
  (`legacyMatch_iff`);
* `deltaB g e`: the **six** Δ classes of the approved Step A, each with its exact guard;
* `refinesB g e g'`: the conclusion of theorem 1 for one step (stutter, legacy step or Δ);
* `canonB g`: `Canon` of theorem 3;
* `tau`: the event translation τ (with the `pickUp` prefix when the disc is on the ground).

This file contains no rules.
-/

namespace UltimateLEAN.Play.P2

open UltimateLEAN (State Phase)

/-! ## Legacy events -/

def legacyCalls : List UltimateLEAN.Call :=
  [.fastCount, .straddle, .discSpace, .wrapping, .doubleTeam, .vision].map .marking ++
  [.markingViolation, .contact, .travel, .pick .offence, .pick .defence, .stallOut false,
   .stallOut true, .checkViolation .offence, .checkViolation .defence, .foul .offence,
   .foul .defence, .violation .offence, .violation .defence, .turnover .offence,
   .turnover .defence, .goal .offence, .goal .defence, .offsettingFouls] ++
  ([UltimateLEAN.Side.offence, .defence].flatMap fun s => [false, true].map (.injury s)) ++
  [.technical .offence, .technical .defence]

def legacyRes : List UltimateLEAN.Resolution :=
  [.accepted, .contested, .retracted, .noEffect, .incorrect]

def legacyEvents : List UltimateLEAN.Event :=
  [.utter, .markerLeaves, .markerReturns, .markerSwitch false, .markerSwitch true,
   .positioning false, .positioning true, .pivotEstablished, .delayWarning,
   .pass .completeNewMarker, .pass .completeSameMarker, .pass .incomplete, .check] ++
  (legacyCalls.flatMap fun c => legacyRes.map (.call c)) ++
  ([false, true].flatMap fun h => [false, true].map (.timeOut h))

theorem mem_legacyEvents (e : UltimateLEAN.Event) : e ∈ legacyEvents := by
  cases e with
  | markerSwitch b => cases b <;> decide
  | positioning b => cases b <;> decide
  | pass r => cases r <;> decide
  | call c res =>
    cases res <;> cases c with
    | marking k => cases k <;> decide
    | pick s => cases s <;> decide
    | stallOut b => cases b <;> decide
    | checkViolation s => cases s <;> decide
    | foul s => cases s <;> decide
    | violation s => cases s <;> decide
    | turnover s => cases s <;> decide
    | goal s => cases s <;> decide
    | injury s b => cases s <;> cases b <;> decide
    | technical s => cases s <;> decide
    | _ => decide
  | timeOut h s => cases h <;> cases s <;> decide
  | _ => decide

/-- Some legacy step (frames on) leads from `s` to `s'`. -/
def legacyMatchB (s s' : State) : Bool :=
  legacyEvents.any fun e₀ => (UltimateLEAN.candidates true s e₀).contains s'

theorem legacyMatch_iff {s s' : State} :
    legacyMatchB s s' = true ↔ ∃ e₀, UltimateLEAN.Rules true s e₀ s' := by
  simp only [legacyMatchB, List.any_eq_true, List.contains_iff_mem, UltimateLEAN.rules_iff]
  constructor
  · rintro ⟨e₀, -, h⟩; exact ⟨e₀, h⟩
  · rintro ⟨e₀, h⟩; exact ⟨e₀, mem_legacyEvents e₀, h⟩

/-! ## The six Δ classes (fixed by the approved Step A) -/

def isUtter : E2 → Bool
  | .inl .utter => true
  | _ => false

def isRespondOrTOEnds : E2 → Bool
  | .inl (.respond _) | .inl .timeOutEnds => true
  | _ => false

def isCheck : E2 → Bool
  | .inl (.check _ _) => true
  | _ => false

def isTransfer : E2 → Bool
  | .inl (.discDown _) | .inl (.possessionEstablished _ _ _) => true
  | _ => false

/-- Δ-ten: "ten" leaves play live until the stall-out call (S4). -/
def deltaTen (g : G2) (e : E2) : Bool :=
  isUtter e && UltimateLEAN.nextUtter? g.stall.count == some 10 &&
  g.calls.status != .stopped && !g.env.otherStoppage

/-- Δ-snapshot: the count changed after the call (S1, S2). -/
def deltaSnapshot (g : G2) (e : E2) : Bool :=
  isRespondOrTOEnds e && g.stall.pending.any (·.x != g.stall.count)

/-- Δ-continuation: 16.2 / 19.1.6 continuations. -/
def deltaContinuation (g : G2) (_ : E2) : Bool :=
  g.calls.status == .continuing || g.calls.status == .awaitPlayOn

/-- Δ-checkPivot: after the check play is still dead under 8.1.2 / 8.1.4. -/
def deltaCheckPivot (g : G2) (e : E2) : Bool :=
  isCheck e && g.calls.status == .stopped && (g.env.pivotRequired || g.env.disc.isOnGround)

/-- Δ-deadCount: counting in dead play through `r_9_1_pivotAfterTurnover` (S13) or under
8.5.2.1 during a stoppage. -/
def deltaDeadCount (g : G2) (e : E2) : Bool :=
  isUtter e && (alpha g).phase != .live &&
  !((alpha g).phase == .awaitingPivot && g.env.retrievalWarned)

/-- Δ-deadTransfer: a throw released in dead play (8.3; P1's A14). -/
def deltaDeadTransfer (g : G2) (e : E2) : Bool :=
  isTransfer e && (alpha g).phase != .live

/-- **Delta**: the disjunction of the six classes. -/
def deltaB (g : G2) (e : E2) : Bool :=
  deltaTen g e || deltaSnapshot g e || deltaContinuation g e || deltaCheckPivot g e ||
  deltaDeadCount g e || deltaDeadTransfer g e

/-- The conclusion of theorem 1 for one step: a stutter, a legacy step, or a Δ step. -/
def refinesB (g : G2) (e : E2) (g' : G2) : Bool :=
  alpha g' == alpha g || legacyMatchB (alpha g) (alpha g') || deltaB g e

/-- **Theorem 1 as approved** (proposal §6.2), as a proposition. -/
def Theorem1 : Prop :=
  ∀ g e g', Reach2 .full g → Step2 .full g e g' → domB g = true →
    alpha g' = alpha g ∨ (∃ e₀, UltimateLEAN.Rules true (alpha g) e₀ (alpha g')) ∨
      deltaB g e = true

/-! ## Canon (theorem 3) -/

/-- The Calls slot holds the stall-out call that τ made after "ten". -/
def isStallOutSlot : Option Calls.PendingCall → Bool
  | some p => p.kind == .turnover true
  | none => false

/-- `Canon g` (proposal §6.2, theorem 3): the Calls slot is empty or holds τ's stall-out call,
the snapshot matches, status ∈ {clear, stopped}, no time-out is open, the disc is held or on
the ground. -/
def canonB (g : G2) : Bool :=
  (match g.calls.slot, g.stall.pending with
   | none, none => true
   | some p, some q => p.kind == .turnover true && q.cls == .stallOut
   | _, _ => false) &&
  (g.calls.status == .clear || g.calls.status == .stopped) &&
  !timeOutOpen g &&
  (g.env.disc.isHeld || g.env.disc.isOnGround)

/-- `Corr g s` of theorem 3. -/
def Corr (g : G2) (s : State) : Prop :=
  Reach2 .full g ∧ domB g = true ∧ alpha g = s ∧ canonB g = true

/-- Theorem 3 (i). -/
theorem corr_start : Corr start₂ UltimateLEAN.start :=
  ⟨.start, by decide, alpha_start₂, by decide⟩

/-! ## τ (proposal §6.2) -/

def tauMarking : UltimateLEAN.MarkingKind → InfractionKind
  | .fastCount => .fastCount
  | .straddle => .straddle
  | .discSpace => .discSpace
  | .wrapping => .wrapping
  | .doubleTeam => .doubleTeam
  | .vision => .vision

/-- The call type of a legacy call (`offsettingFouls` is excluded: P7, two slots). -/
def tauType : UltimateLEAN.Call → Option CallType
  | .marking k => some (.infraction (tauMarking k))
  | .markingViolation => some (.violation (.marking none))
  | .contact => some (.infraction .contact)
  | .travel => some (.infraction .travel)
  | .pick _ => some (.violation .pick)
  | .stallOut _ => some (.turnover .stallOut)
  | .checkViolation _ => some (.violation .check)
  | .foul _ => some (.foul .receiving)
  | .violation _ => some (.violation .generic)
  | .turnover _ => some (.turnover .handover)
  | .goal _ => some .goal
  | .injury _ _ => some (.injury .notByOpponent)
  | .technical _ => some .technical
  | .offsettingFouls => none

/-- The caller's role: the thrower for an offensive caller, the marker for a defensive one. -/
def tauRole : UltimateLEAN.Side → Role
  | .offence => .thrower
  | .defence => .marker

def tauResp : UltimateLEAN.Resolution → List Event
  | .accepted => [.respond .accept]
  | .contested => [.respond .contest, .respond (.cannotAgree .current)]
  | .retracted => [.respond .retract]
  | .noEffect => [.respond .noEffect]
  | .incorrect => [.respond (.incorrect .current)]

/-- τ₀ of a legacy event (`none` when excluded). -/
def tau0 (g : G2) : UltimateLEAN.Event → Option (List E2)
  | .utter =>
    if UltimateLEAN.reachesTen g.stall.count then
      some [.inl .utter, .inl (.call (.turnover .stallOut) .marker false .plain)]
    else some [.inl .utter]
  | .markerLeaves => some [.inl .markerLeaves]
  | .markerReturns => some [.inl .markerReturns]
  | .positioning b => some [.inl (.positioning b)]
  | .markerSwitch false => some [.inl .markerSwitch]
  | .markerSwitch true => some [.inl (.substitute .marker false)]
  | .pivotEstablished => some [.inl (.pivotEstablished true)]
  | .delayWarning => some [.inr .warn85]
  | .pass .completeNewMarker =>
    some [.inl .pass, .inr (.catch .offence), .inl (.possessionEstablished true .rep false)]
  | .pass .completeSameMarker =>
    some [.inl .pass, .inr (.catch .offence), .inl (.possessionEstablished false .rep false)]
  | .pass .incomplete => some [.inl .pass, .inl (.discDown .central)]
  | .call (.stallOut b) res =>
    -- at `sTen` the stall-out call was already made by τ(utter); only the claim and the response
    if isStallOutSlot g.calls.slot then
      some ((if b then [.inl .claimFastCount] else []) ++ (tauResp res).map .inl)
    else
      some ([.inl (.call (.turnover .stallOut) .marker false .plain)] ++
        (if b then [.inl .claimFastCount] else []) ++ (tauResp res).map .inl)
  | .call c res =>
    (tauType c).bind fun t =>
      (c.caller).map fun side =>
        [.inl (.call t (tauRole side) (t == .infraction .travel) .plain)] ++
        (if c == .stallOut true then [.inl .claimFastCount] else []) ++
        (match c with | .injury _ true => [.inr .injuryChoiceTO] | _ => []) ++
        (tauResp res).map .inl
  | .check => some [.inl (.check .defenderTouch true)]
  | .timeOut true sw =>
    some ([.inl (.timeOut .thrower)] ++ (if sw then [.inl .markerSwitch] else []) ++
      [.inl .timeOutEnds])
  | .timeOut false _ => some [.inl (.timeOut .thrower)]

/-- τ: `pickUp` first when the disc is on the ground (revision 2, change 2). -/
def tau (g : G2) (e₀ : UltimateLEAN.Event) : Option (List E2) :=
  (tau0 g e₀).map fun l => (if g.env.disc.isOnGround then [.inl (.pickUp false)] else []) ++ l

end UltimateLEAN.Play.P2
