import UltimateLEAN.Play.P4Harness
import UltimateLEAN.Play.FieldOverlap
import UltimateLEAN.Play.FieldProps

/-!
# Field candidates on the P4 harness (proposal P4 §2, §5.2)

Witness form (as P2 / P3):
1. the witness state `g` is reached under `full` from `start₄` or `start₄air` with the
   `AfterGoal` layer **on** (`Reach4 true .full g`, by `decide` on `runPath4`); by `reach4_mono`
   it is then reachable with the layer off as well;
2. the failing step is shown **on the FieldLoc stage under `alphabet`** (or on Possession / Score),
   for inputs that Calls and Possession actually produce from `g` under `full` (`LocInput`).

All of these are **candidates** (D7): there is no global `start` until P5 (DEFERRED-001); `start₄`
and `start₄air` are stand-ins. None is a GAP entry. Candidates that read the turnover cause are
provisional on DEC-011; those through `r_11_4` on DEC-009 / DEC-010.

**B4 caveat.** On this harness every landing of the pull is a Possession turnover (P3's B4,
provisional on P5: 13.1.1 / 13.1.3 transfer the pull to the pulling team). So the 7.10–7.12
clauses co-fire with the 13.7.1 → 13.8–13.11 clauses on a pull landing (F10), and the F7 witness
also carries `r_13_8`.
-/

namespace UltimateLEAN.Play.P4

open Calls (CallOutcome)
open Field.Loc (Clause)

set_option maxRecDepth 100000

/-! ## Infrastructure -/

def witFrom (g₀ : G4) (p : List (E4 × Nat)) : G4 := (runPath4 true .full g₀ p).getD g₀

abbrev wit (p : List (E4 × Nat)) : G4 := witFrom start₄ p
abbrev witAir (p : List (E4 × Nat)) : G4 := witFrom start₄air p

theorem reach_wit {p : List (E4 × Nat)} (h : (runPath4 true .full start₄ p).isSome = true) :
    Reach4 true .full (wit p) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  have : wit p = t := by simp [wit, witFrom, ht]
  rw [this]
  exact reach_of_run4 p ht

theorem reach_witAir {p : List (E4 × Nat)} (h : (runPath4 true .full start₄air p).isSome = true) :
    Reach4 true .full (witAir p) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  have : witAir p = t := by simp [witAir, witFrom, ht]
  rw [this]
  exact reach_of_run4air p ht

/-- The inputs FieldLoc receives from `g` on `e` under `full`: Calls' outcome and Possession's
signal. -/
def locInputs (g : G4) (e : Event) : List Field.Loc.Input :=
  (callsC .full g (.inl e)).flatMap fun (_, oc, _) =>
    (posC .full g (.inl e) oc).map fun (_, po, _) => (oc, po)

/-- An input Calls and Possession produce from `g` on `e` under `full`. -/
def LocInput (g : G4) (e : Event) (i : Field.Loc.Input) : Prop :=
  ∃ cs c₁ ps c₂, Calls.stage.Step .full (cview g, g.calls) e () cs i.1 c₁ ∧
    Possession.stage.Step .full (pview g, g.pos) e i.1 ps i.2 c₂

theorem locInput_of {g : G4} {e : Event} {i : Field.Loc.Input} (h : i ∈ locInputs g e) :
    LocInput g e i := by
  simp only [locInputs, List.mem_flatMap, List.mem_map] at h
  obtain ⟨⟨cs, oc, c₁⟩, h₁, ⟨ps, po, c₂⟩, h₂, rfl⟩ := h
  exact ⟨cs, c₁, ps, c₂, Calls.rules_iff.2 h₁, Possession.rules_iff.2 h₂⟩

abbrev locAt (g : G4) : Field.Loc.View × Field.Loc.Slice := (lview g, g.loc)

/-- Executable: some produced input gives two different FieldLoc Core results. -/
def locTwoB (g : G4) (e : Event) : Bool :=
  (locInputs g e).any fun i =>
    let rs := (Field.Loc.candidates .alphabet (locAt g) e i).filter (·.2.2)
    rs.any fun a => rs.any fun b => a.1 != b.1

theorem locTwo_of {g : G4} {e : Event} (h : locTwoB g e = true) :
    ∃ i, LocInput g e i ∧ ∃ s₁ s₂, Field.Loc.stage.Step .alphabet (locAt g) e i s₁ () true ∧
      Field.Loc.stage.Step .alphabet (locAt g) e i s₂ () true ∧ s₁ ≠ s₂ := by
  simp only [locTwoB, List.any_eq_true, List.mem_filter, bne_iff_ne, ne_eq] at h
  obtain ⟨i, hi, ⟨⟨s₁, o₁, c₁⟩, ⟨h₁, hc₁⟩, ⟨s₂, o₂, c₂⟩, ⟨h₂, hc₂⟩, hne⟩⟩ := h
  simp only at hc₁ hc₂ hne
  subst hc₁ hc₂
  exact ⟨i, locInput_of hi, s₁, s₂, Field.Loc.rules_iff.2 h₁, Field.Loc.rules_iff.2 h₂, hne⟩

/-- Executable: some produced input with Assume_Field, non-meaningless, has no FieldLoc result
under `alphabet`. -/
def locNoResB (g : G4) (e : Event) : Bool :=
  (locInputs g e).any fun i =>
    Field.Loc.assumeB (lview g) e i && !Field.Loc.meaninglessB (lview g) g.loc e &&
      (Field.Loc.candidates .alphabet (locAt g) e i).isEmpty

theorem locNoRes_of {g : G4} {e : Event} (h : locNoResB g e = true) :
    ∃ i, LocInput g e i ∧ Field.Loc.assumeB (lview g) e i = true ∧
      NoResult Field.Loc.stage.rel .alphabet (locAt g) e i := by
  simp only [locNoResB, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    List.isEmpty_iff] at h
  obtain ⟨i, hi, ⟨ha, -⟩, he⟩ := h
  refine ⟨i, locInput_of hi, ha, fun s o c hs => ?_⟩
  have hm := Field.Loc.rules_iff.1 hs
  rw [he] at hm
  exact List.not_mem_nil hm

/-- A FieldLoc two-result candidate. -/
structure LocTwoResultWitness (g : G4) (e : Event) : Prop where
  reach : Reach4 true .full g
  two : ∃ i, LocInput g e i ∧ ∃ s₁ s₂, Field.Loc.stage.Step .alphabet (locAt g) e i s₁ () true ∧
    Field.Loc.stage.Step .alphabet (locAt g) e i s₂ () true ∧ s₁ ≠ s₂

/-- A FieldLoc no-result candidate. -/
structure LocNoResultWitness (g : G4) (e : Event) : Prop where
  reach : Reach4 true .full g
  none : ∃ i, LocInput g e i ∧ Field.Loc.assumeB (lview g) e i = true ∧
    NoResult Field.Loc.stage.rel .alphabet (locAt g) e i

theorem LocTwoResultWitness.mk' {g : G4} {e : Event} (hr : Reach4 true .full g)
    (h : locTwoB g e = true) : LocTwoResultWitness g e := ⟨hr, locTwo_of h⟩

theorem LocNoResultWitness.mk' {g : G4} {e : Event} (hr : Reach4 true .full g)
    (h : locNoResB g e = true) : LocNoResultWitness g e := ⟨hr, locNoRes_of h⟩

/-- The FieldLoc Core clauses that fire from `g` on `e`, per produced input. -/
def locClauses (g : G4) (e : Event) : List (List Clause) :=
  ((locInputs g e).map fun i =>
    (Field.Loc.coreCandidates (lview g) g.loc e i).map (·.1)).eraseDups

/-- The Possession Core clauses that fire from `g` on `e`, per produced Calls outcome. -/
def posClauses (g : G4) (e : Event) : List (List Possession.Clause) :=
  ((callsC .full g (.inl e)).map fun x =>
    (Possession.coreCandidates (pview g) g.pos e x.2.1).map (·.1)).eraseDups

/-- Possession: some produced input gives two different Core results (the B6 pairs). -/
def posTwoB (g : G4) (e : Event) : Bool :=
  (callsC .full g (.inl e)).any fun x =>
    let rs := Possession.coreCandidates (pview g) g.pos e x.2.1
    rs.any fun a => rs.any fun b => a.2 != b.2

/-! ## Paths -/

/-- Team A picks up the landed pull and establishes a pivot. -/
def base : List (E4 × Nat) := [ev (.pickUp false), ev (.pivotEstablished true)]

/-! ## F1–F25 -/

/-- **F3 / F4** (13.8 + 13.7.2 vs 11.3.2.1): a defender intercepts and comes to a stop outside the
playing field (spot `outside central`). 13.7.2 + 13.8: the central-zone location nearest to where
the disc "went out-of-bounds" (it never did: `ref_11_8_undefined`, F3); 11.3.2.1: where they
crossed the perimeter line. Two labels; at the central spot they may name the same point
(label-equality artefact risk, Q7): see `w_F4_besideEZ` for the case that really differs. -/
def pF4 : List (E4 × Nat) := base ++ [ev .pass, ev (.catchDisc .defence)]

theorem w_F4 : LocTwoResultWitness (wit pF4) (.possessionEstablished false (.outside .central) false) :=
  .mk' (reach_wit (by decide)) (by decide)

theorem w_F4_clauses :
    locClauses (wit pF4) (.possessionEstablished false (.outside .central) false) =
      [[.r_13_8, .r_11_3_2_1]] := by decide

/-- **F4, end-zone case** (refutation round 1, item 1). In the central-spot case above
(`outside central`), 13.8's "location in the central zone nearest to where the disc went
out-of-bounds" and 11.3.2.1's "location on the playing field where they crossed the perimeter
line" may name the **same physical point** under two labels: **label-equality artefact risk**
(Q7). Here the interceptor leaves the field beside an end zone, and the two locations really
differ: 13.8 gives a point in the central zone, while 11.3.2.1 gives the crossing point beside the end zone.
The event's zone is given in the thrower's frame (`base` swaps it on the turnover):
`outside attackEZ` is beside the interceptor's **defending** end zone (13.8 vs 11.3.2.1 only);
`outside defendEZ` is beside the interceptor's **attacking** end zone, where `r_14_3_crossed`
(F5's reading) also fires. F3 is folded into this case: 11.8.1 + Def. "Possession" fix the
out-of-bounds point, so the open question is 13.8 vs 11.3.2.1 beside an end zone. -/
theorem w_F4_besideEZ :
    LocTwoResultWitness (wit pF4) (.possessionEstablished false (.outside .attackEZ) false) :=
  .mk' (reach_wit (by decide)) (by decide)

theorem w_F4_besideEZ_clauses :
    locClauses (wit pF4) (.possessionEstablished false (.outside .attackEZ) false) =
      [[.r_13_8, .r_11_3_2_1]] := by decide

/-- F4 beside the interceptor's attacking end zone. Note (P4 "Revisit at P5", added in P5 Step
B): the zone in the spot `outside defendEZ` is relative to the **pre-catch** offence (the thrower's
team), so it is the end zone the interceptor now attacks; no proof changes. -/
theorem w_F4_besideAttackEZ :
    LocTwoResultWitness (wit pF4) (.possessionEstablished false (.outside .defendEZ) false) :=
  .mk' (reach_wit (by decide)) (by decide)

theorem w_F4_besideAttackEZ_clauses :
    locClauses (wit pF4) (.possessionEstablished false (.outside .defendEZ) false) =
      [[.r_13_8, .r_11_3_2_1, .r_14_3_crossed]] := by decide

/-- F3 (folded into F4 by the refutation, round 1): after the step taking `r_13_8`, the 13.8 location refers to an out-of-bounds crossing that
never happened (`ref_11_8_undefined`). -/
theorem w_F3 :
    let g := wit (pF4 ++ [ev (.possessionEstablished false (.outside .central) false)])
    g.loc.pivotLoc = .centralNearestOB ∧ Field.ref_11_8_undefined g.loc = true := by decide

/-- **F5** (11.3.2.1 "unless 14.3 is in effect"): a receiver keeps the catch and leaves the field
across the attacking end zone's perimeter. Reading R1 `r_11_3_2_1` (crossing) vs R2
`r_14_3_crossed` (goal line). -/
def pF5 : List (E4 × Nat) := base ++ [ev .pass, ev (.catchDisc .offence)]

theorem w_F5 :
    LocTwoResultWitness (wit pF5) (.possessionEstablished true (.outside .attackEZ) false) :=
  .mk' (reach_wit (by decide)) (by decide)

theorem w_F5_clauses :
    locClauses (wit pF5) (.possessionEstablished true (.outside .attackEZ) false) =
      [[.r_11_3_2_1, .r_14_3_crossed]] := by decide

/-- **F6, first case** (7.10 vs 14.3), realistic path: the pull has landed in the central zone
(`start₄`), rolls about 82 m into the receivers' **attacking** end zone (7.10 fires: the pivot is
where the disc stops, in the attacking end zone), and is picked up there (14.3 fires: the goal
line). No event fires both clauses: 7.10 fires when the disc stops, 14.3 at the pick-up, and the
later label replaces the earlier one (E-P4-6). The two demands are shown in sequence. -/
def pF6 : List (E4 × Nat) := [ev (.discRolls .attackEZ)]

theorem w_F6_stop :
    (wit pF6).loc.pivotLoc = .discStop ∧ (wit pF6).loc.discZone = some .attackEZ ∧
      locClauses start₄ (.discRolls .attackEZ) = [[.r_7_10]] := by decide

theorem w_F6_pickUp :
    Reach4 true .full (wit pF6) ∧ locClauses (wit pF6) (.pickUp false) = [[.r_14_3]] ∧
      (wit (pF6 ++ [ev (.pickUp false)])).loc.pivotLoc = .goalLine :=
  ⟨reach_wit (by decide), by decide, by decide⟩

/-- **F6, second case** (7.9 vs 11.3.2.1): a receiver catches the pull and leaves the field. -/
theorem w_F6_catch :
    LocTwoResultWitness (witAir [ev (.catchDisc .offence)])
      (.possessionEstablished true (.outside .central) false) :=
  .mk' (reach_witAir (by decide)) (by decide)

theorem w_F6_catch_clauses :
    locClauses (witAir [ev (.catchDisc .offence)])
      (.possessionEstablished true (.outside .central) false) = [[.r_7_9, .r_11_3_2_1]] := by
  decide

/-- **F7** (7.12 open vs closed): the pull goes straight out-of-bounds, nobody signals brick, the
disc is picked up. B4 caveat: `r_13_8` co-fires (the out pull is a 13.1.3 turnover here). -/
theorem w_F7 : LocTwoResultWitness (witAir [ev .discOut]) (.pickUp false) :=
  .mk' (reach_witAir (by decide)) (by decide)

theorem w_F7_clauses :
    locClauses (witAir [ev .discOut]) (.pickUp false) =
      [[.r_7_12_open, .r_7_12_closed, .r_13_8]] := by decide

/-- **F8** (8.4.1 binding vs unstated): a defender significantly alters the landed pull; the
offence requests the contact point. -/
def pF8 : List (E4 × Nat) := [ev (.discContact .defence true)]

theorem w_F8 : LocTwoResultWitness (wit pF8) (.requestContactPoint .offence) :=
  .mk' (reach_wit (by decide)) (by decide)

theorem w_F8_clauses :
    locClauses (wit pF8) (.requestContactPoint .offence) = [[.r_8_4_1, .r_8_4_1_unstated]] := by
  decide

/-- The turnover in the new offence's defending end zone (a pass lands in the old offence's
attacking end zone), and the thrower stays (13.11.1, "cannot be reversed"). -/
def pStay : List (E4 × Nat) :=
  base ++ [ev .pass, ev (.discDown .attackEZ), ev (.stayOrMove false)]

/-- **F9** (8.5.4 vs 13.11.3): a pivot dispute after the binding 13.11 choice gives the midpoint
(`r_8_5_4` is not guarded by `determined`). -/
theorem w_F9 :
    (wit pStay).loc.pivotLoc = .atTL ∧ (wit pStay).loc.determined = true ∧
      locClauses (wit pStay) .pivotDispute = [[.r_8_5_4]] ∧
      (wit (pStay ++ [ev .pivotDispute])).loc.pivotLoc = .midpoint := by decide

/-- **F24** (13.8 vs 13.11.3): after the binding choice the disc rolls out-of-bounds (Possession's
`r_8_1` branch: no new turnover); 13.8 relabels the determined pivot location. -/
theorem w_F24 :
    Reach4 true .full (wit pStay) ∧ locClauses (wit pStay) .discOut = [[.r_13_8]] ∧
      (wit (pStay ++ [ev .discOut 1])).pos.offence = (wit pStay).pos.offence ∧
      (wit (pStay ++ [ev .discOut 1])).loc.pivotLoc = .centralNearestOB ∧
      (wit (pStay ++ [ev .discOut 1])).loc.determined = true :=
  ⟨reach_wit (by decide), by decide, by decide, by decide, by decide⟩

/-- **F10 / B4** (7.10 vs 13.7.1 + 13.9): the pull is touched by a receiver and dropped, and lands
in the central zone. Possession: 13.1.1 / 13.1.4 (a turnover); Field: the pull clause and the
turnover clause, two labels. -/
def pF10 : List (E4 × Nat) := [ev (.catchDisc .offence), ev .catchLost]

theorem w_F10 : LocTwoResultWitness (witAir pF10) (.discDown .central) :=
  .mk' (reach_witAir (by decide)) (by decide)

theorem w_F10_clauses :
    locClauses (witAir pF10) (.discDown .central) = [[.r_7_10, .r_13_9]] := by decide

/-- **B4 on the untouched pull** (Field echo): the untouched pull lands; the same two clauses.
**Changed in P5 (re-run, not patched):** Possession now also produces the reading-R landing
(`r_7_10_land`, DEC-015, no turnover signal), on whose input FieldLoc gives `r_7_10` alone; the
P4 value was `[[.r_7_10, .r_13_9]]`. -/
theorem w_B4_field :
    locClauses start₄air (.discDown .central) = [[.r_7_10, .r_13_9], [.r_7_10]] := by
  decide

/-- **F11** (14.3 vs 8.1.2): 14.3 requires a pivot at the goal line while Possession requires no
pivot (play is live). -/
theorem w_F11 :
    let g := wit (pF5 ++ [ev (.possessionEstablished true (.field .attackEZ) false)])
    Reach4 true .full g ∧ g.loc.pivotLoc = .goalLine ∧ g.pos.pivotReq = .none :=
  ⟨reach_wit (by decide), by decide, by decide⟩

/-- **F12** (14.1 vs 14.2 / 1.12): a goal by the 14.1 inputs, the goal call is contested, players
cannot agree (1.12: return to the previous thrower), the disc is checked in. `goal = true` is
still set and Calls' status is clear. With `AfterGoal` on, `pass` has no successor; with it off,
it has one (masked pending P5). -/
def pF12 : List (E4 × Nat) :=
  pF5 ++ [ev (.possessionEstablished true (.field .attackEZ) true),
    ev (.call .goal .thrower false .plain), ev (.respond .contest),
    ev (.respond (.cannotAgree .previous)), ev (.check .defenderTouch true)]

theorem w_F12 :
    Reach4 true .full (wit pF12) ∧ (wit pF12).score.goal.isSome = true ∧
      (wit pF12).calls.status = .clear ∧ (wit pF12).calls.slot = none ∧
      cands4 true .full (wit pF12) (.inl .pass) = [] ∧
      (cands4 false .full (wit pF12) (.inl .pass)).length = 1 :=
  ⟨reach_wit (by decide), by decide, by decide, by decide, by decide, by decide⟩

/-- **F14** (11.5 vs 10.6.2): a turnover out-of-bounds, an injury stoppage, the disc is checked in
on the ground: Field's disc zone is still out-of-bounds at the check-in. -/
def pF14 : List (E4 × Nat) :=
  base ++ [ev .pass, ev (.discDown .out), ev (.call (.injury .notByOpponent) .thrower false .plain),
    ev (.respond .accept), ev (.check .groundDiscIn false)]

theorem w_F14 :
    Reach4 true .full (wit pF14) ∧ (wit pF14).calls.status = .clear ∧
      (wit pF14).loc.discZone = some .out := ⟨reach_wit (by decide), by decide, by decide⟩

/-- **F18** (13.7.3 under 13.2.2 reading (a0)): the turnover happens at the "ten" `utter`; its
location is the thrower's at the later call. In between, no turnover-location candidate while
the disc has not stopped (`tlCandidates _ false`; under F1's reading L, a stop or pick-up would
make 13.7.1 supply the disc's own zone). -/
def pF18 : List (E4 × Nat) := base ++ List.replicate 10 (ev .utter)

theorem w_F18 :
    Reach4 true .full (wit pF18) ∧ (wit pF18).loc.tlKind = some .thrower ∧
      (wit pF18).loc.tlZone = none ∧ Field.tlCandidates (wit pF18).loc false = [] ∧
      (wit pF18).pos.pivotReq = .afterTurnover := ⟨reach_wit (by decide), by decide, by decide,
        by decide, by decide⟩

/-- **F2** (a return is a turnover with no 13.7 case): a receiving-foul call on a defender's catch,
players cannot agree (1.12: the disc goes back to the previous thrower, of the other team). The
team in possession changes, Possession requires a pivot after a turnover, and Field has no 13.7
kind, no candidate and no pivot location. -/
def pF2 : List (E4 × Nat) :=
  base ++ [ev .pass, ev (.catchDisc .defence), ev (.call (.foul .receiving) .thrower false .plain),
    ev (.respond (.cannotAgree .previous)) 1]

theorem w_F2 :
    Reach4 true .full (wit pF2) ∧
      (wit pF2).pos.offence ≠ (wit (pF2.take 5)).pos.offence ∧
      (wit pF2).pos.pivotReq = .afterTurnover ∧ (wit pF2).loc.tlKind = none ∧
      (wit pF2).loc.pivotLoc = .none ∧ Field.tlCandidates (wit pF2).loc true = [] :=
  ⟨reach_wit (by decide), by decide, by decide, by decide, by decide, by decide⟩

/-- **F21 / F22** (11.4.2 / 12.3 vs 11.4.1): a simultaneous catch, the offensive catcher is
out-of-bounds: `r_11_4` transfers and leaves the disc `awarded` (no route to the new team is
stated, F21; whether the defender's catch is an interception, F22). -/
def pF22 : List (E4 × Nat) := base ++ [ev .pass, ev (.catchDisc .both)]

theorem w_F22 :
    Reach4 true .full (wit pF22) ∧ posClauses (wit pF22) .discOut = [[.r_11_4]] ∧
      (wit (pF22 ++ [ev .discOut])).pos.disc = .awarded false ∧
      (wit (pF22 ++ [ev .discOut])).pos.offence ≠ (wit pF22).pos.offence :=
  ⟨reach_wit (by decide), by decide, by decide, by decide⟩

/-- **F23** (Callahan): an interception in the interceptor's attacking end zone is a goal (Score)
and a 13.10 turnover location (FieldLoc), compatibly. -/
def pF23 : List (E4 × Nat) := pF4 ++ [ev (.possessionEstablished false (.field .defendEZ) true)]

theorem w_F23 :
    Reach4 true .full (wit pF23) ∧ (wit pF23).score.goal.isSome = true ∧
      (wit pF23).loc.pivotLoc = .goalLine ∧
      locClauses (wit pF4) (.possessionEstablished false (.field .defendEZ) true) =
        [[.r_13_10]] := ⟨reach_wit (by decide), by decide, by decide, by decide⟩

/-- **F25** (11.4.1 / 11.4.2 vs 7.12, 7.11.1, 7.8, 7.9): a receiver catches the pull and their
first contact is out-of-bounds: `r_11_4` gives the disc to the pulling team.
P5 round 2 showed `[r_11_4, r_7_8_oob]` (7.8's reading R-b); DEC-025 removed `r_7_8_oob` from Core,
so the P4 values are back: `[[.r_11_4]]` and FieldLoc `[[.r_13_8]]`. -/
theorem w_F25 :
    Reach4 true .full (witAir [ev (.catchDisc .offence)]) ∧
      posClauses (witAir [ev (.catchDisc .offence)]) .discOut = [[.r_11_4]] ∧
      (witAir [ev (.catchDisc .offence), ev .discOut]).pos.offence ≠ start₄air.pos.offence ∧
      locClauses (witAir [ev (.catchDisc .offence)]) .discOut = [[.r_13_8]] :=
  ⟨reach_witAir (by decide), by decide, by decide, by decide⟩

/-- **F1** (13.7.1 reading L vs 13.7.3): a handover call (13.2.3) snapshots the thrower's zone
(central) and, on the transferring branch (reading (a) of 13.2.3), is a turnover; the disc then rolls into the attacking end zone and stops there. Reading K: 13.7.3's
location (central, 13.9). Reading L: 13.7.1 also gives where the disc stopped (13.10). Two labels.
(Path found by `scripts/FieldSearch.lean`.) -/
def pF1 : List (E4 × Nat) := [ev (.call (.turnover .handover) .thrower false .plain) 1]

theorem w_F1 : LocTwoResultWitness (wit pF1) (.discRolls .attackEZ) :=
  .mk' (reach_wit (by decide)) (by decide)

theorem w_F1_clauses : locClauses (wit pF1) (.discRolls .attackEZ) = [[.r_13_9, .r_13_10]] := by
  decide

/-- **F6, 7.9 vs 14.3** (found by the search; the proposal had judged it inexpressible): a receiver
catches the pull and establishes possession in their attacking end zone. 7.9: the nearest
playing-field location to where possession is established; 14.3: the goal line. Physically remote
(the pull would have to be caught about 82 m beyond the receivers' own goal line). -/
theorem w_F6_catchAttackEZ :
    LocTwoResultWitness (witAir [ev (.catchDisc .offence)])
      (.possessionEstablished true (.field .attackEZ) false) :=
  .mk' (reach_witAir (by decide)) (by decide)

theorem w_F6_catchAttackEZ_clauses :
    locClauses (witAir [ev (.catchDisc .offence)])
      (.possessionEstablished true (.field .attackEZ) false) = [[.r_7_9, .r_14_3]] := by decide

/-- **F19** (13.12 with no turnover location): after an accepted receiving foul (13.2.1) whose
13.7.5 location has not been given, play continues unknowingly: 13.12's "returned to the
turnover location" has no candidate. -/
def pF19 : List (E4 × Nat) :=
  [ev (.call (.foul .receiving) .marker false .plain), ev (.respond .accept) 1]

theorem w_F19 : LocNoResultWitness (wit pF19) .unknowingContinuation :=
  .mk' (reach_wit (by decide)) (by decide)

/-- **F26** (new, from the Possession search): a defender has caught a pass and, before
establishing possession, the disc contacts the out-of-bounds area. 11.6: "A disc becomes
out-of-bounds when it first contacts the out-of-bounds area"; 11.2: defenders "are always
considered in-bounds"; 11.4 names only "an offensive receiver". No Possession clause applies
(Assume_Pos holds: AP-phys admits `discOut` from `caught`, DEC-009). Provisional (DEC-009). -/
theorem w_F26 :
    Reach4 true .full (wit pF4) ∧ (wit pF4).pos.disc = .caught .defence .pass ∧
      posClauses (wit pF4) .discOut = [[]] ∧
      ((callsC .full (wit pF4) (.inl .discOut)).all fun x =>
        Possession.assumeB (wit pF4).pos .discOut x.2.1) = true :=
  ⟨reach_wit (by decide), by decide, by decide, by decide⟩

/-! ## P3 candidates re-run on the P4 harness -/

/-- **B6** (8.1.2 I1 vs I2), interception: a defender intercepts and stops in the central zone,
where the pivot location is (13.9 at the interception spot). -/
def pB6i : List (E4 × Nat) := pF4

theorem w_B6_intercept :
    Reach4 true .full (wit pB6i) ∧
      posClauses (wit pB6i) (.possessionEstablished false (.field .central) false) =
        [[.r_13_1_2, .r_8_1_2_noCarry_catch]] ∧
      posTwoB (wit pB6i) (.possessionEstablished false (.field .central) false) = true :=
  ⟨reach_wit (by decide), by decide, by decide⟩

/-- **B6**, pick-up: a pass lands in the central zone (13.1.1), the new offence picks it up where
it lies (13.9 at the turnover location, which is where the disc stopped). -/
def pB6p : List (E4 × Nat) := base ++ [ev .pass, ev (.discDown .central)]

theorem w_B6_pickUp :
    Reach4 true .full (wit pB6p) ∧
      posClauses (wit pB6p) (.pickUp false) = [[.def_pickUp, .r_13_5, .r_8_1_2_noCarry_pickUp]] ∧
      posTwoB (wit pB6p) (.pickUp false) = true :=
  ⟨reach_wit (by decide), by decide, by decide⟩

/-- **B1** (8.1 vs 13.1.3) on the P4 harness: the landed pull rolls out-of-bounds. On the 13.1.3
branch Field gives two labels (7.11 crossing vs 13.8, F10's echo); on the 8.1 branch only 7.11. -/
theorem w_B1_field :
    posClauses start₄ .discOut = [[.r_13_1_3, .r_8_1]] ∧
      locClauses start₄ .discOut = [[.r_7_11, .r_13_8], [.r_7_11]] := by decide

/-! ## Module verdicts witnessed on the harness -/

/-- FieldLoc is not deterministic on the P4 harness (in every mode, `mono`). -/
theorem not_det4_loc : ∃ g e, Reach4 true .full g ∧ locTwoB g e = true :=
  ⟨_, _, reach_witAir (by decide), (by decide : locTwoB (witAir pF10) (.discDown .central) = true)⟩

end UltimateLEAN.Play.P4
