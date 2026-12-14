import UltimateLEAN.Play.P6Witness
import UltimateLEAN.Play.Refinement5

/-!
# Refinement of the P2–P5 stand-in, legacy α (proposal P6 §5.2)

* **`stop_refines_env`** (refinement check, DEC-003 style; findings, not gaps): on a step,
  Stoppages' result projected by `envOf` together with its `granted` is one of the stand-in's
  `P4.envCands` alternatives on the projected state (`stopRefinesB`). Checked on every reached
  state by the global search (`scripts/global6-search-output.txt` would list deltas; here the
  anchors and the expected deltas are kernel-checked):
  - holds at a granted 20.3 time-out (`refines_timeOut_live`);
  - **delta 1**: a 20.2 time-out by a non-thrower before the pull (the stand-in had no 20.2 row:
    it kept `otherStoppage` false; the real module sets `phase := pre`, which `envOf` does not
    show, so the projection agrees: `refines_20_2`);
  - **delta 2**: `timeOut thrower` in dead play with one remaining: the stand-in offered a
    non-granted alternative `(x, false)`; the real `r_20_3` only grants (`delta_dead_timeOut`);
  - **delta 3**: every stand-in alternative no real clause gives (e.g. `timeOutEnds` outside a
    time-out, QP6-fsTO), the stand-in-only class of P2.
* **Legacy α**: `alpha₆ := P5.alpha₅ ∘ proj₅env`; the six theorem-1 families are re-checked from
  `start₆` (`t1_families_P6`).

This file contains no rules.
-/

namespace UltimateLEAN.Play.P6

open UltimateLEAN (State)
open P2 (deltaB legacyMatchB legacyMatch_iff)

set_option maxRecDepth 100000

/-! ## The stand-in refinement check -/

/-- Every Stoppages result on `e` (for every Calls outcome), projected by `envOf`, is one of the
stand-in's alternatives on the projected state. -/
def stopRefinesB (ta : Bool) (g : G6) (e : Event) : Bool :=
  (outcomes g e).all fun oc =>
    (stopC ta .full g e oc).all fun (s, gr, _) =>
      (P5.envCands (proj₅env g) (.inl e) oc).contains (envOf s, gr)

theorem refines_timeOut_live : GW true true 1 catchBase6
    (stopRefinesB true (w 1 catchBase6) (.timeOut .thrower) = true) :=
  .mk' (by decide) (by decide)

theorem refines_20_2 : GW true true 1 [] (stopRefinesB true (w 1 []) (.timeOut .receiver) = true) :=
  .mk' (by decide) (by decide)

/-- Delta 2: in dead play (a foul call pending) the stand-in also offered "not granted"; the real
module only grants (`r_20_3`), so the stand-in's extra alternative has no real counterpart. -/
theorem delta_dead_timeOut : GW true true 1 (catchBase6 ++ [ev foulM])
    ((P5.envCands (proj₅env (w 1 (catchBase6 ++ [ev foulM]))) (.inl (.timeOut .thrower))
        (.quiet)).length = 3 ∧
     (stopC true .full (w 1 (catchBase6 ++ [ev foulM])) (.timeOut .thrower) .quiet).length = 1) :=
  .mk' (by decide) (by decide)

/-! ## Legacy α and theorem 1 -/

def alpha₆ (g : G6) : State := P5.alpha₅ (proj₅env g)

def domB₆ (g : G6) : Bool := P5.domB₅ (proj₅env g)

def toE5 (e : Event) : P5.E5 := .inl e

def Theorem1₆ : Prop :=
  ∀ n g e g', Reach6 true true .full n g → Step6 true true .full g e g' → domB₆ g = true →
    alpha₆ g' = alpha₆ g ∨ (∃ e₀, UltimateLEAN.Rules true (alpha₆ g) e₀ (alpha₆ g')) ∨
      deltaB (P5.toG2₅ (proj₅env g)) (P3.toE2 (P4.toE3 (toE5 e))) = true

structure T1Counter6 (n : Fin 3) (g : G6) (e : Event) (g' : G6) : Prop where
  reach : Reach6 true true .full n g
  step : Step6 true true .full g e g'
  dom : domB₆ g = true
  moved : alpha₆ g' ≠ alpha₆ g
  noLegacy : ¬ ∃ e₀, UltimateLEAN.Rules true (alpha₆ g) e₀ (alpha₆ g')
  noDelta : deltaB (P5.toG2₅ (proj₅env g)) (P3.toE2 (P4.toE3 (toE5 e))) = false

def t1ViolB₆ (g : G6) (e : Event) : Bool :=
  domB₆ g && !deltaB (P5.toG2₅ (proj₅env g)) (P3.toE2 (P4.toE3 (toE5 e))) &&
    (cands6 true true .full g e).any fun g' =>
      alpha₆ g' != alpha₆ g && !legacyMatchB (alpha₆ g) (alpha₆ g')

theorem t1Counter6_of {n : Fin 3} {p : List (Event × Nat)} {e : Event}
    (h₀ : (runPath6 true true .full (start₆ ⟨.A, .e1⟩ n) p).isSome = true)
    (h : t1ViolB₆ (w n p) e = true) : ∃ g', T1Counter6 n (w n p) e g' := by
  simp only [t1ViolB₆, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨hd, hδ⟩, g', hm, hne, hl⟩ := h
  refine ⟨g', reach_wit6 .A h₀, step6_iff.2 hm, hd, hne, fun hx => ?_, hδ⟩
  rw [← legacyMatch_iff, hl] at hx
  cases hx

theorem not_theorem1₆_of {n : Fin 3} {g : G6} {e : Event} {g' : G6} (h : T1Counter6 n g e g') :
    ¬ Theorem1₆ := by
  intro h1
  rcases h1 n g e g' h.reach h.step h.dom with hx | hx | hx
  · exact h.moved hx
  · exact h.noLegacy hx
  · rw [h.noDelta] at hx; cases hx

/-- P4 paths (events of `E4`, all `inl`) as P6 paths. -/
def ofP4 (p : List (P4.E4 × Nat)) : List (Event × Nat) :=
  p.filterMap fun (e, k) =>
    match e with
    | .inl e => some (e, k)
    | .inr _ => none

/-- The landed pull (via K14 reading R, index of the `r_7_10_land` alternative). -/
def landPrefix6 : List (Event × Nat) := airPrefix6 ++ [ev (.discDown .central) 2]

/-- **Family 1 changes** (`t1_family1_changes`): on P4/P5's path (`p_TO`: pick-up, a granted
time-out, a retrieval warning) the check comes **during** the 75 s; with the real module that is not
a check-in (Calls' `checkPendingElsewhere` holds only "at the completion of a time-out", 10.1), so
the check has a single global successor and no theorem-1 violation. The stand-in's alternative
"otherStoppage" made it a check-in. -/
theorem t1_family1_changes :
    GW true true 1 (landPrefix6 ++ ofP4 P4.p_TO)
      (t1ViolB₆ (w 1 (landPrefix6 ++ ofP4 P4.p_TO)) (.check .defenderTouch true) = false ∧
       outcomes (w 1 (landPrefix6 ++ ofP4 P4.p_TO)) (.check .defenderTouch true) = [.quiet]) :=
  .mk' (by decide) (by decide)

/-- **The six theorem-1 families persist from `start₆`** (n = 1; via K14 reading R, as in P5),
family 1 with the time-out ended first (`timeOutEnds`, then the check-in). -/
theorem t1_families_P6 :
    (∃ g', T1Counter6 1 (w 1 (landPrefix6 ++ ofP4 P4.p_TO ++ [ev .timeOutEnds]))
      (.check .defenderTouch true) g') ∧
    (∃ g', T1Counter6 1 (w 1 (landPrefix6 ++ ofP4 P4.p_SO)) (.respond .accept) g') ∧
    (∃ g', T1Counter6 1 (w 1 (landPrefix6 ++ ofP4 P4.p_TO)) (.pivotEstablished true) g') ∧
    (∃ g', T1Counter6 1 (w 1 (landPrefix6 ++ ofP4 P4.p_TR)) (.pivotEstablished true) g') ∧
    (∃ g', T1Counter6 1 (w 1 (landPrefix6 ++ ofP4 P4.p_TO2)) P4.warn g') ∧
    (∃ g', T1Counter6 1 (w 1 (landPrefix6 ++ ofP4 P4.p_PS)) .pass g') :=
  ⟨t1Counter6_of (by decide) (by decide), t1Counter6_of (by decide) (by decide),
   t1Counter6_of (by decide) (by decide), t1Counter6_of (by decide) (by decide),
   t1Counter6_of (by decide) (by decide), t1Counter6_of (by decide) (by decide)⟩

theorem not_theorem1₆ : ¬ Theorem1₆ := by
  obtain ⟨g', h⟩ := t1_families_P6.1
  exact not_theorem1₆_of h

end UltimateLEAN.Play.P6
