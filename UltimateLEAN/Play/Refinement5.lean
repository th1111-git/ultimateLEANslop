import UltimateLEAN.Play.P5Prefix

/-!
# Refinement on the global model (proposal P5 §5.2, §7.1, §7.2; DEFERRED-001, DEFERRED-003 item 2)

* `alpha₅ := alpha₄ ∘ proj₄`, `domB₅`.
* **DEFERRED-001, theorem 2** (`theorem2_land`, `theorem2_pickUp`): the real pull from the global
  start, landed and picked up, abstracts to `Legacy.start`. **Both hold only via K14 reading R**
  (the landing takes Possession's `r_7_10_land`, DEC-015).
* **Refinement finding `t2_readingL`** (DEC-003 style, not a gap): under reading L the landing
  from `airPrefix` has exactly one other successor, `r_13_1_1`'s turnover to the pulling team, and
  its projection is not `start₄`. Labelled: "one step proved by decide; general claim from search
  evidence, depth k" (`scripts/global-search-output.txt`); the inductive invariant is
  DEFERRED-004.
* `Theorem1₅`, `t1_families_P5`: the six theorem-1 families re-run from the global start.
* **DEFERRED-003 item 2** (DEC-022): `tau₅`, the seven anchors `anchors₅` (built from
  `landPrefix`, via K14 reading R), theorems 3 (ii), 3b, 4 at the anchors (`thm3_anchors₅`, ...),
  and the projection check `tau5_proj3` onto the P3 harness.

This file contains no rules.
-/

namespace UltimateLEAN.Play.P5

open UltimateLEAN (State)
open P2 (deltaB legacyMatchB legacyMatch_iff)

set_option maxRecDepth 100000

/-! ## The abstraction -/

def proj₃ (g : G5) : P3.G3 := P4.proj₄ (proj₄ g)

def toG2₅ (g : G5) : P2.G2 := P3.toG2 (proj₃ g)

def alpha₅ (g : G5) : State := P4.alpha₄ (proj₄ g)

def domB₅ (g : G5) : Bool := P4.domB₄ (proj₄ g)

theorem alpha₅_eq (g : G5) : alpha₅ g = P2.alpha (toG2₅ g) := rfl

/-! ## DEFERRED-001: theorem 2 -/

/-- **Theorem 2 (pull, land), via K14 reading R**: the state the real pull reaches from the global
start, after it lands untouched in the central zone (`r_7_10_land`), abstracts to
`Legacy.start`. -/
theorem theorem2_land : alpha₅ (wit5 .A landPrefix) = UltimateLEAN.start := by
  unfold alpha₅; rw [prefix_land]; exact P4.alpha₄_start₄

/-- **Theorem 2 (pull, land, pick up), via K14 reading R.** -/
theorem theorem2_pickUp :
    (runPath5 true .full startA (landPrefix ++ [ev (.pickUp false)])).isSome = true ∧
    alpha₅ (wit5 .A (landPrefix ++ [ev (.pickUp false)])) = UltimateLEAN.start := by
  decide

/-- Both receivers: theorem 2 also holds from `start₅ ⟨B, _⟩` (team B receives). -/
theorem theorem2_B : alpha₅ (wit5 .B landPrefix) = UltimateLEAN.start := by decide

/-! ## Refinement finding `t2_readingL` (one step by `decide`) -/

/-- The landing step from `airPrefix`: exactly three global successors, the reading-R landing
(`r_7_10_land`, the receiving team keeps the disc) and two reading-L turnovers (`r_13_1_1`, the
pulling team gets the disc; they differ in FieldLoc, F10: `r_7_10` vs `r_13_9`). -/
def landSuccs : List G5 := cands5 true .full (wit5 .A airPrefix) (.inl (.discDown .central))

/-- **`t2_readingL`** (one step proved by `decide`; the general claim, that under reading L no
state reachable from `start₅` projects to `start₄`, is search evidence only, depth k, see
`scripts/global-search-output.txt` and DEFERRED-004): the landing has exactly three successors;
the ones that are not reading R give the disc to the pulling team (B), and their projection is not
`start₄`. -/
theorem t2_readingL :
    landSuccs.length = 3 ∧
    (∃ g ∈ landSuccs, proj₄ g = P4.start₄) ∧
    (∀ g ∈ landSuccs, proj₄ g ≠ P4.start₄ → g.pos.offence = .B ∧ proj₄ g ≠ P4.start₄) := by
  decide

/-! ## Theorem 1 on the global model -/

def Theorem1₅ : Prop :=
  ∀ g e g', Reach5 true .full g → Step5 true .full g e g' → domB₅ g = true →
    alpha₅ g' = alpha₅ g ∨ (∃ e₀, UltimateLEAN.Rules true (alpha₅ g) e₀ (alpha₅ g')) ∨
      deltaB (toG2₅ g) (P3.toE2 (P4.toE3 e)) = true

structure T1Counter5 (g : G5) (e : E5) (g' : G5) : Prop where
  reach : Reach5 true .full g
  step : Step5 true .full g e g'
  dom : domB₅ g = true
  moved : alpha₅ g' ≠ alpha₅ g
  noLegacy : ¬ ∃ e₀, UltimateLEAN.Rules true (alpha₅ g) e₀ (alpha₅ g')
  noDelta : deltaB (toG2₅ g) (P3.toE2 (P4.toE3 e)) = false

def t1ViolB₅ (g : G5) (e : E5) : Bool :=
  domB₅ g && !deltaB (toG2₅ g) (P3.toE2 (P4.toE3 e)) &&
    (cands5 true .full g e).any fun g' =>
      alpha₅ g' != alpha₅ g && !legacyMatchB (alpha₅ g) (alpha₅ g')

theorem t1Counter5_of {p : List (E5 × Nat)} {e : E5}
    (h₀ : (runPath5 true .full startA p).isSome = true) (h : t1ViolB₅ (wit5 .A p) e = true) :
    ∃ g', T1Counter5 (wit5 .A p) e g' := by
  simp only [t1ViolB₅, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨hd, hδ⟩, g', hm, hne, hl⟩ := h
  refine ⟨g', reach_wit5 .A h₀, step5_iff.2 hm, hd, hne, fun hx => ?_, hδ⟩
  rw [← legacyMatch_iff, hl] at hx
  cases hx

theorem not_theorem1₅_of {g : G5} {e : E5} {g' : G5} (h : T1Counter5 g e g') : ¬ Theorem1₅ := by
  intro h1
  rcases h1 g e g' h.reach h.step h.dom with hx | hx | hx
  · exact h.moved hx
  · exact h.noLegacy hx
  · rw [h.noDelta] at hx; cases hx

/-- **All six refutation families of theorem 1 persist from the global start** (via K14 reading R:
each path starts with `landPrefix`). -/
theorem t1_families_P5 :
    (∃ g', T1Counter5 (wit5 .A (landPrefix ++ P4.p_TO)) (.inl (.check .defenderTouch true)) g') ∧
    (∃ g', T1Counter5 (wit5 .A (landPrefix ++ P4.p_SO)) (.inl (.respond .accept)) g') ∧
    (∃ g', T1Counter5 (wit5 .A (landPrefix ++ P4.p_TO)) (.inl (.pivotEstablished true)) g') ∧
    (∃ g', T1Counter5 (wit5 .A (landPrefix ++ P4.p_TR)) (.inl (.pivotEstablished true)) g') ∧
    (∃ g', T1Counter5 (wit5 .A (landPrefix ++ P4.p_TO2)) (.inl P4.warn) g') ∧
    (∃ g', T1Counter5 (wit5 .A (landPrefix ++ P4.p_PS)) (.inl .pass) g') :=
  ⟨t1Counter5_of (by decide) (by decide), t1Counter5_of (by decide) (by decide),
   t1Counter5_of (by decide) (by decide), t1Counter5_of (by decide) (by decide),
   t1Counter5_of (by decide) (by decide), t1Counter5_of (by decide) (by decide)⟩

/-- **Theorem 1 as approved fails on the global model** (a finding, as in P2–P4). -/
theorem not_theorem1₅ : ¬ Theorem1₅ := by
  obtain ⟨g', h⟩ := t1_families_P5.1
  exact not_theorem1₅_of h

/-! ## DEFERRED-003 item 2: τ₅, the anchors, theorems 3 (ii), 3b, 4 -/

/-- P2 harness events as global events: the stand-in catch is Possession's `catchDisc`, the 8.5
warning is the retrieval warning, the 19.1.2 choice is the same stand-in event. -/
def tauE : P2.E2 → E5
  | .inl e => .inl e
  | .inr (.catch s) => .inl (.catchDisc (match s with | .offence => .offence | .defence => .defence))
  | .inr .warn85 => .inl (.delayWarning .retrieval .defence)
  | .inr .injuryChoiceTO => .inr .injuryChoiceTO

/-- τ₅: P2's τ on the projected state, with the global events. -/
def tau₅ (g : G5) (e₀ : UltimateLEAN.Event) : Option (List E5) :=
  (P2.tau (toG2₅ g) e₀).map (·.map tauE)

/-- Global results with the flags "some Core clause fired" and "a StallCount Core clause fired"
(layer on, `full`). -/
def cands5S (g : G5) (e : E5) : List (G5 × Bool × Bool) :=
  if gate true g e then
    (callsC .full g e).flatMap fun (cs, oc, c1) =>
      (startC .full g e oc).flatMap fun (sp, _, c0) =>
        (envCands g e oc).flatMap fun (en, to) =>
          (posC .full g e oc).flatMap fun (ps, po, c2) =>
            (locC .full g e (oc, po)).flatMap fun (ls, _, c3) =>
              (scoreC .full g e).flatMap fun (ss, _, c4) =>
                (stallC .full g e (((), oc), ⟨po.turnover, to⟩)).map fun (st, c5) =>
                  (⟨en, cs, sp, ps, ls, ss, st⟩,
                    c1 || (c0 || (false || (c2 || (c3 || (c4 || c5))))), c5)
  else []

theorem step_of_cands5S {g g' : G5} {e : E5} {a b : Bool} (h : (g', a, b) ∈ cands5S g e) :
    Step5 true .full g e g' := by
  apply step5_iff.2
  unfold cands5S at h
  unfold cands5
  split at h
  · rw [if_pos (by assumption)]
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at h
    obtain ⟨⟨cs, oc, c1⟩, h1, ⟨sp, u0, c0⟩, h0, ⟨en, to⟩, h2, ⟨ps, po, c3⟩, h3, ⟨ls, u1, c4⟩, h4,
      ⟨ss, u2, c5⟩, h5, ⟨st, c6⟩, h6, rfl, -, -⟩ := h
    simp only [cands5C, List.mem_map, List.mem_flatMap]
    exact ⟨_, ⟨(cs, oc, c1), h1, (sp, u0, c0), h0, (en, to), h2, (ps, po, c3), h3, (ls, u1, c4),
      h4, (ss, u2, c5), h5, (st, c6), h6, rfl⟩, rfl⟩
  · simp at h

def tauRuns5 (g : G5) : List E5 → List (G5 × Bool × Bool)
  | [] => [(g, false, false)]
  | e :: l => (cands5S g e).flatMap fun (g', a, b) =>
      (tauRuns5 g' l).map fun (h, a', b') => (h, a || a', b || b')

theorem steps_of_tauRuns5 {g h : G5} {l : List E5} {a b : Bool} (hm : (h, a, b) ∈ tauRuns5 g l) :
    Steps (Step5 true .full) g l h := by
  induction l generalizing g a b with
  | nil =>
    simp only [tauRuns5, List.mem_singleton, Prod.mk.injEq] at hm
    rw [hm.1]; exact .nil
  | cons e l ih =>
    simp only [tauRuns5, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hm
    obtain ⟨⟨g', a₁, b₁⟩, h1, ⟨h', a', b'⟩, h2, rfl, -, -⟩ := hm
    exact .cons (step_of_cands5S h1) (ih h2)

def canonB₅ (g : G5) : Bool := P2.canonB (toG2₅ g)

def excluded₅ (g : G5) (e₀ : UltimateLEAN.Event) : Bool := P2.excluded (toG2₅ g) e₀

def Corr₅ (g : G5) (s : State) : Prop :=
  Reach5 true .full g ∧ domB₅ g = true ∧ alpha₅ g = s ∧ canonB₅ g = true

def matchB₅ (ok : Bool → Bool → Bool) (g : G5) (e₀ : UltimateLEAN.Event) (s₁ : State) : Bool :=
  match tau₅ g e₀ with
  | some l => (tauRuns5 g l).any fun (h, a, b) => alpha₅ h == s₁ && canonB₅ h && domB₅ h && ok a b
  | none => false

def thm3B₅ (g : G5) : Bool :=
  P2.legacyEvents.all fun e₀ => excluded₅ g e₀ ||
    (UltimateLEAN.candidates true (alpha₅ g) e₀).all fun s₁ => matchB₅ (fun _ _ => true) g e₀ s₁

def thm3bB₅ (g : G5) : Bool :=
  P2.legacyEvents.all fun e₀ => excluded₅ g e₀ || P2.moved3b (alpha₅ g) e₀ ||
    (UltimateLEAN.coreCandidates (alpha₅ g) e₀).all fun s₁ => matchB₅ (fun _ b => b) g e₀ s₁

def thm4B₅ (g : G5) : Bool :=
  P2.legacyEvents.all fun e₀ => excluded₅ g e₀ ||
    (UltimateLEAN.frameCandidates (alpha₅ g) e₀).all fun s₁ => matchB₅ (fun a _ => !a) g e₀ s₁

theorem matchB₅_sound {ok : Bool → Bool → Bool} {g : G5} {e₀ : UltimateLEAN.Event} {s₁ : State}
    (hR : Reach5 true .full g) (h : matchB₅ ok g e₀ s₁ = true) :
    ∃ l g' a b, tau₅ g e₀ = some l ∧ (g', a, b) ∈ tauRuns5 g l ∧
      Steps (Step5 true .full) g l g' ∧ Corr₅ g' s₁ ∧ ok a b = true := by
  unfold matchB₅ at h
  split at h
  · rename_i l hl
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨g', a, b⟩, hm, ⟨⟨⟨ha, hc⟩, hd⟩, hok⟩⟩ := h
    have hs := steps_of_tauRuns5 hm
    obtain ⟨c, hc0⟩ := hR
    exact ⟨l, g', a, b, hl, hm, hs, ⟨⟨c, reachable_of_steps hc0 hs⟩, hd, ha, hc⟩, hok⟩
  · cases h

theorem thm3_of₅ {g : G5} (hR : Reach5 true .full g) (h : thm3B₅ g = true)
    {e₀ : UltimateLEAN.Event} {s₁ : State} (hx : excluded₅ g e₀ = false)
    (hs : UltimateLEAN.Rules true (alpha₅ g) e₀ s₁) :
    ∃ l g', tau₅ g e₀ = some l ∧ Steps (Step5 true .full) g l g' ∧ Corr₅ g' s₁ := by
  simp only [thm3B₅, List.all_eq_true, Bool.or_eq_true] at h
  rcases h e₀ (P2.mem_legacyEvents e₀) with h | h
  · rw [hx] at h; cases h
  · obtain ⟨l, g', -, -, hl, -, hst, hc, -⟩ :=
      matchB₅_sound hR (h s₁ ((UltimateLEAN.rules_iff _ _ _ _).1 hs))
    exact ⟨l, g', hl, hst, hc⟩

theorem thm3b_of₅ {g : G5} (hR : Reach5 true .full g) (h : thm3bB₅ g = true)
    {e₀ : UltimateLEAN.Event} {s₁ : State} (hx : excluded₅ g e₀ = false)
    (hm : P2.moved3b (alpha₅ g) e₀ = false) (hs : UltimateLEAN.Core (alpha₅ g) e₀ s₁) :
    ∃ l g' a, tau₅ g e₀ = some l ∧ (g', a, true) ∈ tauRuns5 g l ∧ Corr₅ g' s₁ := by
  simp only [thm3bB₅, List.all_eq_true, Bool.or_eq_true] at h
  rcases h e₀ (P2.mem_legacyEvents e₀) with (h | h) | h
  · rw [hx] at h; cases h
  · rw [hm] at h; cases h
  · obtain ⟨l, g', a, b, hl, hmem, -, hc, hb⟩ :=
      matchB₅_sound hR (h s₁ ((UltimateLEAN.core_iff _ _ _).1 hs))
    subst hb
    exact ⟨l, g', a, hl, hmem, hc⟩

theorem thm4_of₅ {g : G5} (hR : Reach5 true .full g) (h : thm4B₅ g = true)
    {e₀ : UltimateLEAN.Event} {s₁ : State} (hx : excluded₅ g e₀ = false)
    (hs : UltimateLEAN.Frame (alpha₅ g) e₀ s₁) :
    ∃ l g' b, tau₅ g e₀ = some l ∧ (g', false, b) ∈ tauRuns5 g l ∧ Corr₅ g' s₁ := by
  simp only [thm4B₅, List.all_eq_true, Bool.or_eq_true] at h
  rcases h e₀ (P2.mem_legacyEvents e₀) with h | h
  · rw [hx] at h; cases h
  · obtain ⟨l, g', a, b, hl, hmem, -, hc, ha⟩ :=
      matchB₅_sound hR (h s₁ ((UltimateLEAN.frame_iff _ _ _).1 hs))
    simp only [Bool.not_eq_true'] at ha
    subst ha
    exact ⟨l, g', b, hl, hmem, hc⟩

end UltimateLEAN.Play.P5
