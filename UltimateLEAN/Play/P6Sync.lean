import UltimateLEAN.Play.P6Defs

/-!
# P6: synchronisation, order independence, layers and module touches (proposal P6 §4.2, §5.2)

DEC-030's conditions (binding): `granted_sync`, `tech_sync` and `seq_swap_of_ignores` for
StartOfPlay / Stoppages in both orders are **proved theorems** here (every mode, both
`TOAccounting` settings), not search checks. Where one side of a two-module effect can fire without
the other, the theorem states the exact condition and the case is a finding with a path
(`P6Witness.lean`): 19.2.3.2 with no thrower known under either reading (L39, residual).

Also: `newPoint_sync6` (with `Stop.r_4_5`), `otherStoppage_P5_agree`, `toAccounting_mono`
(DEC-026), `restartAtPivot_20_3_2` (META, 20.3.2: FieldLoc's alphabet frame), `sub_roles_19_3_1`
(META, 19.3.1), `calls_ignores_injuryCause` (DEC-027), `stall_ignores_subEq`,
`start_ignores_subEq` (DEC-029), `new_events_outside` (§3.4).
-/

namespace UltimateLEAN.Play.P6

open Calls (CallsSlice CallOutcome)

/-! ## Destructuring a global step -/

theorem step_parts {ta : Bool} {m : FrameMode} {g : G6} {e : Event} {g' : G6} {c : Bool}
    (h : StepC (pipeline ta) pack m g e g' c) :
    ∃ oc gr po c1 c0 c2 c3 c4 c5 c6 i4 i5 u0 u1 u2 u3 s0,
      Calls.stage.Step m (cview g, g.calls) e () g'.calls oc c1 ∧
      Start.stage.Step m (spview g, g.sop) e oc g'.sop u0 c0 ∧
      Stop.stage.Step m (stview g, g.stop) e oc s0 gr c2 ∧ g'.stop = toAcc ta (stview g) e c2 s0 ∧
      Possession.stage.Step m (pview g, g.pos) e oc g'.pos po c3 ∧
      Field.Loc.stage.Step m (lview g, g.loc) e i4 g'.loc u1 c4 ∧
      Field.Score.stage.Step m (scview g, g.score) e i5 g'.score u2 c5 ∧
      Stall.stage.Step m (sview g, g.stall) e (((), oc), ⟨po.turnover, gr⟩) g'.stall u3 c6 := by
  obtain ⟨⟨cs, sp, st, ps, ls, ss, sk⟩, ⟨oc, u0, gr, po, u1, u2, u3⟩, hp, rfl⟩ := h
  obtain ⟨c1, cr1, h1, hr1, -⟩ := hp
  obtain ⟨c0, cr0, h0, hr0, -⟩ := hr1
  obtain ⟨c2, cr2, h2, hr2, -⟩ := hr0
  obtain ⟨s0, h2, hs⟩ := h2
  obtain ⟨c3, cr3, h3, hr3, -⟩ := hr2
  obtain ⟨c4, cr4, h4, hr4, -⟩ := hr3
  obtain ⟨c5, c6, h5, h6, -⟩ := hr4
  exact ⟨oc, gr, po, c1, c0, c2, c3, c4, c5, c6, _, _, u0, u1, u2, u3, s0, h1, h0, h2, hs, h3, h4,
    h5, h6⟩

/-! ## `granted_sync` (DEC-030) -/

/-- **`granted_sync`** (module form): Stoppages' output `granted` is `true` exactly when the
result taken is `r_20_3`'s (the 20.3 time-out begins). At 0 in live play with the disc held,
`r_20_4`'s result is the other alternative (L36): on that branch `granted` is `false`. -/
theorem granted_sync {m : FrameMode} {g : G6} {e : Event} {oc : CallOutcome} {s : Stop.Slice}
    {o c : Bool} (h : Stop.stage.Step m (stview g, g.stop) e oc s o c) :
    o = true ↔ Stop.Core .r_20_3 (stview g) g.stop e oc s true := by
  constructor
  · intro ho
    subst ho
    exact (Stop.granted_only h).2.2
  · intro hc
    rcases Stop.step_cases h with ⟨-, cl, hcl⟩ | ⟨-, -, -, hn⟩
    · obtain ⟨hg1, he1, ho1⟩ := Stop.core_guard hcl
      obtain ⟨hg2, he2, -⟩ := Stop.core_guard hc
      have hph : s.phase = .running := by rw [← he2]; rfl
      have hev : e = .timeOut .thrower := by
        simp only [Stop.guard, Stop.g_r_20_3, Bool.and_eq_true, beq_iff_eq] at hg2
        exact hg2.1
      subst hev
      rw [← ho1]
      cases cl <;> (try (rw [← he1] at hph; simp [Stop.eff] at hph)) <;>
        simp_all [Stop.guard, Stop.eff, Stop.out, Stop.g_r_19_1_1, Stop.g_r_19_1_2_sub,
        Stop.g_r_19_1_2_charge, Stop.g_r_19_1_3, Stop.g_r_19_1_6, Stop.g_fact_technical,
        Stop.g_r_19_2_1_2_limit, Stop.g_r_19_2_1_2_limit_any, Stop.g_r_19_2_1_2_sub, Stop.g_r_19_2_1_2_charge,
        Stop.g_r_19_2_3_cont, Stop.g_r_19_2_3, Stop.g_r_19_3, Stop.g_r_19_3_opp,
        Stop.g_r_19_3_wound, Stop.g_r_20_2, Stop.g_r_20_2_end, Stop.g_r_20_3, Stop.g_r_20_3_end,
        Stop.g_r_20_4, Stop.g_fact_markerSwitched, Stop.g_fact_checkedIn, Stop.g_r_10_3,
        Stop.g_r_4_5, Event.endsInjuryContinuation, Calls.DiscView.isHeld]
    · exact absurd hc (hn _ _ _)

/-- **`granted_sync`** (global form): on every global step, StallCount's input `timeOutAvailable`
is Stoppages' `granted` on that step, so it is `true` exactly when Stoppages' result is
`r_20_3`'s. -/
theorem granted_sync_global {ta : Bool} {m : FrameMode} {g : G6} {e : Event} {g' : G6} {c : Bool}
    (h : StepC (pipeline ta) pack m g e g' c) :
    ∃ oc s0 gr c2 i6 c6, Stop.stage.Step m (stview g, g.stop) e oc s0 gr c2 ∧
      Stall.stage.Step m (sview g, g.stall) e i6 g'.stall () c6 ∧
      (i6.2.timeOutAvailable = true ↔ Stop.Core .r_20_3 (stview g) g.stop e oc s0 true) := by
  obtain ⟨oc, gr, po, -, -, c2, -, -, -, c6, -, -, -, -, -, u3, s0, -, -, h2, -, -, -, -, h6⟩ :=
    step_parts h
  cases u3
  exact ⟨oc, s0, gr, c2, _, c6, h2, h6, granted_sync h2⟩

/-! ## `tech_sync` (DEC-030, E-P6-4) -/

/-- **`tech_sync` (19.2.3.1)**: Stoppages' `r_19_2_3_1` guard and Possession's are the same bit on
every pre-state: on every step both fire or neither does. -/
theorem tech_sync_1 (g : G6) (e : Event) :
    Stop.guard .r_19_2_3_1 (stview g) g.stop e oc = Possession.guard .r_19_2_3_1 (pview g) g.pos e oc' := by
  cases e with
  | affectsPlay b => cases b <;> rfl
  | _ => rfl

/-- **`tech_sync` (19.2.3.2)** (review round 1): Possession has two readings of "the thrower"
(Q3: the current thrower, `r_19_2_3_2`; the passer, `r_19_2_3_2_passer`). At least one of them fires
exactly when Stoppages' `r_19_2_3_2` fires **and** some thrower is known (a current thrower or a
last thrower). The residual one-sided case (Stoppages fires, no Possession reading does) needs
neither: the disc on the ground after 8.1's transferring branch (`lastThrower := none`), or a
technical called before the pull (`wL39`). -/
theorem tech_sync_2 (g : G6) (e : Event) :
    (Possession.guard .r_19_2_3_2 (pview g) g.pos e oc' ||
      Possession.guard .r_19_2_3_2_passer (pview g) g.pos e oc') =
      (Stop.guard .r_19_2_3_2 (stview g) g.stop e oc &&
        ((Possession.throwerTeam g.pos .current).isSome || g.pos.lastThrower.isSome)) := by
  cases e with
  | affectsPlay b =>
    cases b <;> simp only [Stop.guard, Possession.guard, Stop.g_r_19_2_3, Possession.g_r_19_2_3_2,
      Possession.g_r_19_2_3, pview] <;>
      cases g.stop.techAfter <;> cases (Possession.throwerTeam g.pos .current).isSome <;>
      cases g.pos.lastThrower.isSome <;> rfl
  | _ => rfl

/-! ## Order independence of StartOfPlay and Stoppages (DEC-030) -/

/-- Stoppages placed after StartOfPlay (its input carries StartOfPlay's `Unit` output). -/
abbrev stopAfterStart (ta : Bool) : Rel G6 Event (IS0 × Unit) Stop.Slice Bool := stopRel ta

/-- StartOfPlay placed after Stoppages (its input carries Stoppages' `granted`). -/
def startAfterStop : Rel G6 Event (IS0 × Bool) Start.Slice Unit := fun m g e i s o c =>
  Start.stage.Step m (spview g, g.sop) e i.1.2 s o c

/-- Stoppages as the first of the two. -/
def stopFirst (ta : Bool) : Rel G6 Event IS0 Stop.Slice Bool := fun m g e i s o c =>
  ∃ s0, Stop.stage.Step m (stview g, g.stop) e i.2 s0 o c ∧ s = toAcc ta (stview g) e c s0

theorem stop_ignores_start (ta : Bool) : Ignores (stopAfterStart ta) := by
  intro m g e i oa oa' s o c
  cases oa; cases oa'; exact Iff.rfl

theorem start_ignores_stop : Ignores startAfterStop := fun _ _ _ _ _ _ _ _ _ => Iff.rfl

/-- **`seq_swap_start_stop`** (order StartOfPlay, Stoppages): running Stoppages first gives the
same relation, up to the order of slices and outputs. -/
theorem seq_swap_start_stop (ta : Bool) {m : FrameMode} {g : G6} {e : Event} {i : IS0}
    {sa : Start.Slice} {sb : Stop.Slice} {oa : Unit} {ob : Bool} {c : Bool} :
    seq startRel (stopAfterStart ta) m g e i (sa, sb) (oa, ob) c ↔
      seq (dropIn (stopAfterStart ta)) (padIn startRel) m g e i (sb, sa) (ob, oa) c :=
  seq_swap_of_ignores (stop_ignores_start ta)

/-- **`seq_swap_stop_start`** (the other order, Stoppages, StartOfPlay). -/
theorem seq_swap_stop_start (ta : Bool) {m : FrameMode} {g : G6} {e : Event} {i : IS0}
    {sa : Stop.Slice} {sb : Start.Slice} {oa : Bool} {ob : Unit} {c : Bool} :
    seq (stopFirst ta) startAfterStop m g e i (sa, sb) (oa, ob) c ↔
      seq (dropIn startAfterStop) (padIn (stopFirst ta)) m g e i (sb, sa) (ob, oa) c :=
  seq_swap_of_ignores start_ignores_stop

/-- The two orders agree with the pipeline's: `dropIn (stopAfterStart ta)` is `stopFirst ta`
and `padIn startRel` is `startAfterStop` (definitionally). -/
theorem orders_agree (ta : Bool) :
    dropIn (stopAfterStart ta) = stopFirst ta ∧ padIn startRel = startAfterStop := ⟨rfl, rfl⟩

/-! ## `newPoint_sync` (GSP-2, DEC-014), extended with `Stop.r_4_5` -/

/-- **`newPoint_sync6`**: the six P5 `r_4_5` guards are equal on the P6 views, and Stoppages'
`r_4_5` fires exactly when they do **and no injury choice is pending** (R4 (b)); on a state with a
choice pending (L34 (a)) Stoppages' is the one that does not fire. -/
theorem newPoint_sync6 (g : G6) (e : Event) :
    (Calls.fire_r_4_5 (cview g) g.calls e).isSome = Start.g_r_4_5 (spview g) e ∧
    Start.g_r_4_5 (spview g) e = Possession.g_r_4_5 (pview g) e ∧
    Start.g_r_4_5 (spview g) e = Field.Loc.g_r_4_5 (lview g) e ∧
    Start.g_r_4_5 (spview g) e = Field.Score.g_r_4_5 (scview g) e ∧
    Start.g_r_4_5 (spview g) e = Stall.g_r_4_5 (sview g) e ∧
    Stop.g_r_4_5 (stview g) g.stop e = (Start.g_r_4_5 (spview g) e && !Stop.choicePending g.stop) := by
  have h5 := P5.newPoint_sync (proj₅env g) e
  refine ⟨?_, h5.2.1, h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2, ?_⟩
  · exact h5.1
  · cases e <;> rfl

/-! ## Views agree with P5 (§5.2) -/

/-- **`otherStoppage_P5_agree`**: Possession's `otherStoppage` is Stoppages' phase only (P5's
`pview` took the stand-in's `otherStoppage` alone), StallCount's also includes Possession's
`checkRequired` and the 7.5.1 restart (P5's `sview`); P6 changes neither. -/
theorem otherStoppage_P5_agree (g : G6) :
    (pview g).otherStoppage = Stop.phaseStops g.stop ∧
    (sview g).otherStoppage =
      (Stop.phaseStops g.stop || g.pos.checkRequired || fsRestartPending g) := by
  constructor
  · rfl
  · simp [sview, P5.sview, P4.sview, proj₅env, envOf, P5.fsRestartPending, fsRestartPending, P5.proj₄]

/-! ## `toAccounting_mono` (DEC-026) -/

theorem toAcc_counters (ta : Bool) (v : Stop.View) (e : Event) (c : Bool) (s : Stop.Slice) :
    ∃ a b, toAcc ta v e c s = { s with toLeftA := a, toLeftB := b } := by
  unfold toAcc
  split
  · split
    · rename_i t _
      cases hc : s.charge? t with
      | none => exact ⟨s.toLeftA, s.toLeftB, by simp⟩
      | some s' =>
        simp only [Option.getD_some]
        cases t <;> simp only [Stop.Slice.charge?, Stop.Slice.setToLeft, Option.map_eq_some_iff] at hc <;>
          obtain ⟨k, -, rfl⟩ := hc
        · exact ⟨k, s.toLeftB, rfl⟩
        · exact ⟨s.toLeftA, k, rfl⟩
    · exact ⟨s.toLeftA, s.toLeftB, rfl⟩
  · exact ⟨s.toLeftA, s.toLeftB, rfl⟩

/-- **`toAccounting_mono`**: every step with the `TOAccounting` layer on is a step with it off, up
to the two counters `toLeftA` / `toLeftB`. -/
theorem toAccounting_mono {ag : Bool} {m : FrameMode} {g : G6} {e : Event} {g' : G6}
    (h : Step6 ag true m g e g') :
    ∃ g'' a b, Step6 ag false m g e g'' ∧
      g' = { g'' with stop := { g''.stop with toLeftA := a, toLeftB := b } } := by
  obtain ⟨hg, c, ⟨cs, sp, st, ps, ls, ss, sk⟩, ⟨oc, u0, gr, po, u1, u2, u3⟩, hp, rfl⟩ := h
  obtain ⟨c1, cr1, h1, hr1, hc1⟩ := hp
  obtain ⟨c0, cr0, h0, hr0, hc0⟩ := hr1
  obtain ⟨c2, cr2, h2, hrest, hc2⟩ := hr0
  obtain ⟨s0, h2, hs⟩ := h2
  obtain ⟨a, b, hab⟩ := toAcc_counters true (stview g) e c2 s0
  refine ⟨⟨cs, sp, s0, ps, ls, ss, sk⟩, a, b, ⟨hg, _, (cs, sp, s0, ps, ls, ss, sk),
    (oc, u0, gr, po, u1, u2, u3), ⟨c1, cr1, h1, ⟨c0, cr0, h0, ⟨c2, cr2, ⟨s0, h2, rfl⟩, hrest, hc2⟩,
      hc0⟩, hc1⟩, rfl⟩, ?_⟩
  have hs' : st = toAcc true (stview g) e c2 s0 := hs
  simp only [pack]
  rw [hs', hab]

/-! ## META theorems (20.3.2, 19.3.1) -/

/-- **`restartAtPivot_20_3_2`** (META, 20.3.2 "Play is restarted at the pivot location"): with
frames on (`alphabet` / `full`), FieldLoc's slice (the pivot location) is unchanged on a time-out
call, its end, and a check (the restart): these events are outside FieldLoc's alphabet. **No
Core transition**: 20.3.2 is carried by FieldLoc's alphabet frame, so under `coreOnly` these
steps have no FieldLoc result and so no global step (not a gap). -/
theorem restartAtPivot_20_3_2 {ta : Bool} {m : FrameMode} {g : G6}
    {e : Event} {g' : G6} {c : Bool} (h : StepC (pipeline ta) pack m g e g' c)
    (he : (∃ r, e = .timeOut r) ∨ e = .timeOutEnds ∨ ∃ a w, e = .check a w) : g'.loc = g.loc := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h4, _, _⟩ :=
    step_parts h
  have ha : Field.Loc.alphabet e = false := by
    rcases he with ⟨r, rfl⟩ | rfl | ⟨a, w, rfl⟩ <;> rfl
  exact (Stage.outside_alphabet Field.Loc.alphabet_sound h4 ha).1

/-- **`sub_roles_19_3_1`** (META, 19.3.1 "Substitute players take on the full state (location,
possession, stall count etc) of the player they are substituting and may make a call on their
behalf"): with frames on, a substitution changes no Calls, Possession, FieldLoc or Score field
(roles, not players, Q13; the count part is StallCount's `r_19_3_1`; calls are by role). -/
theorem sub_roles_19_3_1 {ta : Bool} {m : FrameMode} {g : G6} {r : Role} {eq : Bool} {g' : G6}
    {c : Bool} (h : StepC (pipeline ta) pack m g (.substitute r eq) g' c) :
    g'.calls = g.calls ∧ g'.pos = g.pos ∧ g'.loc = g.loc ∧ g'.score = g.score := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _, _, _, h3, h4, h5, _⟩ :=
    step_parts h
  exact ⟨(Stage.outside_alphabet Calls.calls_alphabet_sound h1 rfl).1,
    (Stage.outside_alphabet Possession.alphabet_sound h3 rfl).1,
    (Stage.outside_alphabet Field.Loc.alphabet_sound h4 rfl).1,
    (Stage.outside_alphabet Field.Score.alphabet_sound h5 rfl).1⟩

/-! ## Modules ignore the new parameters (DEC-027, DEC-029) and the new events (§3.4) -/

/-- **`calls_ignores_injuryCause`** (DEC-027): Calls' result on an injury call does not depend on
the cause. -/
theorem calls_ignores_injuryCause (cl : Calls.Clause) (v : Calls.CallsView) (s : CallsSlice)
    (c c' : InjuryCause) (r : Role) (a : Bool) (tm : CallTiming) :
    Calls.fire cl v s (.call (.injury c) r a tm) = Calls.fire cl v s (.call (.injury c') r a tm) := by
  cases cl <;> rfl

/-- **`stall_ignores_subEq`** (DEC-029): StallCount's result on a substitution does not depend on
the 19.3 equipment judgment. -/
theorem stall_ignores_subEq (cl : Stall.Clause) (v : Stall.View) (s : Stall.Slice) (r : Role)
    (eq eq' : Bool) (i : Stall.Input) :
    Stall.fire cl v s (.substitute r eq) i = Stall.fire cl v s (.substitute r eq') i := by
  cases cl <;> cases r <;> rfl

/-- **`start_ignores_subEq`** (DEC-029). -/
theorem start_ignores_subEq (cl : Start.Clause) (v : Start.View) (s : Start.Slice) (r : Role)
    (eq eq' : Bool) (i : Start.Input) :
    Start.fire cl v s (.substitute r eq) i = Start.fire cl v s (.substitute r eq') i := by
  cases cl <;> rfl

/-- **`new_events_outside`** (§3.4): the P6 events are outside Calls, StartOfPlay, FieldLoc,
Score and StallCount; `affectsPlay _` and `injuryDrop` are in Possession's alphabet;
`injuryDrop` is outside Stoppages' (DEC-035 addendum). -/
theorem new_events_outside (c : PlayerChoice) (b : Bool) (r : Role) :
    ∀ e ∈ [Event.playerChoice c, .affectsPlay b, .injuryDrop,
      .limitExceeded (.wound r)],
      Calls.alphabet e = false ∧ Start.alphabet e = false ∧ Field.Loc.alphabet e = false ∧
      Field.Score.alphabet e = false ∧ Stall.alphabet e = false := by
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **DEC-036 addendum, condition 2**: every module other than Calls ignores the caller of
`equipmentFix r`: Stoppages (`r_10_3`) by `Stop.fire` equality; StartOfPlay, Possession, FieldLoc,
Score and StallCount have it outside their alphabets. -/
theorem stop_ignores_equipCaller (cl : Stop.Clause) (v : Stop.View) (s : Stop.Slice)
    (r r' : Role) (i : Stop.Input) :
    Stop.fire cl v s (.equipmentFix r) i = Stop.fire cl v s (.equipmentFix r') i := by
  cases cl <;> rfl

theorem equipment_outside_others (r : Role) :
    Start.alphabet (.equipmentFix r) = false ∧ Possession.alphabet (.equipmentFix r) = false ∧
    Field.Loc.alphabet (.equipmentFix r) = false ∧ Field.Score.alphabet (.equipmentFix r) = false ∧
    Stall.alphabet (.equipmentFix r) = false ∧ Calls.alphabet (.equipmentFix r) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **`r_10_3_attempt_disjoint`** (DEC-036 touch, B5): Stoppages' 10.3 permission needs a stoppage
open, Calls' non-call 16.1 attempt needs live play; on a global pre-state they never both fire. -/
theorem r_10_3_attempt_disjoint (g : G6) (r : Role)
    (h : Stop.g_r_10_3 (stview g) g.stop (.equipmentFix r) = true) :
    Calls.fire .r_16_1_attempt_noCall (cview g) g.calls (.equipmentFix r) = none := by
  have hl : live (sview g) = false := by
    revert h
    simp only [Stop.g_r_10_3, Stop.stoppage813, Stop.phaseStops, stview, live, dead, dead_8_1_1,
      dead_8_1_2, dead_8_1_3, dead_8_1_4, Stall.View.deadFacts, DeadFacts.d_8_1_1,
      DeadFacts.d_8_1_2, DeadFacts.d_8_1_3, DeadFacts.d_8_1_4, sview, P5.sview, P4.sview,
      proj₅env, envOf, P5.proj₄, P5.fsRestartPending]
    cases g.calls.status <;> cases g.stop.phase <;> cases g.pos.checkRequired <;> simp
  simp [Calls.fire, Calls.fire_r_16_1_attempt_noCall, Calls.attemptCaller, Calls.guardIf, cview, hl]

theorem new_events_pos_stop (b : Bool) :
    Possession.alphabet (.affectsPlay b) = true ∧ Possession.alphabet .injuryDrop = true ∧
    Stop.alphabet .injuryDrop = false := ⟨rfl, rfl, rfl⟩

end UltimateLEAN.Play.P6
