import UltimateLEAN.Play.P5Harness
import UltimateLEAN.Play.Refinement4

/-!
# The prefixes: the old stand-in starts are reachable from the global start (proposal P5 §5.2)

Four prefixes from `start₅ c` (both receivers):
* `airPrefix := [signalReady offence, signalReady defence, pullReleased]` (the pull in the air);
* `landPrefix := airPrefix ++ [discDown central]`, taking Possession's `r_7_10_land`
  alternative (**via K14 reading R**, DEC-015);
* `catchPrefix := airPrefix ++ [catchDisc offence, possessionEstablished false (field central)
  false]` (the pull caught);
* `oobPrefix := airPrefix ++ [discOut]`, taking `r_7_12_land` (**via K14 reading R**).

`prefix_air` / `prefix_land`: the projections onto the P4 harness of the states these prefixes
reach from `start₅ ⟨A, _⟩` are `start₄air` / `start₄` (the latter via K14 reading R). Through
`start₄_proj` the same holds for `start₃air` / `start₃`, and `start₂_view` relates `start₂`'s
environment facts to the views projected from the `landPrefix` state. So the stand-in starts are
no longer stand-ins: each is (the projection of) a state proved reachable from `start₅`.
-/

namespace UltimateLEAN.Play.P5

set_option maxRecDepth 100000

/-- The index of the alternative (in `cands5 true full`) whose Possession slice took the reading-R
landing; computed once by `#eval` and fixed here. -/
def landIdx : Nat := 2
def oobIdx : Nat := 2

def airPrefix : List (E5 × Nat) :=
  [ev (.signalReady .offence), ev (.signalReady .defence), ev .pullReleased]
def landPrefix : List (E5 × Nat) := airPrefix ++ [ev (.discDown .central) landIdx]
def catchPrefix : List (E5 × Nat) :=
  airPrefix ++ [ev (.catchDisc .offence), ev (.possessionEstablished false (.field .central) false)]
def oobPrefix : List (E5 × Nat) := airPrefix ++ [ev .discOut oobIdx]

/-- `wit5 r p`: the state the path `p` reaches from the start with receiver `r` (layer on, `full`). -/
abbrev wit5 (r : Team) (p : List (E5 × Nat)) : G5 := witFrom (start₅ ⟨r, .e1⟩) p

theorem reach_wit5 (r : Team) {p : List (E5 × Nat)}
    (h : (runPath5 true .full (start₅ ⟨r, .e1⟩) p).isSome = true) :
    Reach5 true .full (wit5 r p) := reach_wit _ h

/-- The four prefixes run from both starts (layer on, `full`). -/
theorem prefixes_run :
    (runPath5 true .full startA airPrefix).isSome ∧ (runPath5 true .full startB airPrefix).isSome ∧
    (runPath5 true .full startA landPrefix).isSome ∧
      (runPath5 true .full startB landPrefix).isSome ∧
    (runPath5 true .full startA catchPrefix).isSome ∧
      (runPath5 true .full startB catchPrefix).isSome ∧
    (runPath5 true .full startA oobPrefix).isSome ∧
      (runPath5 true .full startB oobPrefix).isSome := by decide

/-- The landing step took Possession's reading-R alternative (`r_7_10_land`: the receiving team
keeps the disc, the pivot is required, 7.10), and the out-of-bounds landing `r_7_12_land`. -/
theorem landPrefix_readingR :
    (wit5 .A landPrefix).pos.offence = .A ∧ (wit5 .A landPrefix).pos.disc = .onGround true ∧
    (wit5 .A landPrefix).pos.pivotReq = .afterPull ∧
    (wit5 .A oobPrefix).pos.offence = .A ∧ (wit5 .A oobPrefix).pos.pivotReq = .afterPull := by
  decide

/-- **`prefix_air`**: the pull in the air, reached from the global start, projects onto
`start₄air`. -/
theorem prefix_air : proj₄ (wit5 .A airPrefix) = P4.start₄air := by decide

/-- **`prefix_land`** (via K14 reading R): the landed pull, reached from the global start,
projects onto `start₄`. -/
theorem prefix_land : proj₄ (wit5 .A landPrefix) = P4.start₄ := by decide

/-- Through `start₄_proj`: the P3 stand-in starts (via K14 reading R for `start₃`). -/
theorem prefix_P3 :
    P4.proj₄ (proj₄ (wit5 .A landPrefix)) = P3.start₃ ∧
    P4.proj₄ (proj₄ (wit5 .A airPrefix)) = P3.start₃air := by
  rw [prefix_land, prefix_air]; exact P4.proj₄_start₄

/-- **`start₂_view`** (via K14 reading R): `start₂`'s environment facts are the views projected
from the `landPrefix` state (the P2 stand-in start is the P3 projection of a reachable state). -/
theorem start₂_view : P3.toG2 (P4.proj₄ (proj₄ (wit5 .A landPrefix))) = P2.start₂ := by
  rw [prefix_P3.1]; decide

/-- `posStart_reach`, `locStart_reach`: the old module starts (`posStart`, `posStartAir`,
`locStart`, `empty`) are slices of states reachable from `start₅` (`posStart`, `locStart` via K14
reading R). -/
theorem posStart_reach :
    Reach5 true .full (wit5 .A landPrefix) ∧ (wit5 .A landPrefix).pos = Possession.posStart ∧
    Reach5 true .full (wit5 .A airPrefix) ∧ (wit5 .A airPrefix).pos = Possession.posStartAir :=
  ⟨reach_wit5 .A (by decide), by decide, reach_wit5 .A (by decide), by decide⟩

theorem locStart_reach :
    (wit5 .A landPrefix).loc = Field.Loc.locStart ∧ (wit5 .A airPrefix).loc = Field.Loc.empty := by
  decide

/-- Goal seeds reached from the global start (the global search's G-goal run): the receiver's
goal (`catchPrefix`, a pass, a catch in the attacking end zone and the goal), and the Callahan goal
(an interception in the defending end zone). -/
def goalPathO : List (E5 × Nat) :=
  catchPrefix ++ [ev (.pivotEstablished true), ev .pass, ev (.catchDisc .offence),
    ev (.possessionEstablished true (.field .attackEZ) true)]
def goalPathD : List (E5 × Nat) :=
  catchPrefix ++ [ev (.pivotEstablished true), ev .pass, ev (.catchDisc .defence),
    ev (.possessionEstablished false (.field .defendEZ) true)]

def goalSeeds₅ : Array G5 := #[wit5 .A goalPathO, wit5 .A goalPathD]

theorem goalSeeds_goal :
    (runPath5 true .full startA goalPathO).isSome ∧ (wit5 .A goalPathO).score.goal = some .A ∧
    (runPath5 true .full startA goalPathD).isSome ∧ (wit5 .A goalPathD).score.goal = some .B := by
  decide

end UltimateLEAN.Play.P5
