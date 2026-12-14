import UltimateLEAN.Play.StartTypes

/-!
# P5 definitions: teams (Section 5, S4), the initial choice (6.1, 6.2), the Game stub (DEC-018),
the absolute shadow (4.5.2, 6.1.2), shared predicates (proposal P5 §1.1, §1.2, §3.6, §4.1)

This file contains no rules (constants, types and derived predicates only).
-/

namespace UltimateLEAN.Play

namespace Teams

/-- 5.1: "Each team will put a maximum of seven (7) players and a minimum of five (5) players on
the field during each point." (S4: constants; no rule in the model reads them, roles not players, Q13.) -/
def maxOnField : Nat := 7
def minOnField : Nat := 5

/-- 5.2: "Each team must designate a captain and a spirit captain." (S4; read by 1.2.1 / 3.1, P9.)
-/
inductive Representative
  | captain
  | spiritCaptain
  deriving DecidableEq, Repr

end Teams

namespace P5

/-- **`gameGoesOn`** (DEC-018): the stub for 4.5's "the game has not been won or half time has not
been reached" (the Game layer is P9, S2). It occurs only in the harness projection of
`newPointDue`, never in a Core guard. Limitation K18: it never fails in P5. -/
def gameGoesOn : Bool := true

/-- 6.1: "Representatives of the two teams fairly determine which team first chooses either:
6.1.1. whether to receive or throw the initial pull; or 6.1.2. which end zone they will initially
defend." 6.2: "The other team is given the remaining choice." The outcome of the two choices: the
team that receives the initial pull, and the end zone it defends (absolute, Q6: only in the
shadow). A parameter of the global start. -/
structure InitialChoice where
  /-- 6.1.1: the team that receives the initial pull. -/
  receiver : Team
  /-- 6.1.2: the end zone the receiving team initially defends (absolute shadow). -/
  receiverDefends : End
  deriving DecidableEq, Repr

/-- **`pointOver`** (4.1, META): "Each point ends with the scoring of a goal." Read by the
`AfterGoal` layer and `newPointDue`. -/
def pointOver (goal : Option Team) : Bool := goal.isSome

/-- Definitions, "Play": "The time after the Pull has commenced and prior to the scoring of a
goal." (TYPE/CONST; the basis of DEC-019.) -/
def inPlay (disc : Possession.DiscState) (goal : Option Team) : Bool :=
  disc != .notInPlay && goal.isNone

/-- The 4.5 condition as the harness projects it (DEC-018). -/
def newPointDueOf (goal : Option Team) : Bool := goal.isSome && gameGoesOn

/-- **`meaninglessPointStarts`** (§4.1): the one shared Meaningless predicate for `pointStarts`:
a start of a point without a goal to start after. Every module with `pointStarts` in its alphabet
has it as a disjunct of its Meaningless predicate (on its own view's `newPointDue`). -/
def meaninglessPointStarts (newPointDue : Bool) (e : Event) : Bool :=
  match e with
  | .pointStarts => !newPointDue
  | _ => false

/-! ## The absolute shadow (4.5.2, 6.1.2; Q6) -/

/-- **`defends_after_4_5`** (4.5.2, TYPE/CONST): "the teams switch the end zone that they are
defending" The end a team defends after the switch. -/
def defends_after_4_5 (d : End) : End := d.other

/-- The end a team attacks when it defends `d`. -/
def attacks (d : End) : End := d.other

/-- **`zones_4_5_2`**: with 4.5.2 and 4.5.3, the receiving team of the next point attacks the end
zone in which the goal was scored, the one the scoring team attacked. The scoring team defended
`d` and attacked `attacks d`; the other team defended `attacks d`; after the switch it defends
`defends_after_4_5 (attacks d)` and attacks the same end zone as the scorer did. So every zone
relative to the offence (`Zone.ofAbs`) is unchanged across `pointStarts`, and FieldLoc's reset to
`empty` loses no zone information. -/
theorem zones_4_5_2 (d : End) :
    attacks (defends_after_4_5 (attacks d)) = attacks d ∧
    ∀ a : AbsZone, Zone.ofAbs (attacks (defends_after_4_5 (attacks d))) a = Zone.ofAbs (attacks d) a := by
  cases d <;> exact ⟨rfl, fun _ => rfl⟩

/-- The shadow at the global start: the receiving team (the offence) defends
`c.receiverDefends` (6.1.2) and attacks the other end. -/
def startAttacks (c : InitialChoice) : End := attacks c.receiverDefends

end P5

end UltimateLEAN.Play
