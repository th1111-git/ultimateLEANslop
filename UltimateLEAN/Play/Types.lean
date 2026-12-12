/-!
# Shared types for the full play model (PLAN.md §3.1)

Only the types fixed by plan decisions are here. Module-specific types arrive with their
modules.

* `Team`: team identity. Needed for time-out accounting and pull order. Offence and defence
  are roles relative to possession (Definitions: "Offensive player: A player whose team is
  in possession of the disc"; "Defensive player: Any player whose team is not in possession
  of the disc").
* `Zone`: where something is, **relative to the current offence** (decision Q6), with the
  swap lemma that relates it to absolute ends.
* `Role`: players are roles, not individuals (decision Q13).
-/

namespace UltimateLEAN.Play

inductive Team
  | A
  | B
  deriving DecidableEq, Repr

def Team.other : Team → Team
  | .A => .B
  | .B => .A

theorem Team.other_other (t : Team) : t.other.other = t := by cases t <;> rfl

/-- The two physical end zones. -/
inductive End
  | e1
  | e2
  deriving DecidableEq, Repr

def End.other : End → End
  | .e1 => .e2
  | .e2 => .e1

/-- An absolute area. "The goal lines are the lines that separate the central zone from the
end zones and are part of the central zone." (2.4) "The perimeter lines are not part of the
playing field." (2.3) "The perimeter lines ... are out-of-bounds." (11.1) -/
inductive AbsZone
  | central
  | endZone (x : End)
  | out
  deriving DecidableEq, Repr

/-- An area relative to the current offence (decision Q6).
"Attacking end zone: The end zone in which the team in question is currently attempting to
score." "Defending end zone: The end zone in which the team in question is currently
attempting to prevent the opposition from scoring." (Definitions) -/
inductive Zone
  | central
  | attackEZ
  | defendEZ
  | out
  deriving DecidableEq, Repr

/-- Swap the end zones: the same place, seen from the other team. -/
def Zone.swap : Zone → Zone
  | .central => .central
  | .attackEZ => .defendEZ
  | .defendEZ => .attackEZ
  | .out => .out

theorem Zone.swap_swap (z : Zone) : z.swap.swap = z := by cases z <;> rfl

theorem Zone.swap_inj {z z' : Zone} (h : z.swap = z'.swap) : z = z' := by
  rw [← Zone.swap_swap z, h, Zone.swap_swap]

/-- The relative zone of an absolute place, for an offence attacking end `att`. A team
defends the end it does not attack. -/
def Zone.ofAbs (att : End) : AbsZone → Zone
  | .central => .central
  | .endZone x => if x = att then .attackEZ else .defendEZ
  | .out => .out

/-- **Swap lemma** (decision Q6). When possession changes, the new offence attacks the other
end, so every place's relative zone is swapped. Keeping zones relative to the offence is
therefore equivalent to absolute zones, provided every change of offence applies
`Zone.swap`. -/
theorem Zone.ofAbs_other (att : End) (a : AbsZone) :
    Zone.ofAbs att.other a = (Zone.ofAbs att a).swap := by
  cases att <;> cases a with
  | endZone x => cases x <;> rfl
  | _ => rfl

/-- Roles, not individual players (decision Q13). -/
inductive Role
  | thrower
  | marker
  | receiver
  | otherDefender
  deriving DecidableEq, Repr

/-- A side relative to possession (PLAN.md §3.1). "Offensive player: A player whose team is in
possession of the disc"; "Defensive player: Any player whose team is not in possession of the
disc" (Definitions). -/
inductive Side
  | offence
  | defence
  deriving DecidableEq, Repr

def Side.other : Side → Side
  | .offence => .defence
  | .defence => .offence

/-- The side a role plays on. "Thrower: The offensive player in possession of the disc, ...";
"Receivers: All offensive players other than the thrower"; "Marker: The defensive player who
may call the stall count on the thrower" (Definitions). `otherDefender` is any other
defensive player. -/
def Role.side : Role → Side
  | .thrower => .offence
  | .receiver => .offence
  | .marker => .defence
  | .otherDefender => .defence

/-! ## Field zones and catch spots (phase P4, proposal P4 §3.1, E-P4-3) -/

/-- An area of the playing field, relative to the current offence (Q6). Definitions, "Playing
Field": "The area including the central zone and the end zones, but excluding the perimeter
lines." 2.4: "The goal lines ... are part of the central zone." -/
inductive FieldZone
  | central
  | attackEZ
  | defendEZ
  deriving DecidableEq, Repr

def FieldZone.toZone : FieldZone → Zone
  | .central => .central
  | .attackEZ => .attackEZ
  | .defendEZ => .defendEZ

def FieldZone.swap : FieldZone → FieldZone
  | .central => .central
  | .attackEZ => .defendEZ
  | .defendEZ => .attackEZ

theorem FieldZone.toZone_swap (z : FieldZone) : z.swap.toZone = z.toZone.swap := by
  cases z <;> rfl

theorem FieldZone.toZone_inj {z z' : FieldZone} (h : z.toZone = z'.toZone) : z = z' := by
  cases z <;> cases z' <;> first | rfl | cases h

/-- Where a catching player is when they come to a stop after the catch (E-P4-3; 6 values):
* `field z`: on the playing field, in zone `z`;
* `outside via`: the player left the playing field across the perimeter line of zone `via`
  while keeping the catch (11.3.2), or, for a defender, stands on out-of-bounds ground and is
  still "in-bounds" (11.2: "except defensive players, who are always considered
  “in-bounds”"). -/
inductive Spot
  | field (z : FieldZone)
  | outside (via : FieldZone)
  deriving DecidableEq, Repr

/-- The zone of a spot: a player outside the playing field is on out-of-bounds ground. -/
def Spot.zone : Spot → Zone
  | .field z => z.toZone
  | .outside _ => .out

/-- The representative spot used by the P1–P3 searches and harness witnesses, where the spot is
not read (`calls_ignores_spot`, `stall_ignores_spot`). -/
def Spot.rep : Spot := .field .central

end UltimateLEAN.Play
