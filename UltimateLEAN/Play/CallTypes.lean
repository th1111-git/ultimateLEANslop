import UltimateLEAN.Play.Types

/-!
# Call types (proposal P1 §3.1, decision QP1-6)

The full call type is a parameter of the `call` event. Calls keeps only the projection
`SlotKind` (in `Calls.lean`); the fine kind stays with Infractions (P7).

Definitions, "Call": "A clearly communicated statement that a foul, infraction, violation,
turnover or injury has occurred. The following terms may be used: Foul, Travel, specific name
of Marking Infraction, Violation (or specific name of Violation), specific name of turnovers,
Technical, and Injury."

This file contains no rules.
-/

namespace UltimateLEAN.Play

/-- 17.1–17.8 (section headings "Dangerous Play", "Receiving Fouls", "Strip Fouls", "Blocking
Fouls", "Force-out Fouls", "Defensive Throwing (Marking) Fouls", "Offensive Throwing (Thrower)
Fouls", "Indirect Fouls"). 15.1: "A breach of the rules due to non-minor contact between two or
more opposing players is a foul." -/
inductive FoulKind
  | dangerous
  | receiving
  | strip
  | blocking
  | forceOut
  | defThrowing
  | offThrowing
  | indirect
  deriving DecidableEq, Repr

/-- 18.1.1.1–18.1.1.6 (marking infractions), 18.2.4 (travel infraction), 17.6.1.3 ("contact
infraction"). 15.2: "A breach of the rules regarding a Marking or Travel breach is an
infraction." -/
inductive InfractionKind
  | fastCount
  | straddle
  | discSpace
  | wrapping
  | doubleTeam
  | vision
  | travel
  | contact
  deriving DecidableEq, Repr

/-- 18.1.4.1–18.1.4.4: the grounds on which a marking violation may be called. -/
inductive MVGround
  | notCorrected
  | noCount
  | egregious
  | pattern
  deriving DecidableEq, Repr

/-- Violations. 15.3: "Every other breach of the rules is a violation."
`marking g`: 18.1.4 (with its ground, if one is given); `travel`: 18.2.6; `pick`: 18.3;
`check`: 10.7; `falseStart`, `offside`: 7.5; `delay`: 8.5.2; `obstruction`: 2.7;
`generic`: "Violation" (15.6). -/
inductive ViolationKind
  | marking (g : Option MVGround)
  | travel
  | pick
  | check
  | falseStart
  | offside
  | delay
  | obstruction
  | generic
  deriving DecidableEq, Repr

/-- 13.1.1–13.1.4 and 13.2.2–13.2.7. -/
inductive TurnoverKind
  | down
  | interception
  | out
  | droppedPull
  | stallOut
  | handover
  | deflection
  | selfCatch
  | assist
  | objectAssist
  deriving DecidableEq, Repr

/-- The 13.2 kinds: "A turnover that transfers possession of the disc from one team to the
other, and results in a stoppage of play, occurs when: ... 13.2.2 ... 13.2.7". (13.2.1, an
accepted offensive receiving foul, is a foul call, not a turnover call.) -/
def TurnoverKind.is13_2 : TurnoverKind → Bool
  | .stallOut | .handover | .deflection | .selfCatch | .assist | .objectAssist => true
  | _ => false

/-- P6 (E-P6-1, DEC-027): the cause of an injury, a judgment carried by the injury call.
19.1.2: "If the injury was not caused by an opponent"; 19.1.3: "If the injury was caused by an
opponent"; 19.1.6: "If the injury is not the result of a foul by an opponent". Three values: a
foul by an opponent that injures is caused by that opponent (`byOpponentFoul`); the fourth
combination has no reading (DEC-027). -/
inductive InjuryCause
  | notByOpponent
  | byOpponent
  | byOpponentFoul
  deriving DecidableEq, Repr

def InjuryCause.all : List InjuryCause := [.notByOpponent, .byOpponent, .byOpponentFoul]

/-- 19.1.3's "caused by an opponent" (both opponent causes). -/
def InjuryCause.byOpp : InjuryCause → Bool
  | .notByOpponent => false
  | _ => true

/-- The call type (45 values since P6; 43 before). `spirit` is 1.7.4 / Definitions "Spirit
Stoppage" (S5). P6 (E-P6-1, DEC-027): `injury c` carries the cause `c` (Calls ignores it,
`Calls.calls_ignores_injuryCause`). -/
inductive CallType
  | foul (k : FoulKind)
  | infraction (k : InfractionKind)
  | violation (k : ViolationKind)
  | turnover (k : TurnoverKind)
  | goal
  | injury (c : InjuryCause)
  | technical
  | spirit
  deriving DecidableEq, Repr

/-! ## Enumerations (for searches and finite checks) -/

def FoulKind.all : List FoulKind :=
  [.dangerous, .receiving, .strip, .blocking, .forceOut, .defThrowing, .offThrowing, .indirect]

def InfractionKind.all : List InfractionKind :=
  [.fastCount, .straddle, .discSpace, .wrapping, .doubleTeam, .vision, .travel, .contact]

def MVGround.all : List MVGround := [.notCorrected, .noCount, .egregious, .pattern]

def ViolationKind.all : List ViolationKind :=
  (none :: MVGround.all.map some).map .marking ++
  [.travel, .pick, .check, .falseStart, .offside, .delay, .obstruction, .generic]

def TurnoverKind.all : List TurnoverKind :=
  [.down, .interception, .out, .droppedPull, .stallOut, .handover, .deflection, .selfCatch,
   .assist, .objectAssist]

def CallType.all : List CallType :=
  FoulKind.all.map .foul ++ InfractionKind.all.map .infraction ++
  ViolationKind.all.map .violation ++ TurnoverKind.all.map .turnover ++
  [.goal, .injury .notByOpponent, .injury .byOpponent, .injury .byOpponentFoul, .technical,
   .spirit]

theorem CallType.all_length : CallType.all.length = 45 := by decide

theorem CallType.mem_all (t : CallType) : t ∈ CallType.all := by
  cases t with
  | foul k => cases k <;> decide
  | infraction k => cases k <;> decide
  | violation k =>
    cases k with
    | marking g => cases g with
      | none => decide
      | some g => cases g <;> decide
    | _ => decide
  | turnover k => cases k <;> decide
  | injury c => cases c <;> decide
  | _ => decide

/-- The 18.1.4 ground of a marking violation, if any. -/
def CallType.hasGround : CallType → Bool
  | .violation (.marking (some _)) => true
  | _ => false

/-- **A-wf** (proposal §5): the `againstThrower` flag of a call agrees with the offender fixed
by the call type's definition. Marking infractions and contact: the defence breaches
(18.1.1, 17.6.1); travel: the thrower (18.2.4); offensive throwing foul: the thrower (17.7.1);
defensive throwing foul: not the thrower (17.6.1). Free otherwise. Owned by P7. -/
def CallType.wfAgainst : CallType → Bool → Bool
  | .infraction .travel, a => a
  | .infraction _, a => !a
  | .foul .offThrowing, a => a
  | .foul .defThrowing, a => !a
  | _, _ => true

end UltimateLEAN.Play
