import UltimateLEAN.Play.PossStage

/-!
# Possession: the overlap list (proposal P3 §4, DEFERRED-003 item 4)

`overlapList` is the list of clause pairs that may fire on the same step with different
results. `core_overlap` (in `PossOverlap.lean`) proves that every other pair of firing Core
clauses gives equal results. The proof is split by first clause over `PossOverlapRows1` …
`PossOverlapRows8` (about 60 s per row; the files build in parallel).

The list over-approximates: it contains every pair the bounded search
(`scripts/poss-search-output.txt`, depth 5) found, plus pairs the symbolic proof could not
exclude. Each pair is tagged: `search` (two different results found by the depth-5 search),
`Step A §4` (anticipated in the Step A overlap list, not found by the search at depth 5),
`symbolic only` (added because the symbolic proof could not exclude it; not found by the search,
no witness). Only `search` pairs are known to occur from a reachable state; the others are
not candidates until a witness is built (D7). The list is sufficient for `core_overlap`; it is
not shown to be minimal.
-/

namespace UltimateLEAN.Play.Possession

def overlapList : List (Clause × Clause) :=
  [(.def_throw, .r_13_6_drop), -- search
   (.def_throw, .r_13_6_pass), -- search
   (.r_13_1_1, .r_13_1_1_1), -- search
   (.r_13_1_1, .r_13_1_1_1_pull), -- search
   (.r_13_1_1, .r_8_1), -- search
   (.r_13_1_1_1, .r_8_1), -- search
   (.r_13_1_1_1_pull, .r_8_1), -- search
   (.r_13_1_4, .r_8_1), -- search
   (.r_13_1_3, .r_8_1), -- search
   (.r_8_1, .r_13_2_1), -- search
   (.r_8_1, .r_13_2_accepted), -- search
   (.r_8_1, .r_16_2_4_2_1_current), -- search
   (.r_8_1, .r_16_2_4_2_1_passer), -- search
   (.r_16_2_4_2_1_current, .r_16_2_4_2_1_passer), -- search
   (.r_8_1, .r_1_12_disc), -- search
   (.r_8_1_2_end, .r_8_1_2_wrongLocation), -- search
   (.r_13_2_2_atTen, .r_13_2_2_notAtUtter), -- Step A §4
   (.r_13_2_2_atTen, .r_8_1), -- Step A §4
   (.r_13_4_3_afterContest, .r_13_1_1), -- Step A §4
   (.r_13_4_3_afterContest, .r_13_1_3), -- Step A §4
   (.r_13_4_3_afterContest, .r_8_1), -- Step A §4
   (.r_13_4_3_afterContest, .r_13_1_2), -- Step A §4
   (.r_13_4_3_afterContest, .r_13_1_1_1), -- Step A §4
   (.r_13_4_3_afterContest, .r_13_1_1_1_pull), -- Step A §4
   (.r_13_4_3_afterContest, .r_13_1_4), -- Step A §4
   (.r_13_4_3_afterPass, .r_8_1), -- Step A §4
   (.r_13_2_1, .fact_turnoverAccepted), -- symbolic only
   (.r_8_1, .fact_turnoverAccepted), -- symbolic only
   (.r_8_1, .r_15_9_1_stands), -- symbolic only
   (.r_8_1, .r_13_2_2_notAtUtter), -- symbolic only
   (.r_8_1, .r_13_2_deferred), -- search
   (.r_13_4_3_afterContest, .r_13_2_2_atTen), -- symbolic only
   (.r_13_4_3_afterContest, .r_13_2_2_notAtUtter), -- symbolic only
   (.r_13_2_2, .r_13_2_deferred), -- Step A §4
   (.r_13_2_3, .r_13_2_deferred), -- search
   (.r_13_2_4, .r_13_2_deferred), -- Step A §4
   (.r_13_2_5, .r_13_2_deferred), -- Step A §4
   (.r_13_2_6, .r_13_2_deferred), -- Step A §4
   (.r_13_2_7, .r_13_2_deferred), -- Step A §4
   (.r_13_2_2, .r_8_1), -- Step A §4
   (.r_13_2_3, .r_8_1), -- search
   (.r_13_2_4, .r_8_1), -- Step A §4
   (.r_13_2_5, .r_8_1), -- Step A §4
   (.r_13_2_6, .r_8_1), -- Step A §4
   (.r_13_2_7, .r_8_1), -- Step A §4
   -- P4 touch T-P2: B6 reading I2 against reading I1 (P4 Step A §3.6)
   (.def_pickUp, .r_8_1_2_noCarry_pickUp), -- P4 Step A §3.6
   (.r_13_5, .r_8_1_2_noCarry_pickUp), -- P4 Step A §3.6
   (.r_12_2, .r_8_1_2_noCarry_catch), -- P4 Step A §3.6
   (.r_12_3, .r_8_1_2_noCarry_catch), -- P4 Step A §3.6
   (.r_13_1_2, .r_8_1_2_noCarry_catch), -- P4 Step A §3.6
   (.r_13_4_3_afterContest, .r_8_1_2_noCarry_catch)] -- symbolic (interception while a stall-out is contested)

def overlapPair (c1 c2 : Clause) : Bool :=
  c1 == c2 || overlapList.contains (c1, c2) || overlapList.contains (c2, c1)

end UltimateLEAN.Play.Possession
