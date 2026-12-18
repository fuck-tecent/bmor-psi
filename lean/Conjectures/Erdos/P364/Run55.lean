import Conjectures.Erdos.P364.Subdivisions

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, check the EMW lattice enumeration by kernel reduction.
-/

namespace BealWork.Packed

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14134 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14135 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14133 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s14134 s14135

theorem s14137 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14138 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14136 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s14137 s14138

theorem s14132 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [false] :=
  chip_split (by decide +kernel) s14133 s14136

theorem s14141 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14142 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14140 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s14141 s14142

theorem s14143 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14139 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [true] :=
  chip_split (by decide +kernel) s14140 s14143

theorem s14131 : Chip ⟨true,2,1,3⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s14132 s14139

theorem s14147 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14148 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14146 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s14147 s14148

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14150 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14151 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14149 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s14150 s14151

theorem s14145 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [false] :=
  chip_split (by decide +kernel) s14146 s14149

theorem s14154 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14155 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14153 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s14154 s14155

theorem s14156 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14152 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [true] :=
  chip_split (by decide +kernel) s14153 s14156

theorem s14144 : Chip ⟨true,2,1,3⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s14145 s14152

theorem s14157 : Chip ⟨true,2,1,3⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14158 : Chip ⟨true,2,1,3⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14130 : Ticket.Board ⟨true,2,1,3⟩ 2 1 :=
  board_join (by decide +kernel) s14131 s14144 s14157 s14158

theorem s1739 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1740 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1738 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s1739 s1740

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1742 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1743 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1741 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s1742 s1743

theorem s1737 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [false] :=
  chip_split (by decide +kernel) s1738 s1741

theorem s1746 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1747 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1745 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s1746 s1747

theorem s1748 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1744 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [true] :=
  chip_split (by decide +kernel) s1745 s1748

theorem s1736 : Chip ⟨false,1,0,5⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s1737 s1744

theorem s1749 : Chip ⟨false,1,0,5⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1753 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1754 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1752 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s1753 s1754

theorem s1756 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1757 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1755 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s1756 s1757

theorem s1751 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s1752 s1755

theorem s1760 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1761 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1759 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s1760 s1761

theorem s1762 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1758 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s1759 s1762

theorem s1750 : Chip ⟨false,1,0,5⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s1751 s1758

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1763 : Chip ⟨false,1,0,5⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1735 : Ticket.Board ⟨false,1,0,5⟩ 2 1 :=
  board_join (by decide +kernel) s1736 s1749 s1750 s1763

theorem s1458 : Chip ⟨false,1,0,3⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1461 : Chip ⟨false,1,0,3⟩ 1 1 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1462 : Chip ⟨false,1,0,3⟩ 1 1 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1460 : Chip ⟨false,1,0,3⟩ 1 1 1 1 [false] :=
  chip_split (by decide +kernel) s1461 s1462

theorem s1464 : Chip ⟨false,1,0,3⟩ 1 1 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1465 : Chip ⟨false,1,0,3⟩ 1 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1463 : Chip ⟨false,1,0,3⟩ 1 1 1 1 [true] :=
  chip_split (by decide +kernel) s1464 s1465

theorem s1459 : Chip ⟨false,1,0,3⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s1460 s1463

theorem s1468 : Chip ⟨false,1,0,3⟩ 1 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1469 : Chip ⟨false,1,0,3⟩ 1 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1467 : Chip ⟨false,1,0,3⟩ 1 1 2 1 [false] :=
  chip_split (by decide +kernel) s1468 s1469

theorem s1471 : Chip ⟨false,1,0,3⟩ 1 1 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1472 : Chip ⟨false,1,0,3⟩ 1 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1470 : Chip ⟨false,1,0,3⟩ 1 1 2 1 [true] :=
  chip_split (by decide +kernel) s1471 s1472

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1466 : Chip ⟨false,1,0,3⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s1467 s1470

theorem s1473 : Chip ⟨false,1,0,3⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1457 : Ticket.Board ⟨false,1,0,3⟩ 1 1 :=
  board_join (by decide +kernel) s1458 s1459 s1466 s1473

theorem s11955 : Chip ⟨true,1,0,11⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s11956 : Chip ⟨true,1,0,11⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s11954 : Chip ⟨true,1,0,11⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s11955 s11956

theorem s11958 : Chip ⟨true,1,0,11⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11959 : Chip ⟨true,1,0,11⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11957 : Chip ⟨true,1,0,11⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s11958 s11959

theorem s11960 : Chip ⟨true,1,0,11⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11961 : Chip ⟨true,1,0,11⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11953 : Ticket.Board ⟨true,1,0,11⟩ 0 1 :=
  board_join (by decide +kernel) s11954 s11957 s11960 s11961

theorem s14927 : Chip ⟨true,3,1,6⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14929 : Chip ⟨true,3,1,6⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14930 : Chip ⟨true,3,1,6⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14928 : Chip ⟨true,3,1,6⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s14929 s14930

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14932 : Chip ⟨true,3,1,6⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14933 : Chip ⟨true,3,1,6⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14931 : Chip ⟨true,3,1,6⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s14932 s14933

theorem s14934 : Chip ⟨true,3,1,6⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14926 : Ticket.Board ⟨true,3,1,6⟩ 2 1 :=
  board_join (by decide +kernel) s14927 s14928 s14931 s14934

theorem s13271 : Column true 1 0 1417 1434 :=
  table_pass (by decide +kernel)

theorem s13956 : Column true 2 0 655 673 :=
  table_pass (by decide +kernel)

theorem s4653 : Column false 2 1 571 591 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4650 : Column false 2 1 517 535 :=
  table_pass (by decide +kernel)

theorem s12339 : Chip ⟨true,1,0,23⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12340 : Chip ⟨true,1,0,23⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12341 : Chip ⟨true,1,0,23⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12342 : Chip ⟨true,1,0,23⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12338 : Ticket.Board ⟨true,1,0,23⟩ 2 2 :=
  board_join (by decide +kernel) s12339 s12340 s12341 s12342

theorem s4321 : Chip ⟨false,2,1,9⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4322 : Chip ⟨false,2,1,9⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4320 : Chip ⟨false,2,1,9⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s4321 s4322

theorem s4324 : Chip ⟨false,2,1,9⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4325 : Chip ⟨false,2,1,9⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4323 : Chip ⟨false,2,1,9⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s4324 s4325

theorem s4326 : Chip ⟨false,2,1,9⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4327 : Chip ⟨false,2,1,9⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4319 : Ticket.Board ⟨false,2,1,9⟩ 0 1 :=
  board_join (by decide +kernel) s4320 s4323 s4326 s4327

theorem s4645 : Column false 2 1 427 441 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15817 : Column true 5 0 30 33 :=
  table_pass (by decide +kernel)

theorem s14585 : Column true 2 1 207 215 :=
  table_pass (by decide +kernel)

theorem s13045 : Column true 1 0 182 183 :=
  table_pass (by decide +kernel)

theorem s14342 : Chip ⟨true,2,1,15⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14343 : Chip ⟨true,2,1,15⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14344 : Chip ⟨true,2,1,15⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14345 : Chip ⟨true,2,1,15⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14341 : Ticket.Board ⟨true,2,1,15⟩ 0 2 :=
  board_join (by decide +kernel) s14342 s14343 s14344 s14345

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12606 : Column true 1 0 56 58 :=
  table_pass (by decide +kernel)

theorem s13926 : Column true 2 0 287 295 :=
  table_pass (by decide +kernel)

theorem s16168 : Chip ⟨true,5,2,7⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s16169 : Chip ⟨true,5,2,7⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16170 : Chip ⟨true,5,2,7⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16171 : Chip ⟨true,5,2,7⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s16167 : Ticket.Board ⟨true,5,2,7⟩ 2 2 :=
  board_join (by decide +kernel) s16168 s16169 s16170 s16171

theorem s19731 : Column true 37 15 37 48 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13090 : Column true 1 0 258 262 :=
  table_pass (by decide +kernel)

theorem s16479 : Column true 6 1 33 35 :=
  table_pass (by decide +kernel)

theorem s19005 : Column true 19 6 42 50 :=
  table_pass (by decide +kernel)

theorem s19168 : Column true 22 1 47 63 :=
  table_pass (by decide +kernel)

theorem s19592 : Column true 31 12 31 38 :=
  table_pass (by decide +kernel)

theorem s18497 : Column true 14 3 49 59 :=
  table_pass (by decide +kernel)

theorem s19059 : Column true 20 5 57 79 :=
  table_pass (by decide +kernel)

theorem s19414 : Column true 26 13 37 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15489 : Column true 3 1 445 453 :=
  table_pass (by decide +kernel)

theorem s19390 : Column true 26 6 26 37 :=
  table_pass (by decide +kernel)

theorem s18940 : Column true 18 8 67 79 :=
  table_pass (by decide +kernel)

theorem s15061 : Ticket.Board ⟨true,3,1,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18172 : Column true 11 5 60 65 :=
  table_pass (by decide +kernel)

theorem s19191 : Column true 22 7 22 29 :=
  table_pass (by decide +kernel)

theorem s4582 : Column false 2 1 75 79 :=
  table_pass (by decide +kernel)

theorem s16330 : Column true 5 2 90 93 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17608 : Column true 9 4 50 53 :=
  table_pass (by decide +kernel)

theorem s18770 : Column true 17 1 46 52 :=
  table_pass (by decide +kernel)

theorem s15483 : Column true 3 1 394 401 :=
  table_pass (by decide +kernel)

theorem s12504 : Ticket.Board ⟨true,1,0,37⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17365 : Column true 9 1 80 84 :=
  table_pass (by decide +kernel)

theorem s18653 : Column true 15 4 97 104 :=
  table_pass (by decide +kernel)

theorem s8503 : Column false 14 5 87 107 :=
  table_pass (by decide +kernel)

theorem s19170 : Column true 22 2 22 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16062 : Column true 5 1 60 63 :=
  table_pass (by decide +kernel)

theorem s13079 : Column true 1 0 233 235 :=
  table_pass (by decide +kernel)

theorem s4014 : Column false 2 0 287 295 :=
  table_pass (by decide +kernel)

theorem s13889 : Column true 2 0 139 141 :=
  table_pass (by decide +kernel)

theorem s18694 : Column true 15 7 36 38 :=
  table_pass (by decide +kernel)

theorem s19678 : Column true 35 3 35 45 :=
  table_pass (by decide +kernel)

theorem s18208 : Column true 12 1 61 67 :=
  table_pass (by decide +kernel)

theorem s8939 : Column false 19 3 53 65 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19258 : Column true 23 7 33 37 :=
  table_pass (by decide +kernel)

theorem s18433 : Column true 13 6 26 29 :=
  table_pass (by decide +kernel)

theorem s8420 : Column false 13 6 71 79 :=
  table_pass (by decide +kernel)

theorem s9110 : Column false 21 8 67 77 :=
  table_pass (by decide +kernel)

theorem s8732 : Column false 17 1 52 60 :=
  table_pass (by decide +kernel)

theorem s8643 : Column false 15 7 17 18 :=
  table_pass (by decide +kernel)

theorem s6763 : Column false 7 0 23 26 :=
  table_pass (by decide +kernel)

theorem s18534 : Column true 14 6 25 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13917 : Column true 2 0 231 235 :=
  table_pass (by decide +kernel)

theorem s8582 : Column false 15 2 69 75 :=
  table_pass (by decide +kernel)

theorem s17219 : Column true 8 1 81 87 :=
  table_pass (by decide +kernel)

theorem s9131 : Column false 22 1 35 47 :=
  table_pass (by decide +kernel)

theorem s7961 : Column false 11 1 105 114 :=
  table_pass (by decide +kernel)

theorem s13544 : Ticket.Board ⟨true,2,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6906 : Column false 7 1 120 128 :=
  table_pass (by decide +kernel)

theorem s9081 : Column false 21 5 39 44 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9554 : Column false 31 12 31 38 :=
  table_pass (by decide +kernel)

theorem s19104 : Column true 21 4 30 33 :=
  table_pass (by decide +kernel)

theorem s5858 : Column false 5 0 119 129 :=
  table_pass (by decide +kernel)

theorem s8699 : Column false 16 5 83 98 :=
  table_pass (by decide +kernel)

theorem s7146 : Column false 7 3 32 33 :=
  table_pass (by decide +kernel)

theorem s8642 : Column false 15 7 15 17 :=
  table_pass (by decide +kernel)

theorem s5492 : Column false 3 1 368 374 :=
  table_pass (by decide +kernel)

theorem s8788 : Column false 17 5 43 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9204 : Column false 23 4 31 37 :=
  table_pass (by decide +kernel)

theorem s6779 : Column false 7 0 62 67 :=
  table_pass (by decide +kernel)

theorem s6382 : Column false 6 0 103 137 :=
  table_pass (by decide +kernel)

theorem s7029 : Column false 7 2 90 95 :=
  table_pass (by decide +kernel)

theorem s9388 : Column false 27 4 34 39 :=
  table_pass (by decide +kernel)

theorem s16766 : Column true 7 0 43 46 :=
  table_pass (by decide +kernel)

theorem s8467 : Column false 14 3 21 25 :=
  table_pass (by decide +kernel)

theorem s16488 : Column true 6 1 53 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8460 : Column false 14 2 63 73 :=
  table_pass (by decide +kernel)

theorem s15098 : Ticket.Board ⟨true,3,1,18⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18752 : Column true 17 0 22 23 :=
  table_pass (by decide +kernel)

theorem s15414 : Column true 3 1 133 134 :=
  table_pass (by decide +kernel)

theorem s6669 : Column false 6 2 127 133 :=
  table_pass (by decide +kernel)

theorem s9215 : Column false 23 6 29 34 :=
  table_pass (by decide +kernel)

theorem s15727 : Ticket.Board ⟨true,5,0,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9422 : Column false 27 13 32 37 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4729 : Column false 3 0 23 26 :=
  table_pass (by decide +kernel)

theorem s14700 : Column true 3 0 35 37 :=
  table_pass (by decide +kernel)

theorem s13591 : Ticket.Board ⟨true,2,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9639 : Column false 35 4 35 45 :=
  table_pass (by decide +kernel)

theorem s7026 : Column false 7 2 77 81 :=
  table_pass (by decide +kernel)

theorem s13137 : Column true 1 0 367 370 :=
  table_pass (by decide +kernel)

theorem s17140 : Column true 7 3 53 56 :=
  table_pass (by decide +kernel)

theorem s8627 : Column false 15 5 37 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4758 : Column false 3 0 347 370 :=
  table_pass (by decide +kernel)

theorem s2687 : Ticket.Board ⟨false,1,0,43⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8944 : Column false 19 4 27 30 :=
  table_pass (by decide +kernel)

theorem s15104 : Ticket.Board ⟨true,3,1,20⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5092 : Ticket.Board ⟨false,3,1,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16418 : Ticket.Board ⟨true,6,1,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16549 : Ticket.Board ⟨true,6,2,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15122 : Ticket.Board ⟨true,3,1,22⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8038 : Column false 11 3 41 46 :=
  table_pass (by decide +kernel)

theorem s19495 : Column true 29 1 48 53 :=
  table_pass (by decide +kernel)

theorem s8597 : Column false 15 4 22 23 :=
  table_pass (by decide +kernel)

theorem s4765 : Column false 3 0 481 502 :=
  table_pass (by decide +kernel)

theorem s7766 : Column false 10 2 39 41 :=
  table_pass (by decide +kernel)

theorem s6888 : Column false 7 1 53 54 :=
  table_pass (by decide +kernel)

theorem s8221 : Column false 13 0 29 31 :=
  table_pass (by decide +kernel)

theorem s16109 : Ticket.Board ⟨true,5,2,5⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14445 : Ticket.Board ⟨true,2,1,39⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16693 : Ticket.Board ⟨true,7,0,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6808 : Ticket.Board ⟨false,7,1,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13639 : Ticket.Board ⟨true,2,0,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17533 : Ticket.Board ⟨true,9,4,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6696 : Column false 6 3 19 23 :=
  table_pass (by decide +kernel)

theorem s8881 : Column false 18 7 23 25 :=
  table_pass (by decide +kernel)

theorem s3821 : Ticket.Board ⟨false,2,0,35⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4339 : Ticket.Board ⟨false,2,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16233 : Ticket.Board ⟨true,5,2,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5958 : Ticket.Board ⟨false,5,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12420 : Ticket.Board ⟨true,1,0,30⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17721 : Ticket.Board ⟨true,10,2,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15975 : Ticket.Board ⟨true,5,1,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17404 : Ticket.Board ⟨true,9,2,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12822 : Ticket.Board ⟨true,1,0,97⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15822 : Column true 5 0 39 41 :=
  table_pass (by decide +kernel)

theorem s3838 : Ticket.Board ⟨false,2,0,41⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4488 : Ticket.Board ⟨false,2,1,37⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6554 : Ticket.Board ⟨false,6,2,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15631 : Ticket.Board ⟨true,4,1,27⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18214 : Column true 12 1 125 129 :=
  table_pass (by decide +kernel)

theorem s19764 : Column true 39 8 39 42 :=
  table_pass (by decide +kernel)

theorem s6430 : Ticket.Board ⟨false,6,1,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16461 : Ticket.Board ⟨true,6,1,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12908 : Ticket.Board ⟨true,1,0,115⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16545 : Ticket.Board ⟨true,6,2,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5991 : Ticket.Board ⟨false,5,1,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5785 : Ticket.Board ⟨false,5,0,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17199 : Ticket.Board ⟨true,8,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5212 : Ticket.Board ⟨false,3,1,30⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9676 : Column false 37 0 37 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18425 : Ticket.Board ⟨true,13,6,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7896 : Column false 11 0 15 17 :=
  table_pass (by decide +kernel)

theorem s17258 : Ticket.Board ⟨true,8,3,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15297 : Ticket.Board ⟨true,3,1,46⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17634 : Ticket.Board ⟨true,10,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17997 : Ticket.Board ⟨true,11,2,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16272 : Ticket.Board ⟨true,5,2,30⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15308 : Ticket.Board ⟨true,3,1,48⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7569 : Ticket.Board ⟨false,9,4,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4695 : Ticket.Board ⟨false,3,0,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6951 : Ticket.Board ⟨false,7,2,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18153 : Ticket.Board ⟨true,11,5,16⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8478 : Column false 14 4 17 21 :=
  table_pass (by decide +kernel)

theorem s7461 : Ticket.Board ⟨false,9,2,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17442 : Ticket.Board ⟨true,9,2,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7668 : Ticket.Board ⟨false,10,0,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7687 : Ticket.Board ⟨false,10,1,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3926 : Ticket.Board ⟨false,2,0,67⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9562 : Column false 31 14 54 56 :=
  table_pass (by decide +kernel)

theorem s4706 : Ticket.Board ⟨false,3,0,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7343 : Ticket.Board ⟨false,9,1,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s18554 : Ticket.Board ⟨true,14,7,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17560 : Ticket.Board ⟨true,9,4,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6448 : Ticket.Board ⟨false,6,1,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8391 : Ticket.Board ⟨false,13,6,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4397 : Ticket.Board ⟨false,2,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17913 : Ticket.Board ⟨true,11,0,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7297 : Ticket.Board ⟨false,8,3,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17045 : Ticket.Board ⟨true,7,3,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7754 : Ticket.Board ⟨false,10,2,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7282 : Ticket.Board ⟨false,8,3,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7228 : Ticket.Board ⟨false,8,1,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7222 : Ticket.Board ⟨false,8,1,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5957 : Ticket.Board ⟨false,5,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8258 : Ticket.Board ⟨false,13,2,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6209 : Ticket.Board ⟨false,5,2,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8057 : Ticket.Board ⟨false,11,4,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5367 : Ticket.Board ⟨false,3,1,53⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9282 : Column false 24 11 69 70 :=
  table_pass (by decide +kernel)

theorem s5357 : Ticket.Board ⟨false,3,1,52⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5639 : Ticket.Board ⟨false,4,1,27⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16001 : Ticket.Board ⟨true,5,1,24⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3797 : Ticket.Board ⟨false,2,0,29⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12452 : Ticket.Board ⟨true,1,0,33⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2766 : Ticket.Board ⟨false,1,0,61⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2839 : Ticket.Board ⟨false,1,0,74⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4484 : Ticket.Board ⟨false,2,1,37⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3852 : Ticket.Board ⟨false,2,0,43⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4519 : Ticket.Board ⟨false,2,1,45⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4530 : Ticket.Board ⟨false,2,1,49⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3001 : Ticket.Board ⟨false,1,0,107⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s1591 : Column false 1 0 4 5 :=
  table_pass (by decide +kernel)

theorem s3113 : Column false 1 0 132 133 :=
  table_pass (by decide +kernel)

theorem s5611 : Column false 4 1 18 21 :=
  table_pass (by decide +kernel)

theorem s7256 : Column false 8 3 8 11 :=
  table_pass (by decide +kernel)

theorem s9397 : Column false 27 6 27 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9763 : Column false 41 6 41 39 :=
  table_pass (by decide +kernel)

theorem s9838 : Column false 44 16 44 41 :=
  table_pass (by decide +kernel)

theorem s13575 : Column true 2 0 12 13 :=
  table_pass (by decide +kernel)

theorem s15634 : Column true 4 1 28 29 :=
  table_pass (by decide +kernel)

theorem s17311 : Column true 9 1 11 12 :=
  table_pass (by decide +kernel)

theorem s19460 : Column true 27 12 27 63 :=
  table_pass (by decide +kernel)

theorem s19805 : Column true 41 8 41 40 :=
  table_pass (by decide +kernel)

theorem s19880 : Column true 44 18 44 43 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
