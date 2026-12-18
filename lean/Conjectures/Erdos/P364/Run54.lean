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
theorem s14105 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14106 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14104 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s14105 s14106

theorem s14108 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14109 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14107 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s14108 s14109

theorem s14103 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [false] :=
  chip_split (by decide +kernel) s14104 s14107

theorem s14112 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14113 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14111 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s14112 s14113

theorem s14114 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14110 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [true] :=
  chip_split (by decide +kernel) s14111 s14114

theorem s14102 : Chip ⟨true,2,1,3⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s14103 s14110

theorem s14118 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14119 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14117 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s14118 s14119

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14121 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14122 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14120 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s14121 s14122

theorem s14116 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [false] :=
  chip_split (by decide +kernel) s14117 s14120

theorem s14125 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14126 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14124 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s14125 s14126

theorem s14127 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14123 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [true] :=
  chip_split (by decide +kernel) s14124 s14127

theorem s14115 : Chip ⟨true,2,1,3⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s14116 s14123

theorem s14128 : Chip ⟨true,2,1,3⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14129 : Chip ⟨true,2,1,3⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14101 : Ticket.Board ⟨true,2,1,3⟩ 2 0 :=
  board_join (by decide +kernel) s14102 s14115 s14128 s14129

theorem s1710 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1711 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1709 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s1710 s1711

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1713 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1714 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1712 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s1713 s1714

theorem s1708 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [false] :=
  chip_split (by decide +kernel) s1709 s1712

theorem s1717 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1718 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1716 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s1717 s1718

theorem s1719 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1715 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [true] :=
  chip_split (by decide +kernel) s1716 s1719

theorem s1707 : Chip ⟨false,1,0,5⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s1708 s1715

theorem s1720 : Chip ⟨false,1,0,5⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1724 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1725 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1723 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s1724 s1725

theorem s1727 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1728 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1726 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s1727 s1728

theorem s1722 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s1723 s1726

theorem s1731 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1732 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1730 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s1731 s1732

theorem s1733 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1729 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s1730 s1733

theorem s1721 : Chip ⟨false,1,0,5⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s1722 s1729

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1734 : Chip ⟨false,1,0,5⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1706 : Ticket.Board ⟨false,1,0,5⟩ 2 0 :=
  board_join (by decide +kernel) s1707 s1720 s1721 s1734

theorem s1441 : Chip ⟨false,1,0,3⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1444 : Chip ⟨false,1,0,3⟩ 1 0 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1445 : Chip ⟨false,1,0,3⟩ 1 0 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1443 : Chip ⟨false,1,0,3⟩ 1 0 1 1 [false] :=
  chip_split (by decide +kernel) s1444 s1445

theorem s1447 : Chip ⟨false,1,0,3⟩ 1 0 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1448 : Chip ⟨false,1,0,3⟩ 1 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1446 : Chip ⟨false,1,0,3⟩ 1 0 1 1 [true] :=
  chip_split (by decide +kernel) s1447 s1448

theorem s1442 : Chip ⟨false,1,0,3⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s1443 s1446

theorem s1451 : Chip ⟨false,1,0,3⟩ 1 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1452 : Chip ⟨false,1,0,3⟩ 1 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1450 : Chip ⟨false,1,0,3⟩ 1 0 2 1 [false] :=
  chip_split (by decide +kernel) s1451 s1452

theorem s1454 : Chip ⟨false,1,0,3⟩ 1 0 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1455 : Chip ⟨false,1,0,3⟩ 1 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1453 : Chip ⟨false,1,0,3⟩ 1 0 2 1 [true] :=
  chip_split (by decide +kernel) s1454 s1455

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1449 : Chip ⟨false,1,0,3⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s1450 s1453

theorem s1456 : Chip ⟨false,1,0,3⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1440 : Ticket.Board ⟨false,1,0,3⟩ 1 0 :=
  board_join (by decide +kernel) s1441 s1442 s1449 s1456

theorem s11946 : Chip ⟨true,1,0,11⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s11947 : Chip ⟨true,1,0,11⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s11945 : Chip ⟨true,1,0,11⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s11946 s11947

theorem s11949 : Chip ⟨true,1,0,11⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11950 : Chip ⟨true,1,0,11⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11948 : Chip ⟨true,1,0,11⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s11949 s11950

theorem s11951 : Chip ⟨true,1,0,11⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11952 : Chip ⟨true,1,0,11⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11944 : Ticket.Board ⟨true,1,0,11⟩ 0 0 :=
  board_join (by decide +kernel) s11945 s11948 s11951 s11952

theorem s14918 : Chip ⟨true,3,1,6⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14920 : Chip ⟨true,3,1,6⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14921 : Chip ⟨true,3,1,6⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14919 : Chip ⟨true,3,1,6⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s14920 s14921

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14923 : Chip ⟨true,3,1,6⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14924 : Chip ⟨true,3,1,6⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14922 : Chip ⟨true,3,1,6⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s14923 s14924

theorem s14925 : Chip ⟨true,3,1,6⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14917 : Ticket.Board ⟨true,3,1,6⟩ 2 0 :=
  board_join (by decide +kernel) s14918 s14919 s14922 s14925

theorem s13269 : Column true 1 0 1390 1403 :=
  table_pass (by decide +kernel)

theorem s13558 : Chip ⟨true,2,0,11⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13559 : Chip ⟨true,2,0,11⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13557 : Chip ⟨true,2,0,11⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s13558 s13559

theorem s13561 : Chip ⟨true,2,0,11⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13562 : Chip ⟨true,2,0,11⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13560 : Chip ⟨true,2,0,11⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s13561 s13562

theorem s13563 : Chip ⟨true,2,0,11⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13564 : Chip ⟨true,2,0,11⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13556 : Ticket.Board ⟨true,2,0,11⟩ 2 1 :=
  board_join (by decide +kernel) s13557 s13560 s13563 s13564

theorem s13235 : Column true 1 0 938 949 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3383 : Column false 1 0 1117 1130 :=
  table_pass (by decide +kernel)

theorem s12329 : Chip ⟨true,1,0,23⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12330 : Chip ⟨true,1,0,23⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12331 : Chip ⟨true,1,0,23⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12332 : Chip ⟨true,1,0,23⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12328 : Ticket.Board ⟨true,1,0,23⟩ 2 0 :=
  board_join (by decide +kernel) s12329 s12330 s12331 s12332

theorem s2283 : Chip ⟨false,1,0,17⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2284 : Chip ⟨false,1,0,17⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2282 : Chip ⟨false,1,0,17⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s2283 s2284

theorem s2286 : Chip ⟨false,1,0,17⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2287 : Chip ⟨false,1,0,17⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2285 : Chip ⟨false,1,0,17⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s2286 s2287

theorem s2288 : Chip ⟨false,1,0,17⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2289 : Chip ⟨false,1,0,17⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2281 : Ticket.Board ⟨false,1,0,17⟩ 0 2 :=
  board_join (by decide +kernel) s2282 s2285 s2288 s2289

theorem s13015 : Column true 1 0 143 145 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17587 : Column true 9 4 19 21 :=
  table_pass (by decide +kernel)

theorem s18386 : Column true 13 5 15 16 :=
  table_pass (by decide +kernel)

theorem s16476 : Column true 6 1 27 29 :=
  table_pass (by decide +kernel)

theorem s17590 : Column true 9 4 23 25 :=
  table_pass (by decide +kernel)

theorem s13170 : Column true 1 0 482 487 :=
  table_pass (by decide +kernel)

theorem s15366 : Column true 3 1 62 64 :=
  table_pass (by decide +kernel)

theorem s3326 : Column false 1 0 595 601 :=
  table_pass (by decide +kernel)

theorem s13623 : Chip ⟨true,2,0,17⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13624 : Chip ⟨true,2,0,17⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13625 : Chip ⟨true,2,0,17⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13626 : Chip ⟨true,2,0,17⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13622 : Ticket.Board ⟨true,2,0,17⟩ 0 0 :=
  board_join (by decide +kernel) s13623 s13624 s13625 s13626

theorem s19072 : Column true 20 9 55 71 :=
  table_pass (by decide +kernel)

theorem s15695 : Column true 4 1 327 351 :=
  table_pass (by decide +kernel)

theorem s19477 : Column true 28 7 28 51 :=
  table_pass (by decide +kernel)

theorem s19630 : Column true 33 4 39 48 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18736 : Column true 16 5 65 83 :=
  table_pass (by decide +kernel)

theorem s19545 : Column true 30 4 39 52 :=
  table_pass (by decide +kernel)

theorem s18957 : Column true 19 1 45 56 :=
  table_pass (by decide +kernel)

theorem s15850 : Column true 5 0 137 143 :=
  table_pass (by decide +kernel)

theorem s17015 : Column true 7 2 99 105 :=
  table_pass (by decide +kernel)

theorem s19336 : Column true 25 4 29 35 :=
  table_pass (by decide +kernel)

theorem s18702 : Column true 15 7 70 77 :=
  table_pass (by decide +kernel)

theorem s18325 : Column true 13 2 74 81 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18911 : Column true 18 5 33 41 :=
  table_pass (by decide +kernel)

theorem s19050 : Column true 20 3 20 29 :=
  table_pass (by decide +kernel)

theorem s6981 : Column false 7 2 21 23 :=
  table_pass (by decide +kernel)

theorem s3172 : Column false 1 0 170 173 :=
  table_pass (by decide +kernel)

theorem s18431 : Column true 13 6 19 21 :=
  table_pass (by decide +kernel)

theorem s18754 : Column true 17 0 26 30 :=
  table_pass (by decide +kernel)

theorem s17135 : Column true 7 3 42 46 :=
  table_pass (by decide +kernel)

theorem s18315 : Column true 13 2 25 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15825 : Column true 5 0 43 46 :=
  table_pass (by decide +kernel)

theorem s18992 : Column true 19 5 24 29 :=
  table_pass (by decide +kernel)

theorem s19691 : Column true 35 14 35 50 :=
  table_pass (by decide +kernel)

theorem s6059 : Column false 5 1 39 40 :=
  table_pass (by decide +kernel)

theorem s19213 : Column true 22 11 27 31 :=
  table_pass (by decide +kernel)

theorem s17009 : Column true 7 2 71 75 :=
  table_pass (by decide +kernel)

theorem s17851 : Column true 10 4 55 63 :=
  table_pass (by decide +kernel)

theorem s9401 : Column false 27 7 46 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6792 : Column false 7 0 187 202 :=
  table_pass (by decide +kernel)

theorem s17134 : Column true 7 3 41 42 :=
  table_pass (by decide +kernel)

theorem s18656 : Column true 15 5 21 22 :=
  table_pass (by decide +kernel)

theorem s9002 : Column false 19 9 58 69 :=
  table_pass (by decide +kernel)

theorem s13892 : Column true 2 0 145 149 :=
  table_pass (by decide +kernel)

theorem s18683 : Column true 15 7 20 21 :=
  table_pass (by decide +kernel)

theorem s9317 : Column false 25 8 38 47 :=
  table_pass (by decide +kernel)

theorem s18861 : Column true 17 8 22 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17340 : Column true 9 1 26 28 :=
  table_pass (by decide +kernel)

theorem s17000 : Column true 7 2 49 51 :=
  table_pass (by decide +kernel)

theorem s13087 : Column true 1 0 253 254 :=
  table_pass (by decide +kernel)

theorem s8476 : Column false 14 3 95 111 :=
  table_pass (by decide +kernel)

theorem s18768 : Column true 17 1 36 40 :=
  table_pass (by decide +kernel)

theorem s18392 : Column true 13 5 24 26 :=
  table_pass (by decide +kernel)

theorem s4007 : Column false 2 0 239 247 :=
  table_pass (by decide +kernel)

theorem s15049 : Ticket.Board ⟨true,3,1,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3245 : Column false 1 0 307 310 :=
  table_pass (by decide +kernel)

theorem s16315 : Column true 5 2 57 58 :=
  table_pass (by decide +kernel)

theorem s9226 : Column false 23 8 23 30 :=
  table_pass (by decide +kernel)

theorem s4727 : Column false 3 0 19 22 :=
  table_pass (by decide +kernel)

theorem s18506 : Column true 14 4 27 31 :=
  table_pass (by decide +kernel)

theorem s16339 : Column true 5 2 123 127 :=
  table_pass (by decide +kernel)

theorem s18248 : Column true 12 5 27 29 :=
  table_pass (by decide +kernel)

theorem s6061 : Column false 5 1 42 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7638 : Column false 9 4 101 106 :=
  table_pass (by decide +kernel)

theorem s8988 : Column false 19 8 41 47 :=
  table_pass (by decide +kernel)

theorem s6353 : Column false 5 2 205 213 :=
  table_pass (by decide +kernel)

theorem s16647 : Column true 6 2 111 117 :=
  table_pass (by decide +kernel)

theorem s8839 : Column false 18 1 33 39 :=
  table_pass (by decide +kernel)

theorem s8784 : Column false 17 5 27 30 :=
  table_pass (by decide +kernel)

theorem s5077 : Ticket.Board ⟨false,3,1,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17280 : Column true 8 3 41 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8323 : Column false 13 4 23 26 :=
  table_pass (by decide +kernel)

theorem s13698 : Ticket.Board ⟨true,2,0,29⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18538 : Column true 14 6 37 41 :=
  table_pass (by decide +kernel)

theorem s7238 : Column false 8 1 39 45 :=
  table_pass (by decide +kernel)

theorem s9642 : Column false 35 7 35 46 :=
  table_pass (by decide +kernel)

theorem s18249 : Column true 12 5 29 31 :=
  table_pass (by decide +kernel)

theorem s19011 : Column true 19 7 24 26 :=
  table_pass (by decide +kernel)

theorem s16401 : Ticket.Board ⟨true,6,1,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9197 : Column false 23 3 23 28 :=
  table_pass (by decide +kernel)

theorem s7634 : Column false 9 4 81 86 :=
  table_pass (by decide +kernel)

theorem s14729 : Column true 3 0 418 437 :=
  table_pass (by decide +kernel)

theorem s6070 : Column false 5 1 55 60 :=
  table_pass (by decide +kernel)

theorem s8786 : Column false 17 5 34 39 :=
  table_pass (by decide +kernel)

theorem s18535 : Column true 14 6 29 31 :=
  table_pass (by decide +kernel)

theorem s6383 : Column false 6 0 137 163 :=
  table_pass (by decide +kernel)

theorem s3784 : Ticket.Board ⟨false,2,0,23⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8217 : Column false 13 0 17 19 :=
  table_pass (by decide +kernel)

theorem s8871 : Column false 18 5 29 33 :=
  table_pass (by decide +kernel)

theorem s3246 : Column false 1 0 310 311 :=
  table_pass (by decide +kernel)

theorem s8535 : Column false 15 0 58 79 :=
  table_pass (by decide +kernel)

theorem s5098 : Ticket.Board ⟨false,3,1,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5705 : Column false 4 1 141 147 :=
  table_pass (by decide +kernel)

theorem s7764 : Column false 10 2 33 35 :=
  table_pass (by decide +kernel)

theorem s7630 : Column false 9 4 62 65 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19720 : Column true 37 4 37 42 :=
  table_pass (by decide +kernel)

theorem s8819 : Column false 17 7 87 94 :=
  table_pass (by decide +kernel)

theorem s15674 : Column true 4 1 87 89 :=
  table_pass (by decide +kernel)

theorem s14322 : Ticket.Board ⟨true,2,1,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15598 : Ticket.Board ⟨true,4,1,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6341 : Column false 5 2 127 130 :=
  table_pass (by decide +kernel)

theorem s15742 : Ticket.Board ⟨true,5,0,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9232 : Column false 23 9 23 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14633 : Ticket.Board ⟨true,3,0,5⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8146 : Column false 12 1 27 29 :=
  table_pass (by decide +kernel)

theorem s16412 : Ticket.Board ⟨true,6,1,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6774 : Column false 7 0 46 47 :=
  table_pass (by decide +kernel)

theorem s15161 : Ticket.Board ⟨true,3,1,26⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9621 : Column false 34 5 34 46 :=
  table_pass (by decide +kernel)

theorem s5572 : Ticket.Board ⟨false,4,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13758 : Ticket.Board ⟨true,2,0,47⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12753 : Ticket.Board ⟨true,1,0,83⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19814 : Column true 41 17 41 45 :=
  table_pass (by decide +kernel)

theorem s17230 : Ticket.Board ⟨true,8,3,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6715 : Ticket.Board ⟨false,7,0,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17309 : Ticket.Board ⟨true,9,1,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12794 : Ticket.Board ⟨true,1,0,91⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7539 : Ticket.Board ⟨false,9,4,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s13773 : Ticket.Board ⟨true,2,0,53⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6659 : Column false 6 2 77 79 :=
  table_pass (by decide +kernel)

theorem s15185 : Ticket.Board ⟨true,3,1,30⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12327 : Ticket.Board ⟨true,1,0,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16557 : Ticket.Board ⟨true,6,2,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2820 : Ticket.Board ⟨false,1,0,71⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7195 : Ticket.Board ⟨false,8,1,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12842 : Ticket.Board ⟨true,1,0,103⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7189 : Ticket.Board ⟨false,8,1,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6403 : Ticket.Board ⟨false,6,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s19688 : Column true 35 12 46 48 :=
  table_pass (by decide +kernel)

theorem s7422 : Ticket.Board ⟨false,9,2,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6428 : Ticket.Board ⟨false,6,1,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15243 : Ticket.Board ⟨true,3,1,38⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15636 : Ticket.Board ⟨true,4,1,29⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2879 : Ticket.Board ⟨false,1,0,83⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12934 : Ticket.Board ⟨true,1,0,119⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15137 : Ticket.Board ⟨true,3,1,24⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13841 : Ticket.Board ⟨true,2,0,71⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13683 : Ticket.Board ⟨true,2,0,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2928 : Ticket.Board ⟨false,1,0,91⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5985 : Ticket.Board ⟨false,5,1,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s9402 : Column false 27 7 57 59 :=
  table_pass (by decide +kernel)

theorem s7733 : Ticket.Board ⟨false,10,2,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15295 : Ticket.Board ⟨true,3,1,46⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16567 : Ticket.Board ⟨true,6,2,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16852 : Ticket.Board ⟨true,7,1,20⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8114 : Column false 11 5 20 21 :=
  table_pass (by decide +kernel)

theorem s16019 : Ticket.Board ⟨true,5,1,28⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2586 : Ticket.Board ⟨false,1,0,33⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7096 : Ticket.Board ⟨false,7,3,16⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5248 : Ticket.Board ⟨false,3,1,37⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12429 : Ticket.Board ⟨true,1,0,31⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6971 : Ticket.Board ⟨false,7,2,18⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7198 : Ticket.Board ⟨false,8,1,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9040 : Column false 21 0 65 74 :=
  table_pass (by decide +kernel)

theorem s5822 : Ticket.Board ⟨false,5,0,26⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7345 : Ticket.Board ⟨false,9,1,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6961 : Ticket.Board ⟨false,7,2,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5210 : Ticket.Board ⟨false,3,1,30⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16523 : Ticket.Board ⟨true,6,2,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18051 : Ticket.Board ⟨true,11,3,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18547 : Ticket.Board ⟨true,14,7,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7351 : Ticket.Board ⟨false,9,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7118 : Ticket.Board ⟨false,7,3,20⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5260 : Ticket.Board ⟨false,3,1,38⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8055 : Ticket.Board ⟨false,11,4,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5675 : Ticket.Board ⟨false,4,1,35⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7128 : Ticket.Board ⟨false,7,3,22⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16728 : Ticket.Board ⟨true,7,0,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7756 : Ticket.Board ⟨false,10,2,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16031 : Ticket.Board ⟨true,5,1,30⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7227 : Ticket.Board ⟨false,8,1,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6990 : Ticket.Board ⟨false,7,2,23⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19303 : Column true 24 5 65 66 :=
  table_pass (by decide +kernel)

theorem s16750 : Ticket.Board ⟨true,7,0,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15801 : Ticket.Board ⟨true,5,0,26⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9728 : Column false 39 12 39 44 :=
  table_pass (by decide +kernel)

theorem s7558 : Ticket.Board ⟨false,9,4,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7689 : Ticket.Board ⟨false,10,1,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6822 : Ticket.Board ⟨false,7,1,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15583 : Ticket.Board ⟨true,4,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12631 : Ticket.Board ⟨true,1,0,61⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7970 : Ticket.Board ⟨false,11,2,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14512 : Ticket.Board ⟨true,2,1,57⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12717 : Ticket.Board ⟨true,1,0,77⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3831 : Ticket.Board ⟨false,2,0,37⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3841 : Ticket.Board ⟨false,2,0,41⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12823 : Ticket.Board ⟨true,1,0,97⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7588 : Ticket.Board ⟨false,9,4,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12996 : Ticket.Board ⟨true,1,0,134⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3032 : Ticket.Board ⟨false,1,0,113⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3086 : Ticket.Board ⟨false,1,0,127⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4469 : Column false 2 1 32 33 :=
  table_pass (by decide +kernel)

theorem s6529 : Column false 6 2 6 7 :=
  table_pass (by decide +kernel)

theorem s8214 : Column false 12 6 12 131 :=
  table_pass (by decide +kernel)

theorem s9672 : Column false 36 15 36 49 :=
  table_pass (by decide +kernel)

theorem s9805 : Column false 43 5 43 37 :=
  table_pass (by decide +kernel)

theorem s11458 : Column true 1 0 4 5 :=
  table_pass (by decide +kernel)

theorem s14486 : Column true 2 1 50 51 :=
  table_pass (by decide +kernel)

theorem s16563 : Column true 6 2 16 19 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18546 : Column true 14 7 14 15 :=
  table_pass (by decide +kernel)

theorem s19715 : Column true 36 18 36 52 :=
  table_pass (by decide +kernel)

theorem s19847 : Column true 43 7 43 37 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
