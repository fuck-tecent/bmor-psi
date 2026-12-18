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
theorem s1495 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1496 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1494 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s1495 s1496

theorem s1498 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1499 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1497 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s1498 s1499

theorem s1493 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [false] :=
  chip_split (by decide +kernel) s1494 s1497

theorem s1502 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1503 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1501 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s1502 s1503

theorem s1505 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1506 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1504 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [true,true] :=
  chip_split (by decide +kernel) s1505 s1506

theorem s1500 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [true] :=
  chip_split (by decide +kernel) s1501 s1504

theorem s1492 : Chip ⟨false,1,0,3⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s1493 s1500

theorem s1507 : Chip ⟨false,1,0,3⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1511 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1512 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1510 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s1511 s1512

theorem s1514 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1515 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1513 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s1514 s1515

theorem s1509 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s1510 s1513

theorem s1518 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1519 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1517 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s1518 s1519

theorem s1521 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1522 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1520 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [true,true] :=
  chip_split (by decide +kernel) s1521 s1522

theorem s1516 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s1517 s1520

theorem s1508 : Chip ⟨false,1,0,3⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s1509 s1516

theorem s1523 : Chip ⟨false,1,0,3⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1491 : Ticket.Board ⟨false,1,0,3⟩ 2 0 :=
  board_join (by decide +kernel) s1492 s1507 s1508 s1523

theorem s1596 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1597 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1595 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s1596 s1597

theorem s1599 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1600 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1598 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s1599 s1600

theorem s1594 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s1595 s1598

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1603 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1604 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1602 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s1603 s1604

theorem s1605 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1601 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [true] :=
  chip_split (by decide +kernel) s1602 s1605

theorem s1593 : Chip ⟨false,1,0,5⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s1594 s1601

theorem s1609 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1610 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1608 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s1609 s1610

theorem s1612 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1613 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1611 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s1612 s1613

theorem s1607 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [false] :=
  chip_split (by decide +kernel) s1608 s1611

theorem s1616 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1617 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1615 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s1616 s1617

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1618 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1614 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [true] :=
  chip_split (by decide +kernel) s1615 s1618

theorem s1606 : Chip ⟨false,1,0,5⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s1607 s1614

theorem s1619 : Chip ⟨false,1,0,5⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1620 : Chip ⟨false,1,0,5⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1592 : Ticket.Board ⟨false,1,0,5⟩ 0 0 :=
  board_join (by decide +kernel) s1593 s1606 s1619 s1620

theorem s2026 : Chip ⟨false,1,0,10⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2029 : Chip ⟨false,1,0,10⟩ 2 0 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2030 : Chip ⟨false,1,0,10⟩ 2 0 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s2028 : Chip ⟨false,1,0,10⟩ 2 0 1 1 [false] :=
  chip_split (by decide +kernel) s2029 s2030

theorem s2032 : Chip ⟨false,1,0,10⟩ 2 0 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s2033 : Chip ⟨false,1,0,10⟩ 2 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s2031 : Chip ⟨false,1,0,10⟩ 2 0 1 1 [true] :=
  chip_split (by decide +kernel) s2032 s2033

theorem s2027 : Chip ⟨false,1,0,10⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s2028 s2031

theorem s2036 : Chip ⟨false,1,0,10⟩ 2 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s2037 : Chip ⟨false,1,0,10⟩ 2 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2035 : Chip ⟨false,1,0,10⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s2036 s2037

theorem s2039 : Chip ⟨false,1,0,10⟩ 2 0 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s2040 : Chip ⟨false,1,0,10⟩ 2 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s2038 : Chip ⟨false,1,0,10⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s2039 s2040

theorem s2034 : Chip ⟨false,1,0,10⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s2035 s2038

theorem s2041 : Chip ⟨false,1,0,10⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2025 : Ticket.Board ⟨false,1,0,10⟩ 2 0 :=
  board_join (by decide +kernel) s2026 s2027 s2034 s2041

theorem s2109 : Chip ⟨false,1,0,11⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2110 : Chip ⟨false,1,0,11⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2108 : Chip ⟨false,1,0,11⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s2109 s2110

theorem s2111 : Chip ⟨false,1,0,11⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2113 : Chip ⟨false,1,0,11⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2114 : Chip ⟨false,1,0,11⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2112 : Chip ⟨false,1,0,11⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s2113 s2114

theorem s2115 : Chip ⟨false,1,0,11⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2107 : Ticket.Board ⟨false,1,0,11⟩ 2 0 :=
  board_join (by decide +kernel) s2108 s2111 s2112 s2115

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13954 : Column true 2 0 613 635 :=
  table_pass (by decide +kernel)

theorem s13246 : Column true 1 0 1066 1081 :=
  table_pass (by decide +kernel)

theorem s13951 : Column true 2 0 555 571 :=
  table_pass (by decide +kernel)

theorem s4262 : Chip ⟨false,2,1,7⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4263 : Chip ⟨false,2,1,7⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4261 : Chip ⟨false,2,1,7⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s4262 s4263

theorem s4265 : Chip ⟨false,2,1,7⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4266 : Chip ⟨false,2,1,7⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4264 : Chip ⟨false,2,1,7⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s4265 s4266

theorem s4267 : Chip ⟨false,2,1,7⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4268 : Chip ⟨false,2,1,7⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4260 : Ticket.Board ⟨false,2,1,7⟩ 0 1 :=
  board_join (by decide +kernel) s4261 s4264 s4267 s4268

theorem s13240 : Column true 1 0 994 1003 :=
  table_pass (by decide +kernel)

theorem s14947 : Chip ⟨true,3,1,8⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14948 : Chip ⟨true,3,1,8⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14949 : Chip ⟨true,3,1,8⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14950 : Chip ⟨true,3,1,8⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14946 : Ticket.Board ⟨true,3,1,8⟩ 0 0 :=
  board_join (by decide +kernel) s14947 s14948 s14949 s14950

theorem s14627 : Column true 2 1 751 769 :=
  table_pass (by decide +kernel)

theorem s3432 : Chip ⟨false,2,0,3⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3434 : Chip ⟨false,2,0,3⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3435 : Chip ⟨false,2,0,3⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3433 : Chip ⟨false,2,0,3⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s3434 s3435

theorem s3437 : Chip ⟨false,2,0,3⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3438 : Chip ⟨false,2,0,3⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3436 : Chip ⟨false,2,0,3⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s3437 s3438

theorem s3439 : Chip ⟨false,2,0,3⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3431 : Ticket.Board ⟨false,2,0,3⟩ 2 0 :=
  board_join (by decide +kernel) s3432 s3433 s3436 s3439

theorem s17125 : Column true 7 3 26 28 :=
  table_pass (by decide +kernel)

theorem s3349 : Column false 1 0 761 769 :=
  table_pass (by decide +kernel)

theorem s15894 : Chip ⟨true,5,1,6⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15895 : Chip ⟨true,5,1,6⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15896 : Chip ⟨true,5,1,6⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15897 : Chip ⟨true,5,1,6⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15893 : Ticket.Board ⟨true,5,1,6⟩ 2 2 :=
  board_join (by decide +kernel) s15894 s15895 s15896 s15897

theorem s18476 : Column true 14 2 14 19 :=
  table_pass (by decide +kernel)

theorem s17274 : Column true 8 3 25 29 :=
  table_pass (by decide +kernel)

theorem s16908 : Column true 7 1 186 198 :=
  table_pass (by decide +kernel)

theorem s17501 : Column true 9 2 150 159 :=
  table_pass (by decide +kernel)

theorem s17296 : Column true 8 3 167 187 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16661 : Column true 6 2 225 237 :=
  table_pass (by decide +kernel)

theorem s18305 : Column true 13 1 86 96 :=
  table_pass (by decide +kernel)

theorem s18004 : Column true 11 2 19 21 :=
  table_pass (by decide +kernel)

theorem s16658 : Column true 6 2 191 201 :=
  table_pass (by decide +kernel)

theorem s13665 : Ticket.Board ⟨true,2,0,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19097 : Column true 21 2 63 74 :=
  table_pass (by decide +kernel)

theorem s19172 : Column true 22 2 41 53 :=
  table_pass (by decide +kernel)

theorem s16520 : Ticket.Board ⟨true,6,2,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16508 : Column true 6 1 133 145 :=
  table_pass (by decide +kernel)

theorem s19040 : Column true 19 9 53 64 :=
  table_pass (by decide +kernel)

theorem s15055 : Ticket.Board ⟨true,3,1,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s19572 : Column true 31 2 31 42 :=
  table_pass (by decide +kernel)

theorem s15660 : Column true 4 1 47 49 :=
  table_pass (by decide +kernel)

theorem s15900 : Ticket.Board ⟨true,5,1,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13082 : Column true 1 0 238 239 :=
  table_pass (by decide +kernel)

theorem s18700 : Column true 15 7 60 65 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18623 : Column true 15 3 15 25 :=
  table_pass (by decide +kernel)

theorem s17494 : Column true 9 2 98 103 :=
  table_pass (by decide +kernel)

theorem s19173 : Column true 22 2 53 70 :=
  table_pass (by decide +kernel)

theorem s13117 : Column true 1 0 317 319 :=
  table_pass (by decide +kernel)

theorem s19443 : Column true 27 8 27 31 :=
  table_pass (by decide +kernel)

theorem s8434 : Column false 14 0 85 109 :=
  table_pass (by decide +kernel)

theorem s19223 : Column true 23 1 23 28 :=
  table_pass (by decide +kernel)

theorem s3963 : Column false 2 0 91 93 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16056 : Column true 5 1 48 50 :=
  table_pass (by decide +kernel)

theorem s4601 : Column false 2 1 121 127 :=
  table_pass (by decide +kernel)

theorem s5720 : Column false 4 1 347 371 :=
  table_pass (by decide +kernel)

theorem s9541 : Column false 31 6 31 42 :=
  table_pass (by decide +kernel)

theorem s13041 : Column true 1 0 174 178 :=
  table_pass (by decide +kernel)

theorem s19350 : Column true 25 7 56 64 :=
  table_pass (by decide +kernel)

theorem s8559 : Column false 15 1 89 98 :=
  table_pass (by decide +kernel)

theorem s19432 : Column true 27 5 27 32 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17758 : Column true 10 2 29 33 :=
  table_pass (by decide +kernel)

theorem s9022 : Column false 20 5 57 79 :=
  table_pass (by decide +kernel)

theorem s5501 : Column false 3 1 450 460 :=
  table_pass (by decide +kernel)

theorem s4605 : Column false 2 1 135 139 :=
  table_pass (by decide +kernel)

theorem s9384 : Column false 27 2 42 50 :=
  table_pass (by decide +kernel)

theorem s16390 : Ticket.Board ⟨true,6,1,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s9155 : Column false 22 6 55 71 :=
  table_pass (by decide +kernel)

theorem s18491 : Column true 14 3 19 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8474 : Column false 14 3 67 79 :=
  table_pass (by decide +kernel)

theorem s7641 : Column false 9 4 118 125 :=
  table_pass (by decide +kernel)

theorem s5711 : Column false 4 1 195 207 :=
  table_pass (by decide +kernel)

theorem s9455 : Column false 29 1 39 48 :=
  table_pass (by decide +kernel)

theorem s18811 : Column true 17 4 37 42 :=
  table_pass (by decide +kernel)

theorem s8157 : Column false 12 1 67 77 :=
  table_pass (by decide +kernel)

theorem s8864 : Column false 18 4 49 57 :=
  table_pass (by decide +kernel)

theorem s8079 : Column false 11 4 47 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12127 : Ticket.Board ⟨true,1,0,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19122 : Column true 21 6 38 62 :=
  table_pass (by decide +kernel)

theorem s14724 : Column true 3 0 317 337 :=
  table_pass (by decide +kernel)

theorem s5478 : Column false 3 1 274 281 :=
  table_pass (by decide +kernel)

theorem s9592 : Column false 33 4 41 48 :=
  table_pass (by decide +kernel)

theorem s8628 : Column false 15 5 41 48 :=
  table_pass (by decide +kernel)

theorem s3302 : Column false 1 0 479 482 :=
  table_pass (by decide +kernel)

theorem s8694 : Column false 16 5 31 39 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6337 : Column false 5 2 111 115 :=
  table_pass (by decide +kernel)

theorem s18161 : Column true 11 5 28 30 :=
  table_pass (by decide +kernel)

theorem s5875 : Ticket.Board ⟨false,5,1,6⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8602 : Column false 15 4 29 31 :=
  table_pass (by decide +kernel)

theorem s8607 : Column false 15 4 43 47 :=
  table_pass (by decide +kernel)

theorem s15831 : Column true 5 0 59 61 :=
  table_pass (by decide +kernel)

theorem s13115 : Column true 1 0 313 314 :=
  table_pass (by decide +kernel)

theorem s2642 : Ticket.Board ⟨false,1,0,37⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9246 : Column false 23 11 23 28 :=
  table_pass (by decide +kernel)

theorem s15401 : Column true 3 1 114 116 :=
  table_pass (by decide +kernel)

theorem s7907 : Column false 11 0 47 58 :=
  table_pass (by decide +kernel)

theorem s7498 : Column false 9 2 53 55 :=
  table_pass (by decide +kernel)

theorem s7887 : Column false 10 5 47 53 :=
  table_pass (by decide +kernel)

theorem s13708 : Ticket.Board ⟨true,2,0,31⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8081 : Column false 11 4 59 66 :=
  table_pass (by decide +kernel)

theorem s17707 : Column true 10 1 35 39 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3984 : Column false 2 0 145 149 :=
  table_pass (by decide +kernel)

theorem s8985 : Column false 19 8 27 30 :=
  table_pass (by decide +kernel)

theorem s8750 : Column false 17 2 81 91 :=
  table_pass (by decide +kernel)

theorem s5474 : Column false 3 1 254 258 :=
  table_pass (by decide +kernel)

theorem s6076 : Column false 5 1 70 72 :=
  table_pass (by decide +kernel)

theorem s8630 : Column false 15 5 53 57 :=
  table_pass (by decide +kernel)

theorem s15413 : Column true 3 1 132 133 :=
  table_pass (by decide +kernel)

theorem s8966 : Column false 19 6 35 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18886 : Column true 18 2 25 27 :=
  table_pass (by decide +kernel)

theorem s15749 : Ticket.Board ⟨true,5,0,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17352 : Column true 9 1 44 46 :=
  table_pass (by decide +kernel)

theorem s15934 : Ticket.Board ⟨true,5,1,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8780 : Column false 17 5 17 19 :=
  table_pass (by decide +kernel)

theorem s8040 : Column false 11 3 50 53 :=
  table_pass (by decide +kernel)

theorem s14429 : Ticket.Board ⟨true,2,1,33⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15949 : Ticket.Board ⟨true,5,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2708 : Ticket.Board ⟨false,1,0,47⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2254 : Ticket.Board ⟨false,1,0,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8162 : Column false 12 1 119 129 :=
  table_pass (by decide +kernel)

theorem s16213 : Ticket.Board ⟨true,5,2,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9635 : Column false 35 0 35 44 :=
  table_pass (by decide +kernel)

theorem s6884 : Column false 7 1 44 45 :=
  table_pass (by decide +kernel)

theorem s7616 : Column false 9 4 37 38 :=
  table_pass (by decide +kernel)

theorem s12774 : Ticket.Board ⟨true,1,0,86⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15160 : Ticket.Board ⟨true,3,1,26⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7712 : Column false 10 1 35 39 :=
  table_pass (by decide +kernel)

theorem s9470 : Column false 29 6 49 55 :=
  table_pass (by decide +kernel)

theorem s9362 : Column false 26 9 55 63 :=
  table_pass (by decide +kernel)

theorem s8231 : Column false 13 0 111 119 :=
  table_pass (by decide +kernel)

theorem s15759 : Ticket.Board ⟨true,5,0,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15165 : Ticket.Board ⟨true,3,1,28⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5695 : Column false 4 1 89 93 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17302 : Ticket.Board ⟨true,9,1,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9565 : Column false 31 15 52 57 :=
  table_pass (by decide +kernel)

theorem s15708 : Ticket.Board ⟨true,5,0,6⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6919 : Ticket.Board ⟨false,7,2,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12853 : Ticket.Board ⟨true,1,0,106⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5609 : Ticket.Board ⟨false,4,1,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14476 : Ticket.Board ⟨true,2,1,49⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17866 : Ticket.Board ⟨true,10,5,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14493 : Ticket.Board ⟨true,2,1,51⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2874 : Ticket.Board ⟨false,1,0,82⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12917 : Ticket.Board ⟨true,1,0,118⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5582 : Ticket.Board ⟨false,4,1,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15632 : Ticket.Board ⟨true,4,1,27⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18265 : Column true 12 5 127 131 :=
  table_pass (by decide +kernel)

theorem s5168 : Ticket.Board ⟨false,3,1,25⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17537 : Ticket.Board ⟨true,9,4,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16460 : Ticket.Board ⟨true,6,1,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12907 : Ticket.Board ⟨true,1,0,115⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13823 : Ticket.Board ⟨true,2,0,67⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16002 : Ticket.Board ⟨true,5,1,24⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4511 : Ticket.Board ⟨false,2,1,43⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15787 : Ticket.Board ⟨true,5,0,23⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6440 : Ticket.Board ⟨false,6,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15664 : Column true 4 1 55 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18093 : Ticket.Board ⟨true,11,4,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5197 : Ticket.Board ⟨false,3,1,29⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17410 : Ticket.Board ⟨true,9,2,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2942 : Ticket.Board ⟨false,1,0,95⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16535 : Ticket.Board ⟨true,6,2,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17999 : Ticket.Board ⟨true,11,2,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17819 : Ticket.Board ⟨true,10,4,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15922 : Ticket.Board ⟨true,5,1,8⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4421 : Ticket.Board ⟨false,2,1,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3051 : Ticket.Board ⟨false,1,0,118⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7434 : Ticket.Board ⟨false,9,2,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16012 : Ticket.Board ⟨true,5,1,27⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3013 : Ticket.Board ⟨false,1,0,109⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6977 : Ticket.Board ⟨false,7,2,18⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17440 : Ticket.Board ⟨true,9,2,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7666 : Ticket.Board ⟨false,10,0,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5996 : Ticket.Board ⟨false,5,1,22⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3126 : Ticket.Board ⟨false,1,0,134⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6437 : Ticket.Board ⟨false,6,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16525 : Ticket.Board ⟨true,6,2,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12496 : Ticket.Board ⟨true,1,0,35⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16295 : Ticket.Board ⟨true,5,2,34⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6579 : Ticket.Board ⟨false,6,2,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2676 : Ticket.Board ⟨false,1,0,42⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18552 : Ticket.Board ⟨true,14,7,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12505 : Ticket.Board ⟨true,1,0,37⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13704 : Ticket.Board ⟨true,2,0,31⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7296 : Ticket.Board ⟨false,8,3,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17044 : Ticket.Board ⟨true,7,3,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6299 : Ticket.Board ⟨false,5,2,34⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19789 : Column true 40 13 40 43 :=
  table_pass (by decide +kernel)

theorem s7203 : Ticket.Board ⟨false,8,1,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5343 : Ticket.Board ⟨false,3,1,50⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5374 : Ticket.Board ⟨false,3,1,57⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17268 : Ticket.Board ⟨true,8,3,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6987 : Ticket.Board ⟨false,7,2,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17747 : Ticket.Board ⟨true,10,2,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14448 : Ticket.Board ⟨true,2,1,39⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8176 : Ticket.Board ⟨false,12,5,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12612 : Ticket.Board ⟨true,1,0,58⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4373 : Ticket.Board ⟨false,2,1,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14479 : Ticket.Board ⟨true,2,1,49⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14490 : Ticket.Board ⟨true,2,1,51⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17685 : Ticket.Board ⟨true,10,1,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2808 : Ticket.Board ⟨false,1,0,70⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7525 : Ticket.Board ⟨false,9,4,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12814 : Ticket.Board ⟨true,1,0,95⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12887 : Ticket.Board ⟨true,1,0,110⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7597 : Ticket.Board ⟨false,9,4,18⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5802 : Ticket.Board ⟨false,5,0,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3011 : Ticket.Board ⟨false,1,0,109⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6755 : Ticket.Board ⟨false,7,0,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4535 : Column false 2 1 50 51 :=
  table_pass (by decide +kernel)

theorem s6573 : Column false 6 2 16 19 :=
  table_pass (by decide +kernel)

theorem s8679 : Column false 16 2 16 97 :=
  table_pass (by decide +kernel)

theorem s9717 : Column false 39 1 39 40 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9809 : Column false 43 9 43 38 :=
  table_pass (by decide +kernel)

theorem s12188 : Column true 1 0 18 19 :=
  table_pass (by decide +kernel)

theorem s14639 : Column true 3 0 6 7 :=
  table_pass (by decide +kernel)

theorem s16607 : Column true 6 2 26 27 :=
  table_pass (by decide +kernel)

theorem s18738 : Column true 16 6 16 99 :=
  table_pass (by decide +kernel)

theorem s19762 : Column true 39 6 39 41 :=
  table_pass (by decide +kernel)

theorem s19851 : Column true 43 11 43 39 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
