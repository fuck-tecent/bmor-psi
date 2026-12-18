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
theorem s1561 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1562 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1560 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s1561 s1562

theorem s1564 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1565 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1563 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s1564 s1565

theorem s1559 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [false] :=
  chip_split (by decide +kernel) s1560 s1563

theorem s1568 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1569 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1567 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s1568 s1569

theorem s1571 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1572 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1570 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [true,true] :=
  chip_split (by decide +kernel) s1571 s1572

theorem s1566 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [true] :=
  chip_split (by decide +kernel) s1567 s1570

theorem s1558 : Chip ⟨false,1,0,3⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s1559 s1566

theorem s1573 : Chip ⟨false,1,0,3⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1577 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1578 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1576 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s1577 s1578

theorem s1580 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1581 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1579 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s1580 s1581

theorem s1575 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s1576 s1579

theorem s1584 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1585 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1583 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s1584 s1585

theorem s1587 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1588 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1586 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [true,true] :=
  chip_split (by decide +kernel) s1587 s1588

theorem s1582 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s1583 s1586

theorem s1574 : Chip ⟨false,1,0,3⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s1575 s1582

theorem s1589 : Chip ⟨false,1,0,3⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1557 : Ticket.Board ⟨false,1,0,3⟩ 2 2 :=
  board_join (by decide +kernel) s1558 s1573 s1574 s1589

theorem s1654 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1655 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1653 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s1654 s1655

theorem s1657 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1658 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1656 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s1657 s1658

theorem s1652 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s1653 s1656

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1661 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1662 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1660 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s1661 s1662

theorem s1663 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1659 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [true] :=
  chip_split (by decide +kernel) s1660 s1663

theorem s1651 : Chip ⟨false,1,0,5⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s1652 s1659

theorem s1667 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1668 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1666 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s1667 s1668

theorem s1670 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1671 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1669 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s1670 s1671

theorem s1665 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [false] :=
  chip_split (by decide +kernel) s1666 s1669

theorem s1674 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1675 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1673 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s1674 s1675

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1676 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1672 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [true] :=
  chip_split (by decide +kernel) s1673 s1676

theorem s1664 : Chip ⟨false,1,0,5⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s1665 s1672

theorem s1677 : Chip ⟨false,1,0,5⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1678 : Chip ⟨false,1,0,5⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1650 : Ticket.Board ⟨false,1,0,5⟩ 0 2 :=
  board_join (by decide +kernel) s1651 s1664 s1677 s1678

theorem s2060 : Chip ⟨false,1,0,10⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2063 : Chip ⟨false,1,0,10⟩ 2 2 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2064 : Chip ⟨false,1,0,10⟩ 2 2 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s2062 : Chip ⟨false,1,0,10⟩ 2 2 1 1 [false] :=
  chip_split (by decide +kernel) s2063 s2064

theorem s2066 : Chip ⟨false,1,0,10⟩ 2 2 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s2067 : Chip ⟨false,1,0,10⟩ 2 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s2065 : Chip ⟨false,1,0,10⟩ 2 2 1 1 [true] :=
  chip_split (by decide +kernel) s2066 s2067

theorem s2061 : Chip ⟨false,1,0,10⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s2062 s2065

theorem s2070 : Chip ⟨false,1,0,10⟩ 2 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s2071 : Chip ⟨false,1,0,10⟩ 2 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2069 : Chip ⟨false,1,0,10⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s2070 s2071

theorem s2073 : Chip ⟨false,1,0,10⟩ 2 2 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s2074 : Chip ⟨false,1,0,10⟩ 2 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s2072 : Chip ⟨false,1,0,10⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s2073 s2074

theorem s2068 : Chip ⟨false,1,0,10⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s2069 s2072

theorem s2075 : Chip ⟨false,1,0,10⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2059 : Ticket.Board ⟨false,1,0,10⟩ 2 2 :=
  board_join (by decide +kernel) s2060 s2061 s2068 s2075

theorem s2127 : Chip ⟨false,1,0,11⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2128 : Chip ⟨false,1,0,11⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2126 : Chip ⟨false,1,0,11⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s2127 s2128

theorem s2129 : Chip ⟨false,1,0,11⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2131 : Chip ⟨false,1,0,11⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2132 : Chip ⟨false,1,0,11⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2130 : Chip ⟨false,1,0,11⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s2131 s2132

theorem s2133 : Chip ⟨false,1,0,11⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2125 : Ticket.Board ⟨false,1,0,11⟩ 2 2 :=
  board_join (by decide +kernel) s2126 s2129 s2130 s2133

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1689 : Chip ⟨false,1,0,5⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1691 : Chip ⟨false,1,0,5⟩ 1 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1692 : Chip ⟨false,1,0,5⟩ 1 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1690 : Chip ⟨false,1,0,5⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s1691 s1692

theorem s1694 : Chip ⟨false,1,0,5⟩ 1 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1695 : Chip ⟨false,1,0,5⟩ 1 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1693 : Chip ⟨false,1,0,5⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s1694 s1695

theorem s1696 : Chip ⟨false,1,0,5⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1688 : Ticket.Board ⟨false,1,0,5⟩ 1 1 :=
  board_join (by decide +kernel) s1689 s1690 s1693 s1696

theorem s13952 : Column true 2 0 571 591 :=
  table_pass (by decide +kernel)

theorem s11662 : Chip ⟨true,1,0,6⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11663 : Chip ⟨true,1,0,6⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11664 : Chip ⟨true,1,0,6⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11665 : Chip ⟨true,1,0,6⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11661 : Ticket.Board ⟨true,1,0,6⟩ 0 0 :=
  board_join (by decide +kernel) s11662 s11663 s11664 s11665

theorem s2156 : Chip ⟨false,1,0,13⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2157 : Chip ⟨false,1,0,13⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2155 : Chip ⟨false,1,0,13⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s2156 s2157

theorem s2159 : Chip ⟨false,1,0,13⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2160 : Chip ⟨false,1,0,13⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2158 : Chip ⟨false,1,0,13⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s2159 s2160

theorem s2161 : Chip ⟨false,1,0,13⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2162 : Chip ⟨false,1,0,13⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2154 : Ticket.Board ⟨false,1,0,13⟩ 0 2 :=
  board_join (by decide +kernel) s2155 s2158 s2161 s2162

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13238 : Column true 1 0 973 983 :=
  table_pass (by decide +kernel)

theorem s14952 : Chip ⟨true,3,1,8⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14953 : Chip ⟨true,3,1,8⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14954 : Chip ⟨true,3,1,8⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14955 : Chip ⟨true,3,1,8⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14951 : Ticket.Board ⟨true,3,1,8⟩ 0 1 :=
  board_join (by decide +kernel) s14952 s14953 s14954 s14955

theorem s13937 : Column true 2 0 383 393 :=
  table_pass (by decide +kernel)

theorem s3450 : Chip ⟨false,2,0,3⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3452 : Chip ⟨false,2,0,3⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3453 : Chip ⟨false,2,0,3⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3451 : Chip ⟨false,2,0,3⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s3452 s3453

theorem s3455 : Chip ⟨false,2,0,3⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3456 : Chip ⟨false,2,0,3⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3454 : Chip ⟨false,2,0,3⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s3455 s3456

theorem s3457 : Chip ⟨false,2,0,3⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3449 : Ticket.Board ⟨false,2,0,3⟩ 2 2 :=
  board_join (by decide +kernel) s3450 s3451 s3454 s3457

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18502 : Column true 14 4 14 17 :=
  table_pass (by decide +kernel)

theorem s13921 : Column true 2 0 253 259 :=
  table_pass (by decide +kernel)

theorem s14547 : Column true 2 1 87 89 :=
  table_pass (by decide +kernel)

theorem s4030 : Column false 2 0 455 467 :=
  table_pass (by decide +kernel)

theorem s15916 : Chip ⟨true,5,1,7⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15917 : Chip ⟨true,5,1,7⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15918 : Chip ⟨true,5,1,7⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15919 : Chip ⟨true,5,1,7⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15915 : Ticket.Board ⟨true,5,1,7⟩ 2 2 :=
  board_join (by decide +kernel) s15916 s15917 s15918 s15919

theorem s16357 : Column true 5 2 265 279 :=
  table_pass (by decide +kernel)

theorem s19333 : Column true 25 3 42 51 :=
  table_pass (by decide +kernel)

theorem s13147 : Column true 1 0 394 397 :=
  table_pass (by decide +kernel)

theorem s13155 : Column true 1 0 421 426 :=
  table_pass (by decide +kernel)

theorem s13049 : Column true 1 0 187 190 :=
  table_pass (by decide +kernel)

theorem s17718 : Column true 10 1 123 143 :=
  table_pass (by decide +kernel)

theorem s19599 : Column true 31 14 39 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15066 : Ticket.Board ⟨true,3,1,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s19344 : Column true 25 6 43 53 :=
  table_pass (by decide +kernel)

theorem s17623 : Column true 9 4 118 125 :=
  table_pass (by decide +kernel)

theorem s16521 : Ticket.Board ⟨true,6,2,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18452 : Column true 14 0 17 19 :=
  table_pass (by decide +kernel)

theorem s3148 : Column false 1 0 143 145 :=
  table_pass (by decide +kernel)

theorem s19083 : Column true 21 1 39 44 :=
  table_pass (by decide +kernel)

theorem s16682 : Column true 6 3 41 53 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19155 : Column true 21 10 33 37 :=
  table_pass (by decide +kernel)

theorem s15901 : Ticket.Board ⟨true,5,1,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s19642 : Column true 33 11 33 40 :=
  table_pass (by decide +kernel)

theorem s15841 : Column true 5 0 83 87 :=
  table_pass (by decide +kernel)

theorem s16338 : Column true 5 2 118 123 :=
  table_pass (by decide +kernel)

theorem s15471 : Column true 3 1 316 322 :=
  table_pass (by decide +kernel)

theorem s13068 : Column true 1 0 217 218 :=
  table_pass (by decide +kernel)

theorem s18719 : Column true 16 3 19 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4019 : Column false 2 0 329 337 :=
  table_pass (by decide +kernel)

theorem s19337 : Column true 25 4 35 42 :=
  table_pass (by decide +kernel)

theorem s19368 : Column true 25 12 29 34 :=
  table_pass (by decide +kernel)

theorem s3178 : Column false 1 0 182 183 :=
  table_pass (by decide +kernel)

theorem s15379 : Column true 3 1 80 84 :=
  table_pass (by decide +kernel)

theorem s3217 : Column false 1 0 241 247 :=
  table_pass (by decide +kernel)

theorem s9244 : Column false 23 10 57 69 :=
  table_pass (by decide +kernel)

theorem s9390 : Column false 27 4 46 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17207 : Column true 8 1 31 33 :=
  table_pass (by decide +kernel)

theorem s9615 : Column false 33 16 46 55 :=
  table_pass (by decide +kernel)

theorem s17481 : Column true 9 2 51 54 :=
  table_pass (by decide +kernel)

theorem s4726 : Column false 3 0 15 19 :=
  table_pass (by decide +kernel)

theorem s7301 : Column false 8 3 25 29 :=
  table_pass (by decide +kernel)

theorem s17923 : Column true 11 0 26 29 :=
  table_pass (by decide +kernel)

theorem s6113 : Column false 5 1 243 252 :=
  table_pass (by decide +kernel)

theorem s2609 : Chip ⟨false,1,0,34⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2610 : Chip ⟨false,1,0,34⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2611 : Chip ⟨false,1,0,34⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2612 : Chip ⟨false,1,0,34⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2608 : Ticket.Board ⟨false,1,0,34⟩ 2 0 :=
  board_join (by decide +kernel) s2609 s2610 s2611 s2612

theorem s17666 : Column true 10 0 29 31 :=
  table_pass (by decide +kernel)

theorem s16388 : Ticket.Board ⟨true,6,1,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18008 : Column true 11 2 25 26 :=
  table_pass (by decide +kernel)

theorem s6700 : Column false 6 3 49 67 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9645 : Column false 35 10 35 47 :=
  table_pass (by decide +kernel)

theorem s7517 : Column false 9 2 143 151 :=
  table_pass (by decide +kernel)

theorem s9034 : Column false 20 9 43 55 :=
  table_pass (by decide +kernel)

theorem s17610 : Column true 9 4 55 58 :=
  table_pass (by decide +kernel)

theorem s15387 : Column true 3 1 94 96 :=
  table_pass (by decide +kernel)

theorem s18205 : Column true 12 1 47 51 :=
  table_pass (by decide +kernel)

theorem s7645 : Column false 9 4 150 158 :=
  table_pass (by decide +kernel)

theorem s16484 : Column true 6 1 45 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9038 : Column false 21 0 21 43 :=
  table_pass (by decide +kernel)

theorem s3310 : Column false 1 0 514 517 :=
  table_pass (by decide +kernel)

theorem s18274 : Column true 13 0 29 31 :=
  table_pass (by decide +kernel)

theorem s8430 : Column false 14 0 33 43 :=
  table_pass (by decide +kernel)

theorem s8500 : Column false 14 5 51 61 :=
  table_pass (by decide +kernel)

theorem s9389 : Column false 27 4 39 46 :=
  table_pass (by decide +kernel)

theorem s18393 : Column true 13 5 26 27 :=
  table_pass (by decide +kernel)

theorem s9178 : Column false 22 11 22 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9208 : Column false 23 5 23 30 :=
  table_pass (by decide +kernel)

theorem s7990 : Column false 11 2 42 45 :=
  table_pass (by decide +kernel)

theorem s5049 : Ticket.Board ⟨false,3,1,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3174 : Column false 1 0 174 178 :=
  table_pass (by decide +kernel)

theorem s7611 : Column false 9 4 30 31 :=
  table_pass (by decide +kernel)

theorem s19150 : Column true 21 10 21 22 :=
  table_pass (by decide +kernel)

theorem s6108 : Column false 5 1 198 207 :=
  table_pass (by decide +kernel)

theorem s2641 : Ticket.Board ⟨false,1,0,37⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8245 : Column false 13 1 42 47 :=
  table_pass (by decide +kernel)

theorem s17849 : Column true 10 4 47 51 :=
  table_pass (by decide +kernel)

theorem s9007 : Column false 20 1 29 37 :=
  table_pass (by decide +kernel)

theorem s16689 : Column true 6 3 209 235 :=
  table_pass (by decide +kernel)

theorem s17473 : Column true 9 2 39 41 :=
  table_pass (by decide +kernel)

theorem s4737 : Column false 3 0 43 47 :=
  table_pass (by decide +kernel)

theorem s6781 : Column false 7 0 73 79 :=
  table_pass (by decide +kernel)

theorem s3981 : Column false 2 0 137 139 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8899 : Column false 18 8 49 55 :=
  table_pass (by decide +kernel)

theorem s17930 : Column true 11 0 41 43 :=
  table_pass (by decide +kernel)

theorem s7952 : Column false 11 1 48 52 :=
  table_pass (by decide +kernel)

theorem s9146 : Column false 22 4 59 71 :=
  table_pass (by decide +kernel)

theorem s18507 : Column true 14 4 31 33 :=
  table_pass (by decide +kernel)

theorem s6327 : Column false 5 2 82 85 :=
  table_pass (by decide +kernel)

theorem s18201 : Column true 12 1 33 35 :=
  table_pass (by decide +kernel)

theorem s8512 : Column false 14 6 31 35 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6384 : Column false 6 0 163 197 :=
  table_pass (by decide +kernel)

theorem s15748 : Ticket.Board ⟨true,5,0,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12679 : Ticket.Board ⟨true,1,0,70⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15836 : Column true 5 0 73 74 :=
  table_pass (by decide +kernel)

theorem s19621 : Column true 32 15 49 56 :=
  table_pass (by decide +kernel)

theorem s14647 : Ticket.Board ⟨true,3,0,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15128 : Ticket.Board ⟨true,3,1,22⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7855 : Column false 10 4 47 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7162 : Column false 7 3 65 68 :=
  table_pass (by decide +kernel)

theorem s6328 : Column false 5 2 85 87 :=
  table_pass (by decide +kernel)

theorem s3271 : Column false 1 0 370 371 :=
  table_pass (by decide +kernel)

theorem s17512 : Ticket.Board ⟨true,9,4,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15645 : Column true 4 1 30 33 :=
  table_pass (by decide +kernel)

theorem s6651 : Column false 6 2 61 63 :=
  table_pass (by decide +kernel)

theorem s9134 : Column false 22 2 22 27 :=
  table_pass (by decide +kernel)

theorem s4450 : Ticket.Board ⟨false,2,1,27⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6813 : Ticket.Board ⟨false,7,1,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2778 : Ticket.Board ⟨false,1,0,62⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5075 : Ticket.Board ⟨false,3,1,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13756 : Ticket.Board ⟨true,2,0,47⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8834 : Column false 18 1 18 21 :=
  table_pass (by decide +kernel)

theorem s7948 : Column false 11 1 36 37 :=
  table_pass (by decide +kernel)

theorem s17232 : Ticket.Board ⟨true,8,3,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6015 : Column false 5 1 25 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7621 : Column false 9 4 43 45 :=
  table_pass (by decide +kernel)

theorem s7057 : Ticket.Board ⟨false,7,3,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15613 : Ticket.Board ⟨true,4,1,23⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9534 : Column false 31 2 43 50 :=
  table_pass (by decide +kernel)

theorem s5954 : Ticket.Board ⟨false,5,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12816 : Ticket.Board ⟨true,1,0,95⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15233 : Ticket.Board ⟨true,3,1,37⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13613 : Ticket.Board ⟨true,2,0,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15946 : Ticket.Board ⟨true,5,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17784 : Ticket.Board ⟨true,10,3,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12849 : Ticket.Board ⟨true,1,0,103⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6707 : Column false 6 3 241 258 :=
  table_pass (by decide +kernel)

theorem s16054 : Column true 5 1 44 46 :=
  table_pass (by decide +kernel)

theorem s5126 : Ticket.Board ⟨false,3,1,20⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4499 : Ticket.Board ⟨false,2,1,39⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17681 : Ticket.Board ⟨true,10,1,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12895 : Ticket.Board ⟨true,1,0,113⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16915 : Ticket.Board ⟨true,7,2,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18037 : Ticket.Board ⟨true,11,3,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2932 : Ticket.Board ⟨false,1,0,94⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16015 : Ticket.Board ⟨true,5,1,27⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17401 : Ticket.Board ⟨true,9,2,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13005 : Ticket.Board ⟨true,1,0,142⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16370 : Ticket.Board ⟨true,6,0,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16266 : Ticket.Board ⟨true,5,2,27⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12976 : Ticket.Board ⟨true,1,0,131⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9479 : Column false 29 9 52 56 :=
  table_pass (by decide +kernel)

theorem s5973 : Ticket.Board ⟨false,5,1,18⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15882 : Ticket.Board ⟨true,5,1,6⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7650 : Ticket.Board ⟨false,10,0,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16038 : Ticket.Board ⟨true,5,1,31⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17905 : Ticket.Board ⟨true,11,0,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5254 : Ticket.Board ⟨false,3,1,37⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2981 : Ticket.Board ⟨false,1,0,103⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17447 : Ticket.Board ⟨true,9,2,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3078 : Ticket.Board ⟨false,1,0,122⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17264 : Ticket.Board ⟨true,8,3,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9252 : Column false 23 11 70 73 :=
  table_pass (by decide +kernel)

theorem s6444 : Ticket.Board ⟨false,6,1,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5593 : Ticket.Board ⟨false,4,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5838 : Column false 5 0 42 43 :=
  table_pass (by decide +kernel)

theorem s19743 : Column true 38 7 38 42 :=
  table_pass (by decide +kernel)

theorem s6178 : Ticket.Board ⟨false,5,2,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6018 : Ticket.Board ⟨false,5,1,27⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12495 : Ticket.Board ⟨true,1,0,35⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18548 : Ticket.Board ⟨true,14,7,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8005 : Ticket.Board ⟨false,11,3,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16365 : Ticket.Board ⟨true,6,0,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4577 : Ticket.Board ⟨false,2,1,67⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6054 : Ticket.Board ⟨false,5,1,31⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7573 : Ticket.Board ⟨false,9,4,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5944 : Ticket.Board ⟨false,5,1,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18187 : Ticket.Board ⟨true,12,1,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6484 : Ticket.Board ⟨false,6,1,25⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15303 : Ticket.Board ⟨true,3,1,48⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16981 : Ticket.Board ⟨true,7,2,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6259 : Ticket.Board ⟨false,5,2,27⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7363 : Ticket.Board ⟨false,9,1,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16749 : Ticket.Board ⟨true,7,0,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15315 : Ticket.Board ⟨true,3,1,49⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8138 : Column false 11 5 141 142 :=
  table_pass (by decide +kernel)

theorem s7557 : Ticket.Board ⟨false,9,4,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13748 : Ticket.Board ⟨true,2,0,43⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7364 : Ticket.Board ⟨false,9,1,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6284 : Ticket.Board ⟨false,5,2,31⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18033 : Ticket.Board ⟨true,11,3,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15595 : Ticket.Board ⟨true,4,1,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12696 : Ticket.Board ⟨true,1,0,73⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13814 : Ticket.Board ⟨true,2,0,65⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12802 : Ticket.Board ⟨true,1,0,94⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12547 : Ticket.Board ⟨true,1,0,42⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2882 : Ticket.Board ⟨false,1,0,83⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7932 : Ticket.Board ⟨false,11,1,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12931 : Ticket.Board ⟨true,1,0,119⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4561 : Ticket.Board ⟨false,2,1,57⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3107 : Ticket.Board ⟨false,1,0,131⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4309 : Column false 2 1 8 9 :=
  table_pass (by decide +kernel)

theorem s6410 : Column false 6 1 10 11 :=
  table_pass (by decide +kernel)

theorem s7965 : Column false 11 2 11 13 :=
  table_pass (by decide +kernel)

theorem s9661 : Column false 36 4 36 44 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9793 : Column false 42 15 42 42 :=
  table_pass (by decide +kernel)

theorem s9861 : Column false 45 16 45 40 :=
  table_pass (by decide +kernel)

theorem s14376 : Column true 2 1 18 19 :=
  table_pass (by decide +kernel)

theorem s16442 : Column true 6 1 16 17 :=
  table_pass (by decide +kernel)

theorem s18182 : Column true 12 1 12 13 :=
  table_pass (by decide +kernel)

theorem s19705 : Column true 36 8 36 45 :=
  table_pass (by decide +kernel)

theorem s19840 : Column true 43 0 43 36 :=
  table_pass (by decide +kernel)

theorem s19903 : Column true 45 18 45 42 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
