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
theorem s1528 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1529 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1527 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s1528 s1529

theorem s1531 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1532 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1530 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s1531 s1532

theorem s1526 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [false] :=
  chip_split (by decide +kernel) s1527 s1530

theorem s1535 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1536 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1534 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s1535 s1536

theorem s1538 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1539 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1537 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [true,true] :=
  chip_split (by decide +kernel) s1538 s1539

theorem s1533 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [true] :=
  chip_split (by decide +kernel) s1534 s1537

theorem s1525 : Chip ⟨false,1,0,3⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s1526 s1533

theorem s1540 : Chip ⟨false,1,0,3⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1544 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1545 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1543 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s1544 s1545

theorem s1547 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1548 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1546 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s1547 s1548

theorem s1542 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s1543 s1546

theorem s1551 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1552 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1550 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s1551 s1552

theorem s1554 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1555 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1553 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [true,true] :=
  chip_split (by decide +kernel) s1554 s1555

theorem s1549 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s1550 s1553

theorem s1541 : Chip ⟨false,1,0,3⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s1542 s1549

theorem s1556 : Chip ⟨false,1,0,3⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1524 : Ticket.Board ⟨false,1,0,3⟩ 2 1 :=
  board_join (by decide +kernel) s1525 s1540 s1541 s1556

theorem s1625 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1626 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1624 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s1625 s1626

theorem s1628 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1629 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1627 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s1628 s1629

theorem s1623 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s1624 s1627

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1632 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1633 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1631 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s1632 s1633

theorem s1634 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1630 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [true] :=
  chip_split (by decide +kernel) s1631 s1634

theorem s1622 : Chip ⟨false,1,0,5⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s1623 s1630

theorem s1638 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1639 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1637 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s1638 s1639

theorem s1641 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1642 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1640 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s1641 s1642

theorem s1636 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [false] :=
  chip_split (by decide +kernel) s1637 s1640

theorem s1645 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1646 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1644 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s1645 s1646

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1647 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1643 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [true] :=
  chip_split (by decide +kernel) s1644 s1647

theorem s1635 : Chip ⟨false,1,0,5⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s1636 s1643

theorem s1648 : Chip ⟨false,1,0,5⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1649 : Chip ⟨false,1,0,5⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1621 : Ticket.Board ⟨false,1,0,5⟩ 0 1 :=
  board_join (by decide +kernel) s1622 s1635 s1648 s1649

theorem s2043 : Chip ⟨false,1,0,10⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2046 : Chip ⟨false,1,0,10⟩ 2 1 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2047 : Chip ⟨false,1,0,10⟩ 2 1 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s2045 : Chip ⟨false,1,0,10⟩ 2 1 1 1 [false] :=
  chip_split (by decide +kernel) s2046 s2047

theorem s2049 : Chip ⟨false,1,0,10⟩ 2 1 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s2050 : Chip ⟨false,1,0,10⟩ 2 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s2048 : Chip ⟨false,1,0,10⟩ 2 1 1 1 [true] :=
  chip_split (by decide +kernel) s2049 s2050

theorem s2044 : Chip ⟨false,1,0,10⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s2045 s2048

theorem s2053 : Chip ⟨false,1,0,10⟩ 2 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s2054 : Chip ⟨false,1,0,10⟩ 2 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2052 : Chip ⟨false,1,0,10⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s2053 s2054

theorem s2056 : Chip ⟨false,1,0,10⟩ 2 1 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s2057 : Chip ⟨false,1,0,10⟩ 2 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s2055 : Chip ⟨false,1,0,10⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s2056 s2057

theorem s2051 : Chip ⟨false,1,0,10⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s2052 s2055

theorem s2058 : Chip ⟨false,1,0,10⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2042 : Ticket.Board ⟨false,1,0,10⟩ 2 1 :=
  board_join (by decide +kernel) s2043 s2044 s2051 s2058

theorem s2118 : Chip ⟨false,1,0,11⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2119 : Chip ⟨false,1,0,11⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2117 : Chip ⟨false,1,0,11⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s2118 s2119

theorem s2120 : Chip ⟨false,1,0,11⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2122 : Chip ⟨false,1,0,11⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2123 : Chip ⟨false,1,0,11⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2121 : Chip ⟨false,1,0,11⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s2122 s2123

theorem s2124 : Chip ⟨false,1,0,11⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2116 : Ticket.Board ⟨false,1,0,11⟩ 2 1 :=
  board_join (by decide +kernel) s2117 s2120 s2121 s2124

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1680 : Chip ⟨false,1,0,5⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1682 : Chip ⟨false,1,0,5⟩ 1 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1683 : Chip ⟨false,1,0,5⟩ 1 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1681 : Chip ⟨false,1,0,5⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s1682 s1683

theorem s1685 : Chip ⟨false,1,0,5⟩ 1 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1686 : Chip ⟨false,1,0,5⟩ 1 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1684 : Chip ⟨false,1,0,5⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s1685 s1686

theorem s1687 : Chip ⟨false,1,0,5⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1679 : Ticket.Board ⟨false,1,0,5⟩ 1 0 :=
  board_join (by decide +kernel) s1680 s1681 s1684 s1687

theorem s13244 : Column true 1 0 1039 1051 :=
  table_pass (by decide +kernel)

theorem s11667 : Chip ⟨true,1,0,6⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11668 : Chip ⟨true,1,0,6⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11669 : Chip ⟨true,1,0,6⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11670 : Chip ⟨true,1,0,6⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11666 : Ticket.Board ⟨true,1,0,6⟩ 0 1 :=
  board_join (by decide +kernel) s11667 s11668 s11669 s11670

theorem s4253 : Chip ⟨false,2,1,7⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4254 : Chip ⟨false,2,1,7⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4252 : Chip ⟨false,2,1,7⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s4253 s4254

theorem s4256 : Chip ⟨false,2,1,7⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4257 : Chip ⟨false,2,1,7⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4255 : Chip ⟨false,2,1,7⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s4256 s4257

theorem s4258 : Chip ⟨false,2,1,7⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4259 : Chip ⟨false,2,1,7⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4251 : Ticket.Board ⟨false,2,1,7⟩ 0 0 :=
  board_join (by decide +kernel) s4252 s4255 s4258 s4259

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4661 : Column false 2 1 747 769 :=
  table_pass (by decide +kernel)

theorem s12321 : Chip ⟨true,1,0,23⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12322 : Chip ⟨true,1,0,23⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12323 : Chip ⟨true,1,0,23⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12324 : Chip ⟨true,1,0,23⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12320 : Ticket.Board ⟨true,1,0,23⟩ 0 2 :=
  board_join (by decide +kernel) s12321 s12322 s12323 s12324

theorem s13222 : Column true 1 0 809 817 :=
  table_pass (by decide +kernel)

theorem s3441 : Chip ⟨false,2,0,3⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3443 : Chip ⟨false,2,0,3⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3444 : Chip ⟨false,2,0,3⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3442 : Chip ⟨false,2,0,3⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s3443 s3444

theorem s3446 : Chip ⟨false,2,0,3⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3447 : Chip ⟨false,2,0,3⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3445 : Chip ⟨false,2,0,3⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s3446 s3447

theorem s3448 : Chip ⟨false,2,0,3⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3440 : Ticket.Board ⟨false,2,0,3⟩ 2 1 :=
  board_join (by decide +kernel) s3441 s3442 s3445 s3448

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12584 : Column true 1 0 48 53 :=
  table_pass (by decide +kernel)

theorem s13939 : Column true 2 0 403 413 :=
  table_pass (by decide +kernel)

theorem s17588 : Column true 9 4 21 22 :=
  table_pass (by decide +kernel)

theorem s15861 : Column true 5 0 266 282 :=
  table_pass (by decide +kernel)

theorem s15911 : Chip ⟨true,5,1,7⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15912 : Chip ⟨true,5,1,7⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15913 : Chip ⟨true,5,1,7⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15914 : Chip ⟨true,5,1,7⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15910 : Ticket.Board ⟨true,5,1,7⟩ 2 1 :=
  board_join (by decide +kernel) s15911 s15912 s15913 s15914

theorem s4023 : Column false 2 0 371 381 :=
  table_pass (by decide +kernel)

theorem s17627 : Column true 9 4 153 162 :=
  table_pass (by decide +kernel)

theorem s16909 : Column true 7 1 198 210 :=
  table_pass (by decide +kernel)

theorem s13935 : Column true 2 0 365 373 :=
  table_pass (by decide +kernel)

theorem s17502 : Column true 9 2 159 170 :=
  table_pass (by decide +kernel)

theorem s18915 : Column true 18 5 67 83 :=
  table_pass (by decide +kernel)

theorem s18883 : Column true 18 1 71 86 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15065 : Ticket.Board ⟨true,3,1,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18593 : Column true 15 1 65 72 :=
  table_pass (by decide +kernel)

theorem s19640 : Column true 33 10 39 47 :=
  table_pass (by decide +kernel)

theorem s12514 : Ticket.Board ⟨true,1,0,38⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15852 : Column true 5 0 151 159 :=
  table_pass (by decide +kernel)

theorem s3323 : Column false 1 0 577 583 :=
  table_pass (by decide +kernel)

theorem s15056 : Ticket.Board ⟨true,3,1,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18914 : Column true 18 5 57 67 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18824 : Column true 17 5 31 35 :=
  table_pass (by decide +kernel)

theorem s16762 : Column true 7 0 34 37 :=
  table_pass (by decide +kernel)

theorem s15470 : Column true 3 1 310 316 :=
  table_pass (by decide +kernel)

theorem s16640 : Column true 6 2 79 83 :=
  table_pass (by decide +kernel)

theorem s7895 : Column false 11 0 14 15 :=
  table_pass (by decide +kernel)

theorem s16073 : Column true 5 1 82 86 :=
  table_pass (by decide +kernel)

theorem s7230 : Column false 8 1 20 23 :=
  table_pass (by decide +kernel)

theorem s17797 : Column true 10 3 49 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5373 : Column false 3 1 56 57 :=
  table_pass (by decide +kernel)

theorem s18614 : Column true 15 2 47 51 :=
  table_pass (by decide +kernel)

theorem s16066 : Column true 5 1 67 70 :=
  table_pass (by decide +kernel)

theorem s19544 : Column true 30 4 30 39 :=
  table_pass (by decide +kernel)

theorem s17276 : Column true 8 3 31 33 :=
  table_pass (by decide +kernel)

theorem s18490 : Column true 14 3 17 19 :=
  table_pass (by decide +kernel)

theorem s18469 : Column true 14 1 33 39 :=
  table_pass (by decide +kernel)

theorem s9201 : Column false 23 3 50 65 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9489 : Column false 29 12 43 55 :=
  table_pass (by decide +kernel)

theorem s16686 : Column true 6 3 121 151 :=
  table_pass (by decide +kernel)

theorem s3283 : Column false 1 0 403 407 :=
  table_pass (by decide +kernel)

theorem s3287 : Column false 1 0 418 421 :=
  table_pass (by decide +kernel)

theorem s8284 : Column false 13 2 106 119 :=
  table_pass (by decide +kernel)

theorem s17922 : Column true 11 0 23 26 :=
  table_pass (by decide +kernel)

theorem s9537 : Column false 31 4 31 42 :=
  table_pass (by decide +kernel)

theorem s2614 : Chip ⟨false,1,0,34⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2615 : Chip ⟨false,1,0,34⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2616 : Chip ⟨false,1,0,34⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2617 : Chip ⟨false,1,0,34⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2613 : Ticket.Board ⟨false,1,0,34⟩ 2 1 :=
  board_join (by decide +kernel) s2614 s2615 s2616 s2617

theorem s9369 : Column false 26 11 49 64 :=
  table_pass (by decide +kernel)

theorem s16389 : Ticket.Board ⟨true,6,1,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15465 : Column true 3 1 285 289 :=
  table_pass (by decide +kernel)

theorem s6785 : Column false 7 0 101 109 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18626 : Column true 15 3 58 76 :=
  table_pass (by decide +kernel)

theorem s8805 : Column false 17 6 71 82 :=
  table_pass (by decide +kernel)

theorem s19127 : Column true 21 7 27 31 :=
  table_pass (by decide +kernel)

theorem s9300 : Column false 25 4 30 38 :=
  table_pass (by decide +kernel)

theorem s7680 : Column false 10 0 71 83 :=
  table_pass (by decide +kernel)

theorem s5488 : Column false 3 1 338 346 :=
  table_pass (by decide +kernel)

theorem s9140 : Column false 22 3 29 37 :=
  table_pass (by decide +kernel)

theorem s8886 : Column false 18 7 45 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18520 : Column true 14 5 27 31 :=
  table_pass (by decide +kernel)

theorem s9263 : Column false 24 5 33 41 :=
  table_pass (by decide +kernel)

theorem s8374 : Column false 13 5 42 47 :=
  table_pass (by decide +kernel)

theorem s8974 : Column false 19 7 26 30 :=
  table_pass (by decide +kernel)

theorem s8964 : Column false 19 6 26 31 :=
  table_pass (by decide +kernel)

theorem s8744 : Column false 17 2 33 39 :=
  table_pass (by decide +kernel)

theorem s19022 : Column true 19 8 23 26 :=
  table_pass (by decide +kernel)

theorem s8444 : Column false 14 1 43 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9526 : Column false 30 14 37 45 :=
  table_pass (by decide +kernel)

theorem s16997 : Column true 7 2 41 42 :=
  table_pass (by decide +kernel)

theorem s5874 : Ticket.Board ⟨false,5,1,6⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8693 : Column false 16 5 27 31 :=
  table_pass (by decide +kernel)

theorem s7608 : Column false 9 4 25 26 :=
  table_pass (by decide +kernel)

theorem s13903 : Column true 2 0 185 187 :=
  table_pass (by decide +kernel)

theorem s8727 : Column false 17 1 27 31 :=
  table_pass (by decide +kernel)

theorem s4433 : Ticket.Board ⟨false,2,1,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8068 : Column false 11 4 22 23 :=
  table_pass (by decide +kernel)

theorem s15092 : Ticket.Board ⟨true,3,1,18⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16723 : Column true 7 0 14 17 :=
  table_pass (by decide +kernel)

theorem s17817 : Column true 10 4 12 15 :=
  table_pass (by decide +kernel)

theorem s6508 : Column false 6 1 75 79 :=
  table_pass (by decide +kernel)

theorem s17137 : Column true 7 3 49 50 :=
  table_pass (by decide +kernel)

theorem s7717 : Column false 10 1 59 65 :=
  table_pass (by decide +kernel)

theorem s12597 : Ticket.Board ⟨true,1,0,55⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6096 : Column false 5 1 127 132 :=
  table_pass (by decide +kernel)

theorem s9091 : Column false 21 7 26 30 :=
  table_pass (by decide +kernel)

theorem s16883 : Column true 7 1 50 53 :=
  table_pass (by decide +kernel)

theorem s6517 : Column false 6 1 119 127 :=
  table_pass (by decide +kernel)

theorem s16177 : Ticket.Board ⟨true,5,2,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15580 : Ticket.Board ⟨true,4,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6510 : Column false 6 1 83 87 :=
  table_pass (by decide +kernel)

theorem s17046 : Ticket.Board ⟨true,7,3,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8032 : Column false 11 3 26 28 :=
  table_pass (by decide +kernel)

theorem s12629 : Ticket.Board ⟨true,1,0,61⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12673 : Ticket.Board ⟨true,1,0,70⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8932 : Column false 19 3 19 22 :=
  table_pass (by decide +kernel)

theorem s8725 : Column false 17 1 22 24 :=
  table_pass (by decide +kernel)

theorem s18817 : Column true 17 4 87 92 :=
  table_pass (by decide +kernel)

theorem s15129 : Ticket.Board ⟨true,3,1,22⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6385 : Column false 6 0 197 223 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8219 : Column false 13 0 22 23 :=
  table_pass (by decide +kernel)

theorem s6883 : Column false 7 1 42 44 :=
  table_pass (by decide +kernel)

theorem s8648 : Column false 15 7 24 25 :=
  table_pass (by decide +kernel)

theorem s3258 : Column false 1 0 335 337 :=
  table_pass (by decide +kernel)

theorem s9504 : Column false 30 3 30 52 :=
  table_pass (by decide +kernel)

theorem s8915 : Column false 19 1 24 26 :=
  table_pass (by decide +kernel)

theorem s8324 : Column false 13 4 26 27 :=
  table_pass (by decide +kernel)

theorem s8741 : Column false 17 2 25 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16219 : Ticket.Board ⟨true,5,2,18⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18308 : Column true 13 2 13 14 :=
  table_pass (by decide +kernel)

theorem s9319 : Column false 25 8 59 64 :=
  table_pass (by decide +kernel)

theorem s3935 : Column false 2 0 68 71 :=
  table_pass (by decide +kernel)

theorem s2751 : Ticket.Board ⟨false,1,0,59⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5427 : Column false 3 1 122 124 :=
  table_pass (by decide +kernel)

theorem s17525 : Ticket.Board ⟨true,9,4,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6980 : Column false 7 2 19 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5112 : Ticket.Board ⟨false,3,1,18⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16721 : Ticket.Board ⟨true,7,0,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17069 : Ticket.Board ⟨true,7,3,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3828 : Ticket.Board ⟨false,2,0,37⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5133 : Ticket.Board ⟨false,3,1,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2793 : Ticket.Board ⟨false,1,0,67⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12885 : Ticket.Board ⟨true,1,0,110⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12826 : Ticket.Board ⟨true,1,0,97⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2814 : Ticket.Board ⟨false,1,0,71⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2868 : Ticket.Board ⟨false,1,0,82⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19813 : Column true 41 16 41 44 :=
  table_pass (by decide +kernel)

theorem s7188 : Ticket.Board ⟨false,8,1,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5117 : Ticket.Board ⟨false,3,1,18⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17426 : Ticket.Board ⟨true,9,2,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17181 : Ticket.Board ⟨true,8,1,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14516 : Ticket.Board ⟨true,2,1,57⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17400 : Ticket.Board ⟨true,9,2,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3972 : Column false 2 0 111 113 :=
  table_pass (by decide +kernel)

theorem s5913 : Ticket.Board ⟨false,5,1,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5990 : Ticket.Board ⟨false,5,1,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5783 : Ticket.Board ⟨false,5,0,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17197 : Ticket.Board ⟨true,8,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5964 : Ticket.Board ⟨false,5,1,16⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5630 : Ticket.Board ⟨false,4,1,23⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5984 : Ticket.Board ⟨false,5,1,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5732 : Ticket.Board ⟨false,5,0,6⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7440 : Ticket.Board ⟨false,9,2,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5724 : Ticket.Board ⟨false,5,0,6⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2459 : Ticket.Board ⟨false,1,0,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3024 : Ticket.Board ⟨false,1,0,110⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4532 : Ticket.Board ⟨false,2,1,49⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4544 : Ticket.Board ⟨false,2,1,51⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17235 : Ticket.Board ⟨true,8,3,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17733 : Ticket.Board ⟨true,10,2,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6574 : Ticket.Board ⟨false,6,2,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16156 : Ticket.Board ⟨true,5,2,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7456 : Ticket.Board ⟨false,9,2,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17780 : Ticket.Board ⟨true,10,3,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17255 : Ticket.Board ⟨true,8,3,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7660 : Ticket.Board ⟨false,10,0,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6839 : Ticket.Board ⟨false,7,1,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16030 : Ticket.Board ⟨true,5,1,30⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6747 : Ticket.Board ⟨false,7,0,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7935 : Ticket.Board ⟨false,11,1,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16580 : Ticket.Board ⟨true,6,2,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6868 : Ticket.Board ⟨false,7,1,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6278 : Ticket.Board ⟨false,5,2,30⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2683 : Ticket.Board ⟨false,1,0,42⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8385 : Ticket.Board ⟨false,13,6,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7585 : Ticket.Board ⟨false,9,4,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5332 : Ticket.Board ⟨false,3,1,49⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8021 : Ticket.Board ⟨false,11,3,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15334 : Ticket.Board ⟨true,3,1,52⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5290 : Ticket.Board ⟨false,3,1,44⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5362 : Ticket.Board ⟨false,3,1,53⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8264 : Ticket.Board ⟨false,13,2,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15574 : Ticket.Board ⟨true,4,1,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5977 : Ticket.Board ⟨false,5,1,18⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5738 : Ticket.Board ⟨false,5,0,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6210 : Ticket.Board ⟨false,5,2,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8058 : Ticket.Board ⟨false,11,4,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6621 : Ticket.Board ⟨false,6,2,27⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5324 : Ticket.Board ⟨false,3,1,48⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16042 : Ticket.Board ⟨true,5,1,31⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4677 : Ticket.Board ⟨false,3,0,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14481 : Ticket.Board ⟨true,2,1,49⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14492 : Ticket.Board ⟨true,2,1,51⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6973 : Ticket.Board ⟨false,7,2,18⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2809 : Ticket.Board ⟨false,1,0,70⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7526 : Ticket.Board ⟨false,9,4,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2871 : Ticket.Board ⟨false,1,0,82⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12858 : Ticket.Board ⟨true,1,0,106⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3863 : Ticket.Board ⟨false,2,0,47⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2969 : Ticket.Board ⟨false,1,0,101⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3906 : Ticket.Board ⟨false,2,0,61⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3142 : Ticket.Board ⟨false,1,0,142⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3792 : Column false 2 0 24 29 :=
  table_pass (by decide +kernel)

theorem s5819 : Column false 5 0 24 26 :=
  table_pass (by decide +kernel)

theorem s7583 : Column false 9 4 16 17 :=
  table_pass (by decide +kernel)

theorem s9566 : Column false 32 0 32 48 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9781 : Column false 42 3 42 37 :=
  table_pass (by decide +kernel)

theorem s9849 : Column false 45 4 45 35 :=
  table_pass (by decide +kernel)

theorem s13777 : Column true 2 0 54 55 :=
  table_pass (by decide +kernel)

theorem s15963 : Column true 5 1 17 18 :=
  table_pass (by decide +kernel)

theorem s17720 : Column true 10 2 10 11 :=
  table_pass (by decide +kernel)

theorem s19608 : Column true 32 4 32 49 :=
  table_pass (by decide +kernel)

theorem s19823 : Column true 42 5 42 38 :=
  table_pass (by decide +kernel)

theorem s19891 : Column true 45 6 45 35 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
