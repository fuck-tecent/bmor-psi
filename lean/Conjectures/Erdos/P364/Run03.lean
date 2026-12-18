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
theorem s565 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s566 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s564 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s565 s566

theorem s568 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s569 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s567 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s568 s569

theorem s563 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s564 s567

theorem s572 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s573 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s571 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s572 s573

theorem s575 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s576 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s574 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s575 s576

theorem s570 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s571 s574

theorem s562 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s563 s570

theorem s580 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s581 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s579 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s580 s581

theorem s583 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s584 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s582 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s583 s584

theorem s578 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s579 s582

theorem s587 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s588 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s586 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s587 s588

theorem s590 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s591 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s589 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true,true,false] :=
  chip_split (by decide +kernel) s590 s591

theorem s585 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s586 s589

theorem s577 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s578 s585

theorem s561 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false] :=
  chip_split (by decide +kernel) s562 s577

theorem s596 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s597 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s595 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s596 s597

theorem s599 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s600 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s598 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s599 s600

theorem s594 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s595 s598

theorem s603 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s604 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s602 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s603 s604

theorem s606 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s607 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s605 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true,false,true] :=
  chip_split (by decide +kernel) s606 s607

theorem s601 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s602 s605

theorem s593 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s594 s601

theorem s611 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s612 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s610 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,false,true,true] :=
  chip_split (by decide +kernel) s611 s612

theorem s613 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s609 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [false,true,true] :=
  chip_split (by decide +kernel) s610 s613

theorem s614 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s608 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true,true] :=
  chip_split (by decide +kernel) s609 s614

theorem s592 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [true] :=
  chip_split (by decide +kernel) s593 s608

theorem s560 : Chip ⟨false,1,0,1⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s561 s592

theorem s615 : Chip ⟨false,1,0,1⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s621 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s622 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s620 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s621 s622

theorem s624 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s625 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s623 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s624 s625

theorem s619 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s620 s623

theorem s628 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s629 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s627 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s628 s629

theorem s631 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s632 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s630 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s631 s632

theorem s626 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s627 s630

theorem s618 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s619 s626

theorem s636 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s637 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s635 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s636 s637

theorem s639 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s640 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s638 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s639 s640

theorem s634 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s635 s638

theorem s643 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s644 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s642 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s643 s644

theorem s646 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s647 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s645 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true,true,false] :=
  chip_split (by decide +kernel) s646 s647

theorem s641 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s642 s645

theorem s633 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s634 s641

theorem s617 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s618 s633

theorem s652 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s653 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s651 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s652 s653

theorem s655 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s656 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s654 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s655 s656

theorem s650 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s651 s654

theorem s659 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s660 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s658 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s659 s660

theorem s662 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s663 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s661 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true,false,true] :=
  chip_split (by decide +kernel) s662 s663

theorem s657 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s658 s661

theorem s649 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s650 s657

theorem s667 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s668 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s666 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,false,true,true] :=
  chip_split (by decide +kernel) s667 s668

theorem s669 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s665 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s666 s669

theorem s670 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s664 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true,true] :=
  chip_split (by decide +kernel) s665 s670

theorem s648 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s649 s664

theorem s616 : Chip ⟨false,1,0,1⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s617 s648

theorem s671 : Chip ⟨false,1,0,1⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s559 : Ticket.Board ⟨false,1,0,1⟩ 2 0 :=
  board_join (by decide +kernel) s560 s615 s616 s671

theorem s14957 : Chip ⟨true,3,1,8⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14958 : Chip ⟨true,3,1,8⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14959 : Chip ⟨true,3,1,8⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14960 : Chip ⟨true,3,1,8⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14956 : Ticket.Board ⟨true,3,1,8⟩ 0 2 :=
  board_join (by decide +kernel) s14957 s14958 s14959 s14960

theorem s13032 : Column true 1 0 158 159 :=
  table_pass (by decide +kernel)

theorem s14544 : Column true 2 1 79 81 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14595 : Column true 2 1 273 281 :=
  table_pass (by decide +kernel)

theorem s13187 : Column true 1 0 562 566 :=
  table_pass (by decide +kernel)

theorem s15579 : Column true 4 1 12 15 :=
  table_pass (by decide +kernel)

theorem s13053 : Column true 1 0 194 195 :=
  table_pass (by decide +kernel)

theorem s13084 : Column true 1 0 241 247 :=
  table_pass (by decide +kernel)

theorem s15492 : Column true 3 1 469 480 :=
  table_pass (by decide +kernel)

theorem s19200 : Column true 22 8 57 73 :=
  table_pass (by decide +kernel)

theorem s18705 : Column true 15 7 93 104 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19556 : Column true 30 10 41 55 :=
  table_pass (by decide +kernel)

theorem s19424 : Column true 27 2 42 50 :=
  table_pass (by decide +kernel)

theorem s18348 : Column true 13 3 79 87 :=
  table_pass (by decide +kernel)

theorem s16205 : Column true 5 2 14 15 :=
  table_pass (by decide +kernel)

theorem s15488 : Column true 3 1 434 445 :=
  table_pass (by decide +kernel)

theorem s19006 : Column true 19 6 50 59 :=
  table_pass (by decide +kernel)

theorem s18828 : Column true 17 5 52 63 :=
  table_pass (by decide +kernel)

theorem s19202 : Column true 22 9 31 39 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19643 : Column true 33 11 40 50 :=
  table_pass (by decide +kernel)

theorem s19183 : Column true 22 5 29 41 :=
  table_pass (by decide +kernel)

theorem s16340 : Column true 5 2 127 131 :=
  table_pass (by decide +kernel)

theorem s19144 : Column true 21 8 51 58 :=
  table_pass (by decide +kernel)

theorem s17620 : Column true 9 4 98 105 :=
  table_pass (by decide +kernel)

theorem s19229 : Column true 23 2 31 39 :=
  table_pass (by decide +kernel)

theorem s17892 : Column true 10 5 69 81 :=
  table_pass (by decide +kernel)

theorem s6639 : Column false 6 2 30 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17764 : Column true 10 2 47 53 :=
  table_pass (by decide +kernel)

theorem s17886 : Column true 10 5 31 37 :=
  table_pass (by decide +kernel)

theorem s19243 : Column true 23 4 57 68 :=
  table_pass (by decide +kernel)

theorem s13927 : Column true 2 0 295 301 :=
  table_pass (by decide +kernel)

theorem s16061 : Column true 5 1 55 60 :=
  table_pass (by decide +kernel)

theorem s9086 : Column false 21 6 21 38 :=
  table_pass (by decide +kernel)

theorem s13169 : Column true 1 0 479 482 :=
  table_pass (by decide +kernel)

theorem s17363 : Column true 9 1 72 76 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8253 : Column false 13 1 104 118 :=
  table_pass (by decide +kernel)

theorem s19291 : Column true 24 1 24 31 :=
  table_pass (by decide +kernel)

theorem s18864 : Column true 17 8 31 34 :=
  table_pass (by decide +kernel)

theorem s19141 : Column true 21 8 37 41 :=
  table_pass (by decide +kernel)

theorem s7723 : Column false 10 1 117 133 :=
  table_pass (by decide +kernel)

theorem s3982 : Column false 2 0 139 143 :=
  table_pass (by decide +kernel)

theorem s12539 : Ticket.Board ⟨true,1,0,41⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18937 : Column true 18 8 45 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19051 : Column true 20 3 29 35 :=
  table_pass (by decide +kernel)

theorem s4381 : Chip ⟨false,2,1,15⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4382 : Chip ⟨false,2,1,15⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4383 : Chip ⟨false,2,1,15⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4384 : Chip ⟨false,2,1,15⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4380 : Ticket.Board ⟨false,2,1,15⟩ 0 0 :=
  board_join (by decide +kernel) s4381 s4382 s4383 s4384

theorem s14696 : Column true 3 0 26 29 :=
  table_pass (by decide +kernel)

theorem s9212 : Column false 23 5 49 60 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19211 : Column true 22 10 63 75 :=
  table_pass (by decide +kernel)

theorem s16781 : Column true 7 0 106 110 :=
  table_pass (by decide +kernel)

theorem s9506 : Column false 30 4 39 52 :=
  table_pass (by decide +kernel)

theorem s7809 : Column false 10 3 107 121 :=
  table_pass (by decide +kernel)

theorem s8421 : Column false 13 6 79 87 :=
  table_pass (by decide +kernel)

theorem s9223 : Column false 23 7 37 46 :=
  table_pass (by decide +kernel)

theorem s2557 : Ticket.Board ⟨false,1,0,31⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19663 : Column true 34 7 34 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9299 : Column false 25 4 25 30 :=
  table_pass (by decide +kernel)

theorem s6339 : Column false 5 2 118 123 :=
  table_pass (by decide +kernel)

theorem s19103 : Column true 21 4 27 30 :=
  table_pass (by decide +kernel)

theorem s6345 : Column false 5 2 147 153 :=
  table_pass (by decide +kernel)

theorem s5391 : Column false 3 1 68 69 :=
  table_pass (by decide +kernel)

theorem s9280 : Column false 24 11 45 55 :=
  table_pass (by decide +kernel)

theorem s3974 : Column false 2 0 115 119 :=
  table_pass (by decide +kernel)

theorem s9351 : Column false 26 6 26 37 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2106 : Ticket.Board ⟨false,1,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8414 : Column false 13 6 38 42 :=
  table_pass (by decide +kernel)

theorem s18257 : Column true 12 5 53 57 :=
  table_pass (by decide +kernel)

theorem s7404 : Column false 9 1 100 106 :=
  table_pass (by decide +kernel)

theorem s17871 : Column true 10 5 12 17 :=
  table_pass (by decide +kernel)

theorem s18970 : Column true 19 3 19 22 :=
  table_pass (by decide +kernel)

theorem s6698 : Column false 6 3 29 37 :=
  table_pass (by decide +kernel)

theorem s8572 : Column false 15 2 30 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8037 : Column false 11 3 38 41 :=
  table_pass (by decide +kernel)

theorem s18508 : Column true 14 4 33 37 :=
  table_pass (by decide +kernel)

theorem s16074 : Column true 5 1 86 88 :=
  table_pass (by decide +kernel)

theorem s6100 : Column false 5 1 147 151 :=
  table_pass (by decide +kernel)

theorem s8870 : Column false 18 5 23 29 :=
  table_pass (by decide +kernel)

theorem s8709 : Column false 16 7 51 59 :=
  table_pass (by decide +kernel)

theorem s16631 : Column true 6 2 61 63 :=
  table_pass (by decide +kernel)

theorem s5878 : Ticket.Board ⟨false,5,1,6⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7015 : Column false 7 2 49 51 :=
  table_pass (by decide +kernel)

theorem s16808 : Ticket.Board ⟨true,7,1,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17710 : Column true 10 1 47 51 :=
  table_pass (by decide +kernel)

theorem s17889 : Column true 10 5 47 51 :=
  table_pass (by decide +kernel)

theorem s9321 : Column false 25 9 31 35 :=
  table_pass (by decide +kernel)

theorem s13913 : Column true 2 0 215 217 :=
  table_pass (by decide +kernel)

theorem s4602 : Column false 2 1 127 129 :=
  table_pass (by decide +kernel)

theorem s6767 : Column false 7 0 31 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9167 : Column false 22 9 22 31 :=
  table_pass (by decide +kernel)

theorem s7805 : Column false 10 3 65 71 :=
  table_pass (by decide +kernel)

theorem s8916 : Column false 19 1 26 32 :=
  table_pass (by decide +kernel)

theorem s17042 : Ticket.Board ⟨true,7,3,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8862 : Column false 18 4 31 43 :=
  table_pass (by decide +kernel)

theorem s4738 : Column false 3 0 47 55 :=
  table_pass (by decide +kernel)

theorem s7984 : Column false 11 2 27 30 :=
  table_pass (by decide +kernel)

theorem s14541 : Column true 2 1 70 73 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6649 : Column false 6 2 53 55 :=
  table_pass (by decide +kernel)

theorem s15739 : Ticket.Board ⟨true,5,0,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17795 : Column true 10 3 41 43 :=
  table_pass (by decide +kernel)

theorem s2714 : Ticket.Board ⟨false,1,0,47⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s19723 : Column true 37 7 37 43 :=
  table_pass (by decide +kernel)

theorem s14546 : Column true 2 1 83 87 :=
  table_pass (by decide +kernel)

theorem s18989 : Column true 19 4 77 82 :=
  table_pass (by decide +kernel)

theorem s2747 : Ticket.Board ⟨false,1,0,58⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2740 : Ticket.Board ⟨false,1,0,58⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15133 : Ticket.Board ⟨true,3,1,24⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5418 : Column false 3 1 108 109 :=
  table_pass (by decide +kernel)

theorem s5429 : Column false 3 1 125 126 :=
  table_pass (by decide +kernel)

theorem s6814 : Ticket.Board ⟨false,7,1,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12724 : Ticket.Board ⟨true,1,0,79⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8121 : Column false 11 5 36 37 :=
  table_pass (by decide +kernel)

theorem s7383 : Column false 9 1 38 40 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5949 : Ticket.Board ⟨false,5,1,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14460 : Ticket.Board ⟨true,2,1,43⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8441 : Column false 14 1 27 31 :=
  table_pass (by decide +kernel)

theorem s6201 : Ticket.Board ⟨false,5,2,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12779 : Ticket.Board ⟨true,1,0,89⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2389 : Ticket.Board ⟨false,1,0,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2782 : Ticket.Board ⟨false,1,0,65⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16250 : Ticket.Board ⟨true,5,2,22⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16211 : Ticket.Board ⟨true,5,2,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17381 : Ticket.Board ⟨true,9,2,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13661 : Ticket.Board ⟨true,2,0,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9099 : Column false 21 8 21 22 :=
  table_pass (by decide +kernel)

theorem s13797 : Ticket.Board ⟨true,2,0,59⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16449 : Ticket.Board ⟨true,6,1,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s19641 : Column true 33 10 47 50 :=
  table_pass (by decide +kernel)

theorem s15228 : Ticket.Board ⟨true,3,1,37⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2905 : Ticket.Board ⟨false,1,0,86⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6721 : Ticket.Board ⟨false,7,0,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14504 : Ticket.Board ⟨true,2,1,55⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7265 : Ticket.Board ⟨false,8,3,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15937 : Ticket.Board ⟨true,5,1,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7254 : Column false 8 1 187 193 :=
  table_pass (by decide +kernel)

theorem s5618 : Ticket.Board ⟨false,4,1,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17072 : Ticket.Board ⟨true,7,3,16⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12522 : Ticket.Board ⟨true,1,0,39⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17961 : Ticket.Board ⟨true,11,1,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16278 : Ticket.Board ⟨true,5,2,30⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15187 : Ticket.Board ⟨true,3,1,30⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12549 : Ticket.Board ⟨true,1,0,42⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18420 : Ticket.Board ⟨true,13,6,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18290 : Column true 13 1 19 20 :=
  table_pass (by decide +kernel)

theorem s18089 : Ticket.Board ⟨true,11,4,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7274 : Ticket.Board ⟨false,8,3,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6568 : Ticket.Board ⟨false,6,2,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17904 : Ticket.Board ⟨true,11,0,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15814 : Ticket.Board ⟨true,5,0,29⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7051 : Ticket.Board ⟨false,7,3,8⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s18416 : Ticket.Board ⟨true,13,6,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12473 : Ticket.Board ⟨true,1,0,34⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2998 : Ticket.Board ⟨false,1,0,107⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8407 : Column false 13 6 21 23 :=
  table_pass (by decide +kernel)

theorem s17412 : Ticket.Board ⟨true,9,2,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3101 : Ticket.Board ⟨false,1,0,130⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17810 : Ticket.Board ⟨true,10,4,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8103 : Ticket.Board ⟨false,11,5,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6741 : Ticket.Board ⟨false,7,0,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15096 : Ticket.Board ⟨true,3,1,18⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6220 : Ticket.Board ⟨false,5,2,18⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3144 : Ticket.Board ⟨false,1,0,142⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5269 : Ticket.Board ⟨false,3,1,40⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8449 : Column false 14 1 105 110 :=
  table_pass (by decide +kernel)

theorem s3105 : Ticket.Board ⟨false,1,0,131⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6457 : Ticket.Board ⟨false,6,1,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17696 : Ticket.Board ⟨true,10,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16969 : Ticket.Board ⟨true,7,2,18⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15230 : Ticket.Board ⟨true,3,1,37⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5241 : Ticket.Board ⟨false,3,1,36⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15324 : Ticket.Board ⟨true,3,1,50⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16033 : Ticket.Board ⟨true,5,1,30⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6988 : Ticket.Board ⟨false,7,2,23⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6261 : Ticket.Board ⟨false,5,2,27⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13615 : Ticket.Board ⟨true,2,0,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5616 : Ticket.Board ⟨false,4,1,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8346 : Ticket.Board ⟨false,13,5,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6953 : Ticket.Board ⟨false,7,2,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8311 : Ticket.Board ⟨false,13,4,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6019 : Ticket.Board ⟨false,5,1,27⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8355 : Ticket.Board ⟨false,13,5,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16851 : Ticket.Board ⟨true,7,1,20⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6042 : Ticket.Board ⟨false,5,1,30⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5748 : Ticket.Board ⟨false,5,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2755 : Ticket.Board ⟨false,1,0,59⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7113 : Ticket.Board ⟨false,7,3,20⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15969 : Ticket.Board ⟨true,5,1,18⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6724 : Ticket.Board ⟨false,7,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7872 : Ticket.Board ⟨false,10,5,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4720 : Ticket.Board ⟨false,3,0,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13010 : Ticket.Board ⟨true,1,0,142⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5823 : Ticket.Board ⟨false,5,0,26⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2728 : Column false 1 0 54 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5184 : Column false 3 1 27 28 :=
  table_pass (by decide +kernel)

theorem s6916 : Column false 7 2 7 9 :=
  table_pass (by decide +kernel)

theorem s9037 : Column false 20 10 20 82 :=
  table_pass (by decide +kernel)

theorem s9746 : Column false 40 10 40 41 :=
  table_pass (by decide +kernel)

theorem s9825 : Column false 44 3 44 36 :=
  table_pass (by decide +kernel)

theorem s12734 : Column true 1 0 80 82 :=
  table_pass (by decide +kernel)

theorem s15216 : Column true 3 1 35 36 :=
  table_pass (by decide +kernel)

theorem s17050 : Column true 7 3 11 13 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19295 : Column true 24 2 24 65 :=
  table_pass (by decide +kernel)

theorem s19788 : Column true 40 12 40 42 :=
  table_pass (by decide +kernel)

theorem s19867 : Column true 44 5 44 36 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
