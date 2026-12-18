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
theorem s10771 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10772 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10770 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s10771 s10772

theorem s10774 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10775 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10773 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s10774 s10775

theorem s10769 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s10770 s10773

theorem s10778 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10779 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10777 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s10778 s10779

theorem s10780 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10776 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s10777 s10780

theorem s10768 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s10769 s10776

theorem s10784 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10785 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10783 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s10784 s10785

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10786 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10782 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s10783 s10786

theorem s10787 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10781 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [true] :=
  chip_split (by decide +kernel) s10782 s10787

theorem s10767 : Chip ⟨true,1,0,2⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s10768 s10781

theorem s10788 : Chip ⟨true,1,0,2⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s10793 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10794 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10792 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s10793 s10794

theorem s10796 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10797 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10795 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s10796 s10797

theorem s10791 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s10792 s10795

theorem s10800 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10801 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10799 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s10800 s10801

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10802 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10798 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s10799 s10802

theorem s10790 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [false] :=
  chip_split (by decide +kernel) s10791 s10798

theorem s10806 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10807 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10805 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s10806 s10807

theorem s10808 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10804 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s10805 s10808

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10809 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10803 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [true] :=
  chip_split (by decide +kernel) s10804 s10809

theorem s10789 : Chip ⟨true,1,0,2⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s10790 s10803

theorem s10810 : Chip ⟨true,1,0,2⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s10766 : Ticket.Board ⟨true,1,0,2⟩ 0 0 :=
  board_join (by decide +kernel) s10767 s10788 s10789 s10810

theorem s3515 : Chip ⟨false,2,0,5⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3518 : Chip ⟨false,2,0,5⟩ 2 0 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s3519 : Chip ⟨false,2,0,5⟩ 2 0 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3517 : Chip ⟨false,2,0,5⟩ 2 0 1 1 [false] :=
  chip_split (by decide +kernel) s3518 s3519

theorem s3521 : Chip ⟨false,2,0,5⟩ 2 0 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s3522 : Chip ⟨false,2,0,5⟩ 2 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s3520 : Chip ⟨false,2,0,5⟩ 2 0 1 1 [true] :=
  chip_split (by decide +kernel) s3521 s3522

theorem s3516 : Chip ⟨false,2,0,5⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s3517 s3520

theorem s3525 : Chip ⟨false,2,0,5⟩ 2 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s3526 : Chip ⟨false,2,0,5⟩ 2 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s3524 : Chip ⟨false,2,0,5⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s3525 s3526

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3528 : Chip ⟨false,2,0,5⟩ 2 0 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s3529 : Chip ⟨false,2,0,5⟩ 2 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s3527 : Chip ⟨false,2,0,5⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s3528 s3529

theorem s3523 : Chip ⟨false,2,0,5⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s3524 s3527

theorem s3530 : Chip ⟨false,2,0,5⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3514 : Ticket.Board ⟨false,2,0,5⟩ 2 0 :=
  board_join (by decide +kernel) s3515 s3516 s3523 s3530

theorem s13459 : Chip ⟨true,2,0,7⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13461 : Chip ⟨true,2,0,7⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13462 : Chip ⟨true,2,0,7⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13460 : Chip ⟨true,2,0,7⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s13461 s13462

theorem s13464 : Chip ⟨true,2,0,7⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13465 : Chip ⟨true,2,0,7⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13463 : Chip ⟨true,2,0,7⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s13464 s13465

theorem s13466 : Chip ⟨true,2,0,7⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13458 : Ticket.Board ⟨true,2,0,7⟩ 0 0 :=
  board_join (by decide +kernel) s13459 s13460 s13463 s13466

theorem s4154 : Chip ⟨false,2,1,3⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4156 : Chip ⟨false,2,1,3⟩ 1 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4157 : Chip ⟨false,2,1,3⟩ 1 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4155 : Chip ⟨false,2,1,3⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s4156 s4157

theorem s4159 : Chip ⟨false,2,1,3⟩ 1 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4160 : Chip ⟨false,2,1,3⟩ 1 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4158 : Chip ⟨false,2,1,3⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s4159 s4160

theorem s4161 : Chip ⟨false,2,1,3⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4153 : Ticket.Board ⟨false,2,1,3⟩ 1 2 :=
  board_join (by decide +kernel) s4154 s4155 s4158 s4161

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13250 : Column true 1 0 1117 1130 :=
  table_pass (by decide +kernel)

theorem s3569 : Chip ⟨false,2,0,7⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s3570 : Chip ⟨false,2,0,7⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s3568 : Chip ⟨false,2,0,7⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s3569 s3570

theorem s3571 : Chip ⟨false,2,0,7⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3573 : Chip ⟨false,2,0,7⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3574 : Chip ⟨false,2,0,7⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3572 : Chip ⟨false,2,0,7⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s3573 s3574

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3575 : Chip ⟨false,2,0,7⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3567 : Ticket.Board ⟨false,2,0,7⟩ 0 0 :=
  board_join (by decide +kernel) s3568 s3571 s3572 s3575

theorem s14610 : Column true 2 1 435 449 :=
  table_pass (by decide +kernel)

theorem s13208 : Column true 1 0 695 703 :=
  table_pass (by decide +kernel)

theorem s4342 : Chip ⟨false,2,1,9⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4343 : Chip ⟨false,2,1,9⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4341 : Chip ⟨false,2,1,9⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s4342 s4343

theorem s4344 : Chip ⟨false,2,1,9⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4346 : Chip ⟨false,2,1,9⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4347 : Chip ⟨false,2,1,9⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4345 : Chip ⟨false,2,1,9⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s4346 s4347

theorem s4348 : Chip ⟨false,2,1,9⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4340 : Ticket.Board ⟨false,2,1,9⟩ 2 0 :=
  board_join (by decide +kernel) s4341 s4344 s4345 s4348

theorem s1901 : Chip ⟨false,1,0,7⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1903 : Chip ⟨false,1,0,7⟩ 1 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1904 : Chip ⟨false,1,0,7⟩ 1 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1902 : Chip ⟨false,1,0,7⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s1903 s1904

theorem s1906 : Chip ⟨false,1,0,7⟩ 1 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1907 : Chip ⟨false,1,0,7⟩ 1 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1905 : Chip ⟨false,1,0,7⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s1906 s1907

theorem s1908 : Chip ⟨false,1,0,7⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1900 : Ticket.Board ⟨false,1,0,7⟩ 1 1 :=
  board_join (by decide +kernel) s1901 s1902 s1905 s1908

theorem s13027 : Column true 1 0 147 151 :=
  table_pass (by decide +kernel)

theorem s14545 : Column true 2 1 81 83 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14603 : Column true 2 1 349 357 :=
  table_pass (by decide +kernel)

theorem s16380 : Column true 6 0 73 101 :=
  table_pass (by decide +kernel)

theorem s12476 : Chip ⟨true,1,0,34⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12477 : Chip ⟨true,1,0,34⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12478 : Chip ⟨true,1,0,34⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12479 : Chip ⟨true,1,0,34⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12475 : Ticket.Board ⟨true,1,0,34⟩ 2 0 :=
  board_join (by decide +kernel) s12476 s12477 s12478 s12479

theorem s18978 : Column true 19 3 62 74 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18217 : Column true 12 3 29 61 :=
  table_pass (by decide +kernel)

theorem s19602 : Column true 31 15 40 52 :=
  table_pass (by decide +kernel)

theorem s17165 : Column true 7 3 202 217 :=
  table_pass (by decide +kernel)

theorem s13044 : Column true 1 0 181 182 :=
  table_pass (by decide +kernel)

theorem s19184 : Column true 22 5 41 55 :=
  table_pass (by decide +kernel)

theorem s18746 : Column true 16 7 51 63 :=
  table_pass (by decide +kernel)

theorem s3690 : Chip ⟨false,2,0,13⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3691 : Chip ⟨false,2,0,13⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3692 : Chip ⟨false,2,0,13⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3693 : Chip ⟨false,2,0,13⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3689 : Ticket.Board ⟨false,2,0,13⟩ 0 2 :=
  board_join (by decide +kernel) s3690 s3691 s3692 s3693

theorem s17339 : Column true 9 1 24 26 :=
  table_pass (by decide +kernel)

theorem s16676 : Column true 6 3 13 17 :=
  table_pass (by decide +kernel)

theorem s14717 : Column true 3 0 181 199 :=
  table_pass (by decide +kernel)

theorem s18448 : Column true 13 6 94 106 :=
  table_pass (by decide +kernel)

theorem s19422 : Column true 27 2 27 35 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4888 : Chip ⟨false,3,1,5⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4889 : Chip ⟨false,3,1,5⟩ 1 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4890 : Chip ⟨false,3,1,5⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4891 : Chip ⟨false,3,1,5⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4887 : Ticket.Board ⟨false,3,1,5⟩ 1 2 :=
  board_join (by decide +kernel) s4888 s4889 s4890 s4891

theorem s19323 : Column true 25 1 32 39 :=
  table_pass (by decide +kernel)

theorem s19435 : Column true 27 5 44 53 :=
  table_pass (by decide +kernel)

theorem s12492 : Ticket.Board ⟨true,1,0,35⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15381 : Column true 3 1 85 86 :=
  table_pass (by decide +kernel)

theorem s19629 : Column true 33 4 33 39 :=
  table_pass (by decide +kernel)

theorem s18600 : Column true 15 2 18 19 :=
  table_pass (by decide +kernel)

theorem s16509 : Column true 6 1 145 153 :=
  table_pass (by decide +kernel)

theorem s18740 : Column true 16 7 19 23 :=
  table_pass (by decide +kernel)

theorem s6290 : Column false 5 2 32 34 :=
  table_pass (by decide +kernel)

theorem s19143 : Column true 21 8 46 51 :=
  table_pass (by decide +kernel)

theorem s17842 : Column true 10 4 27 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18016 : Column true 11 2 45 49 :=
  table_pass (by decide +kernel)

theorem s18921 : Column true 18 7 25 29 :=
  table_pass (by decide +kernel)

theorem s16505 : Column true 6 1 113 119 :=
  table_pass (by decide +kernel)

theorem s18722 : Column true 16 3 31 37 :=
  table_pass (by decide +kernel)

theorem s19480 : Column true 28 9 28 37 :=
  table_pass (by decide +kernel)

theorem s18525 : Column true 14 5 53 63 :=
  table_pass (by decide +kernel)

theorem s19252 : Column true 23 6 34 38 :=
  table_pass (by decide +kernel)

theorem s13908 : Column true 2 0 199 203 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16058 : Column true 5 1 51 52 :=
  table_pass (by decide +kernel)

theorem s14396 : Ticket.Board ⟨true,2,1,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13914 : Column true 2 0 217 221 :=
  table_pass (by decide +kernel)

theorem s16498 : Column true 6 1 79 83 :=
  table_pass (by decide +kernel)

theorem s19013 : Column true 19 7 29 32 :=
  table_pass (by decide +kernel)

theorem s6355 : Column false 5 2 222 230 :=
  table_pass (by decide +kernel)

theorem s5715 : Column false 4 1 251 267 :=
  table_pass (by decide +kernel)

theorem s18338 : Column true 13 3 28 31 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16778 : Column true 7 0 85 89 :=
  table_pass (by decide +kernel)

theorem s8677 : Column false 16 1 63 77 :=
  table_pass (by decide +kernel)

theorem s16895 : Column true 7 1 84 89 :=
  table_pass (by decide +kernel)

theorem s15385 : Column true 3 1 90 93 :=
  table_pass (by decide +kernel)

theorem s9573 : Column false 32 7 32 50 :=
  table_pass (by decide +kernel)

theorem s9200 : Column false 23 3 41 50 :=
  table_pass (by decide +kernel)

theorem s17612 : Column true 9 4 61 63 :=
  table_pass (by decide +kernel)

theorem s8534 : Column false 15 0 31 58 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9354 : Column false 26 7 26 37 :=
  table_pass (by decide +kernel)

theorem s7248 : Column false 8 1 93 105 :=
  table_pass (by decide +kernel)

theorem s8027 : Column false 11 3 20 21 :=
  table_pass (by decide +kernel)

theorem s9264 : Column false 24 5 41 51 :=
  table_pass (by decide +kernel)

theorem s6672 : Column false 6 2 145 153 :=
  table_pass (by decide +kernel)

theorem s4612 : Column false 2 1 159 165 :=
  table_pass (by decide +kernel)

theorem s12576 : Ticket.Board ⟨true,1,0,47⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3760 : Ticket.Board ⟨false,2,0,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7175 : Column false 7 3 125 133 :=
  table_pass (by decide +kernel)

theorem s19469 : Column true 28 1 45 55 :=
  table_pass (by decide +kernel)

theorem s19696 : Column true 35 17 46 53 :=
  table_pass (by decide +kernel)

theorem s9557 : Column false 31 13 31 38 :=
  table_pass (by decide +kernel)

theorem s15446 : Column true 3 1 206 209 :=
  table_pass (by decide +kernel)

theorem s6331 : Column false 5 2 91 94 :=
  table_pass (by decide +kernel)

theorem s8967 : Column false 19 6 41 47 :=
  table_pass (by decide +kernel)

theorem s9136 : Column false 22 2 35 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8518 : Column false 14 6 65 73 :=
  table_pass (by decide +kernel)

theorem s18011 : Column true 11 2 31 33 :=
  table_pass (by decide +kernel)

theorem s7906 : Column false 11 0 42 47 :=
  table_pass (by decide +kernel)

theorem s17847 : Column true 10 4 41 45 :=
  table_pass (by decide +kernel)

theorem s12591 : Ticket.Board ⟨true,1,0,53⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7313 : Column false 8 3 59 65 :=
  table_pass (by decide +kernel)

theorem s6094 : Column false 5 1 120 124 :=
  table_pass (by decide +kernel)

theorem s7673 : Column false 10 0 23 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12638 : Ticket.Board ⟨true,1,0,62⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8465 : Column false 14 3 17 19 :=
  table_pass (by decide +kernel)

theorem s7508 : Column false 9 2 85 89 :=
  table_pass (by decide +kernel)

theorem s5030 : Ticket.Board ⟨false,3,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3788 : Ticket.Board ⟨false,2,0,23⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8577 : Column false 15 2 45 50 :=
  table_pass (by decide +kernel)

theorem s8548 : Column false 15 1 34 38 :=
  table_pass (by decide +kernel)

theorem s14519 : Column true 2 1 58 67 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18493 : Column true 14 3 25 29 :=
  table_pass (by decide +kernel)

theorem s9113 : Column false 21 9 59 77 :=
  table_pass (by decide +kernel)

theorem s17040 : Ticket.Board ⟨true,7,3,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4279 : Ticket.Board ⟨false,2,1,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18863 : Column true 17 8 30 31 :=
  table_pass (by decide +kernel)

theorem s8821 : Column false 17 8 21 22 :=
  table_pass (by decide +kernel)

theorem s7395 : Column false 9 1 63 67 :=
  table_pass (by decide +kernel)

theorem s18521 : Column true 14 5 31 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8714 : Column false 17 0 17 22 :=
  table_pass (by decide +kernel)

theorem s2260 : Ticket.Board ⟨false,1,0,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5409 : Column false 3 1 96 97 :=
  table_pass (by decide +kernel)

theorem s17786 : Column true 10 3 12 17 :=
  table_pass (by decide +kernel)

theorem s9419 : Column false 27 11 56 62 :=
  table_pass (by decide +kernel)

theorem s8542 : Column false 15 1 22 24 :=
  table_pass (by decide +kernel)

theorem s19769 : Column true 39 13 39 44 :=
  table_pass (by decide +kernel)

theorem s8905 : Column false 19 0 19 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13751 : Ticket.Board ⟨true,2,0,43⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8271 : Column false 13 2 26 27 :=
  table_pass (by decide +kernel)

theorem s13746 : Ticket.Board ⟨true,2,0,43⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5139 : Ticket.Board ⟨false,3,1,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5747 : Ticket.Board ⟨false,5,0,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17389 : Ticket.Board ⟨true,9,2,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16924 : Ticket.Board ⟨true,7,2,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7625 : Column false 9 4 50 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8569 : Column false 15 2 26 27 :=
  table_pass (by decide +kernel)

theorem s6889 : Column false 7 1 54 56 :=
  table_pass (by decide +kernel)

theorem s9514 : Column false 30 8 49 54 :=
  table_pass (by decide +kernel)

theorem s15971 : Ticket.Board ⟨true,5,1,18⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6127 : Ticket.Board ⟨false,5,2,5⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7522 : Ticket.Board ⟨false,9,4,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7624 : Column false 9 4 47 50 :=
  table_pass (by decide +kernel)

theorem s16210 : Ticket.Board ⟨true,5,2,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17380 : Ticket.Board ⟨true,9,2,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13660 : Ticket.Board ⟨true,2,0,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6560 : Ticket.Board ⟨false,6,2,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13796 : Ticket.Board ⟨true,2,0,59⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15958 : Ticket.Board ⟨true,5,1,16⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12449 : Ticket.Board ⟨true,1,0,33⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15775 : Ticket.Board ⟨true,5,0,22⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2907 : Ticket.Board ⟨false,1,0,86⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7415 : Ticket.Board ⟨false,9,2,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14506 : Ticket.Board ⟨true,2,1,55⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15747 : Ticket.Board ⟨true,5,0,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17415 : Ticket.Board ⟨true,9,2,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5970 : Ticket.Board ⟨false,5,1,16⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19077 : Column true 21 0 65 74 :=
  table_pass (by decide +kernel)

theorem s14678 : Ticket.Board ⟨true,3,0,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15239 : Ticket.Board ⟨true,3,1,38⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5980 : Ticket.Board ⟨false,5,1,18⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12951 : Ticket.Board ⟨true,1,0,127⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16436 : Ticket.Board ⟨true,6,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15199 : Ticket.Board ⟨true,3,1,32⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18271 : Column true 13 0 21 22 :=
  table_pass (by decide +kernel)

theorem s5158 : Ticket.Board ⟨false,3,1,24⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12396 : Ticket.Board ⟨true,1,0,29⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6834 : Ticket.Board ⟨false,7,1,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6921 : Ticket.Board ⟨false,7,2,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9161 : Column false 22 7 69 73 :=
  table_pass (by decide +kernel)

theorem s9391 : Column false 27 4 55 58 :=
  table_pass (by decide +kernel)

theorem s7559 : Ticket.Board ⟨false,9,4,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17111 : Ticket.Board ⟨true,7,3,22⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15360 : Ticket.Board ⟨true,3,1,57⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17076 : Ticket.Board ⟨true,7,3,16⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15809 : Ticket.Board ⟨true,5,0,29⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4547 : Ticket.Board ⟨false,2,1,55⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5207 : Ticket.Board ⟨false,3,1,30⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3040 : Ticket.Board ⟨false,1,0,115⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15758 : Ticket.Board ⟨true,5,0,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3062 : Ticket.Board ⟨false,1,0,119⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16362 : Ticket.Board ⟨true,6,0,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5221 : Ticket.Board ⟨false,3,1,32⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17539 : Ticket.Board ⟨true,9,4,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7211 : Ticket.Board ⟨false,8,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8059 : Ticket.Board ⟨false,11,4,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7924 : Ticket.Board ⟨false,11,1,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6613 : Ticket.Board ⟨false,6,2,25⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16283 : Ticket.Board ⟨true,5,2,31⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6596 : Ticket.Board ⟨false,6,2,23⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7138 : Ticket.Board ⟨false,7,3,25⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7466 : Ticket.Board ⟨false,9,2,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19217 : Column true 22 11 75 76 :=
  table_pass (by decide +kernel)

theorem s7226 : Ticket.Board ⟨false,8,1,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s19774 : Column true 39 18 39 48 :=
  table_pass (by decide +kernel)

theorem s19249 : Column true 23 5 66 68 :=
  table_pass (by decide +kernel)

theorem s16958 : Ticket.Board ⟨true,7,2,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8343 : Ticket.Board ⟨false,13,5,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15293 : Ticket.Board ⟨true,3,1,46⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15345 : Ticket.Board ⟨true,3,1,53⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9723 : Column false 39 7 39 41 :=
  table_pass (by decide +kernel)

theorem s12588 : Ticket.Board ⟨true,1,0,53⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8356 : Ticket.Board ⟨false,13,5,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17994 : Ticket.Board ⟨true,11,2,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7700 : Ticket.Board ⟨false,10,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5749 : Ticket.Board ⟨false,5,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s19736 : Column true 38 0 38 41 :=
  table_pass (by decide +kernel)

theorem s4689 : Ticket.Board ⟨false,3,0,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12780 : Ticket.Board ⟨true,1,0,89⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2851 : Ticket.Board ⟨false,1,0,77⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2894 : Ticket.Board ⟨false,1,0,85⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6733 : Ticket.Board ⟨false,7,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12985 : Ticket.Board ⟨true,1,0,133⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6745 : Ticket.Board ⟨false,7,0,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3049 : Column false 1 0 116 118 :=
  table_pass (by decide +kernel)

theorem s5578 : Column false 4 1 10 11 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7219 : Column false 8 1 16 19 :=
  table_pass (by decide +kernel)

theorem s9376 : Column false 27 0 27 57 :=
  table_pass (by decide +kernel)

theorem s9761 : Column false 41 4 41 38 :=
  table_pass (by decide +kernel)

theorem s9836 : Column false 44 14 44 40 :=
  table_pass (by decide +kernel)

theorem s13457 : Column true 2 0 6 7 :=
  table_pass (by decide +kernel)

theorem s15612 : Column true 4 1 22 23 :=
  table_pass (by decide +kernel)

theorem s17299 : Column true 9 0 9 171 :=
  table_pass (by decide +kernel)

theorem s19437 : Column true 27 6 27 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19803 : Column true 41 6 41 39 :=
  table_pass (by decide +kernel)

theorem s19878 : Column true 44 16 44 41 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
