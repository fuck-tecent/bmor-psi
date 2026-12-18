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
theorem s11577 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11578 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11576 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s11577 s11578

theorem s11580 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11581 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11579 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s11580 s11581

theorem s11575 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [false] :=
  chip_split (by decide +kernel) s11576 s11579

theorem s11584 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11585 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11583 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s11584 s11585

theorem s11586 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11582 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [true] :=
  chip_split (by decide +kernel) s11583 s11586

theorem s11574 : Chip ⟨true,1,0,5⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s11575 s11582

theorem s11587 : Chip ⟨true,1,0,5⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11591 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11592 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11590 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s11591 s11592

theorem s11594 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11595 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11593 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s11594 s11595

theorem s11589 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s11590 s11593

theorem s11598 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11599 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11597 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s11598 s11599

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11600 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11596 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s11597 s11600

theorem s11588 : Chip ⟨true,1,0,5⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s11589 s11596

theorem s11601 : Chip ⟨true,1,0,5⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11573 : Ticket.Board ⟨true,1,0,5⟩ 2 0 :=
  board_join (by decide +kernel) s11574 s11587 s11588 s11601

theorem s11710 : Chip ⟨true,1,0,7⟩ 0 0 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11711 : Chip ⟨true,1,0,7⟩ 0 0 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11709 : Chip ⟨true,1,0,7⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s11710 s11711

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11713 : Chip ⟨true,1,0,7⟩ 0 0 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11714 : Chip ⟨true,1,0,7⟩ 0 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11712 : Chip ⟨true,1,0,7⟩ 0 0 1 2 [true] :=
  chip_split (by decide +kernel) s11713 s11714

theorem s11708 : Chip ⟨true,1,0,7⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s11709 s11712

theorem s11717 : Chip ⟨true,1,0,7⟩ 0 0 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11718 : Chip ⟨true,1,0,7⟩ 0 0 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11716 : Chip ⟨true,1,0,7⟩ 0 0 1 1 [false] :=
  chip_split (by decide +kernel) s11717 s11718

theorem s11720 : Chip ⟨true,1,0,7⟩ 0 0 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11721 : Chip ⟨true,1,0,7⟩ 0 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11719 : Chip ⟨true,1,0,7⟩ 0 0 1 1 [true] :=
  chip_split (by decide +kernel) s11720 s11721

theorem s11715 : Chip ⟨true,1,0,7⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s11716 s11719

theorem s11722 : Chip ⟨true,1,0,7⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11723 : Chip ⟨true,1,0,7⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11707 : Ticket.Board ⟨true,1,0,7⟩ 0 0 :=
  board_join (by decide +kernel) s11708 s11715 s11722 s11723

theorem s14767 : Chip ⟨true,3,1,4⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14768 : Chip ⟨true,3,1,4⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14766 : Chip ⟨true,3,1,4⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s14767 s14768

theorem s14769 : Chip ⟨true,3,1,4⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14771 : Chip ⟨true,3,1,4⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14772 : Chip ⟨true,3,1,4⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14770 : Chip ⟨true,3,1,4⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s14771 s14772

theorem s14773 : Chip ⟨true,3,1,4⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14765 : Ticket.Board ⟨true,3,1,4⟩ 2 0 :=
  board_join (by decide +kernel) s14766 s14769 s14770 s14773

theorem s3463 : Chip ⟨false,2,0,5⟩ 0 0 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3464 : Chip ⟨false,2,0,5⟩ 0 0 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s3462 : Chip ⟨false,2,0,5⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s3463 s3464

theorem s3465 : Chip ⟨false,2,0,5⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s3461 : Chip ⟨false,2,0,5⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s3462 s3465

theorem s3466 : Chip ⟨false,2,0,5⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3469 : Chip ⟨false,2,0,5⟩ 0 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s3470 : Chip ⟨false,2,0,5⟩ 0 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s3468 : Chip ⟨false,2,0,5⟩ 0 0 2 1 [false] :=
  chip_split (by decide +kernel) s3469 s3470

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3471 : Chip ⟨false,2,0,5⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3467 : Chip ⟨false,2,0,5⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s3468 s3471

theorem s3472 : Chip ⟨false,2,0,5⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3460 : Ticket.Board ⟨false,2,0,5⟩ 0 0 :=
  board_join (by decide +kernel) s3461 s3466 s3467 s3472

theorem s14262 : Chip ⟨true,2,1,9⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14264 : Chip ⟨true,2,1,9⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14265 : Chip ⟨true,2,1,9⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14263 : Chip ⟨true,2,1,9⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s14264 s14265

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14267 : Chip ⟨true,2,1,9⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14268 : Chip ⟨true,2,1,9⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14266 : Chip ⟨true,2,1,9⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s14267 s14268

theorem s14269 : Chip ⟨true,2,1,9⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14261 : Ticket.Board ⟨true,2,1,9⟩ 0 0 :=
  board_join (by decide +kernel) s14262 s14263 s14266 s14269

theorem s13266 : Column true 1 0 1346 1361 :=
  table_pass (by decide +kernel)

theorem s13278 : Column true 1 0 1522 1536 :=
  table_pass (by decide +kernel)

theorem s4042 : Column false 2 0 667 687 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3409 : Column false 1 0 1493 1507 :=
  table_pass (by decide +kernel)

theorem s15004 : Chip ⟨true,3,1,9⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15005 : Chip ⟨true,3,1,9⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15006 : Chip ⟨true,3,1,9⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15007 : Chip ⟨true,3,1,9⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15003 : Ticket.Board ⟨true,3,1,9⟩ 2 1 :=
  board_join (by decide +kernel) s15004 s15005 s15006 s15007

theorem s4939 : Chip ⟨false,3,1,6⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4941 : Chip ⟨false,3,1,6⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4942 : Chip ⟨false,3,1,6⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4940 : Chip ⟨false,3,1,6⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s4941 s4942

theorem s4944 : Chip ⟨false,3,1,6⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4945 : Chip ⟨false,3,1,6⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4943 : Chip ⟨false,3,1,6⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s4944 s4945

theorem s4946 : Chip ⟨false,3,1,6⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4938 : Ticket.Board ⟨false,3,1,6⟩ 0 2 :=
  board_join (by decide +kernel) s4939 s4940 s4943 s4946

theorem s17201 : Column true 8 1 16 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17334 : Column true 9 1 18 19 :=
  table_pass (by decide +kernel)

theorem s1800 : Chip ⟨false,1,0,6⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1801 : Chip ⟨false,1,0,6⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1802 : Chip ⟨false,1,0,6⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1803 : Chip ⟨false,1,0,6⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1799 : Ticket.Board ⟨false,1,0,6⟩ 0 1 :=
  board_join (by decide +kernel) s1800 s1801 s1802 s1803

theorem s14409 : Column true 2 1 28 31 :=
  table_pass (by decide +kernel)

theorem s15876 : Chip ⟨true,5,1,6⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15877 : Chip ⟨true,5,1,6⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15878 : Chip ⟨true,5,1,6⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15879 : Chip ⟨true,5,1,6⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15875 : Ticket.Board ⟨true,5,1,6⟩ 0 2 :=
  board_join (by decide +kernel) s15876 s15877 s15878 s15879

theorem s16907 : Column true 7 1 174 186 :=
  table_pass (by decide +kernel)

theorem s19521 : Column true 29 10 43 55 :=
  table_pass (by decide +kernel)

theorem s19324 : Column true 25 1 39 50 :=
  table_pass (by decide +kernel)

theorem s19246 : Column true 23 5 36 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13104 : Column true 1 0 290 293 :=
  table_pass (by decide +kernel)

theorem s18857 : Column true 17 7 79 91 :=
  table_pass (by decide +kernel)

theorem s2497 : Chip ⟨false,1,0,26⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2498 : Chip ⟨false,1,0,26⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2499 : Chip ⟨false,1,0,26⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2500 : Chip ⟨false,1,0,26⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2496 : Ticket.Board ⟨false,1,0,26⟩ 2 0 :=
  board_join (by decide +kernel) s2497 s2498 s2499 s2500

theorem s17204 : Column true 8 1 25 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19617 : Column true 32 13 32 49 :=
  table_pass (by decide +kernel)

theorem s14554 : Column true 2 1 103 105 :=
  table_pass (by decide +kernel)

theorem s19393 : Column true 26 7 26 37 :=
  table_pass (by decide +kernel)

theorem s13055 : Column true 1 0 197 199 :=
  table_pass (by decide +kernel)

theorem s19499 : Column true 29 3 29 38 :=
  table_pass (by decide +kernel)

theorem s18216 : Column true 12 3 12 29 :=
  table_pass (by decide +kernel)

theorem s18402 : Column true 13 5 54 60 :=
  table_pass (by decide +kernel)

theorem s13657 : Ticket.Board ⟨true,2,0,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18020 : Column true 11 2 61 69 :=
  table_pass (by decide +kernel)

theorem s17964 : Column true 11 1 18 20 :=
  table_pass (by decide +kernel)

theorem s18747 : Column true 16 7 63 75 :=
  table_pass (by decide +kernel)

theorem s19362 : Column true 25 11 25 32 :=
  table_pass (by decide +kernel)

theorem s3292 : Column false 1 0 437 442 :=
  table_pass (by decide +kernel)

theorem s18631 : Column true 15 4 18 19 :=
  table_pass (by decide +kernel)

theorem s19449 : Column true 27 10 27 31 :=
  table_pass (by decide +kernel)

theorem s12502 : Ticket.Board ⟨true,1,0,37⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16481 : Column true 6 1 37 39 :=
  table_pass (by decide +kernel)

theorem s14579 : Column true 2 1 177 183 :=
  table_pass (by decide +kernel)

theorem s18980 : Column true 19 4 19 23 :=
  table_pass (by decide +kernel)

theorem s15435 : Column true 3 1 172 174 :=
  table_pass (by decide +kernel)

theorem s9375 : Column false 26 13 45 66 :=
  table_pass (by decide +kernel)

theorem s13127 : Column true 1 0 341 346 :=
  table_pass (by decide +kernel)

theorem s17931 : Column true 11 0 43 47 :=
  table_pass (by decide +kernel)

theorem s8990 : Column false 19 8 54 65 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16625 : Column true 6 2 45 47 :=
  table_pass (by decide +kernel)

theorem s7683 : Column false 10 0 119 143 :=
  table_pass (by decide +kernel)

theorem s16992 : Column true 7 2 33 35 :=
  table_pass (by decide +kernel)

theorem s15827 : Column true 5 0 47 51 :=
  table_pass (by decide +kernel)

theorem s7914 : Column false 11 0 118 134 :=
  table_pass (by decide +kernel)

theorem s13679 : Ticket.Board ⟨true,2,0,23⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19335 : Column true 25 4 25 29 :=
  table_pass (by decide +kernel)

theorem s9649 : Column false 35 13 35 46 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4749 : Column false 3 0 166 187 :=
  table_pass (by decide +kernel)

theorem s9176 : Column false 22 10 47 59 :=
  table_pass (by decide +kernel)

theorem s9481 : Column false 29 10 34 43 :=
  table_pass (by decide +kernel)

theorem s9242 : Column false 23 10 39 46 :=
  table_pass (by decide +kernel)

theorem s8676 : Column false 16 1 47 63 :=
  table_pass (by decide +kernel)

theorem s8556 : Column false 15 1 66 73 :=
  table_pass (by decide +kernel)

theorem s9188 : Column false 23 1 34 44 :=
  table_pass (by decide +kernel)

theorem s8775 : Column false 17 4 51 58 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9361 : Column false 26 9 41 55 :=
  table_pass (by decide +kernel)

theorem s9014 : Column false 20 3 31 39 :=
  table_pass (by decide +kernel)

theorem s17844 : Column true 10 4 33 35 :=
  table_pass (by decide +kernel)

theorem s9073 : Column false 21 4 62 70 :=
  table_pass (by decide +kernel)

theorem s18286 : Column true 13 0 110 119 :=
  table_pass (by decide +kernel)

theorem s17179 : Column true 8 1 10 13 :=
  table_pass (by decide +kernel)

theorem s3767 : Ticket.Board ⟨false,2,0,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8205 : Column false 12 5 53 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5852 : Column false 5 0 83 89 :=
  table_pass (by decide +kernel)

theorem s9257 : Column false 24 1 53 65 :=
  table_pass (by decide +kernel)

theorem s9060 : Column false 21 2 65 74 :=
  table_pass (by decide +kernel)

theorem s7173 : Column false 7 3 110 118 :=
  table_pass (by decide +kernel)

theorem s8631 : Column false 15 5 57 66 :=
  table_pass (by decide +kernel)

theorem s2632 : Ticket.Board ⟨false,1,0,35⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5576 : Ticket.Board ⟨false,4,1,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18072 : Column true 11 3 41 46 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8376 : Column false 13 5 51 56 :=
  table_pass (by decide +kernel)

theorem s9259 : Column false 24 3 24 59 :=
  table_pass (by decide +kernel)

theorem s18635 : Column true 15 4 23 25 :=
  table_pass (by decide +kernel)

theorem s15715 : Ticket.Board ⟨true,5,0,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17347 : Column true 9 1 36 38 :=
  table_pass (by decide +kernel)

theorem s9087 : Column false 21 6 38 62 :=
  table_pass (by decide +kernel)

theorem s8563 : Column false 15 2 18 19 :=
  table_pass (by decide +kernel)

theorem s12587 : Ticket.Board ⟨true,1,0,53⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8655 : Column false 15 7 34 37 :=
  table_pass (by decide +kernel)

theorem s15404 : Column true 3 1 120 121 :=
  table_pass (by decide +kernel)

theorem s6531 : Ticket.Board ⟨false,6,2,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7025 : Column false 7 2 74 77 :=
  table_pass (by decide +kernel)

theorem s13703 : Ticket.Board ⟨true,2,0,31⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6190 : Ticket.Board ⟨false,5,2,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13593 : Ticket.Board ⟨true,2,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17008 : Column true 7 2 67 71 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9606 : Column false 33 12 33 51 :=
  table_pass (by decide +kernel)

theorem s8042 : Column false 11 3 58 62 :=
  table_pass (by decide +kernel)

theorem s15938 : Ticket.Board ⟨true,5,1,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15113 : Ticket.Board ⟨true,3,1,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18339 : Column true 13 3 31 32 :=
  table_pass (by decide +kernel)

theorem s6901 : Column false 7 1 92 98 :=
  table_pass (by decide +kernel)

theorem s3252 : Column false 1 0 322 323 :=
  table_pass (by decide +kernel)

theorem s9213 : Column false 23 5 60 68 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18253 : Column true 12 5 37 39 :=
  table_pass (by decide +kernel)

theorem s8956 : Column false 19 5 32 36 :=
  table_pass (by decide +kernel)

theorem s5581 : Ticket.Board ⟨false,4,1,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14321 : Ticket.Board ⟨true,2,1,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15597 : Ticket.Board ⟨true,4,1,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8596 : Column false 15 4 21 22 :=
  table_pass (by decide +kernel)

theorem s15743 : Ticket.Board ⟨true,5,0,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9587 : Column false 33 1 42 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14632 : Ticket.Board ⟨true,3,0,5⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12699 : Ticket.Board ⟨true,1,0,73⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8033 : Column false 11 3 28 29 :=
  table_pass (by decide +kernel)

theorem s12768 : Ticket.Board ⟨true,1,0,86⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12721 : Ticket.Board ⟨true,1,0,77⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5432 : Column false 3 1 129 130 :=
  table_pass (by decide +kernel)

theorem s17237 : Ticket.Board ⟨true,8,3,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6392 : Ticket.Board ⟨false,6,1,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15172 : Ticket.Board ⟨true,3,1,28⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19537 : Column true 30 0 30 52 :=
  table_pass (by decide +kernel)

theorem s16391 : Ticket.Board ⟨true,6,1,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13063 : Column true 1 0 210 211 :=
  table_pass (by decide +kernel)

theorem s17301 : Ticket.Board ⟨true,9,1,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15619 : Ticket.Board ⟨true,4,1,23⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16440 : Ticket.Board ⟨true,6,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2837 : Ticket.Board ⟨false,1,0,74⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3169 : Column false 1 0 165 166 :=
  table_pass (by decide +kernel)

theorem s17862 : Ticket.Board ⟨true,10,5,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15235 : Ticket.Board ⟨true,3,1,37⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15202 : Ticket.Board ⟨true,3,1,32⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12362 : Ticket.Board ⟨true,1,0,26⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17032 : Ticket.Board ⟨true,7,3,8⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2825 : Ticket.Board ⟨false,1,0,73⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5138 : Ticket.Board ⟨false,3,1,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13800 : Ticket.Board ⟨true,2,0,61⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17420 : Ticket.Board ⟨true,9,2,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16227 : Ticket.Board ⟨true,5,2,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14509 : Ticket.Board ⟨true,2,1,57⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15804 : Ticket.Board ⟨true,5,0,26⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7424 : Ticket.Board ⟨false,9,2,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8981 : Column false 19 7 80 84 :=
  table_pass (by decide +kernel)

theorem s18031 : Ticket.Board ⟨true,11,3,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5784 : Ticket.Board ⟨false,5,0,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17198 : Ticket.Board ⟨true,8,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5211 : Ticket.Board ⟨false,3,1,30⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16863 : Ticket.Board ⟨true,7,1,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18427 : Ticket.Board ⟨true,13,6,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2553 : Ticket.Board ⟨false,1,0,30⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3878 : Ticket.Board ⟨false,2,0,53⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7328 : Ticket.Board ⟨false,9,1,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16534 : Ticket.Board ⟨true,6,2,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8362 : Column false 13 5 16 18 :=
  table_pass (by decide +kernel)

theorem s16610 : Ticket.Board ⟨true,6,2,27⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2970 : Ticket.Board ⟨false,1,0,101⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6582 : Ticket.Board ⟨false,6,2,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2582 : Ticket.Board ⟨false,1,0,33⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17642 : Ticket.Board ⟨true,10,0,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3909 : Ticket.Board ⟨false,2,0,61⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5234 : Ticket.Board ⟨false,3,1,34⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17878 : Ticket.Board ⟨true,10,5,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7446 : Ticket.Board ⟨false,9,2,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3094 : Ticket.Board ⟨false,1,0,130⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6248 : Ticket.Board ⟨false,5,2,22⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17093 : Ticket.Board ⟨true,7,3,20⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17958 : Ticket.Board ⟨true,11,1,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16264 : Ticket.Board ⟨true,5,2,27⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17823 : Ticket.Board ⟨true,10,4,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16861 : Ticket.Board ⟨true,7,1,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15168 : Ticket.Board ⟨true,3,1,28⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6364 : Ticket.Board ⟨false,6,0,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5656 : Ticket.Board ⟨false,4,1,33⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7591 : Ticket.Board ⟨false,9,4,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6608 : Ticket.Board ⟨false,6,2,25⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14664 : Ticket.Board ⟨true,3,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7966 : Ticket.Board ⟨false,11,2,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2605 : Ticket.Board ⟨false,1,0,34⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s19859 : Column true 43 19 43 45 :=
  table_pass (by decide +kernel)

theorem s8188 : Ticket.Board ⟨false,12,5,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15356 : Ticket.Board ⟨true,3,1,57⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5956 : Ticket.Board ⟨false,5,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8257 : Ticket.Board ⟨false,13,2,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5336 : Ticket.Board ⟨false,3,1,49⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8056 : Ticket.Board ⟨false,11,4,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5366 : Ticket.Board ⟨false,3,1,53⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9603 : Column false 33 10 49 50 :=
  table_pass (by decide +kernel)

theorem s12601 : Ticket.Board ⟨true,1,0,55⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5935 : Ticket.Board ⟨false,5,1,8⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7752 : Ticket.Board ⟨false,10,2,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12707 : Ticket.Board ⟨true,1,0,74⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14501 : Ticket.Board ⟨true,2,1,55⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12729 : Ticket.Board ⟨true,1,0,79⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8399 : Ticket.Board ⟨false,13,6,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13859 : Ticket.Board ⟨true,2,0,77⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16838 : Ticket.Board ⟨true,7,1,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15990 : Ticket.Board ⟨true,5,1,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12995 : Ticket.Board ⟨true,1,0,134⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3031 : Ticket.Board ⟨false,1,0,113⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3085 : Ticket.Board ⟨false,1,0,127⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4447 : Column false 2 1 22 27 :=
  table_pass (by decide +kernel)

theorem s6476 : Column false 6 1 24 25 :=
  table_pass (by decide +kernel)

theorem s8181 : Column false 12 5 14 15 :=
  table_pass (by decide +kernel)

theorem s9671 : Column false 36 14 36 49 :=
  table_pass (by decide +kernel)

theorem s9804 : Column false 43 4 43 37 :=
  table_pass (by decide +kernel)

theorem s9867 : Column false 45 22 45 45 :=
  table_pass (by decide +kernel)

theorem s14464 : Column true 2 1 44 45 :=
  table_pass (by decide +kernel)

theorem s16552 : Column true 6 2 14 15 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18352 : Column true 13 4 13 14 :=
  table_pass (by decide +kernel)

theorem s19713 : Column true 36 16 36 50 :=
  table_pass (by decide +kernel)

theorem s19846 : Column true 43 6 43 37 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
