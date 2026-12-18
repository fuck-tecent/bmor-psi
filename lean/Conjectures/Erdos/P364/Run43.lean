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
theorem s11606 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11607 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11605 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s11606 s11607

theorem s11609 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11610 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11608 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s11609 s11610

theorem s11604 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [false] :=
  chip_split (by decide +kernel) s11605 s11608

theorem s11613 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11614 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11612 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s11613 s11614

theorem s11615 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11611 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [true] :=
  chip_split (by decide +kernel) s11612 s11615

theorem s11603 : Chip ⟨true,1,0,5⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s11604 s11611

theorem s11616 : Chip ⟨true,1,0,5⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11620 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11621 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11619 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s11620 s11621

theorem s11623 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11624 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11622 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s11623 s11624

theorem s11618 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s11619 s11622

theorem s11627 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11628 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11626 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s11627 s11628

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11629 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11625 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s11626 s11629

theorem s11617 : Chip ⟨true,1,0,5⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s11618 s11625

theorem s11630 : Chip ⟨true,1,0,5⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11602 : Ticket.Board ⟨true,1,0,5⟩ 2 1 :=
  board_join (by decide +kernel) s11603 s11616 s11617 s11630

theorem s11727 : Chip ⟨true,1,0,7⟩ 0 1 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11728 : Chip ⟨true,1,0,7⟩ 0 1 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11726 : Chip ⟨true,1,0,7⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s11727 s11728

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11730 : Chip ⟨true,1,0,7⟩ 0 1 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11731 : Chip ⟨true,1,0,7⟩ 0 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11729 : Chip ⟨true,1,0,7⟩ 0 1 1 2 [true] :=
  chip_split (by decide +kernel) s11730 s11731

theorem s11725 : Chip ⟨true,1,0,7⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s11726 s11729

theorem s11734 : Chip ⟨true,1,0,7⟩ 0 1 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11735 : Chip ⟨true,1,0,7⟩ 0 1 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11733 : Chip ⟨true,1,0,7⟩ 0 1 1 1 [false] :=
  chip_split (by decide +kernel) s11734 s11735

theorem s11737 : Chip ⟨true,1,0,7⟩ 0 1 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11738 : Chip ⟨true,1,0,7⟩ 0 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11736 : Chip ⟨true,1,0,7⟩ 0 1 1 1 [true] :=
  chip_split (by decide +kernel) s11737 s11738

theorem s11732 : Chip ⟨true,1,0,7⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s11733 s11736

theorem s11739 : Chip ⟨true,1,0,7⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11740 : Chip ⟨true,1,0,7⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11724 : Ticket.Board ⟨true,1,0,7⟩ 0 1 :=
  board_join (by decide +kernel) s11725 s11732 s11739 s11740

theorem s14776 : Chip ⟨true,3,1,4⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14777 : Chip ⟨true,3,1,4⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14775 : Chip ⟨true,3,1,4⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s14776 s14777

theorem s14778 : Chip ⟨true,3,1,4⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14780 : Chip ⟨true,3,1,4⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14781 : Chip ⟨true,3,1,4⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14779 : Chip ⟨true,3,1,4⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s14780 s14781

theorem s14782 : Chip ⟨true,3,1,4⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14774 : Ticket.Board ⟨true,3,1,4⟩ 2 1 :=
  board_join (by decide +kernel) s14775 s14778 s14779 s14782

theorem s3476 : Chip ⟨false,2,0,5⟩ 0 1 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3477 : Chip ⟨false,2,0,5⟩ 0 1 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s3475 : Chip ⟨false,2,0,5⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s3476 s3477

theorem s3478 : Chip ⟨false,2,0,5⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s3474 : Chip ⟨false,2,0,5⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s3475 s3478

theorem s3479 : Chip ⟨false,2,0,5⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3482 : Chip ⟨false,2,0,5⟩ 0 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s3483 : Chip ⟨false,2,0,5⟩ 0 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s3481 : Chip ⟨false,2,0,5⟩ 0 1 2 1 [false] :=
  chip_split (by decide +kernel) s3482 s3483

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3484 : Chip ⟨false,2,0,5⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3480 : Chip ⟨false,2,0,5⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s3481 s3484

theorem s3485 : Chip ⟨false,2,0,5⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3473 : Ticket.Board ⟨false,2,0,5⟩ 0 1 :=
  board_join (by decide +kernel) s3474 s3479 s3480 s3485

theorem s14271 : Chip ⟨true,2,1,9⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14273 : Chip ⟨true,2,1,9⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14274 : Chip ⟨true,2,1,9⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14272 : Chip ⟨true,2,1,9⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s14273 s14274

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14276 : Chip ⟨true,2,1,9⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14277 : Chip ⟨true,2,1,9⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14275 : Chip ⟨true,2,1,9⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s14276 s14277

theorem s14278 : Chip ⟨true,2,1,9⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14270 : Ticket.Board ⟨true,2,1,9⟩ 0 1 :=
  board_join (by decide +kernel) s14271 s14272 s14275 s14278

theorem s13263 : Column true 1 0 1302 1317 :=
  table_pass (by decide +kernel)

theorem s13567 : Chip ⟨true,2,0,11⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13568 : Chip ⟨true,2,0,11⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13566 : Chip ⟨true,2,0,11⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s13567 s13568

theorem s13570 : Chip ⟨true,2,0,11⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13571 : Chip ⟨true,2,0,11⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13569 : Chip ⟨true,2,0,11⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s13570 s13571

theorem s13572 : Chip ⟨true,2,0,11⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13573 : Chip ⟨true,2,0,11⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13565 : Ticket.Board ⟨true,2,0,11⟩ 2 2 :=
  board_join (by decide +kernel) s13566 s13569 s13572 s13573

theorem s3391 : Column false 1 0 1230 1245 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3406 : Column false 1 0 1447 1463 :=
  table_pass (by decide +kernel)

theorem s4646 : Column false 2 1 441 457 :=
  table_pass (by decide +kernel)

theorem s2265 : Chip ⟨false,1,0,17⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2266 : Chip ⟨false,1,0,17⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2264 : Chip ⟨false,1,0,17⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s2265 s2266

theorem s2268 : Chip ⟨false,1,0,17⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2269 : Chip ⟨false,1,0,17⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2267 : Chip ⟨false,1,0,17⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s2268 s2269

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2270 : Chip ⟨false,1,0,17⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2271 : Chip ⟨false,1,0,17⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2263 : Ticket.Board ⟨false,1,0,17⟩ 0 0 :=
  board_join (by decide +kernel) s2264 s2267 s2270 s2271

theorem s3364 : Column false 1 0 898 906 :=
  table_pass (by decide +kernel)

theorem s3362 : Column false 1 0 879 889 :=
  table_pass (by decide +kernel)

theorem s3327 : Column false 1 0 601 610 :=
  table_pass (by decide +kernel)

theorem s18158 : Column true 11 5 21 22 :=
  table_pass (by decide +kernel)

theorem s18500 : Column true 14 3 89 109 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18178 : Column true 11 5 108 120 :=
  table_pass (by decide +kernel)

theorem s18487 : Column true 14 2 81 97 :=
  table_pass (by decide +kernel)

theorem s19497 : Column true 29 2 37 50 :=
  table_pass (by decide +kernel)

theorem s19371 : Column true 25 12 47 58 :=
  table_pass (by decide +kernel)

theorem s19458 : Column true 27 11 50 61 :=
  table_pass (by decide +kernel)

theorem s19481 : Column true 28 9 37 53 :=
  table_pass (by decide +kernel)

theorem s18177 : Column true 11 5 96 108 :=
  table_pass (by decide +kernel)

theorem s19075 : Column true 21 0 21 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19278 : Column true 23 10 39 46 :=
  table_pass (by decide +kernel)

theorem s19365 : Column true 25 11 47 56 :=
  table_pass (by decide +kernel)

theorem s19488 : Column true 28 13 39 53 :=
  table_pass (by decide +kernel)

theorem s19530 : Column true 29 13 29 39 :=
  table_pass (by decide +kernel)

theorem s19549 : Column true 30 7 30 41 :=
  table_pass (by decide +kernel)

theorem s19347 : Column true 25 7 30 38 :=
  table_pass (by decide +kernel)

theorem s18485 : Column true 14 2 57 69 :=
  table_pass (by decide +kernel)

theorem s17016 : Column true 7 2 105 111 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4581 : Column false 2 1 73 75 :=
  table_pass (by decide +kernel)

theorem s19263 : Column true 23 8 30 34 :=
  table_pass (by decide +kernel)

theorem s18582 : Column true 15 1 26 29 :=
  table_pass (by decide +kernel)

theorem s16660 : Column true 6 2 215 225 :=
  table_pass (by decide +kernel)

theorem s19493 : Column true 29 1 29 39 :=
  table_pass (by decide +kernel)

theorem s13902 : Column true 2 0 181 185 :=
  table_pass (by decide +kernel)

theorem s14378 : Ticket.Board ⟨true,2,1,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16332 : Column true 5 2 95 101 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18810 : Column true 17 4 33 37 :=
  table_pass (by decide +kernel)

theorem s19462 : Column true 27 13 30 36 :=
  table_pass (by decide +kernel)

theorem s7605 : Column false 9 4 21 22 :=
  table_pass (by decide +kernel)

theorem s5504 : Column false 3 1 481 494 :=
  table_pass (by decide +kernel)

theorem s6870 : Column false 7 1 22 25 :=
  table_pass (by decide +kernel)

theorem s18518 : Column true 14 5 19 21 :=
  table_pass (by decide +kernel)

theorem s18196 : Column true 12 1 21 25 :=
  table_pass (by decide +kernel)

theorem s17364 : Column true 9 1 76 80 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3272 : Column false 1 0 371 374 :=
  table_pass (by decide +kernel)

theorem s8229 : Column false 13 0 83 97 :=
  table_pass (by decide +kernel)

theorem s8615 : Column false 15 4 89 98 :=
  table_pass (by decide +kernel)

theorem s14564 : Column true 2 1 127 129 :=
  table_pass (by decide +kernel)

theorem s16395 : Ticket.Board ⟨true,6,1,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9183 : Column false 23 0 34 42 :=
  table_pass (by decide +kernel)

theorem s9507 : Column false 30 5 30 47 :=
  table_pass (by decide +kernel)

theorem s5493 : Column false 3 1 374 384 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16063 : Column true 5 1 63 64 :=
  table_pass (by decide +kernel)

theorem s17668 : Column true 10 0 37 41 :=
  table_pass (by decide +kernel)

theorem s13894 : Column true 2 0 151 155 :=
  table_pass (by decide +kernel)

theorem s16072 : Column true 5 1 79 82 :=
  table_pass (by decide +kernel)

theorem s9539 : Column false 31 5 31 42 :=
  table_pass (by decide +kernel)

theorem s8876 : Column false 18 5 65 79 :=
  table_pass (by decide +kernel)

theorem s9582 : Column false 32 15 32 47 :=
  table_pass (by decide +kernel)

theorem s9328 : Column false 25 11 38 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8843 : Column false 18 1 67 81 :=
  table_pass (by decide +kernel)

theorem s8976 : Column false 19 7 36 42 :=
  table_pass (by decide +kernel)

theorem s9387 : Column false 27 4 27 34 :=
  table_pass (by decide +kernel)

theorem s17712 : Column true 10 1 59 65 :=
  table_pass (by decide +kernel)

theorem s9083 : Column false 21 5 51 58 :=
  table_pass (by decide +kernel)

theorem s6518 : Column false 6 1 127 135 :=
  table_pass (by decide +kernel)

theorem s8281 : Column false 13 2 74 81 :=
  table_pass (by decide +kernel)

theorem s8557 : Column false 15 1 73 80 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7995 : Column false 11 2 61 69 :=
  table_pass (by decide +kernel)

theorem s7482 : Column false 9 2 26 27 :=
  table_pass (by decide +kernel)

theorem s3215 : Column false 1 0 238 239 :=
  table_pass (by decide +kernel)

theorem s7316 : Column false 8 3 79 87 :=
  table_pass (by decide +kernel)

theorem s8244 : Column false 13 1 38 42 :=
  table_pass (by decide +kernel)

theorem s5848 : Column false 5 0 71 74 :=
  table_pass (by decide +kernel)

theorem s8658 : Column false 15 7 42 46 :=
  table_pass (by decide +kernel)

theorem s8270 : Column false 13 2 23 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18109 : Column true 11 4 37 39 :=
  table_pass (by decide +kernel)

theorem s14725 : Column true 3 0 337 362 :=
  table_pass (by decide +kernel)

theorem s6674 : Column false 6 2 163 171 :=
  table_pass (by decide +kernel)

theorem s6318 : Column false 5 2 63 66 :=
  table_pass (by decide +kernel)

theorem s3213 : Column false 1 0 235 237 :=
  table_pass (by decide +kernel)

theorem s14727 : Column true 3 0 382 398 :=
  table_pass (by decide +kernel)

theorem s9398 : Column false 27 7 27 32 :=
  table_pass (by decide +kernel)

theorem s8745 : Column false 17 2 39 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8526 : Column false 14 7 31 37 :=
  table_pass (by decide +kernel)

theorem s8117 : Column false 11 5 24 28 :=
  table_pass (by decide +kernel)

theorem s12604 : Ticket.Board ⟨true,1,0,55⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18250 : Column true 12 5 31 33 :=
  table_pass (by decide +kernel)

theorem s16533 : Ticket.Board ⟨true,6,2,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7484 : Column false 9 2 29 30 :=
  table_pass (by decide +kernel)

theorem s8410 : Column false 13 6 29 31 :=
  table_pass (by decide +kernel)

theorem s8890 : Column false 18 8 18 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4438 : Ticket.Board ⟨false,2,1,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15410 : Column true 3 1 128 129 :=
  table_pass (by decide +kernel)

theorem s18108 : Column true 11 4 34 37 :=
  table_pass (by decide +kernel)

theorem s18583 : Column true 15 1 29 30 :=
  table_pass (by decide +kernel)

theorem s8891 : Column false 18 8 21 25 :=
  table_pass (by decide +kernel)

theorem s6885 : Column false 7 1 45 46 :=
  table_pass (by decide +kernel)

theorem s6495 : Column false 6 1 45 47 :=
  table_pass (by decide +kernel)

theorem s9268 : Column false 24 7 24 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8153 : Column false 12 1 47 51 :=
  table_pass (by decide +kernel)

theorem s12255 : Ticket.Board ⟨true,1,0,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6775 : Column false 7 0 47 53 :=
  table_pass (by decide +kernel)

theorem s15951 : Ticket.Board ⟨true,5,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8647 : Column false 15 7 22 24 :=
  table_pass (by decide +kernel)

theorem s9465 : Column false 29 4 46 54 :=
  table_pass (by decide +kernel)

theorem s3273 : Column false 1 0 374 377 :=
  table_pass (by decide +kernel)

theorem s5108 : Ticket.Board ⟨false,3,1,16⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12736 : Ticket.Board ⟨true,1,0,82⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15145 : Ticket.Board ⟨true,3,1,25⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7489 : Column false 9 2 37 39 :=
  table_pass (by decide +kernel)

theorem s17057 : Ticket.Board ⟨true,7,3,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8621 : Column false 15 5 24 26 :=
  table_pass (by decide +kernel)

theorem s5753 : Ticket.Board ⟨false,5,0,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5424 : Column false 3 1 118 120 :=
  table_pass (by decide +kernel)

theorem s13054 : Column true 1 0 195 197 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7947 : Column false 11 1 34 36 :=
  table_pass (by decide +kernel)

theorem s19031 : Column true 19 8 78 85 :=
  table_pass (by decide +kernel)

theorem s16814 : Ticket.Board ⟨true,7,1,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5766 : Ticket.Board ⟨false,5,0,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8894 : Column false 18 8 29 31 :=
  table_pass (by decide +kernel)

theorem s16719 : Ticket.Board ⟨true,7,0,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15191 : Ticket.Board ⟨true,3,1,30⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16255 : Ticket.Board ⟨true,5,2,22⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4585 : Column false 2 1 83 87 :=
  table_pass (by decide +kernel)

theorem s17863 : Ticket.Board ⟨true,10,5,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15781 : Ticket.Board ⟨true,5,0,22⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15203 : Ticket.Board ⟨true,3,1,32⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14995 : Ticket.Board ⟨true,3,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17033 : Ticket.Board ⟨true,7,3,8⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2826 : Ticket.Board ⟨false,1,0,73⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6544 : Ticket.Board ⟨false,6,2,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13801 : Ticket.Board ⟨true,2,0,61⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17421 : Ticket.Board ⟨true,9,2,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16228 : Ticket.Board ⟨true,5,2,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14510 : Ticket.Board ⟨true,2,1,57⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9775 : Column false 41 18 41 46 :=
  table_pass (by decide +kernel)

theorem s6218 : Ticket.Board ⟨false,5,2,18⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13829 : Ticket.Board ⟨true,2,0,67⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15206 : Ticket.Board ⟨true,3,1,34⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7869 : Ticket.Board ⟨false,10,5,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15248 : Ticket.Board ⟨true,3,1,40⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7335 : Ticket.Board ⟨false,9,1,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16862 : Ticket.Board ⟨true,7,1,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6732 : Ticket.Board ⟨false,7,0,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12983 : Ticket.Board ⟨true,1,0,133⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6228 : Ticket.Board ⟨false,5,2,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5790 : Ticket.Board ⟨false,5,0,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13670 : Ticket.Board ⟨true,2,0,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16025 : Ticket.Board ⟨true,5,1,28⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17835 : Ticket.Board ⟨true,10,4,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14682 : Ticket.Board ⟨true,3,0,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4702 : Ticket.Board ⟨false,3,0,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6845 : Ticket.Board ⟨false,7,1,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17643 : Ticket.Board ⟨true,10,0,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3910 : Ticket.Board ⟨false,2,0,61⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5235 : Ticket.Board ⟨false,3,1,34⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17880 : Ticket.Board ⟨true,10,5,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5227 : Ticket.Board ⟨false,3,1,34⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4560 : Ticket.Board ⟨false,2,1,57⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7009 : Column false 7 2 37 38 :=
  table_pass (by decide +kernel)

theorem s15301 : Ticket.Board ⟨true,3,1,48⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17956 : Ticket.Board ⟨true,11,1,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16262 : Ticket.Board ⟨true,5,2,27⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7429 : Ticket.Board ⟨false,9,2,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6768 : Column false 7 0 33 34 :=
  table_pass (by decide +kernel)

theorem s17529 : Ticket.Board ⟨true,9,4,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4723 : Ticket.Board ⟨false,3,0,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5240 : Ticket.Board ⟨false,3,1,36⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15767 : Ticket.Board ⟨true,5,0,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17570 : Ticket.Board ⟨true,9,4,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17902 : Ticket.Board ⟨true,11,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5311 : Ticket.Board ⟨false,3,1,46⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5348 : Ticket.Board ⟨false,3,1,50⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7121 : Ticket.Board ⟨false,7,3,22⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16273 : Ticket.Board ⟨true,5,2,30⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15358 : Ticket.Board ⟨true,3,1,57⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8105 : Ticket.Board ⟨false,11,5,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17266 : Ticket.Board ⟨true,8,3,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12252 : Ticket.Board ⟨true,1,0,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6051 : Ticket.Board ⟨false,5,1,31⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9725 : Column false 39 9 39 42 :=
  table_pass (by decide +kernel)

theorem s5998 : Ticket.Board ⟨false,5,1,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16041 : Ticket.Board ⟨true,5,1,31⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4374 : Ticket.Board ⟨false,2,1,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14480 : Ticket.Board ⟨true,2,1,49⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14491 : Ticket.Board ⟨true,2,1,51⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17686 : Ticket.Board ⟨true,10,1,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3818 : Ticket.Board ⟨false,2,0,35⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7527 : Ticket.Board ⟨false,9,4,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2872 : Ticket.Board ⟨false,1,0,82⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17724 : Ticket.Board ⟨true,10,2,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3864 : Ticket.Board ⟨false,2,0,47⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4539 : Ticket.Board ⟨false,2,1,51⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3907 : Ticket.Board ⟨false,2,0,61⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3143 : Ticket.Board ⟨false,1,0,142⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3803 : Column false 2 0 30 31 :=
  table_pass (by decide +kernel)

theorem s5873 : Column false 5 1 5 6 :=
  table_pass (by decide +kernel)

theorem s7648 : Column false 10 0 10 11 :=
  table_pass (by decide +kernel)

theorem s9568 : Column false 32 2 32 49 :=
  table_pass (by decide +kernel)

theorem s9782 : Column false 42 4 42 37 :=
  table_pass (by decide +kernel)

theorem s9850 : Column false 45 5 45 35 :=
  table_pass (by decide +kernel)

theorem s13799 : Column true 2 0 60 61 :=
  table_pass (by decide +kernel)

theorem s15984 : Column true 5 1 20 22 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17731 : Column true 10 2 12 15 :=
  table_pass (by decide +kernel)

theorem s19610 : Column true 32 6 32 50 :=
  table_pass (by decide +kernel)

theorem s19824 : Column true 42 6 42 38 :=
  table_pass (by decide +kernel)

theorem s19892 : Column true 45 7 45 36 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
