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
theorem s11635 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11636 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11634 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s11635 s11636

theorem s11638 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11639 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11637 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s11638 s11639

theorem s11633 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [false] :=
  chip_split (by decide +kernel) s11634 s11637

theorem s11642 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11643 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11641 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s11642 s11643

theorem s11644 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11640 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [true] :=
  chip_split (by decide +kernel) s11641 s11644

theorem s11632 : Chip ⟨true,1,0,5⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s11633 s11640

theorem s11645 : Chip ⟨true,1,0,5⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11649 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11650 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11648 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s11649 s11650

theorem s11652 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11653 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11651 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s11652 s11653

theorem s11647 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s11648 s11651

theorem s11656 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11657 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11655 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s11656 s11657

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11658 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11654 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s11655 s11658

theorem s11646 : Chip ⟨true,1,0,5⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s11647 s11654

theorem s11659 : Chip ⟨true,1,0,5⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11631 : Ticket.Board ⟨true,1,0,5⟩ 2 2 :=
  board_join (by decide +kernel) s11632 s11645 s11646 s11659

theorem s11744 : Chip ⟨true,1,0,7⟩ 0 2 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11745 : Chip ⟨true,1,0,7⟩ 0 2 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11743 : Chip ⟨true,1,0,7⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s11744 s11745

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11747 : Chip ⟨true,1,0,7⟩ 0 2 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11748 : Chip ⟨true,1,0,7⟩ 0 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11746 : Chip ⟨true,1,0,7⟩ 0 2 1 2 [true] :=
  chip_split (by decide +kernel) s11747 s11748

theorem s11742 : Chip ⟨true,1,0,7⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s11743 s11746

theorem s11751 : Chip ⟨true,1,0,7⟩ 0 2 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11752 : Chip ⟨true,1,0,7⟩ 0 2 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11750 : Chip ⟨true,1,0,7⟩ 0 2 1 1 [false] :=
  chip_split (by decide +kernel) s11751 s11752

theorem s11754 : Chip ⟨true,1,0,7⟩ 0 2 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11755 : Chip ⟨true,1,0,7⟩ 0 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11753 : Chip ⟨true,1,0,7⟩ 0 2 1 1 [true] :=
  chip_split (by decide +kernel) s11754 s11755

theorem s11749 : Chip ⟨true,1,0,7⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s11750 s11753

theorem s11756 : Chip ⟨true,1,0,7⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11757 : Chip ⟨true,1,0,7⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11741 : Ticket.Board ⟨true,1,0,7⟩ 0 2 :=
  board_join (by decide +kernel) s11742 s11749 s11756 s11757

theorem s14785 : Chip ⟨true,3,1,4⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14786 : Chip ⟨true,3,1,4⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14784 : Chip ⟨true,3,1,4⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s14785 s14786

theorem s14787 : Chip ⟨true,3,1,4⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14789 : Chip ⟨true,3,1,4⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14790 : Chip ⟨true,3,1,4⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14788 : Chip ⟨true,3,1,4⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s14789 s14790

theorem s14791 : Chip ⟨true,3,1,4⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14783 : Ticket.Board ⟨true,3,1,4⟩ 2 2 :=
  board_join (by decide +kernel) s14784 s14787 s14788 s14791

theorem s3489 : Chip ⟨false,2,0,5⟩ 0 2 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3490 : Chip ⟨false,2,0,5⟩ 0 2 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s3488 : Chip ⟨false,2,0,5⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s3489 s3490

theorem s3491 : Chip ⟨false,2,0,5⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s3487 : Chip ⟨false,2,0,5⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s3488 s3491

theorem s3492 : Chip ⟨false,2,0,5⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3495 : Chip ⟨false,2,0,5⟩ 0 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s3496 : Chip ⟨false,2,0,5⟩ 0 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s3494 : Chip ⟨false,2,0,5⟩ 0 2 2 1 [false] :=
  chip_split (by decide +kernel) s3495 s3496

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3497 : Chip ⟨false,2,0,5⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3493 : Chip ⟨false,2,0,5⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s3494 s3497

theorem s3498 : Chip ⟨false,2,0,5⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3486 : Ticket.Board ⟨false,2,0,5⟩ 0 2 :=
  board_join (by decide +kernel) s3487 s3492 s3493 s3498

theorem s14280 : Chip ⟨true,2,1,9⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14282 : Chip ⟨true,2,1,9⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14283 : Chip ⟨true,2,1,9⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14281 : Chip ⟨true,2,1,9⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s14282 s14283

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14285 : Chip ⟨true,2,1,9⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14286 : Chip ⟨true,2,1,9⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14284 : Chip ⟨true,2,1,9⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s14285 s14286

theorem s14287 : Chip ⟨true,2,1,9⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14279 : Ticket.Board ⟨true,2,1,9⟩ 0 2 :=
  board_join (by decide +kernel) s14280 s14281 s14284 s14287

theorem s13265 : Column true 1 0 1333 1346 :=
  table_pass (by decide +kernel)

theorem s13549 : Chip ⟨true,2,0,11⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13550 : Chip ⟨true,2,0,11⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13548 : Chip ⟨true,2,0,11⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s13549 s13550

theorem s13552 : Chip ⟨true,2,0,11⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13553 : Chip ⟨true,2,0,11⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13551 : Chip ⟨true,2,0,11⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s13552 s13553

theorem s13554 : Chip ⟨true,2,0,11⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13555 : Chip ⟨true,2,0,11⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13547 : Ticket.Board ⟨true,2,0,11⟩ 2 0 :=
  board_join (by decide +kernel) s13548 s13551 s13554 s13555

theorem s4654 : Column false 2 1 591 611 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3382 : Column false 1 0 1105 1117 :=
  table_pass (by decide +kernel)

theorem s14965 : Chip ⟨true,3,1,8⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14966 : Chip ⟨true,3,1,8⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14967 : Chip ⟨true,3,1,8⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14968 : Chip ⟨true,3,1,8⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14964 : Ticket.Board ⟨true,3,1,8⟩ 2 0 :=
  board_join (by decide +kernel) s14965 s14966 s14967 s14968

theorem s4330 : Chip ⟨false,2,1,9⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4331 : Chip ⟨false,2,1,9⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4329 : Chip ⟨false,2,1,9⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s4330 s4331

theorem s4333 : Chip ⟨false,2,1,9⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4334 : Chip ⟨false,2,1,9⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4332 : Chip ⟨false,2,1,9⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s4333 s4334

theorem s4335 : Chip ⟨false,2,1,9⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4336 : Chip ⟨false,2,1,9⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4328 : Ticket.Board ⟨false,2,1,9⟩ 0 2 :=
  board_join (by decide +kernel) s4329 s4332 s4335 s4336

theorem s13934 : Column true 2 0 353 365 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15656 : Column true 4 1 34 39 :=
  table_pass (by decide +kernel)

theorem s18050 : Column true 11 3 15 17 :=
  table_pass (by decide +kernel)

theorem s14604 : Column true 2 1 357 369 :=
  table_pass (by decide +kernel)

theorem s12386 : Chip ⟨true,1,0,29⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12387 : Chip ⟨true,1,0,29⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12388 : Chip ⟨true,1,0,29⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12389 : Chip ⟨true,1,0,29⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12385 : Ticket.Board ⟨true,1,0,29⟩ 0 1 :=
  board_join (by decide +kernel) s12386 s12387 s12388 s12389

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13875 : Column true 2 0 103 105 :=
  table_pass (by decide +kernel)

theorem s19517 : Column true 29 9 40 52 :=
  table_pass (by decide +kernel)

theorem s17919 : Column true 11 0 17 19 :=
  table_pass (by decide +kernel)

theorem s18349 : Column true 13 3 87 98 :=
  table_pass (by decide +kernel)

theorem s18082 : Column true 11 3 101 112 :=
  table_pass (by decide +kernel)

theorem s19287 : Column true 23 11 48 60 :=
  table_pass (by decide +kernel)

theorem s18680 : Column true 15 7 15 17 :=
  table_pass (by decide +kernel)

theorem s18544 : Column true 14 6 91 107 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19503 : Column true 29 4 37 46 :=
  table_pass (by decide +kernel)

theorem s18704 : Column true 15 7 84 93 :=
  table_pass (by decide +kernel)

theorem s19684 : Column true 35 9 35 47 :=
  table_pass (by decide +kernel)

theorem s13056 : Column true 1 0 199 201 :=
  table_pass (by decide +kernel)

theorem s19007 : Column true 19 6 59 70 :=
  table_pass (by decide +kernel)

theorem s19400 : Column true 26 9 41 55 :=
  table_pass (by decide +kernel)

theorem s18473 : Column true 14 1 67 79 :=
  table_pass (by decide +kernel)

theorem s17493 : Column true 9 2 91 98 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15942 : Column true 5 1 13 15 :=
  table_pass (by decide +kernel)

theorem s14574 : Column true 2 1 159 165 :=
  table_pass (by decide +kernel)

theorem s17372 : Column true 9 1 120 127 :=
  table_pass (by decide +kernel)

theorem s17932 : Column true 11 0 47 58 :=
  table_pass (by decide +kernel)

theorem s19327 : Column true 25 2 30 38 :=
  table_pass (by decide +kernel)

theorem s18203 : Column true 12 1 37 41 :=
  table_pass (by decide +kernel)

theorem s18314 : Column true 13 2 22 25 :=
  table_pass (by decide +kernel)

theorem s18909 : Column true 18 5 23 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16780 : Column true 7 0 97 106 :=
  table_pass (by decide +kernel)

theorem s19300 : Column true 24 5 33 41 :=
  table_pass (by decide +kernel)

theorem s9458 : Column false 29 2 37 53 :=
  table_pass (by decide +kernel)

theorem s15833 : Column true 5 0 62 67 :=
  table_pass (by decide +kernel)

theorem s15457 : Column true 3 1 250 254 :=
  table_pass (by decide +kernel)

theorem s4001 : Column false 2 0 205 211 :=
  table_pass (by decide +kernel)

theorem s19259 : Column true 23 7 37 45 :=
  table_pass (by decide +kernel)

theorem s9184 : Column false 23 0 42 61 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3322 : Column false 1 0 571 577 :=
  table_pass (by decide +kernel)

theorem s16506 : Column true 6 1 119 127 :=
  table_pass (by decide +kernel)

theorem s19372 : Column true 25 12 58 68 :=
  table_pass (by decide +kernel)

theorem s19154 : Column true 21 10 30 33 :=
  table_pass (by decide +kernel)

theorem s16394 : Ticket.Board ⟨true,6,1,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9238 : Column false 23 9 61 71 :=
  table_pass (by decide +kernel)

theorem s8086 : Column false 11 4 93 103 :=
  table_pass (by decide +kernel)

theorem s9485 : Column false 29 11 36 46 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9072 : Column false 21 4 54 62 :=
  table_pass (by decide +kernel)

theorem s16483 : Column true 6 1 43 45 :=
  table_pass (by decide +kernel)

theorem s8522 : Column false 14 7 14 19 :=
  table_pass (by decide +kernel)

theorem s18574 : Column true 15 1 15 17 :=
  table_pass (by decide +kernel)

theorem s17278 : Column true 8 3 35 37 :=
  table_pass (by decide +kernel)

theorem s16763 : Column true 7 0 37 38 :=
  table_pass (by decide +kernel)

theorem s19192 : Column true 22 7 29 35 :=
  table_pass (by decide +kernel)

theorem s19726 : Column true 37 10 37 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16878 : Column true 7 1 41 42 :=
  table_pass (by decide +kernel)

theorem s6352 : Column false 5 2 198 205 :=
  table_pass (by decide +kernel)

theorem s8968 : Column false 19 6 47 55 :=
  table_pass (by decide +kernel)

theorem s9122 : Column false 21 10 39 46 :=
  table_pass (by decide +kernel)

theorem s16646 : Column true 6 2 105 111 :=
  table_pass (by decide +kernel)

theorem s9106 : Column false 21 8 41 46 :=
  table_pass (by decide +kernel)

theorem s9010 : Column false 20 1 63 77 :=
  table_pass (by decide +kernel)

theorem s7707 : Column false 10 1 16 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7317 : Column false 8 3 87 97 :=
  table_pass (by decide +kernel)

theorem s17151 : Column true 7 3 86 89 :=
  table_pass (by decide +kernel)

theorem s16337 : Column true 5 2 115 118 :=
  table_pass (by decide +kernel)

theorem s8946 : Column false 19 4 35 42 :=
  table_pass (by decide +kernel)

theorem s15680 : Column true 4 1 123 129 :=
  table_pass (by decide +kernel)

theorem s8824 : Column false 17 8 30 33 :=
  table_pass (by decide +kernel)

theorem s18789 : Column true 17 3 17 20 :=
  table_pass (by decide +kernel)

theorem s18171 : Column true 11 5 57 60 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5481 : Column false 3 1 294 300 :=
  table_pass (by decide +kernel)

theorem s12613 : Ticket.Board ⟨true,1,0,58⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9444 : Column false 28 11 28 39 :=
  table_pass (by decide +kernel)

theorem s4002 : Column false 2 0 211 215 :=
  table_pass (by decide +kernel)

theorem s14575 : Column true 2 1 165 169 :=
  table_pass (by decide +kernel)

theorem s18335 : Column true 13 3 22 23 :=
  table_pass (by decide +kernel)

theorem s7981 : Column false 11 2 22 23 :=
  table_pass (by decide +kernel)

theorem s8041 : Column false 11 3 53 58 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7904 : Column false 11 0 35 38 :=
  table_pass (by decide +kernel)

theorem s5468 : Column false 3 1 226 232 :=
  table_pass (by decide +kernel)

theorem s5081 : Ticket.Board ⟨false,3,1,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5701 : Column false 4 1 111 117 :=
  table_pass (by decide +kernel)

theorem s16532 : Ticket.Board ⟨true,6,2,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8917 : Column false 19 1 32 36 :=
  table_pass (by decide +kernel)

theorem s8238 : Column false 13 1 23 24 :=
  table_pass (by decide +kernel)

theorem s9637 : Column false 35 2 35 44 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5401 : Column false 3 1 84 85 :=
  table_pass (by decide +kernel)

theorem s9066 : Column false 21 4 26 29 :=
  table_pass (by decide +kernel)

theorem s8438 : Column false 14 1 19 21 :=
  table_pass (by decide +kernel)

theorem s16188 : Ticket.Board ⟨true,5,2,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16203 : Ticket.Board ⟨true,5,2,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7885 : Column false 10 5 33 39 :=
  table_pass (by decide +kernel)

theorem s8992 : Column false 19 8 75 85 :=
  table_pass (by decide +kernel)

theorem s12159 : Ticket.Board ⟨true,1,0,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8955 : Column false 19 5 29 32 :=
  table_pass (by decide +kernel)

theorem s12254 : Ticket.Board ⟨true,1,0,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13729 : Ticket.Board ⟨true,2,0,37⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15123 : Ticket.Board ⟨true,3,1,22⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12661 : Ticket.Board ⟨true,1,0,67⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8793 : Column false 17 6 17 19 :=
  table_pass (by decide +kernel)

theorem s5461 : Column false 3 1 198 201 :=
  table_pass (by decide +kernel)

theorem s7312 : Column false 8 3 55 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14438 : Ticket.Board ⟨true,2,1,37⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8740 : Column false 17 2 22 25 :=
  table_pass (by decide +kernel)

theorem s4455 : Ticket.Board ⟨false,2,1,27⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14640 : Ticket.Board ⟨true,3,0,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5700 : Column false 4 1 107 111 :=
  table_pass (by decide +kernel)

theorem s6653 : Column false 6 2 65 67 :=
  table_pass (by decide +kernel)

theorem s17238 : Ticket.Board ⟨true,8,3,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8810 : Column false 17 7 27 28 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19816 : Column true 41 19 41 47 :=
  table_pass (by decide +kernel)

theorem s6086 : Column false 5 1 91 94 :=
  table_pass (by decide +kernel)

theorem s9076 : Column false 21 5 23 24 :=
  table_pass (by decide +kernel)

theorem s7696 : Column false 10 1 12 15 :=
  table_pass (by decide +kernel)

theorem s5114 : Ticket.Board ⟨false,3,1,18⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7769 : Column false 10 2 47 51 :=
  table_pass (by decide +kernel)

theorem s15707 : Ticket.Board ⟨true,5,0,6⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6918 : Ticket.Board ⟨false,7,2,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6121 : Ticket.Board ⟨false,5,2,5⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7915 : Column false 11 0 134 140 :=
  table_pass (by decide +kernel)

theorem s14482 : Ticket.Board ⟨true,2,1,49⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7684 : Column false 10 0 143 154 :=
  table_pass (by decide +kernel)

theorem s14487 : Ticket.Board ⟨true,2,1,51⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19838 : Column true 42 20 42 47 :=
  table_pass (by decide +kernel)

theorem s12918 : Ticket.Board ⟨true,1,0,118⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5583 : Ticket.Board ⟨false,4,1,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8941 : Column false 19 3 77 82 :=
  table_pass (by decide +kernel)

theorem s15991 : Ticket.Board ⟨true,5,1,22⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16713 : Ticket.Board ⟨true,7,0,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16239 : Ticket.Board ⟨true,5,2,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15802 : Ticket.Board ⟨true,5,0,26⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6217 : Ticket.Board ⟨false,5,2,18⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7550 : Ticket.Board ⟨false,9,4,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16004 : Ticket.Board ⟨true,5,1,24⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5778 : Ticket.Board ⟨false,5,0,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16956 : Ticket.Board ⟨true,7,2,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16937 : Ticket.Board ⟨true,7,2,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14688 : Ticket.Board ⟨true,3,0,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18095 : Ticket.Board ⟨true,11,4,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6564 : Ticket.Board ⟨false,6,2,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17584 : Ticket.Board ⟨true,9,4,18⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5796 : Ticket.Board ⟨false,5,0,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13863 : Ticket.Board ⟨true,2,0,77⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3017 : Ticket.Board ⟨false,1,0,110⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4527 : Ticket.Board ⟨false,2,1,49⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3695 : Ticket.Board ⟨false,2,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17270 : Ticket.Board ⟨true,8,3,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16983 : Ticket.Board ⟨true,7,2,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7100 : Ticket.Board ⟨false,7,3,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5836 : Column false 5 0 39 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6451 : Ticket.Board ⟨false,6,1,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17874 : Ticket.Board ⟨true,10,5,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5229 : Ticket.Board ⟨false,3,1,34⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4565 : Ticket.Board ⟨false,2,1,57⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7761 : Column false 10 2 25 27 :=
  table_pass (by decide +kernel)

theorem s16259 : Ticket.Board ⟨true,5,2,27⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7090 : Ticket.Board ⟨false,7,3,16⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17434 : Ticket.Board ⟨true,9,2,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7342 : Ticket.Board ⟨false,9,1,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7818 : Ticket.Board ⟨false,10,4,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7349 : Ticket.Board ⟨false,9,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6267 : Ticket.Board ⟨false,5,2,27⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6760 : Ticket.Board ⟨false,7,0,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2530 : Ticket.Board ⟨false,1,0,29⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7974 : Ticket.Board ⟨false,11,2,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17901 : Ticket.Board ⟨true,11,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5310 : Ticket.Board ⟨false,3,1,46⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7750 : Ticket.Board ⟨false,10,2,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8016 : Ticket.Board ⟨false,11,3,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s19289 : Column true 23 11 72 73 :=
  table_pass (by decide +kernel)

theorem s8350 : Ticket.Board ⟨false,13,5,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3763 : Ticket.Board ⟨false,2,0,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6048 : Ticket.Board ⟨false,5,1,31⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5335 : Ticket.Board ⟨false,3,1,49⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4431 : Ticket.Board ⟨false,2,1,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6623 : Ticket.Board ⟨false,6,2,27⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7293 : Ticket.Board ⟨false,8,3,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3786 : Ticket.Board ⟨false,2,0,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5638 : Ticket.Board ⟨false,4,1,27⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16000 : Ticket.Board ⟨true,5,1,24⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3796 : Ticket.Board ⟨false,2,0,29⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12451 : Ticket.Board ⟨true,1,0,33⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2765 : Ticket.Board ⟨false,1,0,61⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2838 : Ticket.Board ⟨false,1,0,74⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4420 : Ticket.Board ⟨false,2,1,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3851 : Ticket.Board ⟨false,2,0,43⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4517 : Ticket.Board ⟨false,2,1,45⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2958 : Ticket.Board ⟨false,1,0,97⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3896 : Ticket.Board ⟨false,2,0,59⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2262 : Column false 1 0 16 17 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3566 : Column false 2 0 6 7 :=
  table_pass (by decide +kernel)

theorem s5644 : Column false 4 1 28 29 :=
  table_pass (by decide +kernel)

theorem s7324 : Column false 8 4 8 194 :=
  table_pass (by decide +kernel)

theorem s9427 : Column false 28 0 28 55 :=
  table_pass (by decide +kernel)

theorem s9766 : Column false 41 9 41 40 :=
  table_pass (by decide +kernel)

theorem s9841 : Column false 44 19 44 44 :=
  table_pass (by decide +kernel)

theorem s13656 : Column true 2 0 18 19 :=
  table_pass (by decide +kernel)

theorem s15720 : Column true 5 0 8 11 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17439 : Column true 9 2 16 17 :=
  table_pass (by decide +kernel)

theorem s19473 : Column true 28 4 28 56 :=
  table_pass (by decide +kernel)

theorem s19808 : Column true 41 11 41 41 :=
  table_pass (by decide +kernel)

theorem s19883 : Column true 44 21 44 45 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
