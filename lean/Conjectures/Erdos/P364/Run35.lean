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
theorem s994 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s995 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s993 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s994 s995

theorem s997 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s998 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s996 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s997 s998

theorem s992 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s993 s996

theorem s1001 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1002 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1000 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s1001 s1002

theorem s1003 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s999 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s1000 s1003

theorem s991 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s992 s999

theorem s1007 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1008 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1006 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s1007 s1008

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1009 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1005 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s1006 s1009

theorem s1010 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1004 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [true] :=
  chip_split (by decide +kernel) s1005 s1010

theorem s990 : Chip ⟨false,1,0,2⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s991 s1004

theorem s1011 : Chip ⟨false,1,0,2⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1016 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1017 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1015 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s1016 s1017

theorem s1019 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1020 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1018 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s1019 s1020

theorem s1014 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s1015 s1018

theorem s1023 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1024 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1022 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s1023 s1024

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1025 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1021 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s1022 s1025

theorem s1013 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [false] :=
  chip_split (by decide +kernel) s1014 s1021

theorem s1029 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1030 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1028 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s1029 s1030

theorem s1031 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1027 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s1028 s1031

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1032 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1026 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [true] :=
  chip_split (by decide +kernel) s1027 s1032

theorem s1012 : Chip ⟨false,1,0,2⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s1013 s1026

theorem s1033 : Chip ⟨false,1,0,2⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s989 : Ticket.Board ⟨false,1,0,2⟩ 0 2 :=
  board_join (by decide +kernel) s990 s1011 s1012 s1033

theorem s13442 : Chip ⟨true,2,0,5⟩ 2 2 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s13443 : Chip ⟨true,2,0,5⟩ 2 2 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13441 : Chip ⟨true,2,0,5⟩ 2 2 1 2 [false] :=
  chip_split (by decide +kernel) s13442 s13443

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13445 : Chip ⟨true,2,0,5⟩ 2 2 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s13446 : Chip ⟨true,2,0,5⟩ 2 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s13444 : Chip ⟨true,2,0,5⟩ 2 2 1 2 [true] :=
  chip_split (by decide +kernel) s13445 s13446

theorem s13440 : Chip ⟨true,2,0,5⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s13441 s13444

theorem s13449 : Chip ⟨true,2,0,5⟩ 2 2 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s13450 : Chip ⟨true,2,0,5⟩ 2 2 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13448 : Chip ⟨true,2,0,5⟩ 2 2 1 1 [false] :=
  chip_split (by decide +kernel) s13449 s13450

theorem s13452 : Chip ⟨true,2,0,5⟩ 2 2 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13453 : Chip ⟨true,2,0,5⟩ 2 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s13451 : Chip ⟨true,2,0,5⟩ 2 2 1 1 [true] :=
  chip_split (by decide +kernel) s13452 s13453

theorem s13447 : Chip ⟨true,2,0,5⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s13448 s13451

theorem s13454 : Chip ⟨true,2,0,5⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13455 : Chip ⟨true,2,0,5⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13439 : Ticket.Board ⟨true,2,0,5⟩ 2 2 :=
  board_join (by decide +kernel) s13440 s13447 s13454 s13455

theorem s13520 : Chip ⟨true,2,0,7⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13521 : Chip ⟨true,2,0,7⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13519 : Chip ⟨true,2,0,7⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s13520 s13521

theorem s13523 : Chip ⟨true,2,0,7⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13524 : Chip ⟨true,2,0,7⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13522 : Chip ⟨true,2,0,7⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s13523 s13524

theorem s13525 : Chip ⟨true,2,0,7⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13526 : Chip ⟨true,2,0,7⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13518 : Ticket.Board ⟨true,2,0,7⟩ 2 2 :=
  board_join (by decide +kernel) s13519 s13522 s13525 s13526

theorem s14813 : Chip ⟨true,3,1,5⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14814 : Chip ⟨true,3,1,5⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14812 : Chip ⟨true,3,1,5⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s14813 s14814

theorem s14816 : Chip ⟨true,3,1,5⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14817 : Chip ⟨true,3,1,5⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14815 : Chip ⟨true,3,1,5⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s14816 s14817

theorem s14818 : Chip ⟨true,3,1,5⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14819 : Chip ⟨true,3,1,5⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14811 : Ticket.Board ⟨true,3,1,5⟩ 0 2 :=
  board_join (by decide +kernel) s14812 s14815 s14818 s14819

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13254 : Column true 1 0 1171 1187 :=
  table_pass (by decide +kernel)

theorem s12221 : Chip ⟨true,1,0,19⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12222 : Chip ⟨true,1,0,19⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12220 : Chip ⟨true,1,0,19⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s12221 s12222

theorem s12223 : Chip ⟨true,1,0,19⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12225 : Chip ⟨true,1,0,19⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12226 : Chip ⟨true,1,0,19⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12224 : Chip ⟨true,1,0,19⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s12225 s12226

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12227 : Chip ⟨true,1,0,19⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12219 : Ticket.Board ⟨true,1,0,19⟩ 2 0 :=
  board_join (by decide +kernel) s12220 s12223 s12224 s12227

theorem s3578 : Chip ⟨false,2,0,7⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s3579 : Chip ⟨false,2,0,7⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s3577 : Chip ⟨false,2,0,7⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s3578 s3579

theorem s3580 : Chip ⟨false,2,0,7⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3582 : Chip ⟨false,2,0,7⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3583 : Chip ⟨false,2,0,7⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3581 : Chip ⟨false,2,0,7⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s3582 s3583

theorem s3584 : Chip ⟨false,2,0,7⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3576 : Ticket.Board ⟨false,2,0,7⟩ 0 1 :=
  board_join (by decide +kernel) s3577 s3580 s3581 s3584

theorem s13227 : Column true 1 0 859 869 :=
  table_pass (by decide +kernel)

theorem s13211 : Column true 1 0 718 730 :=
  table_pass (by decide +kernel)

theorem s3370 : Column false 1 0 962 973 :=
  table_pass (by decide +kernel)

theorem s13866 : Column true 2 0 83 85 :=
  table_pass (by decide +kernel)

theorem s13200 : Column true 1 0 643 649 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13870 : Column true 2 0 91 93 :=
  table_pass (by decide +kernel)

theorem s13872 : Column true 2 0 95 97 :=
  table_pass (by decide +kernel)

theorem s13167 : Column true 1 0 469 473 :=
  table_pass (by decide +kernel)

theorem s12486 : Chip ⟨true,1,0,34⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12487 : Chip ⟨true,1,0,34⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12488 : Chip ⟨true,1,0,34⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12489 : Chip ⟨true,1,0,34⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12485 : Ticket.Board ⟨true,1,0,34⟩ 2 2 :=
  board_join (by decide +kernel) s12486 s12487 s12488 s12489

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13925 : Column true 2 0 281 287 :=
  table_pass (by decide +kernel)

theorem s19568 : Column true 31 0 31 42 :=
  table_pass (by decide +kernel)

theorem s16621 : Column true 6 2 35 37 :=
  table_pass (by decide +kernel)

theorem s17226 : Column true 8 1 169 187 :=
  table_pass (by decide +kernel)

theorem s19160 : Column true 21 10 59 67 :=
  table_pass (by decide +kernel)

theorem s17294 : Column true 8 3 133 147 :=
  table_pass (by decide +kernel)

theorem s13896 : Column true 2 0 157 161 :=
  table_pass (by decide +kernel)

theorem s17222 : Column true 8 1 109 119 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19332 : Column true 25 3 32 42 :=
  table_pass (by decide +kernel)

theorem s19159 : Column true 21 10 53 59 :=
  table_pass (by decide +kernel)

theorem s15372 : Column true 3 1 70 72 :=
  table_pass (by decide +kernel)

theorem s3165 : Column false 1 0 158 159 :=
  table_pass (by decide +kernel)

theorem s13898 : Column true 2 0 163 167 :=
  table_pass (by decide +kernel)

theorem s15685 : Column true 4 1 165 175 :=
  table_pass (by decide +kernel)

theorem s16681 : Column true 6 3 31 41 :=
  table_pass (by decide +kernel)

theorem s17362 : Column true 9 1 68 72 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15558 : Ticket.Board ⟨true,4,1,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19189 : Column true 22 6 43 55 :=
  table_pass (by decide +kernel)

theorem s15675 : Column true 4 1 89 95 :=
  table_pass (by decide +kernel)

theorem s19188 : Column true 22 6 35 43 :=
  table_pass (by decide +kernel)

theorem s19403 : Column true 26 10 33 43 :=
  table_pass (by decide +kernel)

theorem s17279 : Column true 8 3 37 41 :=
  table_pass (by decide +kernel)

theorem s7792 : Column false 10 3 17 19 :=
  table_pass (by decide +kernel)

theorem s17368 : Column true 9 1 96 102 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17674 : Column true 10 0 71 79 :=
  table_pass (by decide +kernel)

theorem s18903 : Column true 18 4 53 61 :=
  table_pass (by decide +kernel)

theorem s18261 : Column true 12 5 79 87 :=
  table_pass (by decide +kernel)

theorem s4748 : Column false 3 0 146 166 :=
  table_pass (by decide +kernel)

theorem s19564 : Column true 30 14 30 37 :=
  table_pass (by decide +kernel)

theorem s19384 : Column true 26 4 26 39 :=
  table_pass (by decide +kernel)

theorem s19178 : Column true 22 4 22 35 :=
  table_pass (by decide +kernel)

theorem s5866 : Column false 5 0 202 217 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15389 : Column true 3 1 97 98 :=
  table_pass (by decide +kernel)

theorem s18075 : Column true 11 3 53 58 :=
  table_pass (by decide +kernel)

theorem s14394 : Ticket.Board ⟨true,2,1,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17343 : Column true 9 1 31 32 :=
  table_pass (by decide +kernel)

theorem s7360 : Column false 9 1 18 19 :=
  table_pass (by decide +kernel)

theorem s15682 : Column true 4 1 139 147 :=
  table_pass (by decide +kernel)

theorem s5387 : Column false 3 1 62 64 :=
  table_pass (by decide +kernel)

theorem s16190 : Ticket.Board ⟨true,5,2,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18123 : Column true 11 4 133 142 :=
  table_pass (by decide +kernel)

theorem s8902 : Column false 18 8 75 87 :=
  table_pass (by decide +kernel)

theorem s6358 : Column false 5 2 250 261 :=
  table_pass (by decide +kernel)

theorem s4589 : Column false 2 1 93 97 :=
  table_pass (by decide +kernel)

theorem s9523 : Column false 30 13 39 51 :=
  table_pass (by decide +kernel)

theorem s19153 : Column true 21 10 27 30 :=
  table_pass (by decide +kernel)

theorem s8938 : Column false 19 3 46 53 :=
  table_pass (by decide +kernel)

theorem s18733 : Column true 16 5 39 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9543 : Column false 31 7 31 41 :=
  table_pass (by decide +kernel)

theorem s8719 : Column false 17 0 41 53 :=
  table_pass (by decide +kernel)

theorem s19581 : Column true 31 6 42 51 :=
  table_pass (by decide +kernel)

theorem s7863 : Column false 10 4 93 105 :=
  table_pass (by decide +kernel)

theorem s6643 : Column false 6 2 39 43 :=
  table_pass (by decide +kernel)

theorem s7678 : Column false 10 0 47 59 :=
  table_pass (by decide +kernel)

theorem s3251 : Column false 1 0 319 322 :=
  table_pass (by decide +kernel)

theorem s12575 : Ticket.Board ⟨true,1,0,47⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2647 : Ticket.Board ⟨false,1,0,38⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7773 : Column false 10 2 71 79 :=
  table_pass (by decide +kernel)

theorem s13106 : Column true 1 0 295 298 :=
  table_pass (by decide +kernel)

theorem s18396 : Column true 13 5 32 35 :=
  table_pass (by decide +kernel)

theorem s9448 : Column false 28 13 28 39 :=
  table_pass (by decide +kernel)

theorem s5439 : Column false 3 1 138 141 :=
  table_pass (by decide +kernel)

theorem s5706 : Column false 4 1 147 155 :=
  table_pass (by decide +kernel)

theorem s18275 : Column true 13 0 31 34 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6876 : Column false 7 1 32 33 :=
  table_pass (by decide +kernel)

theorem s5683 : Column false 4 1 53 55 :=
  table_pass (by decide +kernel)

theorem s8429 : Column false 14 0 29 33 :=
  table_pass (by decide +kernel)

theorem s6668 : Column false 6 2 119 127 :=
  table_pass (by decide +kernel)

theorem s5843 : Column false 5 0 57 59 :=
  table_pass (by decide +kernel)

theorem s7720 : Column false 10 1 81 89 :=
  table_pass (by decide +kernel)

theorem s18897 : Column true 18 4 21 23 :=
  table_pass (by decide +kernel)

theorem s7804 : Column false 10 3 57 65 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7010 : Column false 7 2 38 39 :=
  table_pass (by decide +kernel)

theorem s7858 : Column false 10 4 57 63 :=
  table_pass (by decide +kernel)

theorem s19657 : Column true 34 1 34 46 :=
  table_pass (by decide +kernel)

theorem s15119 : Ticket.Board ⟨true,3,1,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8458 : Column false 14 2 45 51 :=
  table_pass (by decide +kernel)

theorem s3789 : Ticket.Board ⟨false,2,0,23⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8573 : Column false 15 2 33 35 :=
  table_pass (by decide +kernel)

theorem s14631 : Ticket.Board ⟨true,3,0,5⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8616 : Column false 15 4 98 104 :=
  table_pass (by decide +kernel)

theorem s12623 : Ticket.Board ⟨true,1,0,59⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14701 : Column true 3 0 37 38 :=
  table_pass (by decide +kernel)

theorem s7797 : Column false 10 3 29 31 :=
  table_pass (by decide +kernel)

theorem s5687 : Column false 4 1 63 65 :=
  table_pass (by decide +kernel)

theorem s17474 : Column true 9 2 41 42 :=
  table_pass (by decide +kernel)

theorem s13832 : Column true 2 0 68 71 :=
  table_pass (by decide +kernel)

theorem s8289 : Column false 13 3 20 22 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18562 : Column true 14 7 33 37 :=
  table_pass (by decide +kernel)

theorem s17521 : Ticket.Board ⟨true,9,4,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8857 : Column false 18 4 18 21 :=
  table_pass (by decide +kernel)

theorem s16804 : Ticket.Board ⟨true,7,1,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3248 : Column false 1 0 313 314 :=
  table_pass (by decide +kernel)

theorem s7154 : Column false 7 3 49 50 :=
  table_pass (by decide +kernel)

theorem s8706 : Column false 16 7 29 33 :=
  table_pass (by decide +kernel)

theorem s3799 : Ticket.Board ⟨false,2,0,29⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3793 : Ticket.Board ⟨false,2,0,29⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9710 : Column false 38 14 38 46 :=
  table_pass (by decide +kernel)

theorem s16223 : Ticket.Board ⟨true,5,2,18⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7986 : Column false 11 2 31 33 :=
  table_pass (by decide +kernel)

theorem s2771 : Ticket.Board ⟨false,1,0,62⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7155 : Column false 7 3 50 52 :=
  table_pass (by decide +kernel)

theorem s8543 : Column false 15 1 24 25 :=
  table_pass (by decide +kernel)

theorem s12746 : Ticket.Board ⟨true,1,0,83⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8860 : Column false 18 4 25 27 :=
  table_pass (by decide +kernel)

theorem s8835 : Column false 18 1 21 23 :=
  table_pass (by decide +kernel)

theorem s17203 : Column true 8 1 23 25 :=
  table_pass (by decide +kernel)

theorem s5849 : Column false 5 0 74 77 :=
  table_pass (by decide +kernel)

theorem s15970 : Ticket.Board ⟨true,5,1,18⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6126 : Ticket.Board ⟨false,5,2,5⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5758 : Ticket.Board ⟨false,5,0,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15726 : Ticket.Board ⟨true,5,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16209 : Ticket.Board ⟨true,5,2,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17379 : Ticket.Board ⟨true,9,2,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17242 : Ticket.Board ⟨true,8,3,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6558 : Ticket.Board ⟨false,6,2,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9366 : Column false 26 10 57 63 :=
  table_pass (by decide +kernel)

theorem s16451 : Ticket.Board ⟨true,6,1,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7069 : Ticket.Board ⟨false,7,3,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6411 : Ticket.Board ⟨false,6,1,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17319 : Ticket.Board ⟨true,9,1,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15264 : Ticket.Board ⟨true,3,1,41⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15986 : Ticket.Board ⟨true,5,1,22⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2858 : Ticket.Board ⟨false,1,0,79⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12961 : Ticket.Board ⟨true,1,0,130⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18389 : Column true 13 5 19 20 :=
  table_pass (by decide +kernel)

theorem s5619 : Ticket.Board ⟨false,4,1,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2890 : Ticket.Board ⟨false,1,0,85⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15700 : Ticket.Board ⟨true,5,0,6⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16874 : Column true 7 1 34 36 :=
  table_pass (by decide +kernel)

theorem s12956 : Ticket.Board ⟨true,1,0,127⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17064 : Ticket.Board ⟨true,7,3,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15646 : Ticket.Board ⟨true,4,1,33⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6801 : Ticket.Board ⟨false,7,1,8⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2549 : Ticket.Board ⟨false,1,0,30⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14539 : Ticket.Board ⟨true,2,1,69⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5222 : Ticket.Board ⟨false,3,1,32⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5200 : Ticket.Board ⟨false,3,1,29⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7060 : Ticket.Board ⟨false,7,3,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5190 : Ticket.Board ⟨false,3,1,28⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17121 : Ticket.Board ⟨true,7,3,25⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17110 : Ticket.Board ⟨true,7,3,22⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7565 : Ticket.Board ⟨false,9,4,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5640 : Ticket.Board ⟨false,4,1,27⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15261 : Ticket.Board ⟨true,3,1,41⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17699 : Ticket.Board ⟨true,10,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7268 : Ticket.Board ⟨false,8,3,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5651 : Ticket.Board ⟨false,4,1,29⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17647 : Ticket.Board ⟨true,10,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3060 : Ticket.Board ⟨false,1,0,119⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15925 : Ticket.Board ⟨true,5,1,8⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7273 : Ticket.Board ⟨false,8,3,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3145 : Ticket.Board ⟨false,1,0,142⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5270 : Ticket.Board ⟨false,3,1,40⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6860 : Ticket.Board ⟨false,7,1,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3104 : Ticket.Board ⟨false,1,0,131⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6456 : Ticket.Board ⟨false,6,1,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18092 : Ticket.Board ⟨true,11,4,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15332 : Ticket.Board ⟨true,3,1,52⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8315 : Ticket.Board ⟨false,13,4,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17455 : Ticket.Board ⟨true,9,2,18⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15323 : Ticket.Board ⟨true,3,1,50⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16032 : Ticket.Board ⟨true,5,1,30⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s19297 : Column true 24 3 59 65 :=
  table_pass (by decide +kernel)

theorem s19761 : Column true 39 5 39 41 :=
  table_pass (by decide +kernel)

theorem s16959 : Ticket.Board ⟨true,7,2,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9700 : Column false 38 4 38 41 :=
  table_pass (by decide +kernel)

theorem s6118 : Column false 5 1 307 308 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7556 : Ticket.Board ⟨false,9,4,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17445 : Ticket.Board ⟨true,9,2,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12590 : Ticket.Board ⟨true,1,0,53⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6029 : Ticket.Board ⟨false,5,1,28⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9718 : Column false 39 2 39 40 :=
  table_pass (by decide +kernel)

theorem s6041 : Ticket.Board ⟨false,5,1,30⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2732 : Ticket.Board ⟨false,1,0,55⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14514 : Ticket.Board ⟨true,2,1,57⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7115 : Ticket.Board ⟨false,7,3,20⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14535 : Ticket.Board ⟨true,2,1,69⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2849 : Ticket.Board ⟨false,1,0,77⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15628 : Ticket.Board ⟨true,4,1,27⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6735 : Ticket.Board ⟨false,7,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15649 : Ticket.Board ⟨true,4,1,33⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3127 : Ticket.Board ⟨false,1,0,134⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2824 : Column false 1 0 72 73 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5237 : Column false 3 1 35 36 :=
  table_pass (by decide +kernel)

theorem s7045 : Column false 7 3 7 8 :=
  table_pass (by decide +kernel)

theorem s9261 : Column false 24 4 24 65 :=
  table_pass (by decide +kernel)

theorem s9750 : Column false 40 14 40 44 :=
  table_pass (by decide +kernel)

theorem s9828 : Column false 44 6 44 36 :=
  table_pass (by decide +kernel)

theorem s12819 : Column true 1 0 96 97 :=
  table_pass (by decide +kernel)

theorem s15299 : Column true 3 1 47 48 :=
  table_pass (by decide +kernel)

theorem s17167 : Column true 8 0 8 192 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19310 : Column true 24 8 24 67 :=
  table_pass (by decide +kernel)

theorem s19794 : Column true 40 18 40 47 :=
  table_pass (by decide +kernel)

theorem s19870 : Column true 44 8 44 37 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
