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
theorem s10951 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10952 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10950 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s10951 s10952

theorem s10954 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10955 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10953 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s10954 s10955

theorem s10949 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s10950 s10953

theorem s10958 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10959 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10957 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s10958 s10959

theorem s10960 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10956 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s10957 s10960

theorem s10948 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [false] :=
  chip_split (by decide +kernel) s10949 s10956

theorem s10964 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10965 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10963 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s10964 s10965

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10966 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10962 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s10963 s10966

theorem s10967 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10961 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [true] :=
  chip_split (by decide +kernel) s10962 s10967

theorem s10947 : Chip ⟨true,1,0,2⟩ 1 1 1 2 [] :=
  chip_split (by decide +kernel) s10948 s10961

theorem s10972 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10973 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10971 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s10972 s10973

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10975 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10976 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10974 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s10975 s10976

theorem s10970 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s10971 s10974

theorem s10979 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10980 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10978 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s10979 s10980

theorem s10981 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10977 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s10978 s10981

theorem s10969 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [false] :=
  chip_split (by decide +kernel) s10970 s10977

theorem s10985 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10986 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10984 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s10985 s10986

theorem s10987 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10983 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s10984 s10987

theorem s10988 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10982 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [true] :=
  chip_split (by decide +kernel) s10983 s10988

theorem s10968 : Chip ⟨true,1,0,2⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s10969 s10982

theorem s10989 : Chip ⟨true,1,0,2⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s10990 : Chip ⟨true,1,0,2⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s10946 : Ticket.Board ⟨true,1,0,2⟩ 1 1 :=
  board_join (by decide +kernel) s10947 s10968 s10989 s10990

theorem s11910 : Chip ⟨true,1,0,10⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11913 : Chip ⟨true,1,0,10⟩ 2 1 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11914 : Chip ⟨true,1,0,10⟩ 2 1 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11912 : Chip ⟨true,1,0,10⟩ 2 1 1 1 [false] :=
  chip_split (by decide +kernel) s11913 s11914

theorem s11916 : Chip ⟨true,1,0,10⟩ 2 1 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11917 : Chip ⟨true,1,0,10⟩ 2 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11915 : Chip ⟨true,1,0,10⟩ 2 1 1 1 [true] :=
  chip_split (by decide +kernel) s11916 s11917

theorem s11911 : Chip ⟨true,1,0,10⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s11912 s11915

theorem s11920 : Chip ⟨true,1,0,10⟩ 2 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11921 : Chip ⟨true,1,0,10⟩ 2 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11919 : Chip ⟨true,1,0,10⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s11920 s11921

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11923 : Chip ⟨true,1,0,10⟩ 2 1 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11924 : Chip ⟨true,1,0,10⟩ 2 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11922 : Chip ⟨true,1,0,10⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s11923 s11924

theorem s11918 : Chip ⟨true,1,0,10⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s11919 s11922

theorem s11925 : Chip ⟨true,1,0,10⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11909 : Ticket.Board ⟨true,1,0,10⟩ 2 1 :=
  board_join (by decide +kernel) s11910 s11911 s11918 s11925

theorem s11556 : Chip ⟨true,1,0,5⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11558 : Chip ⟨true,1,0,5⟩ 1 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11559 : Chip ⟨true,1,0,5⟩ 1 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11557 : Chip ⟨true,1,0,5⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s11558 s11559

theorem s11561 : Chip ⟨true,1,0,5⟩ 1 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11562 : Chip ⟨true,1,0,5⟩ 1 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11560 : Chip ⟨true,1,0,5⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s11561 s11562

theorem s11563 : Chip ⟨true,1,0,5⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11555 : Ticket.Board ⟨true,1,0,5⟩ 1 1 :=
  board_join (by decide +kernel) s11556 s11557 s11560 s11563

theorem s4903 : Chip ⟨false,3,1,5⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4904 : Chip ⟨false,3,1,5⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4902 : Chip ⟨false,3,1,5⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s4903 s4904

theorem s4906 : Chip ⟨false,3,1,5⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4907 : Chip ⟨false,3,1,5⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4905 : Chip ⟨false,3,1,5⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s4906 s4907

theorem s4908 : Chip ⟨false,3,1,5⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4909 : Chip ⟨false,3,1,5⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4901 : Ticket.Board ⟨false,3,1,5⟩ 2 1 :=
  board_join (by decide +kernel) s4902 s4905 s4908 s4909

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4832 : Chip ⟨false,3,1,4⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4834 : Chip ⟨false,3,1,4⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4835 : Chip ⟨false,3,1,4⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4833 : Chip ⟨false,3,1,4⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s4834 s4835

theorem s4837 : Chip ⟨false,3,1,4⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4838 : Chip ⟨false,3,1,4⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4836 : Chip ⟨false,3,1,4⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s4837 s4838

theorem s4839 : Chip ⟨false,3,1,4⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4831 : Ticket.Board ⟨false,3,1,4⟩ 2 1 :=
  board_join (by decide +kernel) s4832 s4833 s4836 s4839

theorem s15540 : Chip ⟨true,4,1,5⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s15541 : Chip ⟨true,4,1,5⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s15539 : Chip ⟨true,4,1,5⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s15540 s15541

theorem s15542 : Chip ⟨true,4,1,5⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15544 : Chip ⟨true,4,1,5⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s15545 : Chip ⟨true,4,1,5⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s15543 : Chip ⟨true,4,1,5⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s15544 s15545

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15546 : Chip ⟨true,4,1,5⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15538 : Ticket.Board ⟨true,4,1,5⟩ 2 1 :=
  board_join (by decide +kernel) s15539 s15542 s15543 s15546

theorem s4045 : Column false 2 0 731 753 :=
  table_pass (by decide +kernel)

theorem s3401 : Column false 1 0 1374 1390 :=
  table_pass (by decide +kernel)

theorem s13196 : Column true 1 0 614 622 :=
  table_pass (by decide +kernel)

theorem s4351 : Chip ⟨false,2,1,9⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4352 : Chip ⟨false,2,1,9⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4350 : Chip ⟨false,2,1,9⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s4351 s4352

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4353 : Chip ⟨false,2,1,9⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4355 : Chip ⟨false,2,1,9⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4356 : Chip ⟨false,2,1,9⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4354 : Chip ⟨false,2,1,9⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s4355 s4356

theorem s4357 : Chip ⟨false,2,1,9⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4349 : Ticket.Board ⟨false,2,1,9⟩ 2 1 :=
  board_join (by decide +kernel) s4350 s4353 s4354 s4357

theorem s4641 : Column false 2 1 369 381 :=
  table_pass (by decide +kernel)

theorem s3373 : Column false 1 0 994 1003 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3634 : Chip ⟨false,2,0,11⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3635 : Chip ⟨false,2,0,11⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3637 : Chip ⟨false,2,0,11⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3638 : Chip ⟨false,2,0,11⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3636 : Chip ⟨false,2,0,11⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s3637 s3638

theorem s3639 : Chip ⟨false,2,0,11⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3633 : Ticket.Board ⟨false,2,0,11⟩ 0 1 :=
  board_join (by decide +kernel) s3634 s3635 s3636 s3639

theorem s13161 : Column true 1 0 445 449 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14360 : Chip ⟨true,2,1,15⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14361 : Chip ⟨true,2,1,15⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14362 : Chip ⟨true,2,1,15⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14363 : Chip ⟨true,2,1,15⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14359 : Ticket.Board ⟨true,2,1,15⟩ 2 2 :=
  board_join (by decide +kernel) s14360 s14361 s14362 s14363

theorem s19388 : Column true 26 5 39 57 :=
  table_pass (by decide +kernel)

theorem s15692 : Column true 4 1 263 285 :=
  table_pass (by decide +kernel)

theorem s18213 : Column true 12 1 107 125 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15694 : Column true 4 1 305 327 :=
  table_pass (by decide +kernel)

theorem s17859 : Column true 10 4 141 156 :=
  table_pass (by decide +kernel)

theorem s5520 : Chip ⟨false,4,1,5⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5521 : Chip ⟨false,4,1,5⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5522 : Chip ⟨false,4,1,5⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5523 : Chip ⟨false,4,1,5⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5519 : Ticket.Board ⟨false,4,1,5⟩ 0 2 :=
  board_join (by decide +kernel) s5520 s5521 s5522 s5523

theorem s19204 : Column true 22 9 51 67 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19272 : Column true 23 9 41 52 :=
  table_pass (by decide +kernel)

theorem s16988 : Column true 7 2 27 29 :=
  table_pass (by decide +kernel)

theorem s12520 : Ticket.Board ⟨true,1,0,38⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18115 : Column true 11 4 61 67 :=
  table_pass (by decide +kernel)

theorem s4016 : Column false 2 0 303 311 :=
  table_pass (by decide +kernel)

theorem s13186 : Column true 1 0 557 562 :=
  table_pass (by decide +kernel)

theorem s18955 : Column true 19 1 33 40 :=
  table_pass (by decide +kernel)

theorem s17027 : Column true 7 2 209 220 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18784 : Column true 17 2 46 54 :=
  table_pass (by decide +kernel)

theorem s18595 : Column true 15 1 78 88 :=
  table_pass (by decide +kernel)

theorem s15696 : Column true 4 1 351 373 :=
  table_pass (by decide +kernel)

theorem s7359 : Column false 9 1 16 18 :=
  table_pass (by decide +kernel)

theorem s19186 : Column true 22 6 22 29 :=
  table_pass (by decide +kernel)

theorem s18061 : Column true 11 3 18 21 :=
  table_pass (by decide +kernel)

theorem s3295 : Column false 1 0 449 454 :=
  table_pass (by decide +kernel)

theorem s17275 : Column true 8 3 29 31 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15678 : Column true 4 1 107 113 :=
  table_pass (by decide +kernel)

theorem s13122 : Column true 1 0 329 331 :=
  table_pass (by decide +kernel)

theorem s15474 : Column true 3 1 333 338 :=
  table_pass (by decide +kernel)

theorem s8791 : Column false 17 5 70 86 :=
  table_pass (by decide +kernel)

theorem s7846 : Column false 10 4 21 23 :=
  table_pass (by decide +kernel)

theorem s7322 : Column false 8 3 151 169 :=
  table_pass (by decide +kernel)

theorem s15475 : Column true 3 1 338 345 :=
  table_pass (by decide +kernel)

theorem s18337 : Column true 13 3 24 28 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5505 : Column false 3 1 494 505 :=
  table_pass (by decide +kernel)

theorem s9492 : Column false 29 13 39 51 :=
  table_pass (by decide +kernel)

theorem s8637 : Column false 15 6 26 41 :=
  table_pass (by decide +kernel)

theorem s16346 : Column true 5 2 163 171 :=
  table_pass (by decide +kernel)

theorem s17357 : Column true 9 1 52 55 :=
  table_pass (by decide +kernel)

theorem s14581 : Column true 2 1 189 193 :=
  table_pass (by decide +kernel)

theorem s19447 : Column true 27 8 51 60 :=
  table_pass (by decide +kernel)

theorem s19363 : Column true 25 11 32 38 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9141 : Column false 22 3 37 53 :=
  table_pass (by decide +kernel)

theorem s19062 : Column true 20 7 25 31 :=
  table_pass (by decide +kernel)

theorem s15395 : Column true 3 1 105 106 :=
  table_pass (by decide +kernel)

theorem s18941 : Column true 18 8 79 89 :=
  table_pass (by decide +kernel)

theorem s8666 : Column false 15 7 85 94 :=
  table_pass (by decide +kernel)

theorem s19660 : Column true 34 4 34 46 :=
  table_pass (by decide +kernel)

theorem s16184 : Ticket.Board ⟨true,5,2,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6308 : Column false 5 2 46 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9344 : Column false 26 3 26 39 :=
  table_pass (by decide +kernel)

theorem s9125 : Column false 21 10 59 67 :=
  table_pass (by decide +kernel)

theorem s9048 : Column false 21 1 51 59 :=
  table_pass (by decide +kernel)

theorem s18313 : Column true 13 2 21 22 :=
  table_pass (by decide +kernel)

theorem s9056 : Column false 21 2 38 43 :=
  table_pass (by decide +kernel)

theorem s9020 : Column false 20 5 29 39 :=
  table_pass (by decide +kernel)

theorem s8067 : Column false 11 4 21 22 :=
  table_pass (by decide +kernel)

theorem s18197 : Column true 12 1 25 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9553 : Column false 31 11 42 54 :=
  table_pass (by decide +kernel)

theorem s9322 : Column false 25 9 35 43 :=
  table_pass (by decide +kernel)

theorem s8576 : Column false 15 2 41 45 :=
  table_pass (by decide +kernel)

theorem s16487 : Column true 6 1 51 53 :=
  table_pass (by decide +kernel)

theorem s6699 : Column false 6 3 37 49 :=
  table_pass (by decide +kernel)

theorem s5465 : Column false 3 1 213 218 :=
  table_pass (by decide +kernel)

theorem s2631 : Ticket.Board ⟨false,1,0,35⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5575 : Ticket.Board ⟨false,4,1,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19068 : Column true 20 9 20 25 :=
  table_pass (by decide +kernel)

theorem s19355 : Column true 25 8 57 64 :=
  table_pass (by decide +kernel)

theorem s12614 : Ticket.Board ⟨true,1,0,58⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17475 : Column true 9 2 42 43 :=
  table_pass (by decide +kernel)

theorem s3206 : Column false 1 0 223 226 :=
  table_pass (by decide +kernel)

theorem s4619 : Column false 2 1 189 193 :=
  table_pass (by decide +kernel)

theorem s8484 : Column false 14 4 37 43 :=
  table_pass (by decide +kernel)

theorem s18637 : Column true 15 4 26 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7635 : Column false 9 4 86 90 :=
  table_pass (by decide +kernel)

theorem s5405 : Column false 3 1 89 90 :=
  table_pass (by decide +kernel)

theorem s8418 : Column false 13 6 59 65 :=
  table_pass (by decide +kernel)

theorem s8116 : Column false 11 5 22 24 :=
  table_pass (by decide +kernel)

theorem s7169 : Column false 7 3 89 94 :=
  table_pass (by decide +kernel)

theorem s3235 : Column false 1 0 286 287 :=
  table_pass (by decide +kernel)

theorem s8144 : Column false 12 1 21 25 :=
  table_pass (by decide +kernel)

theorem s7610 : Column false 9 4 27 30 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4443 : Ticket.Board ⟨false,2,1,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s19309 : Column true 24 7 59 67 :=
  table_pass (by decide +kernel)

theorem s18836 : Column true 17 6 26 29 :=
  table_pass (by decide +kernel)

theorem s5455 : Column false 3 1 178 182 :=
  table_pass (by decide +kernel)

theorem s8539 : Column false 15 1 18 20 :=
  table_pass (by decide +kernel)

theorem s9619 : Column false 34 3 34 46 :=
  table_pass (by decide +kernel)

theorem s8411 : Column false 13 6 31 34 :=
  table_pass (by decide +kernel)

theorem s12672 : Ticket.Board ⟨true,1,0,70⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7310 : Column false 8 3 49 53 :=
  table_pass (by decide +kernel)

theorem s9309 : Column false 25 6 57 63 :=
  table_pass (by decide +kernel)

theorem s9497 : Column false 29 14 54 60 :=
  table_pass (by decide +kernel)

theorem s8035 : Column false 11 3 33 37 :=
  table_pass (by decide +kernel)

theorem s15423 : Column true 3 1 146 148 :=
  table_pass (by decide +kernel)

theorem s7053 : Ticket.Board ⟨false,7,3,8⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18692 : Column true 15 7 32 33 :=
  table_pass (by decide +kernel)

theorem s15149 : Ticket.Board ⟨true,3,1,25⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6386 : Column false 6 0 223 253 :=
  table_pass (by decide +kernel)

theorem s15141 : Ticket.Board ⟨true,3,1,24⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13036 : Column true 1 0 165 166 :=
  table_pass (by decide +kernel)

theorem s6887 : Column false 7 1 50 53 :=
  table_pass (by decide +kernel)

theorem s5101 : Ticket.Board ⟨false,3,1,16⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15146 : Ticket.Board ⟨true,3,1,25⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5752 : Ticket.Board ⟨false,5,0,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8752 : Column false 17 3 20 22 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15959 : Ticket.Board ⟨true,5,1,16⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6080 : Column false 5 1 78 79 :=
  table_pass (by decide +kernel)

theorem s8370 : Column false 13 5 30 32 :=
  table_pass (by decide +kernel)

theorem s8149 : Column false 12 1 33 35 :=
  table_pass (by decide +kernel)

theorem s17227 : Column true 8 1 187 193 :=
  table_pass (by decide +kernel)

theorem s9599 : Column false 33 8 43 49 :=
  table_pass (by decide +kernel)

theorem s6197 : Ticket.Board ⟨false,5,2,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12790 : Ticket.Board ⟨true,1,0,91⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9730 : Column false 39 14 39 45 :=
  table_pass (by decide +kernel)

theorem s7533 : Ticket.Board ⟨false,9,4,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18628 : Column true 15 3 94 103 :=
  table_pass (by decide +kernel)

theorem s14477 : Ticket.Board ⟨true,2,1,49⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16867 : Column true 7 1 25 26 :=
  table_pass (by decide +kernel)

theorem s12837 : Ticket.Board ⟨true,1,0,101⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16928 : Ticket.Board ⟨true,7,2,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14382 : Ticket.Board ⟨true,2,1,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19795 : Column true 40 19 40 48 :=
  table_pass (by decide +kernel)

theorem s12869 : Ticket.Board ⟨true,1,0,107⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15993 : Ticket.Board ⟨true,5,1,22⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16715 : Ticket.Board ⟨true,7,0,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s19563 : Column true 30 13 51 57 :=
  table_pass (by decide +kernel)

theorem s3649 : Ticket.Board ⟨false,2,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15642 : Ticket.Board ⟨true,4,1,29⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16707 : Ticket.Board ⟨true,7,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12929 : Ticket.Board ⟨true,1,0,119⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15929 : Ticket.Board ⟨true,5,1,8⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16593 : Ticket.Board ⟨true,6,2,23⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4515 : Ticket.Board ⟨false,2,1,45⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17193 : Ticket.Board ⟨true,8,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17437 : Ticket.Board ⟨true,9,2,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4691 : Ticket.Board ⟨false,3,0,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7732 : Ticket.Board ⟨false,10,2,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8003 : Column false 11 2 135 140 :=
  table_pass (by decide +kernel)

theorem s5178 : Ticket.Board ⟨false,3,1,26⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5805 : Ticket.Board ⟨false,5,0,22⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17837 : Ticket.Board ⟨true,10,4,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14684 : Ticket.Board ⟨true,3,0,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6689 : Ticket.Board ⟨false,6,3,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8109 : Ticket.Board ⟨false,11,5,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17446 : Ticket.Board ⟨true,9,2,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3077 : Ticket.Board ⟨false,1,0,122⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4555 : Ticket.Board ⟨false,2,1,55⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7692 : Ticket.Board ⟨false,10,1,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6239 : Ticket.Board ⟨false,5,2,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5264 : Ticket.Board ⟨false,3,1,38⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8702 : Column false 16 7 19 21 :=
  table_pass (by decide +kernel)

theorem s17094 : Ticket.Board ⟨true,7,3,20⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6251 : Ticket.Board ⟨false,5,2,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16291 : Ticket.Board ⟨true,5,2,34⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17822 : Ticket.Board ⟨true,10,4,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16860 : Ticket.Board ⟨true,7,1,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15167 : Ticket.Board ⟨true,3,1,28⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4718 : Ticket.Board ⟨false,3,0,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8386 : Ticket.Board ⟨false,13,6,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7586 : Ticket.Board ⟨false,9,4,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6607 : Ticket.Board ⟨false,6,2,25⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8023 : Ticket.Board ⟨false,11,3,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15336 : Ticket.Board ⟨true,3,1,52⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5292 : Ticket.Board ⟨false,3,1,44⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5364 : Ticket.Board ⟨false,3,1,53⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6039 : Ticket.Board ⟨false,5,1,30⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6479 : Ticket.Board ⟨false,6,1,25⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6629 : Ticket.Board ⟨false,6,2,29⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6995 : Ticket.Board ⟨false,7,2,26⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17316 : Ticket.Board ⟨true,9,1,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14437 : Ticket.Board ⟨true,2,1,37⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7964 : Column false 11 1 138 140 :=
  table_pass (by decide +kernel)

theorem s6996 : Ticket.Board ⟨false,7,2,26⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15812 : Ticket.Board ⟨true,5,0,29⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14469 : Ticket.Board ⟨true,2,1,45⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2710 : Ticket.Board ⟨false,1,0,47⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2744 : Ticket.Board ⟨false,1,0,58⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7459 : Ticket.Board ⟨false,9,2,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12748 : Ticket.Board ⟨true,1,0,83⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2787 : Ticket.Board ⟨false,1,0,65⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12792 : Ticket.Board ⟨true,1,0,91⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16840 : Ticket.Board ⟨true,7,1,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2658 : Ticket.Board ⟨false,1,0,39⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12964 : Ticket.Board ⟨true,1,0,130⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4563 : Ticket.Board ⟨false,2,1,57⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3117 : Ticket.Board ⟨false,1,0,133⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4379 : Column false 2 1 12 15 :=
  table_pass (by decide +kernel)

theorem s6432 : Column false 6 1 14 15 :=
  table_pass (by decide +kernel)

theorem s8139 : Column false 12 0 12 128 :=
  table_pass (by decide +kernel)

theorem s9665 : Column false 36 8 36 45 :=
  table_pass (by decide +kernel)

theorem s9800 : Column false 43 0 43 36 :=
  table_pass (by decide +kernel)

theorem s9863 : Column false 45 18 45 42 :=
  table_pass (by decide +kernel)

theorem s14398 : Column true 2 1 22 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16464 : Column true 6 1 20 23 :=
  table_pass (by decide +kernel)

theorem s18221 : Column true 12 4 12 130 :=
  table_pass (by decide +kernel)

theorem s19707 : Column true 36 10 36 46 :=
  table_pass (by decide +kernel)

theorem s19842 : Column true 43 2 43 36 :=
  table_pass (by decide +kernel)

theorem s19905 : Column true 45 20 45 44 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
