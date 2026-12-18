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
theorem s949 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s950 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s948 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s949 s950

theorem s952 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s953 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s951 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s952 s953

theorem s947 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s948 s951

theorem s956 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s957 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s955 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s956 s957

theorem s958 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s954 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s955 s958

theorem s946 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s947 s954

theorem s962 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s963 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s961 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s962 s963

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s964 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s960 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s961 s964

theorem s965 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s959 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [true] :=
  chip_split (by decide +kernel) s960 s965

theorem s945 : Chip ⟨false,1,0,2⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s946 s959

theorem s966 : Chip ⟨false,1,0,2⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s971 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s972 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s970 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s971 s972

theorem s974 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s975 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s973 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s974 s975

theorem s969 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s970 s973

theorem s978 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s979 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s977 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s978 s979

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s980 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s976 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s977 s980

theorem s968 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [false] :=
  chip_split (by decide +kernel) s969 s976

theorem s984 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s985 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s983 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s984 s985

theorem s986 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s982 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s983 s986

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s987 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s981 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [true] :=
  chip_split (by decide +kernel) s982 s987

theorem s967 : Chip ⟨false,1,0,2⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s968 s981

theorem s988 : Chip ⟨false,1,0,2⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s944 : Ticket.Board ⟨false,1,0,2⟩ 0 1 :=
  board_join (by decide +kernel) s945 s966 s967 s988

theorem s13425 : Chip ⟨true,2,0,5⟩ 2 1 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s13426 : Chip ⟨true,2,0,5⟩ 2 1 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13424 : Chip ⟨true,2,0,5⟩ 2 1 1 2 [false] :=
  chip_split (by decide +kernel) s13425 s13426

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13428 : Chip ⟨true,2,0,5⟩ 2 1 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s13429 : Chip ⟨true,2,0,5⟩ 2 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s13427 : Chip ⟨true,2,0,5⟩ 2 1 1 2 [true] :=
  chip_split (by decide +kernel) s13428 s13429

theorem s13423 : Chip ⟨true,2,0,5⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s13424 s13427

theorem s13432 : Chip ⟨true,2,0,5⟩ 2 1 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s13433 : Chip ⟨true,2,0,5⟩ 2 1 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13431 : Chip ⟨true,2,0,5⟩ 2 1 1 1 [false] :=
  chip_split (by decide +kernel) s13432 s13433

theorem s13435 : Chip ⟨true,2,0,5⟩ 2 1 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13436 : Chip ⟨true,2,0,5⟩ 2 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s13434 : Chip ⟨true,2,0,5⟩ 2 1 1 1 [true] :=
  chip_split (by decide +kernel) s13435 s13436

theorem s13430 : Chip ⟨true,2,0,5⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s13431 s13434

theorem s13437 : Chip ⟨true,2,0,5⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13438 : Chip ⟨true,2,0,5⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13422 : Ticket.Board ⟨true,2,0,5⟩ 2 1 :=
  board_join (by decide +kernel) s13423 s13430 s13437 s13438

theorem s13511 : Chip ⟨true,2,0,7⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13512 : Chip ⟨true,2,0,7⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13510 : Chip ⟨true,2,0,7⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s13511 s13512

theorem s13514 : Chip ⟨true,2,0,7⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13515 : Chip ⟨true,2,0,7⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13513 : Chip ⟨true,2,0,7⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s13514 s13515

theorem s13516 : Chip ⟨true,2,0,7⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13517 : Chip ⟨true,2,0,7⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13509 : Ticket.Board ⟨true,2,0,7⟩ 2 1 :=
  board_join (by decide +kernel) s13510 s13513 s13516 s13517

theorem s14804 : Chip ⟨true,3,1,5⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14805 : Chip ⟨true,3,1,5⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14803 : Chip ⟨true,3,1,5⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s14804 s14805

theorem s14807 : Chip ⟨true,3,1,5⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14808 : Chip ⟨true,3,1,5⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14806 : Chip ⟨true,3,1,5⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s14807 s14808

theorem s14809 : Chip ⟨true,3,1,5⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14810 : Chip ⟨true,3,1,5⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14802 : Ticket.Board ⟨true,3,1,5⟩ 0 1 :=
  board_join (by decide +kernel) s14803 s14806 s14809 s14810

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11777 : Chip ⟨true,1,0,7⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11779 : Chip ⟨true,1,0,7⟩ 1 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11780 : Chip ⟨true,1,0,7⟩ 1 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11778 : Chip ⟨true,1,0,7⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s11779 s11780

theorem s11782 : Chip ⟨true,1,0,7⟩ 1 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11783 : Chip ⟨true,1,0,7⟩ 1 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11781 : Chip ⟨true,1,0,7⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s11782 s11783

theorem s11784 : Chip ⟨true,1,0,7⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11776 : Ticket.Board ⟨true,1,0,7⟩ 1 2 :=
  board_join (by decide +kernel) s11777 s11778 s11781 s11784

theorem s12239 : Chip ⟨true,1,0,19⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12240 : Chip ⟨true,1,0,19⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12238 : Chip ⟨true,1,0,19⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s12239 s12240

theorem s12241 : Chip ⟨true,1,0,19⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12243 : Chip ⟨true,1,0,19⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12244 : Chip ⟨true,1,0,19⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12242 : Chip ⟨true,1,0,19⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s12243 s12244

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12245 : Chip ⟨true,1,0,19⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12237 : Ticket.Board ⟨true,1,0,19⟩ 2 2 :=
  board_join (by decide +kernel) s12238 s12241 s12242 s12245

theorem s14626 : Column true 2 1 731 751 :=
  table_pass (by decide +kernel)

theorem s3395 : Column false 1 0 1290 1302 :=
  table_pass (by decide +kernel)

theorem s13194 : Column true 1 0 601 610 :=
  table_pass (by decide +kernel)

theorem s2304 : Chip ⟨false,1,0,17⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2305 : Chip ⟨false,1,0,17⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2303 : Chip ⟨false,1,0,17⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s2304 s2305

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2306 : Chip ⟨false,1,0,17⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2308 : Chip ⟨false,1,0,17⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2309 : Chip ⟨false,1,0,17⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2307 : Chip ⟨false,1,0,17⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s2308 s2309

theorem s2310 : Chip ⟨false,1,0,17⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2302 : Ticket.Board ⟨false,1,0,17⟩ 2 1 :=
  board_join (by decide +kernel) s2303 s2306 s2307 s2310

theorem s13184 : Column true 1 0 545 553 :=
  table_pass (by decide +kernel)

theorem s3371 : Column false 1 0 973 983 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2392 : Chip ⟨false,1,0,22⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2393 : Chip ⟨false,1,0,22⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2395 : Chip ⟨false,1,0,22⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2396 : Chip ⟨false,1,0,22⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2394 : Chip ⟨false,1,0,22⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s2395 s2396

theorem s2397 : Chip ⟨false,1,0,22⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2391 : Ticket.Board ⟨false,1,0,22⟩ 0 0 :=
  board_join (by decide +kernel) s2392 s2393 s2394 s2397

theorem s4020 : Column false 2 0 337 349 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17883 : Column true 10 5 21 23 :=
  table_pass (by decide +kernel)

theorem s13651 : Chip ⟨true,2,0,17⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13652 : Chip ⟨true,2,0,17⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13653 : Chip ⟨true,2,0,17⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13654 : Chip ⟨true,2,0,17⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13650 : Ticket.Board ⟨true,2,0,17⟩ 2 2 :=
  board_join (by decide +kernel) s13651 s13652 s13653 s13654

theorem s19266 : Column true 23 8 54 66 :=
  table_pass (by decide +kernel)

theorem s18287 : Column true 13 1 13 15 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17295 : Column true 8 3 147 167 :=
  table_pass (by decide +kernel)

theorem s19242 : Column true 23 4 46 57 :=
  table_pass (by decide +kernel)

theorem s16104 : Column true 5 1 282 294 :=
  table_pass (by decide +kernel)

theorem s19485 : Column true 28 11 41 60 :=
  table_pass (by decide +kernel)

theorem s18245 : Column true 12 5 19 21 :=
  table_pass (by decide +kernel)

theorem s3680 : Chip ⟨false,2,0,13⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3681 : Chip ⟨false,2,0,13⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3682 : Chip ⟨false,2,0,13⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3683 : Chip ⟨false,2,0,13⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3679 : Ticket.Board ⟨false,2,0,13⟩ 0 0 :=
  board_join (by decide +kernel) s3680 s3681 s3682 s3683

theorem s19566 : Column true 30 14 45 58 :=
  table_pass (by decide +kernel)

theorem s18949 : Column true 19 0 61 71 :=
  table_pass (by decide +kernel)

theorem s17853 : Column true 10 4 69 77 :=
  table_pass (by decide +kernel)

theorem s3958 : Column false 2 0 79 83 :=
  table_pass (by decide +kernel)

theorem s19199 : Column true 22 8 41 57 :=
  table_pass (by decide +kernel)

theorem s19415 : Column true 26 13 51 66 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18598 : Column true 15 2 15 17 :=
  table_pass (by decide +kernel)

theorem s15677 : Column true 4 1 101 107 :=
  table_pass (by decide +kernel)

theorem s12491 : Ticket.Board ⟨true,1,0,35⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14558 : Column true 2 1 111 115 :=
  table_pass (by decide +kernel)

theorem s17934 : Column true 11 0 62 70 :=
  table_pass (by decide +kernel)

theorem s8065 : Column false 11 4 18 19 :=
  table_pass (by decide +kernel)

theorem s18676 : Column true 15 6 41 59 :=
  table_pass (by decide +kernel)

theorem s7043 : Column false 7 2 198 213 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6487 : Column false 6 1 26 29 :=
  table_pass (by decide +kernel)

theorem s3328 : Column false 1 0 610 614 :=
  table_pass (by decide +kernel)

theorem s18737 : Column true 16 5 83 98 :=
  table_pass (by decide +kernel)

theorem s15434 : Column true 3 1 169 172 :=
  table_pass (by decide +kernel)

theorem s18210 : Column true 12 1 77 85 :=
  table_pass (by decide +kernel)

theorem s18116 : Column true 11 4 67 73 :=
  table_pass (by decide +kernel)

theorem s18281 : Column true 13 0 59 67 :=
  table_pass (by decide +kernel)

theorem s18368 : Column true 13 4 23 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12723 : Column true 1 0 78 79 :=
  table_pass (by decide +kernel)

theorem s13891 : Column true 2 0 143 145 :=
  table_pass (by decide +kernel)

theorem s4631 : Column false 2 1 261 271 :=
  table_pass (by decide +kernel)

theorem s3186 : Column false 1 0 194 195 :=
  table_pass (by decide +kernel)

theorem s14388 : Ticket.Board ⟨true,2,1,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19201 : Column true 22 9 22 31 :=
  table_pass (by decide +kernel)

theorem s19162 : Column true 22 0 22 31 :=
  table_pass (by decide +kernel)

theorem s16652 : Column true 6 2 143 149 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6489 : Column false 6 1 31 33 :=
  table_pass (by decide +kernel)

theorem s16191 : Ticket.Board ⟨true,5,2,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15851 : Column true 5 0 143 151 :=
  table_pass (by decide +kernel)

theorem s17485 : Column true 9 2 62 65 :=
  table_pass (by decide +kernel)

theorem s9339 : Column false 26 1 26 41 :=
  table_pass (by decide +kernel)

theorem s5679 : Column false 4 1 45 47 :=
  table_pass (by decide +kernel)

theorem s7410 : Column false 9 1 140 150 :=
  table_pass (by decide +kernel)

theorem s9047 : Column false 21 1 44 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8226 : Column false 13 0 53 61 :=
  table_pass (by decide +kernel)

theorem s16176 : Ticket.Board ⟨true,5,2,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17217 : Column true 8 1 69 75 :=
  table_pass (by decide +kernel)

theorem s5862 : Column false 5 0 154 163 :=
  table_pass (by decide +kernel)

theorem s8502 : Column false 14 5 71 87 :=
  table_pass (by decide +kernel)

theorem s15448 : Column true 3 1 212 214 :=
  table_pass (by decide +kernel)

theorem s18729 : Column true 16 5 16 21 :=
  table_pass (by decide +kernel)

theorem s12580 : Ticket.Board ⟨true,1,0,47⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3250 : Column false 1 0 317 319 :=
  table_pass (by decide +kernel)

theorem s3255 : Column false 1 0 329 331 :=
  table_pass (by decide +kernel)

theorem s6336 : Column false 5 2 106 111 :=
  table_pass (by decide +kernel)

theorem s17596 : Column true 9 4 33 34 :=
  table_pass (by decide +kernel)

theorem s13105 : Column true 1 0 293 295 :=
  table_pass (by decide +kernel)

theorem s8554 : Column false 15 1 56 61 :=
  table_pass (by decide +kernel)

theorem s7716 : Column false 10 1 49 59 :=
  table_pass (by decide +kernel)

theorem s8278 : Column false 13 2 51 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8372 : Column false 13 5 35 38 :=
  table_pass (by decide +kernel)

theorem s7798 : Column false 10 3 31 35 :=
  table_pass (by decide +kernel)

theorem s15399 : Column true 3 1 110 112 :=
  table_pass (by decide +kernel)

theorem s19772 : Column true 39 16 39 46 :=
  table_pass (by decide +kernel)

theorem s8151 : Column false 12 1 37 41 :=
  table_pass (by decide +kernel)

theorem s8124 : Column false 11 5 42 46 :=
  table_pass (by decide +kernel)

theorem s5447 : Column false 3 1 157 160 :=
  table_pass (by decide +kernel)

theorem s16405 : Ticket.Board ⟨true,6,1,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6333 : Column false 5 2 97 101 :=
  table_pass (by decide +kernel)

theorem s5051 : Ticket.Board ⟨false,3,1,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7955 : Column false 11 1 61 69 :=
  table_pass (by decide +kernel)

theorem s12646 : Ticket.Board ⟨true,1,0,62⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8907 : Column false 19 0 29 34 :=
  table_pass (by decide +kernel)

theorem s9130 : Column false 22 1 22 35 :=
  table_pass (by decide +kernel)

theorem s7024 : Column false 7 2 69 74 :=
  table_pass (by decide +kernel)

theorem s7811 : Column false 10 3 139 155 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8538 : Column false 15 1 17 18 :=
  table_pass (by decide +kernel)

theorem s8743 : Column false 17 2 30 33 :=
  table_pass (by decide +kernel)

theorem s7501 : Column false 9 2 61 63 :=
  table_pass (by decide +kernel)

theorem s15587 : Ticket.Board ⟨true,4,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2221 : Ticket.Board ⟨false,1,0,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17047 : Ticket.Board ⟨true,7,3,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7718 : Column false 10 1 65 71 :=
  table_pass (by decide +kernel)

theorem s16699 : Ticket.Board ⟨true,7,0,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17848 : Column true 10 4 45 47 :=
  table_pass (by decide +kernel)

theorem s17763 : Column true 10 2 45 47 :=
  table_pass (by decide +kernel)

theorem s1810 : Ticket.Board ⟨false,1,0,6⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15721 : Ticket.Board ⟨true,5,0,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4669 : Ticket.Board ⟨false,3,0,5⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8703 : Column false 16 7 21 23 :=
  table_pass (by decide +kernel)

theorem s9239 : Column false 23 10 23 30 :=
  table_pass (by decide +kernel)

theorem s8914 : Column false 19 1 21 24 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19547 : Column true 30 5 43 53 :=
  table_pass (by decide +kernel)

theorem s8560 : Column false 15 1 98 103 :=
  table_pass (by decide +kernel)

theorem s3795 : Ticket.Board ⟨false,2,0,29⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16930 : Ticket.Board ⟨true,7,2,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6407 : Ticket.Board ⟨false,6,1,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s13747 : Ticket.Board ⟨true,2,0,43⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5140 : Ticket.Board ⟨false,3,1,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8368 : Column false 13 5 26 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5104 : Ticket.Board ⟨false,3,1,16⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15604 : Ticket.Board ⟨true,4,1,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5597 : Ticket.Board ⟨false,4,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5130 : Ticket.Board ⟨false,3,1,20⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2762 : Ticket.Board ⟨false,1,0,61⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17808 : Ticket.Board ⟨true,10,4,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4735 : Column false 3 0 37 38 :=
  table_pass (by decide +kernel)

theorem s7987 : Column false 11 2 33 34 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14659 : Ticket.Board ⟨true,3,0,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3833 : Ticket.Board ⟨false,2,0,37⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12415 : Ticket.Board ⟨true,1,0,30⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16703 : Ticket.Board ⟨true,7,0,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15062 : Ticket.Board ⟨true,3,1,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15978 : Ticket.Board ⟨true,5,1,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7075 : Ticket.Board ⟨false,7,3,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14367 : Ticket.Board ⟨true,2,1,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14652 : Ticket.Board ⟨true,3,0,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6413 : Ticket.Board ⟨false,6,1,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18132 : Ticket.Board ⟨true,11,5,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2846 : Ticket.Board ⟨false,1,0,77⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18351 : Column true 13 3 115 119 :=
  table_pass (by decide +kernel)

theorem s2864 : Ticket.Board ⟨false,1,0,79⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15106 : Ticket.Board ⟨true,3,1,20⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2940 : Ticket.Board ⟨false,1,0,94⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12992 : Ticket.Board ⟨true,1,0,134⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17074 : Ticket.Board ⟨true,7,3,16⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17324 : Ticket.Board ⟨true,9,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17959 : Ticket.Board ⟨true,11,1,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16276 : Ticket.Board ⟨true,5,2,30⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16586 : Ticket.Board ⟨true,6,2,23⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12972 : Ticket.Board ⟨true,1,0,131⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6799 : Ticket.Board ⟨false,7,1,8⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5157 : Ticket.Board ⟨false,3,1,24⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12395 : Ticket.Board ⟨true,1,0,29⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7275 : Ticket.Board ⟨false,8,3,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2953 : Ticket.Board ⟨false,1,0,97⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16040 : Ticket.Board ⟨true,5,1,31⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16230 : Ticket.Board ⟨true,5,2,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17756 : Column true 10 2 25 27 :=
  table_pass (by decide +kernel)

theorem s15327 : Ticket.Board ⟨true,3,1,50⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17660 : Ticket.Board ⟨true,10,0,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16977 : Ticket.Board ⟨true,7,2,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15263 : Ticket.Board ⟨true,3,1,41⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3007 : Ticket.Board ⟨false,1,0,109⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5218 : Ticket.Board ⟨false,3,1,32⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3047 : Ticket.Board ⟨false,1,0,115⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17646 : Ticket.Board ⟨true,10,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7581 : Ticket.Board ⟨false,9,4,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14404 : Ticket.Board ⟨true,2,1,27⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7356 : Ticket.Board ⟨false,9,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3943 : Ticket.Board ⟨false,2,0,71⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5663 : Ticket.Board ⟨false,4,1,33⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6265 : Ticket.Board ⟨false,5,2,27⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17582 : Ticket.Board ⟨true,9,4,18⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8178 : Ticket.Board ⟨false,12,5,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12507 : Ticket.Board ⟨true,1,0,37⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15331 : Ticket.Board ⟨true,3,1,52⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8314 : Ticket.Board ⟨false,13,4,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17454 : Ticket.Board ⟨true,9,2,18⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s19319 : Column true 24 11 69 70 :=
  table_pass (by decide +kernel)

theorem s7352 : Ticket.Board ⟨false,9,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12568 : Ticket.Board ⟨true,1,0,46⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16740 : Ticket.Board ⟨true,7,0,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6599 : Ticket.Board ⟨false,6,2,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14676 : Ticket.Board ⟨true,3,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7438 : Ticket.Board ⟨false,9,2,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9556 : Column false 31 12 53 55 :=
  table_pass (by decide +kernel)

theorem s17444 : Ticket.Board ⟨true,9,2,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12589 : Ticket.Board ⟨true,1,0,53⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14459 : Ticket.Board ⟨true,2,1,43⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16850 : Ticket.Board ⟨true,7,1,20⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6040 : Ticket.Board ⟨false,5,1,30⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16470 : Ticket.Board ⟨true,6,1,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12739 : Ticket.Board ⟨true,1,0,82⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4690 : Ticket.Board ⟨false,3,0,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12781 : Ticket.Board ⟨true,1,0,89⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4495 : Ticket.Board ⟨false,2,1,39⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4506 : Ticket.Board ⟨false,2,1,43⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6734 : Ticket.Board ⟨false,7,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12986 : Ticket.Board ⟨true,1,0,133⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6746 : Ticket.Board ⟨false,7,0,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3070 : Column false 1 0 120 122 :=
  table_pass (by decide +kernel)

theorem s5600 : Column false 4 1 16 17 :=
  table_pass (by decide +kernel)

theorem s7255 : Column false 8 2 8 193 :=
  table_pass (by decide +kernel)

theorem s9386 : Column false 27 3 27 58 :=
  table_pass (by decide +kernel)

theorem s9762 : Column false 41 5 41 39 :=
  table_pass (by decide +kernel)

theorem s9837 : Column false 44 15 44 41 :=
  table_pass (by decide +kernel)

theorem s13528 : Column true 2 0 8 11 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15623 : Column true 4 1 24 27 :=
  table_pass (by decide +kernel)

theorem s17300 : Column true 9 1 9 10 :=
  table_pass (by decide +kernel)

theorem s19448 : Column true 27 9 27 60 :=
  table_pass (by decide +kernel)

theorem s19804 : Column true 41 7 41 39 :=
  table_pass (by decide +kernel)

theorem s19879 : Column true 44 17 44 42 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
