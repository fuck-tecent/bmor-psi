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
theorem s1415 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1416 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1414 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s1415 s1416

theorem s1418 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1419 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1417 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s1418 s1419

theorem s1413 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s1414 s1417

theorem s1422 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1423 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1421 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s1422 s1423

theorem s1424 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1420 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [true] :=
  chip_split (by decide +kernel) s1421 s1424

theorem s1412 : Chip ⟨false,1,0,3⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s1413 s1420

theorem s1428 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1429 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1427 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s1428 s1429

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1431 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1432 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1430 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s1431 s1432

theorem s1426 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [false] :=
  chip_split (by decide +kernel) s1427 s1430

theorem s1435 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1436 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1434 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s1435 s1436

theorem s1437 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1433 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [true] :=
  chip_split (by decide +kernel) s1434 s1437

theorem s1425 : Chip ⟨false,1,0,3⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s1426 s1433

theorem s1438 : Chip ⟨false,1,0,3⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1439 : Chip ⟨false,1,0,3⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1411 : Ticket.Board ⟨false,1,0,3⟩ 0 2 :=
  board_join (by decide +kernel) s1412 s1425 s1438 s1439

theorem s11822 : Chip ⟨true,1,0,7⟩ 2 2 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11823 : Chip ⟨true,1,0,7⟩ 2 2 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11821 : Chip ⟨true,1,0,7⟩ 2 2 1 2 [false] :=
  chip_split (by decide +kernel) s11822 s11823

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11825 : Chip ⟨true,1,0,7⟩ 2 2 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11826 : Chip ⟨true,1,0,7⟩ 2 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11824 : Chip ⟨true,1,0,7⟩ 2 2 1 2 [true] :=
  chip_split (by decide +kernel) s11825 s11826

theorem s11820 : Chip ⟨true,1,0,7⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s11821 s11824

theorem s11827 : Chip ⟨true,1,0,7⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11830 : Chip ⟨true,1,0,7⟩ 2 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11831 : Chip ⟨true,1,0,7⟩ 2 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11829 : Chip ⟨true,1,0,7⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s11830 s11831

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11833 : Chip ⟨true,1,0,7⟩ 2 2 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11834 : Chip ⟨true,1,0,7⟩ 2 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11832 : Chip ⟨true,1,0,7⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s11833 s11834

theorem s11828 : Chip ⟨true,1,0,7⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s11829 s11832

theorem s11835 : Chip ⟨true,1,0,7⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11819 : Ticket.Board ⟨true,1,0,7⟩ 2 2 :=
  board_join (by decide +kernel) s11820 s11827 s11828 s11835

theorem s11994 : Chip ⟨true,1,0,11⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s11995 : Chip ⟨true,1,0,11⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11993 : Chip ⟨true,1,0,11⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s11994 s11995

theorem s11996 : Chip ⟨true,1,0,11⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11998 : Chip ⟨true,1,0,11⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11999 : Chip ⟨true,1,0,11⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11997 : Chip ⟨true,1,0,11⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s11998 s11999

theorem s12000 : Chip ⟨true,1,0,11⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11992 : Ticket.Board ⟨true,1,0,11⟩ 2 2 :=
  board_join (by decide +kernel) s11993 s11996 s11997 s12000

theorem s14755 : Chip ⟨true,3,1,4⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14756 : Chip ⟨true,3,1,4⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14754 : Chip ⟨true,3,1,4⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s14755 s14756

theorem s14758 : Chip ⟨true,3,1,4⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14759 : Chip ⟨true,3,1,4⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14757 : Chip ⟨true,3,1,4⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s14758 s14759

theorem s14760 : Chip ⟨true,3,1,4⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14761 : Chip ⟨true,3,1,4⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14753 : Ticket.Board ⟨true,3,1,4⟩ 0 2 :=
  board_join (by decide +kernel) s14754 s14757 s14760 s14761

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13389 : Chip ⟨true,2,0,5⟩ 1 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13390 : Chip ⟨true,2,0,5⟩ 1 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s13388 : Chip ⟨true,2,0,5⟩ 1 1 1 2 [] :=
  chip_split (by decide +kernel) s13389 s13390

theorem s13391 : Chip ⟨true,2,0,5⟩ 1 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13393 : Chip ⟨true,2,0,5⟩ 1 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13394 : Chip ⟨true,2,0,5⟩ 1 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13392 : Chip ⟨true,2,0,5⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s13393 s13394

theorem s13395 : Chip ⟨true,2,0,5⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13387 : Ticket.Board ⟨true,2,0,5⟩ 1 1 :=
  board_join (by decide +kernel) s13388 s13391 s13392 s13395

theorem s13321 : Chip ⟨true,2,0,3⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13322 : Chip ⟨true,2,0,3⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s13320 : Chip ⟨true,2,0,3⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s13321 s13322

theorem s13324 : Chip ⟨true,2,0,3⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13325 : Chip ⟨true,2,0,3⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13323 : Chip ⟨true,2,0,3⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s13324 s13325

theorem s13326 : Chip ⟨true,2,0,3⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13327 : Chip ⟨true,2,0,3⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13319 : Ticket.Board ⟨true,2,0,3⟩ 2 1 :=
  board_join (by decide +kernel) s13320 s13323 s13326 s13327

theorem s15510 : Chip ⟨true,4,1,5⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s15511 : Chip ⟨true,4,1,5⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s15509 : Chip ⟨true,4,1,5⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s15510 s15511

theorem s15513 : Chip ⟨true,4,1,5⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s15514 : Chip ⟨true,4,1,5⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s15512 : Chip ⟨true,4,1,5⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s15513 s15514

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15515 : Chip ⟨true,4,1,5⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15516 : Chip ⟨true,4,1,5⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15508 : Ticket.Board ⟨true,4,1,5⟩ 0 1 :=
  board_join (by decide +kernel) s15509 s15512 s15515 s15516

theorem s3393 : Column false 1 0 1259 1273 :=
  table_pass (by decide +kernel)

theorem s3378 : Column false 1 0 1051 1066 :=
  table_pass (by decide +kernel)

theorem s13215 : Column true 1 0 754 761 :=
  table_pass (by decide +kernel)

theorem s13201 : Column true 1 0 649 658 :=
  table_pass (by decide +kernel)

theorem s17333 : Column true 9 1 16 18 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2354 : Chip ⟨false,1,0,19⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2355 : Chip ⟨false,1,0,19⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2353 : Chip ⟨false,1,0,19⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s2354 s2355

theorem s2356 : Chip ⟨false,1,0,19⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2358 : Chip ⟨false,1,0,19⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2359 : Chip ⟨false,1,0,19⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2357 : Chip ⟨false,1,0,19⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s2358 s2359

theorem s2360 : Chip ⟨false,1,0,19⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2352 : Ticket.Board ⟨false,1,0,19⟩ 2 0 :=
  board_join (by decide +kernel) s2353 s2356 s2357 s2360

theorem s14586 : Column true 2 1 215 223 :=
  table_pass (by decide +kernel)

theorem s13301 : Chip ⟨true,2,0,3⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13302 : Chip ⟨true,2,0,3⟩ 1 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13303 : Chip ⟨true,2,0,3⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13304 : Chip ⟨true,2,0,3⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13300 : Ticket.Board ⟨true,2,0,3⟩ 1 1 :=
  board_join (by decide +kernel) s13301 s13302 s13303 s13304

theorem s15866 : Chip ⟨true,5,1,6⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15867 : Chip ⟨true,5,1,6⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15868 : Chip ⟨true,5,1,6⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15869 : Chip ⟨true,5,1,6⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15865 : Ticket.Board ⟨true,5,1,6⟩ 0 0 :=
  board_join (by decide +kernel) s15866 s15867 s15868 s15869

theorem s18026 : Column true 11 2 109 123 :=
  table_pass (by decide +kernel)

theorem s19030 : Column true 19 8 66 78 :=
  table_pass (by decide +kernel)

theorem s19580 : Column true 31 6 31 42 :=
  table_pass (by decide +kernel)

theorem s17164 : Column true 7 3 190 202 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13150 : Column true 1 0 403 407 :=
  table_pass (by decide +kernel)

theorem s16922 : Column true 7 2 10 11 :=
  table_pass (by decide +kernel)

theorem s3698 : Chip ⟨false,2,0,13⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3699 : Chip ⟨false,2,0,13⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3700 : Chip ⟨false,2,0,13⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3701 : Chip ⟨false,2,0,13⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3697 : Ticket.Board ⟨false,2,0,13⟩ 2 0 :=
  board_join (by decide +kernel) s3698 s3699 s3700 s3701

theorem s19562 : Column true 30 13 39 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18380 : Column true 13 4 73 81 :=
  table_pass (by decide +kernel)

theorem s19693 : Column true 35 16 35 46 :=
  table_pass (by decide +kernel)

theorem s16901 : Column true 7 1 117 126 :=
  table_pass (by decide +kernel)

theorem s19611 : Column true 32 7 32 50 :=
  table_pass (by decide +kernel)

theorem s15857 : Column true 5 0 206 218 :=
  table_pass (by decide +kernel)

theorem s14290 : Ticket.Board ⟨true,2,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s19541 : Column true 30 2 39 51 :=
  table_pass (by decide +kernel)

theorem s15855 : Column true 5 0 182 194 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18868 : Column true 17 8 51 58 :=
  table_pass (by decide +kernel)

theorem s18986 : Column true 19 4 47 54 :=
  table_pass (by decide +kernel)

theorem s18757 : Column true 17 0 41 47 :=
  table_pass (by decide +kernel)

theorem s19108 : Column true 21 4 49 55 :=
  table_pass (by decide +kernel)

theorem s19636 : Column true 33 8 33 42 :=
  table_pass (by decide +kernel)

theorem s19358 : Column true 25 9 35 43 :=
  table_pass (by decide +kernel)

theorem s14377 : Ticket.Board ⟨true,2,1,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19081 : Column true 21 1 30 35 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19315 : Column true 24 11 31 37 :=
  table_pass (by decide +kernel)

theorem s19653 : Column true 33 16 33 39 :=
  table_pass (by decide +kernel)

theorem s8001 : Column false 11 2 109 123 :=
  table_pass (by decide +kernel)

theorem s6115 : Column false 5 1 267 280 :=
  table_pass (by decide +kernel)

theorem s19539 : Column true 30 1 41 52 :=
  table_pass (by decide +kernel)

theorem s5389 : Column false 3 1 65 66 :=
  table_pass (by decide +kernel)

theorem s19714 : Column true 36 17 36 51 :=
  table_pass (by decide +kernel)

theorem s16680 : Column true 6 3 25 31 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17971 : Column true 11 1 29 33 :=
  table_pass (by decide +kernel)

theorem s6793 : Column false 7 0 202 219 :=
  table_pass (by decide +kernel)

theorem s3222 : Column false 1 0 255 258 :=
  table_pass (by decide +kernel)

theorem s6680 : Column false 6 2 231 245 :=
  table_pass (by decide +kernel)

theorem s18477 : Column true 14 2 19 21 :=
  table_pass (by decide +kernel)

theorem s16318 : Column true 5 2 63 66 :=
  table_pass (by decide +kernel)

theorem s8979 : Column false 19 7 57 68 :=
  table_pass (by decide +kernel)

theorem s7847 : Column false 10 4 23 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19218 : Column true 23 0 23 31 :=
  table_pass (by decide +kernel)

theorem s18610 : Column true 15 2 34 37 :=
  table_pass (by decide +kernel)

theorem s19182 : Column true 22 5 22 29 :=
  table_pass (by decide +kernel)

theorem s17935 : Column true 11 0 70 74 :=
  table_pass (by decide +kernel)

theorem s15665 : Column true 4 1 57 59 :=
  table_pass (by decide +kernel)

theorem s16185 : Ticket.Board ⟨true,5,2,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18929 : Column true 18 8 18 21 :=
  table_pass (by decide +kernel)

theorem s15051 : Ticket.Board ⟨true,3,1,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9394 : Column false 27 5 37 44 :=
  table_pass (by decide +kernel)

theorem s9256 : Column false 24 1 39 53 :=
  table_pass (by decide +kernel)

theorem s15845 : Column true 5 0 106 109 :=
  table_pass (by decide +kernel)

theorem s9431 : Column false 28 3 28 41 :=
  table_pass (by decide +kernel)

theorem s7642 : Column false 9 4 125 133 :=
  table_pass (by decide +kernel)

theorem s9096 : Column false 21 7 50 58 :=
  table_pass (by decide +kernel)

theorem s15393 : Column true 3 1 102 104 :=
  table_pass (by decide +kernel)

theorem s7397 : Column false 9 1 70 74 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14570 : Column true 2 1 147 151 :=
  table_pass (by decide +kernel)

theorem s8685 : Column false 16 3 33 41 :=
  table_pass (by decide +kernel)

theorem s9501 : Column false 30 2 30 39 :=
  table_pass (by decide +kernel)

theorem s13108 : Column true 1 0 299 301 :=
  table_pass (by decide +kernel)

theorem s6067 : Column false 5 1 51 52 :=
  table_pass (by decide +kernel)

theorem s18761 : Column true 17 0 82 91 :=
  table_pass (by decide +kernel)

theorem s5394 : Column false 3 1 72 73 :=
  table_pass (by decide +kernel)

theorem s8319 : Column false 13 4 17 18 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17603 : Column true 9 4 42 43 :=
  table_pass (by decide +kernel)

theorem s5702 : Column false 4 1 117 125 :=
  table_pass (by decide +kernel)

theorem s8770 : Column false 17 4 27 31 :=
  table_pass (by decide +kernel)

theorem s7980 : Column false 11 2 21 22 :=
  table_pass (by decide +kernel)

theorem s9493 : Column false 29 13 51 59 :=
  table_pass (by decide +kernel)

theorem s9403 : Column false 27 8 27 31 :=
  table_pass (by decide +kernel)

theorem s8288 : Column false 13 3 19 20 :=
  table_pass (by decide +kernel)

theorem s9409 : Column false 27 10 27 31 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9105 : Column false 21 8 37 41 :=
  table_pass (by decide +kernel)

theorem s9546 : Column false 31 8 42 52 :=
  table_pass (by decide +kernel)

theorem s5080 : Ticket.Board ⟨false,3,1,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7951 : Column false 11 1 45 48 :=
  table_pass (by decide +kernel)

theorem s8481 : Column false 14 4 27 31 :=
  table_pass (by decide +kernel)

theorem s5472 : Column false 3 1 246 250 :=
  table_pass (by decide +kernel)

theorem s8365 : Column false 13 5 20 23 :=
  table_pass (by decide +kernel)

theorem s2697 : Ticket.Board ⟨false,1,0,46⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8590 : Column false 15 3 74 92 :=
  table_pass (by decide +kernel)

theorem s8626 : Column false 15 5 34 37 :=
  table_pass (by decide +kernel)

theorem s15110 : Ticket.Board ⟨true,3,1,20⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15112 : Ticket.Board ⟨true,3,1,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9623 : Column false 34 7 34 47 :=
  table_pass (by decide +kernel)

theorem s6314 : Column false 5 2 55 57 :=
  table_pass (by decide +kernel)

theorem s2931 : Column false 1 0 92 94 :=
  table_pass (by decide +kernel)

theorem s6338 : Column false 5 2 115 118 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16769 : Column true 7 0 53 55 :=
  table_pass (by decide +kernel)

theorem s16416 : Ticket.Board ⟨true,6,1,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9567 : Column false 32 1 32 49 :=
  table_pass (by decide +kernel)

theorem s15124 : Ticket.Board ⟨true,3,1,22⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15591 : Ticket.Board ⟨true,4,1,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8536 : Column false 15 0 79 103 :=
  table_pass (by decide +kernel)

theorem s16975 : Column true 7 2 19 21 :=
  table_pass (by decide +kernel)

theorem s19648 : Column true 33 13 48 52 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14432 : Ticket.Board ⟨true,2,1,37⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15526 : Ticket.Board ⟨true,4,1,5⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2726 : Ticket.Board ⟨false,1,0,53⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7156 : Column false 7 3 52 53 :=
  table_pass (by decide +kernel)

theorem s12715 : Ticket.Board ⟨true,1,0,77⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5422 : Column false 3 1 114 116 :=
  table_pass (by decide +kernel)

theorem s17236 : Ticket.Board ⟨true,8,3,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5094 : Ticket.Board ⟨false,3,1,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14556 : Column true 2 1 107 109 :=
  table_pass (by decide +kernel)

theorem s8652 : Column false 15 7 29 30 :=
  table_pass (by decide +kernel)

theorem s16392 : Ticket.Board ⟨true,6,1,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5768 : Ticket.Board ⟨false,5,0,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16207 : Ticket.Board ⟨true,5,2,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16235 : Ticket.Board ⟨true,5,2,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15190 : Ticket.Board ⟨true,3,1,30⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13775 : Ticket.Board ⟨true,2,0,53⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12861 : Ticket.Board ⟨true,1,0,106⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16434 : Ticket.Board ⟨true,6,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16869 : Column true 7 1 28 29 :=
  table_pass (by decide +kernel)

theorem s17082 : Ticket.Board ⟨true,7,3,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6417 : Ticket.Board ⟨false,6,1,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6936 : Ticket.Board ⟨false,7,2,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12843 : Ticket.Board ⟨true,1,0,103⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13791 : Ticket.Board ⟨true,2,0,59⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12946 : Ticket.Board ⟨true,1,0,122⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6571 : Ticket.Board ⟨false,6,2,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4498 : Ticket.Board ⟨false,2,1,39⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14499 : Ticket.Board ⟨true,2,1,55⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9580 : Column false 32 13 49 54 :=
  table_pass (by decide +kernel)

theorem s16454 : Ticket.Board ⟨true,6,1,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17789 : Column true 10 3 21 23 :=
  table_pass (by decide +kernel)

theorem s2934 : Ticket.Board ⟨false,1,0,94⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7845 : Column false 10 4 18 21 :=
  table_pass (by decide +kernel)

theorem s16425 : Ticket.Board ⟨true,6,1,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2910 : Ticket.Board ⟨false,1,0,89⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2929 : Ticket.Board ⟨false,1,0,91⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7813 : Ticket.Board ⟨false,10,4,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16741 : Ticket.Board ⟨true,7,0,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6229 : Ticket.Board ⟨false,5,2,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5794 : Ticket.Board ⟨false,5,0,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16754 : Ticket.Board ⟨true,7,0,22⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17579 : Ticket.Board ⟨true,9,4,18⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16609 : Ticket.Board ⟨true,6,2,27⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2966 : Ticket.Board ⟨false,1,0,101⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6581 : Ticket.Board ⟨false,6,2,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2581 : Ticket.Board ⟨false,1,0,33⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18355 : Ticket.Board ⟨true,13,4,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3904 : Ticket.Board ⟨false,2,0,61⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8028 : Column false 11 3 21 22 :=
  table_pass (by decide +kernel)

theorem s6976 : Ticket.Board ⟨false,7,2,18⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18059 : Ticket.Board ⟨true,11,3,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3036 : Ticket.Board ⟨false,1,0,113⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5994 : Ticket.Board ⟨false,5,1,22⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3124 : Ticket.Board ⟨false,1,0,134⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5209 : Ticket.Board ⟨false,3,1,30⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12517 : Ticket.Board ⟨true,1,0,38⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15322 : Ticket.Board ⟨true,3,1,50⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3953 : Ticket.Board ⟨false,2,0,73⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6578 : Ticket.Board ⟨false,6,2,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3949 : Ticket.Board ⟨false,2,0,73⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6753 : Ticket.Board ⟨false,7,0,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9701 : Column false 38 5 38 42 :=
  table_pass (by decide +kernel)

theorem s13705 : Ticket.Board ⟨true,2,0,31⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7298 : Ticket.Board ⟨false,8,3,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7465 : Ticket.Board ⟨false,9,2,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8360 : Ticket.Board ⟨false,13,5,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7284 : Ticket.Board ⟨false,8,3,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7202 : Ticket.Board ⟨false,8,1,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7221 : Ticket.Board ⟨false,8,1,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5955 : Ticket.Board ⟨false,5,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8256 : Ticket.Board ⟨false,13,2,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18129 : Ticket.Board ⟨true,11,5,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6810 : Ticket.Board ⟨false,7,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15272 : Ticket.Board ⟨true,3,1,44⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13749 : Ticket.Board ⟨true,2,0,43⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7365 : Ticket.Board ⟨false,9,1,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16458 : Ticket.Board ⟨true,6,1,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16198 : Ticket.Board ⟨true,5,2,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2722 : Ticket.Board ⟨false,1,0,53⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12684 : Ticket.Board ⟨true,1,0,71⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6712 : Ticket.Board ⟨false,7,0,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2798 : Ticket.Board ⟨false,1,0,67⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4485 : Ticket.Board ⟨false,2,1,37⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3853 : Ticket.Board ⟨false,2,0,43⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12898 : Ticket.Board ⟨true,1,0,113⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2990 : Ticket.Board ⟨false,1,0,106⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3897 : Ticket.Board ⟨false,2,0,59⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2321 : Column false 1 0 18 19 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3625 : Column false 2 0 8 11 :=
  table_pass (by decide +kernel)

theorem s5666 : Column false 4 1 34 35 :=
  table_pass (by decide +kernel)

theorem s7325 : Column false 9 0 9 171 :=
  table_pass (by decide +kernel)

theorem s9430 : Column false 28 2 28 55 :=
  table_pass (by decide +kernel)

theorem s9767 : Column false 41 10 41 40 :=
  table_pass (by decide +kernel)

theorem s9842 : Column false 44 20 44 44 :=
  table_pass (by decide +kernel)

theorem s13667 : Column true 2 0 20 21 :=
  table_pass (by decide +kernel)

theorem s15731 : Column true 5 0 12 13 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17504 : Column true 9 3 9 172 :=
  table_pass (by decide +kernel)

theorem s19476 : Column true 28 6 28 57 :=
  table_pass (by decide +kernel)

theorem s19809 : Column true 41 12 41 41 :=
  table_pass (by decide +kernel)

theorem s19884 : Column true 44 22 44 46 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
