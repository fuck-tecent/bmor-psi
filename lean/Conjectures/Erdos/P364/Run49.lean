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
theorem s1386 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1387 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1385 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s1386 s1387

theorem s1389 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1390 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1388 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s1389 s1390

theorem s1384 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s1385 s1388

theorem s1393 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1394 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1392 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s1393 s1394

theorem s1395 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1391 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [true] :=
  chip_split (by decide +kernel) s1392 s1395

theorem s1383 : Chip ⟨false,1,0,3⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s1384 s1391

theorem s1399 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1400 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1398 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s1399 s1400

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1402 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1403 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1401 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s1402 s1403

theorem s1397 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [false] :=
  chip_split (by decide +kernel) s1398 s1401

theorem s1406 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1407 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1405 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s1406 s1407

theorem s1408 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1404 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [true] :=
  chip_split (by decide +kernel) s1405 s1408

theorem s1396 : Chip ⟨false,1,0,3⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s1397 s1404

theorem s1409 : Chip ⟨false,1,0,3⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1410 : Chip ⟨false,1,0,3⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1382 : Ticket.Board ⟨false,1,0,3⟩ 0 1 :=
  board_join (by decide +kernel) s1383 s1396 s1409 s1410

theorem s11805 : Chip ⟨true,1,0,7⟩ 2 1 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11806 : Chip ⟨true,1,0,7⟩ 2 1 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11804 : Chip ⟨true,1,0,7⟩ 2 1 1 2 [false] :=
  chip_split (by decide +kernel) s11805 s11806

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11808 : Chip ⟨true,1,0,7⟩ 2 1 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11809 : Chip ⟨true,1,0,7⟩ 2 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11807 : Chip ⟨true,1,0,7⟩ 2 1 1 2 [true] :=
  chip_split (by decide +kernel) s11808 s11809

theorem s11803 : Chip ⟨true,1,0,7⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s11804 s11807

theorem s11810 : Chip ⟨true,1,0,7⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11813 : Chip ⟨true,1,0,7⟩ 2 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11814 : Chip ⟨true,1,0,7⟩ 2 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11812 : Chip ⟨true,1,0,7⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s11813 s11814

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11816 : Chip ⟨true,1,0,7⟩ 2 1 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11817 : Chip ⟨true,1,0,7⟩ 2 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11815 : Chip ⟨true,1,0,7⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s11816 s11817

theorem s11811 : Chip ⟨true,1,0,7⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s11812 s11815

theorem s11818 : Chip ⟨true,1,0,7⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11802 : Ticket.Board ⟨true,1,0,7⟩ 2 1 :=
  board_join (by decide +kernel) s11803 s11810 s11811 s11818

theorem s11985 : Chip ⟨true,1,0,11⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s11986 : Chip ⟨true,1,0,11⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11984 : Chip ⟨true,1,0,11⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s11985 s11986

theorem s11987 : Chip ⟨true,1,0,11⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11989 : Chip ⟨true,1,0,11⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11990 : Chip ⟨true,1,0,11⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11988 : Chip ⟨true,1,0,11⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s11989 s11990

theorem s11991 : Chip ⟨true,1,0,11⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11983 : Ticket.Board ⟨true,1,0,11⟩ 2 1 :=
  board_join (by decide +kernel) s11984 s11987 s11988 s11991

theorem s14746 : Chip ⟨true,3,1,4⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14747 : Chip ⟨true,3,1,4⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14745 : Chip ⟨true,3,1,4⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s14746 s14747

theorem s14749 : Chip ⟨true,3,1,4⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14750 : Chip ⟨true,3,1,4⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14748 : Chip ⟨true,3,1,4⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s14749 s14750

theorem s14751 : Chip ⟨true,3,1,4⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14752 : Chip ⟨true,3,1,4⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14744 : Ticket.Board ⟨true,3,1,4⟩ 0 1 :=
  board_join (by decide +kernel) s14745 s14748 s14751 s14752

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13380 : Chip ⟨true,2,0,5⟩ 1 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13381 : Chip ⟨true,2,0,5⟩ 1 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s13379 : Chip ⟨true,2,0,5⟩ 1 0 1 2 [] :=
  chip_split (by decide +kernel) s13380 s13381

theorem s13382 : Chip ⟨true,2,0,5⟩ 1 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13384 : Chip ⟨true,2,0,5⟩ 1 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13385 : Chip ⟨true,2,0,5⟩ 1 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13383 : Chip ⟨true,2,0,5⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s13384 s13385

theorem s13386 : Chip ⟨true,2,0,5⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13378 : Ticket.Board ⟨true,2,0,5⟩ 1 0 :=
  board_join (by decide +kernel) s13379 s13382 s13383 s13386

theorem s13312 : Chip ⟨true,2,0,3⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13313 : Chip ⟨true,2,0,3⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s13311 : Chip ⟨true,2,0,3⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s13312 s13313

theorem s13315 : Chip ⟨true,2,0,3⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13316 : Chip ⟨true,2,0,3⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13314 : Chip ⟨true,2,0,3⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s13315 s13316

theorem s13317 : Chip ⟨true,2,0,3⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13318 : Chip ⟨true,2,0,3⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13310 : Ticket.Board ⟨true,2,0,3⟩ 2 0 :=
  board_join (by decide +kernel) s13311 s13314 s13317 s13318

theorem s15501 : Chip ⟨true,4,1,5⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s15502 : Chip ⟨true,4,1,5⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s15500 : Chip ⟨true,4,1,5⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s15501 s15502

theorem s15504 : Chip ⟨true,4,1,5⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s15505 : Chip ⟨true,4,1,5⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s15503 : Chip ⟨true,4,1,5⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s15504 s15505

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15506 : Chip ⟨true,4,1,5⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15507 : Chip ⟨true,4,1,5⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15499 : Ticket.Board ⟨true,4,1,5⟩ 0 0 :=
  board_join (by decide +kernel) s15500 s15503 s15506 s15507

theorem s13272 : Column true 1 0 1434 1447 :=
  table_pass (by decide +kernel)

theorem s4651 : Column false 2 1 535 553 :=
  table_pass (by decide +kernel)

theorem s13229 : Column true 1 0 879 889 :=
  table_pass (by decide +kernel)

theorem s4037 : Column false 2 0 565 583 :=
  table_pass (by decide +kernel)

theorem s16987 : Column true 7 2 26 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15351 : Column true 3 1 54 56 :=
  table_pass (by decide +kernel)

theorem s16620 : Column true 6 2 33 35 :=
  table_pass (by decide +kernel)

theorem s18003 : Column true 11 2 18 19 :=
  table_pass (by decide +kernel)

theorem s18383 : Column true 13 4 102 117 :=
  table_pass (by decide +kernel)

theorem s13874 : Column true 2 0 101 103 :=
  table_pass (by decide +kernel)

theorem s19570 : Column true 31 1 31 42 :=
  table_pass (by decide +kernel)

theorem s16158 : Chip ⟨true,5,2,7⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s16159 : Chip ⟨true,5,2,7⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16160 : Chip ⟨true,5,2,7⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16161 : Chip ⟨true,5,2,7⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s16157 : Ticket.Board ⟨true,5,2,7⟩ 2 0 :=
  board_join (by decide +kernel) s16158 s16159 s16160 s16161

theorem s19225 : Column true 23 1 34 45 :=
  table_pass (by decide +kernel)

theorem s19524 : Column true 29 11 36 46 :=
  table_pass (by decide +kernel)

theorem s13047 : Column true 1 0 185 186 :=
  table_pass (by decide +kernel)

theorem s2507 : Chip ⟨false,1,0,26⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2508 : Chip ⟨false,1,0,26⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2509 : Chip ⟨false,1,0,26⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2510 : Chip ⟨false,1,0,26⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2506 : Ticket.Board ⟨false,1,0,26⟩ 2 2 :=
  board_join (by decide +kernel) s2507 s2508 s2509 s2510

theorem s19145 : Column true 21 8 58 67 :=
  table_pass (by decide +kernel)

theorem s17893 : Column true 10 5 81 99 :=
  table_pass (by decide +kernel)

theorem s12519 : Ticket.Board ⟨true,1,0,38⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18175 : Column true 11 5 81 88 :=
  table_pass (by decide +kernel)

theorem s11971 : Ticket.Board ⟨true,1,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19673 : Column true 34 17 34 47 :=
  table_pass (by decide +kernel)

theorem s15480 : Column true 3 1 372 380 :=
  table_pass (by decide +kernel)

theorem s15490 : Column true 3 1 453 461 :=
  table_pass (by decide +kernel)

theorem s18405 : Column true 13 5 78 86 :=
  table_pass (by decide +kernel)

theorem s17289 : Column true 8 3 79 87 :=
  table_pass (by decide +kernel)

theorem s15373 : Column true 3 1 72 73 :=
  table_pass (by decide +kernel)

theorem s3170 : Column false 1 0 166 167 :=
  table_pass (by decide +kernel)

theorem s18826 : Column true 17 5 40 44 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13922 : Column true 2 0 259 265 :=
  table_pass (by decide +kernel)

theorem s19326 : Column true 25 2 25 30 :=
  table_pass (by decide +kernel)

theorem s14383 : Ticket.Board ⟨true,2,1,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18015 : Column true 11 2 42 45 :=
  table_pass (by decide +kernel)

theorem s19487 : Column true 28 13 28 39 :=
  table_pass (by decide +kernel)

theorem s19561 : Column true 30 13 30 39 :=
  table_pass (by decide +kernel)

theorem s19107 : Column true 21 4 42 49 :=
  table_pass (by decide +kernel)

theorem s4628 : Column false 2 1 243 249 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3999 : Column false 2 0 197 201 :=
  table_pass (by decide +kernel)

theorem s9647 : Column false 35 12 35 47 :=
  table_pass (by decide +kernel)

theorem s9129 : Column false 22 0 47 70 :=
  table_pass (by decide +kernel)

theorem s16651 : Column true 6 2 137 143 :=
  table_pass (by decide +kernel)

theorem s19402 : Column true 26 10 26 33 :=
  table_pass (by decide +kernel)

theorem s7180 : Column false 7 3 168 177 :=
  table_pass (by decide +kernel)

theorem s16998 : Column true 7 2 42 45 :=
  table_pass (by decide +kernel)

theorem s4404 : Chip ⟨false,2,1,15⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4405 : Chip ⟨false,2,1,15⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4406 : Chip ⟨false,2,1,15⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4407 : Chip ⟨false,2,1,15⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4403 : Ticket.Board ⟨false,2,1,15⟩ 2 1 :=
  board_join (by decide +kernel) s4404 s4405 s4406 s4407

theorem s18838 : Column true 17 6 31 35 :=
  table_pass (by decide +kernel)

theorem s19413 : Column true 26 13 26 37 :=
  table_pass (by decide +kernel)

theorem s8816 : Column false 17 7 55 64 :=
  table_pass (by decide +kernel)

theorem s13086 : Column true 1 0 251 253 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13145 : Column true 1 0 389 391 :=
  table_pass (by decide +kernel)

theorem s9365 : Column false 26 10 43 57 :=
  table_pass (by decide +kernel)

theorem s15441 : Column true 3 1 189 194 :=
  table_pass (by decide +kernel)

theorem s12554 : Ticket.Board ⟨true,1,0,43⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9466 : Column false 29 5 29 42 :=
  table_pass (by decide +kernel)

theorem s9124 : Column false 21 10 53 59 :=
  table_pass (by decide +kernel)

theorem s17969 : Column true 11 1 25 26 :=
  table_pass (by decide +kernel)

theorem s19346 : Column true 25 7 25 30 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8959 : Column false 19 5 48 60 :=
  table_pass (by decide +kernel)

theorem s8814 : Column false 17 7 42 48 :=
  table_pass (by decide +kernel)

theorem s8517 : Column false 14 6 55 65 :=
  table_pass (by decide +kernel)

theorem s9158 : Column false 22 7 29 39 :=
  table_pass (by decide +kernel)

theorem s18943 : Column true 19 0 19 23 :=
  table_pass (by decide +kernel)

theorem s6101 : Column false 5 1 151 158 :=
  table_pass (by decide +kernel)

theorem s9651 : Column false 35 14 35 50 :=
  table_pass (by decide +kernel)

theorem s4742 : Column false 3 0 73 82 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4594 : Column false 2 1 105 107 :=
  table_pass (by decide +kernel)

theorem s9085 : Column false 21 5 66 75 :=
  table_pass (by decide +kernel)

theorem s17141 : Column true 7 3 56 58 :=
  table_pass (by decide +kernel)

theorem s8047 : Column false 11 3 88 100 :=
  table_pass (by decide +kernel)

theorem s17004 : Column true 7 2 57 59 :=
  table_pass (by decide +kernel)

theorem s2630 : Ticket.Board ⟨false,1,0,35⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5574 : Ticket.Board ⟨false,4,1,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8276 : Column false 13 2 42 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7512 : Column false 9 2 105 111 :=
  table_pass (by decide +kernel)

theorem s8918 : Column false 19 1 36 42 :=
  table_pass (by decide +kernel)

theorem s19645 : Column true 33 12 33 51 :=
  table_pass (by decide +kernel)

theorem s7177 : Column false 7 3 142 149 :=
  table_pass (by decide +kernel)

theorem s7772 : Column false 10 2 61 71 :=
  table_pass (by decide +kernel)

theorem s6661 : Column false 6 2 83 87 :=
  table_pass (by decide +kernel)

theorem s7711 : Column false 10 1 31 35 :=
  table_pass (by decide +kernel)

theorem s8691 : Column false 16 5 16 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16888 : Column true 7 1 60 62 :=
  table_pass (by decide +kernel)

theorem s12905 : Column true 1 0 114 115 :=
  table_pass (by decide +kernel)

theorem s7315 : Column false 8 3 71 79 :=
  table_pass (by decide +kernel)

theorem s8466 : Column false 14 3 19 21 :=
  table_pass (by decide +kernel)

theorem s13910 : Column true 2 0 205 209 :=
  table_pass (by decide +kernel)

theorem s9363 : Column false 26 10 26 33 :=
  table_pass (by decide +kernel)

theorem s18395 : Column true 13 5 30 32 :=
  table_pass (by decide +kernel)

theorem s4444 : Ticket.Board ⟨false,2,1,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8291 : Column false 13 3 23 24 :=
  table_pass (by decide +kernel)

theorem s18742 : Column true 16 7 27 29 :=
  table_pass (by decide +kernel)

theorem s14731 : Column true 3 0 455 473 :=
  table_pass (by decide +kernel)

theorem s7377 : Column false 9 1 30 31 :=
  table_pass (by decide +kernel)

theorem s6397 : Ticket.Board ⟨false,6,1,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12628 : Ticket.Board ⟨true,1,0,61⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6343 : Column false 5 2 135 141 :=
  table_pass (by decide +kernel)

theorem s12157 : Ticket.Board ⟨true,1,0,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7012 : Column false 7 2 41 42 :=
  table_pass (by decide +kernel)

theorem s14648 : Ticket.Board ⟨true,3,0,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15130 : Ticket.Board ⟨true,3,1,22⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3266 : Column false 1 0 358 359 :=
  table_pass (by decide +kernel)

theorem s17928 : Column true 11 0 37 38 :=
  table_pass (by decide +kernel)

theorem s9396 : Column false 27 5 53 58 :=
  table_pass (by decide +kernel)

theorem s19767 : Column true 39 11 39 43 :=
  table_pass (by decide +kernel)

theorem s5109 : Ticket.Board ⟨false,3,1,16⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8340 : Column false 13 4 114 120 :=
  table_pass (by decide +kernel)

theorem s12216 : Ticket.Board ⟨true,1,0,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17510 : Ticket.Board ⟨true,9,4,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s19312 : Column true 24 9 53 68 :=
  table_pass (by decide +kernel)

theorem s15182 : Ticket.Board ⟨true,3,1,29⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2735 : Ticket.Board ⟨false,1,0,55⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15115 : Ticket.Board ⟨true,3,1,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14553 : Column true 2 1 101 103 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7017 : Column false 7 2 53 54 :=
  table_pass (by decide +kernel)

theorem s16940 : Ticket.Board ⟨true,7,2,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16423 : Ticket.Board ⟨true,6,1,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3816 : Ticket.Board ⟨false,2,0,35⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5591 : Ticket.Board ⟨false,4,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5696 : Column false 4 1 93 95 :=
  table_pass (by decide +kernel)

theorem s6796 : Ticket.Board ⟨false,7,1,8⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7528 : Ticket.Board ⟨false,9,4,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4674 : Ticket.Board ⟨false,3,0,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12817 : Ticket.Board ⟨true,1,0,95⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15782 : Ticket.Board ⟨true,5,0,22⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16302 : Column true 5 2 38 39 :=
  table_pass (by decide +kernel)

theorem s12360 : Ticket.Board ⟨true,1,0,26⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2870 : Ticket.Board ⟨false,1,0,82⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2832 : Ticket.Board ⟨false,1,0,73⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5166 : Ticket.Board ⟨false,3,1,25⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15626 : Ticket.Board ⟨true,4,1,27⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5202 : Ticket.Board ⟨false,3,1,29⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3198 : Column false 1 0 213 214 :=
  table_pass (by decide +kernel)

theorem s17683 : Ticket.Board ⟨true,10,1,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12897 : Ticket.Board ⟨true,1,0,113⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16917 : Ticket.Board ⟨true,7,2,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2884 : Ticket.Board ⟨false,1,0,83⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18062 : Column true 11 3 21 22 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7259 : Ticket.Board ⟨false,8,3,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15279 : Ticket.Board ⟨true,3,1,45⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7079 : Ticket.Board ⟨false,7,3,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13852 : Ticket.Board ⟨true,2,0,73⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16242 : Ticket.Board ⟨true,5,2,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14674 : Ticket.Board ⟨true,3,0,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2986 : Ticket.Board ⟨false,1,0,106⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16994 : Column true 7 2 37 38 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6427 : Ticket.Board ⟨false,6,1,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3881 : Ticket.Board ⟨false,2,0,55⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16467 : Ticket.Board ⟨true,6,1,23⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3694 : Ticket.Board ⟨false,2,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15342 : Ticket.Board ⟨true,3,1,53⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3057 : Ticket.Board ⟨false,1,0,118⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16857 : Ticket.Board ⟨true,7,1,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17744 : Ticket.Board ⟨true,10,2,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16298 : Ticket.Board ⟨true,5,2,34⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18241 : Ticket.Board ⟨true,12,5,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18057 : Ticket.Board ⟨true,11,3,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5827 : Ticket.Board ⟨false,5,0,26⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6967 : Ticket.Board ⟨false,7,2,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5308 : Ticket.Board ⟨false,3,1,45⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17115 : Ticket.Board ⟨true,7,3,25⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7825 : Ticket.Board ⟨false,10,4,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15561 : Ticket.Board ⟨true,4,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8400 : Ticket.Board ⟨false,13,6,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7743 : Ticket.Board ⟨false,10,2,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4724 : Ticket.Board ⟨false,3,0,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3120 : Ticket.Board ⟨false,1,0,133⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18043 : Ticket.Board ⟨true,11,3,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17877 : Ticket.Board ⟨true,10,5,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16446 : Ticket.Board ⟨true,6,1,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6468 : Ticket.Board ⟨false,6,1,23⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6286 : Ticket.Board ⟨false,5,2,31⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5283 : Ticket.Board ⟨false,3,1,41⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5273 : Ticket.Board ⟨false,3,1,40⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15357 : Ticket.Board ⟨true,3,1,57⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7536 : Ticket.Board ⟨false,9,4,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2628 : Ticket.Board ⟨false,1,0,35⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18128 : Ticket.Board ⟨true,11,5,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6809 : Ticket.Board ⟨false,7,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13738 : Ticket.Board ⟨true,2,0,41⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6480 : Ticket.Board ⟨false,6,1,25⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2689 : Ticket.Board ⟨false,1,0,43⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17304 : Ticket.Board ⟨true,9,1,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2712 : Ticket.Board ⟨false,1,0,47⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8094 : Ticket.Board ⟨false,11,5,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3809 : Ticket.Board ⟨false,2,0,31⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12771 : Ticket.Board ⟨true,1,0,86⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12527 : Ticket.Board ⟨true,1,0,39⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7450 : Ticket.Board ⟨false,9,2,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6387 : Column false 6 0 253 256 :=
  table_pass (by decide +kernel)

theorem s2937 : Ticket.Board ⟨false,1,0,94⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2967 : Ticket.Board ⟨false,1,0,101⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3075 : Ticket.Board ⟨false,1,0,122⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3087 : Ticket.Board ⟨false,1,0,127⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4491 : Column false 2 1 38 39 :=
  table_pass (by decide +kernel)

theorem s6540 : Column false 6 2 8 11 :=
  table_pass (by decide +kernel)

theorem s8307 : Column false 13 4 13 14 :=
  table_pass (by decide +kernel)

theorem s9673 : Column false 36 16 36 50 :=
  table_pass (by decide +kernel)

theorem s9806 : Column false 43 6 43 37 :=
  table_pass (by decide +kernel)

theorem s11837 : Column true 1 0 8 10 :=
  table_pass (by decide +kernel)

theorem s14508 : Column true 2 1 56 57 :=
  table_pass (by decide +kernel)

theorem s16574 : Column true 6 2 20 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18707 : Column true 16 0 16 96 :=
  table_pass (by decide +kernel)

theorem s19756 : Column true 39 0 39 40 :=
  table_pass (by decide +kernel)

theorem s19848 : Column true 43 8 43 38 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
