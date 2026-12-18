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
theorem s1357 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1358 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1356 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s1357 s1358

theorem s1360 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1361 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1359 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s1360 s1361

theorem s1355 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s1356 s1359

theorem s1364 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1365 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1363 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s1364 s1365

theorem s1366 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1362 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [true] :=
  chip_split (by decide +kernel) s1363 s1366

theorem s1354 : Chip ⟨false,1,0,3⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s1355 s1362

theorem s1370 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1371 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1369 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s1370 s1371

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1373 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1374 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1372 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s1373 s1374

theorem s1368 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [false] :=
  chip_split (by decide +kernel) s1369 s1372

theorem s1377 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1378 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1376 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s1377 s1378

theorem s1379 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1375 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [true] :=
  chip_split (by decide +kernel) s1376 s1379

theorem s1367 : Chip ⟨false,1,0,3⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s1368 s1375

theorem s1380 : Chip ⟨false,1,0,3⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1381 : Chip ⟨false,1,0,3⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1353 : Ticket.Board ⟨false,1,0,3⟩ 0 0 :=
  board_join (by decide +kernel) s1354 s1367 s1380 s1381

theorem s11788 : Chip ⟨true,1,0,7⟩ 2 0 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11789 : Chip ⟨true,1,0,7⟩ 2 0 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11787 : Chip ⟨true,1,0,7⟩ 2 0 1 2 [false] :=
  chip_split (by decide +kernel) s11788 s11789

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11791 : Chip ⟨true,1,0,7⟩ 2 0 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11792 : Chip ⟨true,1,0,7⟩ 2 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11790 : Chip ⟨true,1,0,7⟩ 2 0 1 2 [true] :=
  chip_split (by decide +kernel) s11791 s11792

theorem s11786 : Chip ⟨true,1,0,7⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s11787 s11790

theorem s11793 : Chip ⟨true,1,0,7⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11796 : Chip ⟨true,1,0,7⟩ 2 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11797 : Chip ⟨true,1,0,7⟩ 2 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11795 : Chip ⟨true,1,0,7⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s11796 s11797

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11799 : Chip ⟨true,1,0,7⟩ 2 0 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11800 : Chip ⟨true,1,0,7⟩ 2 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11798 : Chip ⟨true,1,0,7⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s11799 s11800

theorem s11794 : Chip ⟨true,1,0,7⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s11795 s11798

theorem s11801 : Chip ⟨true,1,0,7⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11785 : Ticket.Board ⟨true,1,0,7⟩ 2 0 :=
  board_join (by decide +kernel) s11786 s11793 s11794 s11801

theorem s11976 : Chip ⟨true,1,0,11⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s11977 : Chip ⟨true,1,0,11⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11975 : Chip ⟨true,1,0,11⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s11976 s11977

theorem s11978 : Chip ⟨true,1,0,11⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11980 : Chip ⟨true,1,0,11⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11981 : Chip ⟨true,1,0,11⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11979 : Chip ⟨true,1,0,11⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s11980 s11981

theorem s11982 : Chip ⟨true,1,0,11⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11974 : Ticket.Board ⟨true,1,0,11⟩ 2 0 :=
  board_join (by decide +kernel) s11975 s11978 s11979 s11982

theorem s14737 : Chip ⟨true,3,1,4⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14738 : Chip ⟨true,3,1,4⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14736 : Chip ⟨true,3,1,4⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s14737 s14738

theorem s14740 : Chip ⟨true,3,1,4⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14741 : Chip ⟨true,3,1,4⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14739 : Chip ⟨true,3,1,4⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s14740 s14741

theorem s14742 : Chip ⟨true,3,1,4⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14743 : Chip ⟨true,3,1,4⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14735 : Ticket.Board ⟨true,3,1,4⟩ 0 0 :=
  board_join (by decide +kernel) s14736 s14739 s14742 s14743

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14622 : Column true 2 1 639 659 :=
  table_pass (by decide +kernel)

theorem s13330 : Chip ⟨true,2,0,3⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13331 : Chip ⟨true,2,0,3⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s13329 : Chip ⟨true,2,0,3⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s13330 s13331

theorem s13333 : Chip ⟨true,2,0,3⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13334 : Chip ⟨true,2,0,3⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13332 : Chip ⟨true,2,0,3⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s13333 s13334

theorem s13335 : Chip ⟨true,2,0,3⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13336 : Chip ⟨true,2,0,3⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13328 : Ticket.Board ⟨true,2,0,3⟩ 2 2 :=
  board_join (by decide +kernel) s13329 s13332 s13335 s13336

theorem s15519 : Chip ⟨true,4,1,5⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s15520 : Chip ⟨true,4,1,5⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s15518 : Chip ⟨true,4,1,5⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s15519 s15520

theorem s15522 : Chip ⟨true,4,1,5⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s15523 : Chip ⟨true,4,1,5⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s15521 : Chip ⟨true,4,1,5⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s15522 s15523

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15524 : Chip ⟨true,4,1,5⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15525 : Chip ⟨true,4,1,5⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15517 : Ticket.Board ⟨true,4,1,5⟩ 0 2 :=
  board_join (by decide +kernel) s15518 s15521 s15524 s15525

theorem s13530 : Chip ⟨true,2,0,11⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13531 : Chip ⟨true,2,0,11⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13532 : Chip ⟨true,2,0,11⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13533 : Chip ⟨true,2,0,11⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13529 : Ticket.Board ⟨true,2,0,11⟩ 0 0 :=
  board_join (by decide +kernel) s13530 s13531 s13532 s13533

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3381 : Column false 1 0 1093 1105 :=
  table_pass (by decide +kernel)

theorem s13233 : Column true 1 0 915 926 :=
  table_pass (by decide +kernel)

theorem s4970 : Chip ⟨false,3,1,6⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4971 : Chip ⟨false,3,1,6⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4969 : Chip ⟨false,3,1,6⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s4970 s4971

theorem s4973 : Chip ⟨false,3,1,6⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4974 : Chip ⟨false,3,1,6⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4972 : Chip ⟨false,3,1,6⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s4973 s4974

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4975 : Chip ⟨false,3,1,6⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4976 : Chip ⟨false,3,1,6⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4968 : Ticket.Board ⟨false,3,1,6⟩ 2 2 :=
  board_join (by decide +kernel) s4969 s4972 s4975 s4976

theorem s3365 : Column false 1 0 906 915 :=
  table_pass (by decide +kernel)

theorem s13028 : Column true 1 0 151 154 :=
  table_pass (by decide +kernel)

theorem s13153 : Column true 1 0 413 418 :=
  table_pass (by decide +kernel)

theorem s13035 : Column true 1 0 163 165 :=
  table_pass (by decide +kernel)

theorem s14332 : Chip ⟨true,2,1,15⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14333 : Chip ⟨true,2,1,15⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14334 : Chip ⟨true,2,1,15⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14335 : Chip ⟨true,2,1,15⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14331 : Ticket.Board ⟨true,2,1,15⟩ 0 0 :=
  board_join (by decide +kernel) s14332 s14333 s14334 s14335

theorem s19734 : Column true 37 18 37 49 :=
  table_pass (by decide +kernel)

theorem s13040 : Column true 1 0 173 174 :=
  table_pass (by decide +kernel)

theorem s17677 : Column true 10 0 107 129 :=
  table_pass (by decide +kernel)

theorem s19220 : Column true 23 0 37 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19338 : Column true 25 4 42 53 :=
  table_pass (by decide +kernel)

theorem s18120 : Column true 11 4 94 105 :=
  table_pass (by decide +kernel)

theorem s19500 : Column true 29 3 38 50 :=
  table_pass (by decide +kernel)

theorem s13189 : Column true 1 0 571 577 :=
  table_pass (by decide +kernel)

theorem s5042 : Chip ⟨false,3,1,9⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5043 : Chip ⟨false,3,1,9⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5044 : Chip ⟨false,3,1,9⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5045 : Chip ⟨false,3,1,9⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5041 : Ticket.Board ⟨false,3,1,9⟩ 2 2 :=
  board_join (by decide +kernel) s5042 s5043 s5044 s5045

theorem s19664 : Column true 34 8 34 48 :=
  table_pass (by decide +kernel)

theorem s19353 : Column true 25 8 38 46 :=
  table_pass (by decide +kernel)

theorem s19546 : Column true 30 5 30 43 :=
  table_pass (by decide +kernel)

theorem s17020 : Column true 7 2 134 141 :=
  table_pass (by decide +kernel)

theorem s4622 : Column false 2 1 205 211 :=
  table_pass (by decide +kernel)

theorem s17920 : Column true 11 0 19 21 :=
  table_pass (by decide +kernel)

theorem s15059 : Ticket.Board ⟨true,3,1,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3291 : Column false 1 0 433 437 :=
  table_pass (by decide +kernel)

theorem s16790 : Column true 7 0 206 220 :=
  table_pass (by decide +kernel)

theorem s18644 : Column true 15 4 42 46 :=
  table_pass (by decide +kernel)

theorem s19026 : Column true 19 8 38 42 :=
  table_pass (by decide +kernel)

theorem s16514 : Column true 6 1 191 201 :=
  table_pass (by decide +kernel)

theorem s18378 : Column true 13 4 59 65 :=
  table_pass (by decide +kernel)

theorem s16090 : Column true 5 1 154 160 :=
  table_pass (by decide +kernel)

theorem s16989 : Column true 7 2 29 30 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19042 : Column true 19 9 76 86 :=
  table_pass (by decide +kernel)

theorem s14593 : Column true 2 1 259 267 :=
  table_pass (by decide +kernel)

theorem s19284 : Column true 23 11 29 34 :=
  table_pass (by decide +kernel)

theorem s18563 : Column true 14 7 37 43 :=
  table_pass (by decide +kernel)

theorem s18481 : Column true 14 2 31 37 :=
  table_pass (by decide +kernel)

theorem s6640 : Column false 6 2 33 35 :=
  table_pass (by decide +kernel)

theorem s18399 : Column true 13 5 39 43 :=
  table_pass (by decide +kernel)

theorem s9631 : Column false 34 15 34 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5868 : Column false 5 0 229 249 :=
  table_pass (by decide +kernel)

theorem s9318 : Column false 25 8 47 59 :=
  table_pass (by decide +kernel)

theorem s19195 : Column true 22 7 59 73 :=
  table_pass (by decide +kernel)

theorem s7142 : Column false 7 3 26 28 :=
  table_pass (by decide +kernel)

theorem s13152 : Column true 1 0 410 413 :=
  table_pass (by decide +kernel)

theorem s19669 : Column true 34 13 34 51 :=
  table_pass (by decide +kernel)

theorem s16322 : Column true 5 2 70 75 :=
  table_pass (by decide +kernel)

theorem s19296 : Column true 24 3 24 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19082 : Column true 21 1 35 39 :=
  table_pass (by decide +kernel)

theorem s17150 : Column true 7 3 82 86 :=
  table_pass (by decide +kernel)

theorem s12031 : Ticket.Board ⟨true,1,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3177 : Column false 1 0 181 182 :=
  table_pass (by decide +kernel)

theorem s6907 : Column false 7 1 128 136 :=
  table_pass (by decide +kernel)

theorem s15444 : Column true 3 1 200 204 :=
  table_pass (by decide +kernel)

theorem s5902 : Chip ⟨false,5,1,7⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5903 : Chip ⟨false,5,1,7⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5904 : Chip ⟨false,5,1,7⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5905 : Chip ⟨false,5,1,7⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5901 : Ticket.Board ⟨false,5,1,7⟩ 0 1 :=
  board_join (by decide +kernel) s5902 s5903 s5904 s5905

theorem s17469 : Column true 9 2 33 34 :=
  table_pass (by decide +kernel)

theorem s8459 : Column false 14 2 51 63 :=
  table_pass (by decide +kernel)

theorem s3184 : Column false 1 0 191 193 :=
  table_pass (by decide +kernel)

theorem s9249 : Column false 23 11 37 46 :=
  table_pass (by decide +kernel)

theorem s8131 : Column false 11 5 72 81 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9341 : Column false 26 2 26 37 :=
  table_pass (by decide +kernel)

theorem s19276 : Column true 23 10 30 33 :=
  table_pass (by decide +kernel)

theorem s8489 : Column false 14 4 75 87 :=
  table_pass (by decide +kernel)

theorem s19128 : Column true 21 7 31 34 :=
  table_pass (by decide +kernel)

theorem s15667 : Column true 4 1 63 65 :=
  table_pass (by decide +kernel)

theorem s8707 : Column false 16 7 33 41 :=
  table_pass (by decide +kernel)

theorem s8320 : Column false 13 4 18 19 :=
  table_pass (by decide +kernel)

theorem s7035 : Column false 7 2 126 134 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5086 : Ticket.Board ⟨false,3,1,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9378 : Column false 27 1 33 40 :=
  table_pass (by decide +kernel)

theorem s2625 : Ticket.Board ⟨false,1,0,35⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18627 : Column true 15 3 76 94 :=
  table_pass (by decide +kernel)

theorem s8898 : Column false 18 8 43 49 :=
  table_pass (by decide +kernel)

theorem s8809 : Column false 17 7 20 27 :=
  table_pass (by decide +kernel)

theorem s8794 : Column false 17 6 19 23 :=
  table_pass (by decide +kernel)

theorem s4740 : Column false 3 0 61 67 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7944 : Column false 11 1 26 29 :=
  table_pass (by decide +kernel)

theorem s14407 : Ticket.Board ⟨true,2,1,27⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19573 : Column true 31 2 42 50 :=
  table_pass (by decide +kernel)

theorem s6374 : Column false 6 0 8 13 :=
  table_pass (by decide +kernel)

theorem s9152 : Column false 22 6 29 35 :=
  table_pass (by decide +kernel)

theorem s17139 : Column true 7 3 52 53 :=
  table_pass (by decide +kernel)

theorem s15728 : Ticket.Board ⟨true,5,0,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16798 : Ticket.Board ⟨true,7,1,8⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19034 : Column true 19 9 25 26 :=
  table_pass (by decide +kernel)

theorem s5407 : Column false 3 1 93 94 :=
  table_pass (by decide +kernel)

theorem s15083 : Ticket.Board ⟨true,3,1,16⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6176 : Ticket.Board ⟨false,5,2,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18659 : Column true 15 5 26 28 :=
  table_pass (by decide +kernel)

theorem s8499 : Column false 14 5 43 51 :=
  table_pass (by decide +kernel)

theorem s6533 : Ticket.Board ⟨false,6,2,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16189 : Ticket.Board ⟨true,5,2,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5413 : Column false 3 1 101 102 :=
  table_pass (by decide +kernel)

theorem s19543 : Column true 30 3 30 52 :=
  table_pass (by decide +kernel)

theorem s17605 : Column true 9 4 45 46 :=
  table_pass (by decide +kernel)

theorem s9052 : Column false 21 2 23 26 :=
  table_pass (by decide +kernel)

theorem s17354 : Column true 9 1 47 48 :=
  table_pass (by decide +kernel)

theorem s9616 : Column false 34 0 34 46 :=
  table_pass (by decide +kernel)

theorem s12702 : Ticket.Board ⟨true,1,0,74⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16071 : Column true 5 1 78 79 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3247 : Column false 1 0 311 313 :=
  table_pass (by decide +kernel)

theorem s6073 : Column false 5 1 64 66 :=
  table_pass (by decide +kernel)

theorem s16006 : Column true 5 1 25 27 :=
  table_pass (by decide +kernel)

theorem s17511 : Ticket.Board ⟨true,9,4,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15139 : Ticket.Board ⟨true,3,1,24⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12217 : Ticket.Board ⟨true,1,0,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2724 : Ticket.Board ⟨false,1,0,53⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16111 : Ticket.Board ⟨true,5,2,5⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19100 : Column true 21 3 62 74 :=
  table_pass (by decide +kernel)

theorem s9088 : Column false 21 6 62 75 :=
  table_pass (by decide +kernel)

theorem s5573 : Ticket.Board ⟨false,4,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8148 : Column false 12 1 31 33 :=
  table_pass (by decide +kernel)

theorem s12752 : Ticket.Board ⟨true,1,0,83⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8482 : Column false 14 4 31 33 :=
  table_pass (by decide +kernel)

theorem s8598 : Column false 15 4 23 25 :=
  table_pass (by decide +kernel)

theorem s6710 : Ticket.Board ⟨false,7,0,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2290 : Ticket.Board ⟨false,1,0,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12795 : Ticket.Board ⟨true,1,0,91⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15192 : Ticket.Board ⟨true,3,1,30⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16256 : Ticket.Board ⟨true,5,2,22⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9520 : Column false 30 11 51 56 :=
  table_pass (by decide +kernel)

theorem s17867 : Ticket.Board ⟨true,10,5,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12891 : Ticket.Board ⟨true,1,0,110⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17865 : Ticket.Board ⟨true,10,5,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12839 : Ticket.Board ⟨true,1,0,101⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2876 : Ticket.Board ⟨false,1,0,82⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16835 : Ticket.Board ⟨true,7,1,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9348 : Column false 26 4 55 60 :=
  table_pass (by decide +kernel)

theorem s12871 : Ticket.Board ⟨true,1,0,107⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17419 : Ticket.Board ⟨true,9,2,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9171 : Column false 22 9 67 74 :=
  table_pass (by decide +kernel)

theorem s14517 : Ticket.Board ⟨true,2,1,57⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9677 : Column false 37 1 37 42 :=
  table_pass (by decide +kernel)

theorem s16962 : Ticket.Board ⟨true,7,2,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2886 : Ticket.Board ⟨false,1,0,83⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3861 : Ticket.Board ⟨false,2,0,47⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7258 : Ticket.Board ⟨false,8,3,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16424 : Ticket.Board ⟨true,6,1,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13684 : Ticket.Board ⟨true,2,0,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6737 : Ticket.Board ⟨false,7,0,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7815 : Ticket.Board ⟨false,10,4,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16743 : Ticket.Board ⟨true,7,0,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6254 : Ticket.Board ⟨false,5,2,22⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3716 : Ticket.Board ⟨false,2,0,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13861 : Ticket.Board ⟨true,2,0,77⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3888 : Ticket.Board ⟨false,2,0,55⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16008 : Ticket.Board ⟨true,5,1,27⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17992 : Ticket.Board ⟨true,11,2,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8493 : Column false 14 5 17 19 :=
  table_pass (by decide +kernel)

theorem s7095 : Ticket.Board ⟨false,7,3,16⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9650 : Column false 35 13 46 49 :=
  table_pass (by decide +kernel)

theorem s12428 : Ticket.Board ⟨true,1,0,31⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6970 : Ticket.Board ⟨false,7,2,18⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17873 : Ticket.Board ⟨true,10,5,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5228 : Ticket.Board ⟨false,3,1,34⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4564 : Ticket.Board ⟨false,2,1,57⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7304 : Column false 8 3 33 35 :=
  table_pass (by decide +kernel)

theorem s15302 : Ticket.Board ⟨true,3,1,48⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7731 : Ticket.Board ⟨false,10,2,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7547 : Ticket.Board ⟨false,9,4,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7428 : Ticket.Board ⟨false,9,2,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3090 : Ticket.Board ⟨false,1,0,127⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7601 : Ticket.Board ⟨false,9,4,18⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4716 : Ticket.Board ⟨false,3,0,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5297 : Ticket.Board ⟨false,3,1,44⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7917 : Ticket.Board ⟨false,11,1,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6006 : Ticket.Board ⟨false,5,1,24⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6473 : Ticket.Board ⟨false,6,1,23⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15241 : Ticket.Board ⟨true,3,1,38⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6291 : Ticket.Board ⟨false,5,2,34⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5284 : Ticket.Board ⟨false,3,1,41⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5274 : Ticket.Board ⟨false,3,1,40⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17658 : Ticket.Board ⟨true,10,0,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6263 : Ticket.Board ⟨false,5,2,27⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7836 : Ticket.Board ⟨false,10,4,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6612 : Ticket.Board ⟨false,6,2,25⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7224 : Ticket.Board ⟨false,8,1,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14446 : Ticket.Board ⟨true,2,1,39⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5325 : Ticket.Board ⟨false,3,1,48⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2702 : Ticket.Board ⟨false,1,0,46⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7740 : Ticket.Board ⟨false,10,2,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7073 : Ticket.Board ⟨false,7,3,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17087 : Ticket.Board ⟨true,7,3,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5660 : Ticket.Board ⟨false,4,1,33⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5770 : Ticket.Board ⟨false,5,0,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2796 : Ticket.Board ⟨false,1,0,67⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4418 : Ticket.Board ⟨false,2,1,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2902 : Ticket.Board ⟨false,1,0,86⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12943 : Ticket.Board ⟨true,1,0,122⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7654 : Ticket.Board ⟨false,10,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3074 : Ticket.Board ⟨false,1,0,122⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3930 : Ticket.Board ⟨false,2,0,67⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5111 : Column false 3 1 17 18 :=
  table_pass (by decide +kernel)

theorem s6795 : Column false 7 1 7 8 :=
  table_pass (by decide +kernel)

theorem s9018 : Column false 20 4 20 78 :=
  table_pass (by decide +kernel)

theorem s9743 : Column false 40 7 40 40 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9822 : Column false 44 0 44 35 :=
  table_pass (by decide +kernel)

theorem s12648 : Column true 1 0 63 65 :=
  table_pass (by decide +kernel)

theorem s15163 : Column true 3 1 27 28 :=
  table_pass (by decide +kernel)

theorem s16954 : Column true 7 2 16 17 :=
  table_pass (by decide +kernel)

theorem s19067 : Column true 20 8 20 80 :=
  table_pass (by decide +kernel)

theorem s19785 : Column true 40 9 40 41 :=
  table_pass (by decide +kernel)

theorem s19864 : Column true 44 2 44 35 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
