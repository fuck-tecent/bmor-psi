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
theorem s11492 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11493 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11491 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s11492 s11493

theorem s11495 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11496 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11494 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s11495 s11496

theorem s11490 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s11491 s11494

theorem s11499 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11500 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11498 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s11499 s11500

theorem s11501 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11497 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [true] :=
  chip_split (by decide +kernel) s11498 s11501

theorem s11489 : Chip ⟨true,1,0,5⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s11490 s11497

theorem s11505 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11506 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11504 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s11505 s11506

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11508 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11509 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11507 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s11508 s11509

theorem s11503 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [false] :=
  chip_split (by decide +kernel) s11504 s11507

theorem s11512 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11513 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11511 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s11512 s11513

theorem s11514 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11510 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [true] :=
  chip_split (by decide +kernel) s11511 s11514

theorem s11502 : Chip ⟨true,1,0,5⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s11503 s11510

theorem s11515 : Chip ⟨true,1,0,5⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11516 : Chip ⟨true,1,0,5⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11488 : Ticket.Board ⟨true,1,0,5⟩ 0 1 :=
  board_join (by decide +kernel) s11489 s11502 s11515 s11516

theorem s4195 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4196 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4194 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s4195 s4196

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4198 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4199 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4197 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s4198 s4199

theorem s4193 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [false] :=
  chip_split (by decide +kernel) s4194 s4197

theorem s4202 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4203 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4201 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s4202 s4203

theorem s4204 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4200 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [true] :=
  chip_split (by decide +kernel) s4201 s4204

theorem s4192 : Chip ⟨false,2,1,3⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s4193 s4200

theorem s4205 : Chip ⟨false,2,1,3⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4209 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4210 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4208 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s4209 s4210

theorem s4212 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4213 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4211 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s4212 s4213

theorem s4207 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s4208 s4211

theorem s4216 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4217 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4215 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s4216 s4217

theorem s4218 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s4214 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s4215 s4218

theorem s4206 : Chip ⟨false,2,1,3⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s4207 s4214

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4219 : Chip ⟨false,2,1,3⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4191 : Ticket.Board ⟨false,2,1,3⟩ 2 1 :=
  board_join (by decide +kernel) s4192 s4205 s4206 s4219

theorem s1938 : Chip ⟨false,1,0,7⟩ 2 1 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1939 : Chip ⟨false,1,0,7⟩ 2 1 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1937 : Chip ⟨false,1,0,7⟩ 2 1 1 2 [false] :=
  chip_split (by decide +kernel) s1938 s1939

theorem s1941 : Chip ⟨false,1,0,7⟩ 2 1 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1942 : Chip ⟨false,1,0,7⟩ 2 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1940 : Chip ⟨false,1,0,7⟩ 2 1 1 2 [true] :=
  chip_split (by decide +kernel) s1941 s1942

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1936 : Chip ⟨false,1,0,7⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s1937 s1940

theorem s1943 : Chip ⟨false,1,0,7⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1946 : Chip ⟨false,1,0,7⟩ 2 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1947 : Chip ⟨false,1,0,7⟩ 2 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1945 : Chip ⟨false,1,0,7⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s1946 s1947

theorem s1949 : Chip ⟨false,1,0,7⟩ 2 1 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1950 : Chip ⟨false,1,0,7⟩ 2 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1948 : Chip ⟨false,1,0,7⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s1949 s1950

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1944 : Chip ⟨false,1,0,7⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s1945 s1948

theorem s1951 : Chip ⟨false,1,0,7⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1935 : Ticket.Board ⟨false,1,0,7⟩ 2 1 :=
  board_join (by decide +kernel) s1936 s1943 s1944 s1951

theorem s12044 : Chip ⟨true,1,0,13⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12045 : Chip ⟨true,1,0,13⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12043 : Chip ⟨true,1,0,13⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s12044 s12045

theorem s12046 : Chip ⟨true,1,0,13⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12048 : Chip ⟨true,1,0,13⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12049 : Chip ⟨true,1,0,13⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12047 : Chip ⟨true,1,0,13⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s12048 s12049

theorem s12050 : Chip ⟨true,1,0,13⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12042 : Ticket.Board ⟨true,1,0,13⟩ 2 1 :=
  board_join (by decide +kernel) s12043 s12046 s12047 s12050

theorem s13253 : Column true 1 0 1157 1171 :=
  table_pass (by decide +kernel)

theorem s11689 : Chip ⟨true,1,0,6⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11691 : Chip ⟨true,1,0,6⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11692 : Chip ⟨true,1,0,6⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11690 : Chip ⟨true,1,0,6⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s11691 s11692

theorem s11694 : Chip ⟨true,1,0,6⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11695 : Chip ⟨true,1,0,6⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11693 : Chip ⟨true,1,0,6⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s11694 s11695

theorem s11696 : Chip ⟨true,1,0,6⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11688 : Ticket.Board ⟨true,1,0,6⟩ 2 1 :=
  board_join (by decide +kernel) s11689 s11690 s11693 s11696

theorem s14619 : Column true 2 1 583 601 :=
  table_pass (by decide +kernel)

theorem s13241 : Column true 1 0 1003 1013 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4851 : Chip ⟨false,3,1,5⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4853 : Chip ⟨false,3,1,5⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4854 : Chip ⟨false,3,1,5⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4852 : Chip ⟨false,3,1,5⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s4853 s4854

theorem s4856 : Chip ⟨false,3,1,5⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4857 : Chip ⟨false,3,1,5⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4855 : Chip ⟨false,3,1,5⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s4856 s4857

theorem s4858 : Chip ⟨false,3,1,5⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4850 : Ticket.Board ⟨false,3,1,5⟩ 0 0 :=
  board_join (by decide +kernel) s4851 s4852 s4855 s4858

theorem s15009 : Chip ⟨true,3,1,9⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15010 : Chip ⟨true,3,1,9⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15011 : Chip ⟨true,3,1,9⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15012 : Chip ⟨true,3,1,9⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15008 : Ticket.Board ⟨true,3,1,9⟩ 2 2 :=
  board_join (by decide +kernel) s15009 s15010 s15011 s15012

theorem s13221 : Column true 1 0 802 809 :=
  table_pass (by decide +kernel)

theorem s16475 : Column true 6 1 24 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17460 : Column true 9 2 19 21 :=
  table_pass (by decide +kernel)

theorem s3424 : Chip ⟨false,2,0,3⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3425 : Chip ⟨false,2,0,3⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3426 : Chip ⟨false,2,0,3⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3427 : Chip ⟨false,2,0,3⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3423 : Ticket.Board ⟨false,2,0,3⟩ 0 2 :=
  board_join (by decide +kernel) s3424 s3425 s3426 s3427

theorem s15363 : Column true 3 1 58 60 :=
  table_pass (by decide +kernel)

theorem s15015 : Chip ⟨true,3,1,10⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15016 : Chip ⟨true,3,1,10⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15017 : Chip ⟨true,3,1,10⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15018 : Chip ⟨true,3,1,10⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15014 : Ticket.Board ⟨true,3,1,10⟩ 0 0 :=
  board_join (by decide +kernel) s15015 s15016 s15017 s15018

theorem s3350 : Column false 1 0 769 778 :=
  table_pass (by decide +kernel)

theorem s14582 : Column true 2 1 193 197 :=
  table_pass (by decide +kernel)

theorem s3330 : Column false 1 0 622 629 :=
  table_pass (by decide +kernel)

theorem s15485 : Column true 3 1 408 416 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13877 : Column true 2 0 107 109 :=
  table_pass (by decide +kernel)

theorem s18716 : Column true 16 1 77 97 :=
  table_pass (by decide +kernel)

theorem s19527 : Column true 29 12 35 43 :=
  table_pass (by decide +kernel)

theorem s18379 : Column true 13 4 65 73 :=
  table_pass (by decide +kernel)

theorem s15477 : Column true 3 1 350 358 :=
  table_pass (by decide +kernel)

theorem s18714 : Column true 16 1 47 63 :=
  table_pass (by decide +kernel)

theorem s18668 : Column true 15 5 56 64 :=
  table_pass (by decide +kernel)

theorem s19511 : Column true 29 7 40 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19349 : Column true 25 7 47 56 :=
  table_pass (by decide +kernel)

theorem s3286 : Column false 1 0 413 418 :=
  table_pass (by decide +kernel)

theorem s19692 : Column true 35 15 35 51 :=
  table_pass (by decide +kernel)

theorem s15060 : Ticket.Board ⟨true,3,1,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14555 : Column true 2 1 105 107 :=
  table_pass (by decide +kernel)

theorem s15826 : Column true 5 0 46 47 :=
  table_pass (by decide +kernel)

theorem s8064 : Column false 11 4 15 18 :=
  table_pass (by decide +kernel)

theorem s18269 : Column true 13 0 17 19 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19710 : Column true 36 13 36 48 :=
  table_pass (by decide +kernel)

theorem s16903 : Column true 7 1 134 141 :=
  table_pass (by decide +kernel)

theorem s18394 : Column true 13 5 27 30 :=
  table_pass (by decide +kernel)

theorem s17131 : Column true 7 3 34 38 :=
  table_pass (by decide +kernel)

theorem s18855 : Column true 17 7 60 67 :=
  table_pass (by decide +kernel)

theorem s7894 : Column false 11 0 11 14 :=
  table_pass (by decide +kernel)

theorem s18645 : Column true 15 4 46 50 :=
  table_pass (by decide +kernel)

theorem s8089 : Column false 11 4 129 142 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8283 : Column false 13 2 95 106 :=
  table_pass (by decide +kernel)

theorem s17850 : Column true 10 4 51 55 :=
  table_pass (by decide +kernel)

theorem s13132 : Column true 1 0 355 358 :=
  table_pass (by decide +kernel)

theorem s13094 : Column true 1 0 266 267 :=
  table_pass (by decide +kernel)

theorem s18853 : Column true 17 7 46 52 :=
  table_pass (by decide +kernel)

theorem s17011 : Column true 7 2 78 83 :=
  table_pass (by decide +kernel)

theorem s18888 : Column true 18 2 31 35 :=
  table_pass (by decide +kernel)

theorem s15438 : Column true 3 1 181 184 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12534 : Ticket.Board ⟨true,1,0,41⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7176 : Column false 7 3 133 142 :=
  table_pass (by decide +kernel)

theorem s9237 : Column false 23 9 50 61 :=
  table_pass (by decide +kernel)

theorem s3967 : Column false 2 0 101 103 :=
  table_pass (by decide +kernel)

theorem s7722 : Column false 10 1 101 117 :=
  table_pass (by decide +kernel)

theorem s16181 : Ticket.Board ⟨true,5,2,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9418 : Column false 27 11 46 56 :=
  table_pass (by decide +kernel)

theorem s5484 : Column false 3 1 310 318 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9059 : Column false 21 2 57 65 :=
  table_pass (by decide +kernel)

theorem s9424 : Column false 27 13 42 50 :=
  table_pass (by decide +kernel)

theorem s9517 : Column false 30 10 41 55 :=
  table_pass (by decide +kernel)

theorem s7681 : Column false 10 0 83 101 :=
  table_pass (by decide +kernel)

theorem s4610 : Column false 2 1 153 157 :=
  table_pass (by decide +kernel)

theorem s18878 : Column true 18 1 31 35 :=
  table_pass (by decide +kernel)

theorem s8697 : Column false 16 5 53 65 :=
  table_pass (by decide +kernel)

theorem s9499 : Column false 30 1 30 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7957 : Column false 11 1 73 81 :=
  table_pass (by decide +kernel)

theorem s9255 : Column false 24 1 31 39 :=
  table_pass (by decide +kernel)

theorem s13119 : Column true 1 0 322 323 :=
  table_pass (by decide +kernel)

theorem s6491 : Column false 6 1 35 37 :=
  table_pass (by decide +kernel)

theorem s4739 : Column false 3 0 55 61 :=
  table_pass (by decide +kernel)

theorem s9157 : Column false 22 7 22 29 :=
  table_pass (by decide +kernel)

theorem s7771 : Column false 10 2 55 61 :=
  table_pass (by decide +kernel)

theorem s7511 : Column false 9 2 99 105 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3260 : Column false 1 0 341 346 :=
  table_pass (by decide +kernel)

theorem s8812 : Column false 17 7 31 38 :=
  table_pass (by decide +kernel)

theorem s5076 : Ticket.Board ⟨false,3,1,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8497 : Column false 14 5 31 35 :=
  table_pass (by decide +kernel)

theorem s9613 : Column false 33 16 33 39 :=
  table_pass (by decide +kernel)

theorem s13696 : Ticket.Board ⟨true,2,0,29⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7318 : Column false 8 3 97 109 :=
  table_pass (by decide +kernel)

theorem s15838 : Column true 5 0 77 79 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9353 : Column false 26 6 49 61 :=
  table_pass (by decide +kernel)

theorem s3278 : Column false 1 0 389 391 :=
  table_pass (by decide +kernel)

theorem s7762 : Column false 10 2 27 29 :=
  table_pass (by decide +kernel)

theorem s12586 : Ticket.Board ⟨true,1,0,53⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9333 : Column false 25 12 34 38 :=
  table_pass (by decide +kernel)

theorem s5400 : Column false 3 1 80 84 :=
  table_pass (by decide +kernel)

theorem s16834 : Column true 7 1 15 17 :=
  table_pass (by decide +kernel)

theorem s19728 : Column true 37 12 37 46 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9413 : Column false 27 10 54 61 :=
  table_pass (by decide +kernel)

theorem s8953 : Column false 19 5 21 24 :=
  table_pass (by decide +kernel)

theorem s8645 : Column false 15 7 20 21 :=
  table_pass (by decide +kernel)

theorem s8609 : Column false 15 4 51 55 :=
  table_pass (by decide +kernel)

theorem s8619 : Column false 15 5 21 22 :=
  table_pass (by decide +kernel)

theorem s7402 : Column false 9 1 90 95 :=
  table_pass (by decide +kernel)

theorem s3987 : Column false 2 0 155 157 :=
  table_pass (by decide +kernel)

theorem s9139 : Column false 22 3 22 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6396 : Ticket.Board ⟨false,6,1,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17472 : Column true 9 2 37 39 :=
  table_pass (by decide +kernel)

theorem s9147 : Column false 22 5 22 29 :=
  table_pass (by decide +kernel)

theorem s9120 : Column false 21 10 33 35 :=
  table_pass (by decide +kernel)

theorem s19489 : Column true 28 13 53 61 :=
  table_pass (by decide +kernel)

theorem s8070 : Column false 11 4 25 27 :=
  table_pass (by decide +kernel)

theorem s5579 : Ticket.Board ⟨false,4,1,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17607 : Column true 9 4 47 50 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9589 : Column false 33 2 42 47 :=
  table_pass (by decide +kernel)

theorem s7985 : Column false 11 2 30 31 :=
  table_pass (by decide +kernel)

theorem s7023 : Column false 7 2 66 69 :=
  table_pass (by decide +kernel)

theorem s4764 : Column false 3 0 461 481 :=
  table_pass (by decide +kernel)

theorem s8514 : Column false 14 6 37 41 :=
  table_pass (by decide +kernel)

theorem s13736 : Ticket.Board ⟨true,2,0,41⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17509 : Ticket.Board ⟨true,9,4,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6891 : Column false 7 1 57 60 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16561 : Ticket.Board ⟨true,6,2,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5844 : Column false 5 0 59 61 :=
  table_pass (by decide +kernel)

theorem s12732 : Ticket.Board ⟨true,1,0,79⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5093 : Ticket.Board ⟨false,3,1,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15609 : Ticket.Board ⟨true,4,1,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12757 : Ticket.Board ⟨true,1,0,85⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7240 : Column false 8 1 49 51 :=
  table_pass (by decide +kernel)

theorem s3822 : Ticket.Board ⟨false,2,0,35⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14471 : Ticket.Board ⟨true,2,1,45⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15972 : Ticket.Board ⟨true,5,1,18⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9695 : Column false 37 18 47 51 :=
  table_pass (by decide +kernel)

theorem s16248 : Ticket.Board ⟨true,5,2,22⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6542 : Ticket.Board ⟨false,6,2,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16433 : Ticket.Board ⟨true,6,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14963 : Ticket.Board ⟨true,3,1,8⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12821 : Ticket.Board ⟨true,1,0,97⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15948 : Ticket.Board ⟨true,5,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17034 : Ticket.Board ⟨true,7,3,8⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2827 : Ticket.Board ⟨false,1,0,73⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6545 : Ticket.Board ⟨false,6,2,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13802 : Ticket.Board ⟨true,2,0,61⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16581 : Ticket.Board ⟨true,6,2,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5169 : Ticket.Board ⟨false,3,1,25⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17538 : Ticket.Board ⟨true,9,4,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16462 : Ticket.Board ⟨true,6,1,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12912 : Ticket.Board ⟨true,1,0,115⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16546 : Ticket.Board ⟨true,6,2,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7819 : Ticket.Board ⟨false,10,4,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7870 : Ticket.Board ⟨false,10,5,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15249 : Ticket.Board ⟨true,3,1,40⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5962 : Ticket.Board ⟨false,5,1,16⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16604 : Ticket.Board ⟨true,6,2,25⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5186 : Ticket.Board ⟨false,3,1,28⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15654 : Ticket.Board ⟨true,4,1,33⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15704 : Ticket.Board ⟨true,5,0,6⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17945 : Ticket.Board ⟨true,11,1,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6424 : Ticket.Board ⟨false,6,1,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7542 : Ticket.Board ⟨false,9,4,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17458 : Ticket.Board ⟨true,9,2,18⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2964 : Ticket.Board ⟨false,1,0,101⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5255 : Ticket.Board ⟨false,3,1,37⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2982 : Ticket.Board ⟨false,1,0,103⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17448 : Ticket.Board ⟨true,9,2,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3079 : Ticket.Board ⟨false,1,0,122⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17265 : Ticket.Board ⟨true,8,3,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17879 : Ticket.Board ⟨true,10,5,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7447 : Ticket.Board ⟨false,9,2,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3095 : Ticket.Board ⟨false,1,0,130⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6250 : Ticket.Board ⟨false,5,2,22⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17429 : Ticket.Board ⟨true,9,2,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6253 : Ticket.Board ⟨false,5,2,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16293 : Ticket.Board ⟨true,5,2,34⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17909 : Ticket.Board ⟨true,11,0,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3082 : Ticket.Board ⟨false,1,0,127⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7104 : Ticket.Board ⟨false,7,3,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3771 : Ticket.Board ⟨false,2,0,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3114 : Ticket.Board ⟨false,1,0,133⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7843 : Ticket.Board ⟨false,10,4,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18872 : Column true 17 8 94 95 :=
  table_pass (by decide +kernel)

theorem s15333 : Ticket.Board ⟨true,3,1,52⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6466 : Ticket.Board ⟨false,6,1,23⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17119 : Ticket.Board ⟨true,7,3,25⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6027 : Ticket.Board ⟨false,5,1,28⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18622 : Column true 15 2 102 103 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5321 : Ticket.Board ⟨false,3,1,48⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5978 : Ticket.Board ⟨false,5,1,18⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6243 : Ticket.Board ⟨false,5,2,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6854 : Ticket.Board ⟨false,7,1,20⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14371 : Ticket.Board ⟨true,2,1,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6230 : Ticket.Board ⟨false,5,2,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8435 : Column false 14 0 109 110 :=
  table_pass (by decide +kernel)

theorem s15810 : Ticket.Board ⟨true,5,0,29⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6285 : Ticket.Board ⟨false,5,2,31⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s18034 : Ticket.Board ⟨true,11,3,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15596 : Ticket.Board ⟨true,4,1,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12697 : Ticket.Board ⟨true,1,0,73⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13815 : Ticket.Board ⟨true,2,0,65⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12803 : Ticket.Board ⟨true,1,0,94⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7449 : Ticket.Board ⟨false,9,2,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12836 : Ticket.Board ⟨true,1,0,101⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7587 : Ticket.Board ⟨false,9,4,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2947 : Ticket.Board ⟨false,1,0,95⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3043 : Ticket.Board ⟨false,1,0,115⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3941 : Ticket.Board ⟨false,2,0,71⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4047 : Column false 2 1 2 3 :=
  table_pass (by decide +kernel)

theorem s6388 : Column false 6 1 6 7 :=
  table_pass (by decide +kernel)

theorem s7868 : Column false 10 5 10 11 :=
  table_pass (by decide +kernel)

theorem s9659 : Column false 36 2 36 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9791 : Column false 42 13 42 41 :=
  table_pass (by decide +kernel)

theorem s9859 : Column false 45 14 45 39 :=
  table_pass (by decide +kernel)

theorem s14330 : Column true 2 1 12 15 :=
  table_pass (by decide +kernel)

theorem s16420 : Column true 6 1 12 13 :=
  table_pass (by decide +kernel)

theorem s18124 : Column true 11 5 11 12 :=
  table_pass (by decide +kernel)

theorem s19701 : Column true 36 4 36 44 :=
  table_pass (by decide +kernel)

theorem s19833 : Column true 42 15 42 42 :=
  table_pass (by decide +kernel)

theorem s19901 : Column true 45 16 45 40 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
