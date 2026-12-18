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
theorem s11428 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11429 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11427 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s11428 s11429

theorem s11431 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11432 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11430 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s11431 s11432

theorem s11426 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [false] :=
  chip_split (by decide +kernel) s11427 s11430

theorem s11435 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11436 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11434 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s11435 s11436

theorem s11438 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11439 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11437 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [true,true] :=
  chip_split (by decide +kernel) s11438 s11439

theorem s11433 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [true] :=
  chip_split (by decide +kernel) s11434 s11437

theorem s11425 : Chip ⟨true,1,0,3⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s11426 s11433

theorem s11440 : Chip ⟨true,1,0,3⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11444 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11445 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11443 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s11444 s11445

theorem s11447 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11448 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11446 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s11447 s11448

theorem s11442 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s11443 s11446

theorem s11451 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11452 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11450 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s11451 s11452

theorem s11454 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11455 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11453 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [true,true] :=
  chip_split (by decide +kernel) s11454 s11455

theorem s11449 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s11450 s11453

theorem s11441 : Chip ⟨true,1,0,3⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s11442 s11449

theorem s11456 : Chip ⟨true,1,0,3⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11424 : Ticket.Board ⟨true,1,0,3⟩ 2 2 :=
  board_join (by decide +kernel) s11425 s11440 s11441 s11456

theorem s1877 : Chip ⟨false,1,0,7⟩ 0 2 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1878 : Chip ⟨false,1,0,7⟩ 0 2 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1876 : Chip ⟨false,1,0,7⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s1877 s1878

theorem s1880 : Chip ⟨false,1,0,7⟩ 0 2 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1881 : Chip ⟨false,1,0,7⟩ 0 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1879 : Chip ⟨false,1,0,7⟩ 0 2 1 2 [true] :=
  chip_split (by decide +kernel) s1880 s1881

theorem s1875 : Chip ⟨false,1,0,7⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s1876 s1879

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1884 : Chip ⟨false,1,0,7⟩ 0 2 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1885 : Chip ⟨false,1,0,7⟩ 0 2 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1883 : Chip ⟨false,1,0,7⟩ 0 2 1 1 [false] :=
  chip_split (by decide +kernel) s1884 s1885

theorem s1887 : Chip ⟨false,1,0,7⟩ 0 2 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1888 : Chip ⟨false,1,0,7⟩ 0 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1886 : Chip ⟨false,1,0,7⟩ 0 2 1 1 [true] :=
  chip_split (by decide +kernel) s1887 s1888

theorem s1882 : Chip ⟨false,1,0,7⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s1883 s1886

theorem s1889 : Chip ⟨false,1,0,7⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1890 : Chip ⟨false,1,0,7⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1874 : Ticket.Board ⟨false,1,0,7⟩ 0 2 :=
  board_join (by decide +kernel) s1875 s1882 s1889 s1890

theorem s12023 : Chip ⟨true,1,0,13⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12024 : Chip ⟨true,1,0,13⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12022 : Chip ⟨true,1,0,13⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s12023 s12024

theorem s12026 : Chip ⟨true,1,0,13⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12027 : Chip ⟨true,1,0,13⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12025 : Chip ⟨true,1,0,13⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s12026 s12027

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12028 : Chip ⟨true,1,0,13⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12029 : Chip ⟨true,1,0,13⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12021 : Ticket.Board ⟨true,1,0,13⟩ 0 2 :=
  board_join (by decide +kernel) s12022 s12025 s12028 s12029

theorem s13261 : Column true 1 0 1273 1290 :=
  table_pass (by decide +kernel)

theorem s14877 : Chip ⟨true,3,1,6⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14878 : Chip ⟨true,3,1,6⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14876 : Chip ⟨true,3,1,6⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s14877 s14878

theorem s14879 : Chip ⟨true,3,1,6⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14881 : Chip ⟨true,3,1,6⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14882 : Chip ⟨true,3,1,6⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14880 : Chip ⟨true,3,1,6⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s14881 s14882

theorem s14883 : Chip ⟨true,3,1,6⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14875 : Ticket.Board ⟨true,3,1,6⟩ 0 0 :=
  board_join (by decide +kernel) s14876 s14879 s14880 s14883

theorem s13961 : Column true 2 0 751 768 :=
  table_pass (by decide +kernel)

theorem s3403 : Column false 1 0 1403 1417 :=
  table_pass (by decide +kernel)

theorem s3408 : Column false 1 0 1479 1493 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14986 : Chip ⟨true,3,1,9⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14987 : Chip ⟨true,3,1,9⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14988 : Chip ⟨true,3,1,9⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14989 : Chip ⟨true,3,1,9⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14985 : Ticket.Board ⟨true,3,1,9⟩ 0 1 :=
  board_join (by decide +kernel) s14986 s14987 s14988 s14989

theorem s16123 : Chip ⟨true,5,2,6⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s16124 : Chip ⟨true,5,2,6⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16125 : Chip ⟨true,5,2,6⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16126 : Chip ⟨true,5,2,6⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s16122 : Ticket.Board ⟨true,5,2,6⟩ 0 1 :=
  board_join (by decide +kernel) s16123 s16124 s16125 s16126

theorem s14543 : Column true 2 1 75 79 :=
  table_pass (by decide +kernel)

theorem s5541 : Chip ⟨false,4,1,5⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s5542 : Chip ⟨false,4,1,5⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s5540 : Chip ⟨false,4,1,5⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s5541 s5542

theorem s5544 : Chip ⟨false,4,1,5⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s5545 : Chip ⟨false,4,1,5⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5543 : Chip ⟨false,4,1,5⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s5544 s5545

theorem s5546 : Chip ⟨false,4,1,5⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5547 : Chip ⟨false,4,1,5⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5539 : Ticket.Board ⟨false,4,1,5⟩ 2 0 :=
  board_join (by decide +kernel) s5540 s5543 s5546 s5547

theorem s13920 : Column true 2 0 247 253 :=
  table_pass (by decide +kernel)

theorem s16868 : Column true 7 1 26 28 :=
  table_pass (by decide +kernel)

theorem s17127 : Column true 7 3 29 30 :=
  table_pass (by decide +kernel)

theorem s18100 : Column true 11 4 19 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19528 : Column true 29 12 43 55 :=
  table_pass (by decide +kernel)

theorem s13058 : Column true 1 0 202 203 :=
  table_pass (by decide +kernel)

theorem s12424 : Ticket.Board ⟨true,1,0,31⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19775 : Column true 39 19 39 49 :=
  table_pass (by decide +kernel)

theorem s19164 : Column true 22 0 41 59 :=
  table_pass (by decide +kernel)

theorem s15486 : Column true 3 1 416 426 :=
  table_pass (by decide +kernel)

theorem s19586 : Column true 31 9 31 41 :=
  table_pass (by decide +kernel)

theorem s16623 : Column true 6 2 39 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13151 : Column true 1 0 407 410 :=
  table_pass (by decide +kernel)

theorem s19004 : Column true 19 6 35 42 :=
  table_pass (by decide +kernel)

theorem s14763 : Ticket.Board ⟨true,3,1,4⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s19520 : Column true 29 10 34 43 :=
  table_pass (by decide +kernel)

theorem s5024 : Chip ⟨false,3,1,9⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5025 : Chip ⟨false,3,1,9⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5026 : Chip ⟨false,3,1,9⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5027 : Chip ⟨false,3,1,9⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5023 : Ticket.Board ⟨false,3,1,9⟩ 0 2 :=
  board_join (by decide +kernel) s5024 s5025 s5026 s5027

theorem s18311 : Column true 13 2 17 18 :=
  table_pass (by decide +kernel)

theorem s4006 : Column false 2 0 233 239 :=
  table_pass (by decide +kernel)

theorem s16335 : Column true 5 2 106 111 :=
  table_pass (by decide +kernel)

theorem s4017 : Column false 2 0 311 319 :=
  table_pass (by decide +kernel)

theorem s16344 : Column true 5 2 151 157 :=
  table_pass (by decide +kernel)

theorem s17214 : Column true 8 1 55 59 :=
  table_pass (by decide +kernel)

theorem s18341 : Column true 13 3 35 39 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16089 : Column true 5 1 148 154 :=
  table_pass (by decide +kernel)

theorem s9350 : Column false 26 5 41 61 :=
  table_pass (by decide +kernel)

theorem s18512 : Column true 14 4 57 67 :=
  table_pass (by decide +kernel)

theorem s18666 : Column true 15 5 46 52 :=
  table_pass (by decide +kernel)

theorem s15846 : Column true 5 0 109 118 :=
  table_pass (by decide +kernel)

theorem s7810 : Column false 10 3 121 139 :=
  table_pass (by decide +kernel)

theorem s17129 : Column true 7 3 32 33 :=
  table_pass (by decide +kernel)

theorem s18795 : Column true 17 3 34 40 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5717 : Column false 4 1 287 305 :=
  table_pass (by decide +kernel)

theorem s9452 : Column false 29 0 29 41 :=
  table_pass (by decide +kernel)

theorem s5869 : Column false 5 0 249 266 :=
  table_pass (by decide +kernel)

theorem s8339 : Column false 13 4 101 114 :=
  table_pass (by decide +kernel)

theorem s3965 : Column false 2 0 95 97 :=
  table_pass (by decide +kernel)

theorem s19112 : Column true 21 5 24 27 :=
  table_pass (by decide +kernel)

theorem s17482 : Column true 9 2 54 57 :=
  table_pass (by decide +kernel)

theorem s5719 : Column false 4 1 325 347 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4003 : Column false 2 0 215 219 :=
  table_pass (by decide +kernel)

theorem s13099 : Column true 1 0 278 281 :=
  table_pass (by decide +kernel)

theorem s5714 : Column false 4 1 237 251 :=
  table_pass (by decide +kernel)

theorem s18114 : Column true 11 4 57 61 :=
  table_pass (by decide +kernel)

theorem s9624 : Column false 34 8 34 48 :=
  table_pass (by decide +kernel)

theorem s16485 : Column true 6 1 47 49 :=
  table_pass (by decide +kernel)

theorem s7040 : Column false 7 2 167 177 :=
  table_pass (by decide +kernel)

theorem s8614 : Column false 15 4 79 89 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9109 : Column false 21 8 58 67 :=
  table_pass (by decide +kernel)

theorem s5485 : Column false 3 1 318 325 :=
  table_pass (by decide +kernel)

theorem s8161 : Column false 12 1 105 119 :=
  table_pass (by decide +kernel)

theorem s18599 : Column true 15 2 17 18 :=
  table_pass (by decide +kernel)

theorem s3185 : Column false 1 0 193 194 :=
  table_pass (by decide +kernel)

theorem s6354 : Column false 5 2 213 222 :=
  table_pass (by decide +kernel)

theorem s6171 : Ticket.Board ⟨false,5,2,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18540 : Column true 14 6 47 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7233 : Column false 8 1 27 29 :=
  table_pass (by decide +kernel)

theorem s15391 : Column true 3 1 100 101 :=
  table_pass (by decide +kernel)

theorem s8854 : Column false 18 2 65 77 :=
  table_pass (by decide +kernel)

theorem s8759 : Column false 17 3 47 58 :=
  table_pass (by decide +kernel)

theorem s18018 : Column true 11 2 54 57 :=
  table_pass (by decide +kernel)

theorem s9123 : Column false 21 10 46 53 :=
  table_pass (by decide +kernel)

theorem s16774 : Column true 7 0 66 71 :=
  table_pass (by decide +kernel)

theorem s6538 : Ticket.Board ⟨false,6,2,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8841 : Column false 18 1 45 55 :=
  table_pass (by decide +kernel)

theorem s7398 : Column false 9 1 74 78 :=
  table_pass (by decide +kernel)

theorem s7152 : Column false 7 3 42 46 :=
  table_pass (by decide +kernel)

theorem s16384 : Column true 6 0 193 221 :=
  table_pass (by decide +kernel)

theorem s18110 : Column true 11 4 39 42 :=
  table_pass (by decide +kernel)

theorem s19392 : Column true 26 6 51 61 :=
  table_pass (by decide +kernel)

theorem s7406 : Column false 9 1 111 118 :=
  table_pass (by decide +kernel)

theorem s19637 : Column true 33 8 42 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15099 : Ticket.Board ⟨true,3,1,18⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8811 : Column false 17 7 28 31 :=
  table_pass (by decide +kernel)

theorem s7034 : Column false 7 2 119 126 :=
  table_pass (by decide +kernel)

theorem s8965 : Column false 19 6 31 35 :=
  table_pass (by decide +kernel)

theorem s18834 : Column true 17 6 23 25 :=
  table_pass (by decide +kernel)

theorem s7014 : Column false 7 2 45 49 :=
  table_pass (by decide +kernel)

theorem s8772 : Column false 17 4 34 39 :=
  table_pass (by decide +kernel)

theorem s18200 : Column true 12 1 31 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15837 : Column true 5 0 74 77 :=
  table_pass (by decide +kernel)

theorem s19752 : Column true 38 16 38 48 :=
  table_pass (by decide +kernel)

theorem s18907 : Column true 18 5 18 21 :=
  table_pass (by decide +kernel)

theorem s9102 : Column false 21 8 26 29 :=
  table_pass (by decide +kernel)

theorem s7710 : Column false 10 1 27 31 :=
  table_pass (by decide +kernel)

theorem s8737 : Column false 17 2 18 19 :=
  table_pass (by decide +kernel)

theorem s6704 : Column false 6 3 155 185 :=
  table_pass (by decide +kernel)

theorem s5097 : Ticket.Board ⟨false,3,1,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18931 : Column true 18 8 25 27 :=
  table_pass (by decide +kernel)

theorem s4730 : Column false 3 0 26 29 :=
  table_pass (by decide +kernel)

theorem s18608 : Column true 15 2 30 31 :=
  table_pass (by decide +kernel)

theorem s5408 : Column false 3 1 94 96 :=
  table_pass (by decide +kernel)

theorem s3244 : Column false 1 0 305 307 :=
  table_pass (by decide +kernel)

theorem s13004 : Column true 1 0 141 142 :=
  table_pass (by decide +kernel)

theorem s6666 : Column false 6 2 105 111 :=
  table_pass (by decide +kernel)

theorem s8486 : Column false 14 4 49 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7676 : Column false 10 0 37 41 :=
  table_pass (by decide +kernel)

theorem s9714 : Column false 38 18 38 49 :=
  table_pass (by decide +kernel)

theorem s16214 : Ticket.Board ⟨true,5,2,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5417 : Column false 3 1 106 108 :=
  table_pass (by decide +kernel)

theorem s12700 : Ticket.Board ⟨true,1,0,73⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5850 : Column false 5 0 77 79 :=
  table_pass (by decide +kernel)

theorem s5102 : Ticket.Board ⟨false,3,1,16⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15147 : Ticket.Board ⟨true,3,1,25⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9528 : Column false 30 15 30 59 :=
  table_pass (by decide +kernel)

theorem s5423 : Column false 3 1 116 118 :=
  table_pass (by decide +kernel)

theorem s9640 : Column false 35 5 35 45 :=
  table_pass (by decide +kernel)

theorem s13876 : Column true 2 0 105 107 :=
  table_pass (by decide +kernel)

theorem s19716 : Column true 37 0 37 42 :=
  table_pass (by decide +kernel)

theorem s18387 : Column true 13 5 16 18 :=
  table_pass (by decide +kernel)

theorem s6711 : Ticket.Board ⟨false,7,0,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4337 : Ticket.Board ⟨false,2,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9275 : Column false 24 9 53 68 :=
  table_pass (by decide +kernel)

theorem s5960 : Ticket.Board ⟨false,5,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12422 : Ticket.Board ⟨true,1,0,30⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5697 : Column false 4 1 95 99 :=
  table_pass (by decide +kernel)

theorem s15184 : Ticket.Board ⟨true,3,1,30⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12326 : Ticket.Board ⟨true,1,0,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16556 : Ticket.Board ⟨true,6,2,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18157 : Column true 11 5 20 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6935 : Ticket.Board ⟨false,7,2,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7120 : Column false 7 3 21 22 :=
  table_pass (by decide +kernel)

theorem s13790 : Ticket.Board ⟨true,2,0,59⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12945 : Ticket.Board ⟨true,1,0,122⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6570 : Ticket.Board ⟨false,6,2,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2854 : Ticket.Board ⟨false,1,0,77⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14498 : Ticket.Board ⟨true,2,1,55⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17921 : Column true 11 0 21 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3203 : Column false 1 0 219 221 :=
  table_pass (by decide +kernel)

theorem s16547 : Ticket.Board ⟨true,6,2,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7820 : Ticket.Board ⟨false,10,4,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7875 : Ticket.Board ⟨false,10,5,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15258 : Ticket.Board ⟨true,3,1,41⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5981 : Ticket.Board ⟨false,5,1,18⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6738 : Ticket.Board ⟨false,7,0,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12545 : Ticket.Board ⟨true,1,0,42⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18229 : Ticket.Board ⟨true,12,5,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2993 : Ticket.Board ⟨false,1,0,106⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15270 : Ticket.Board ⟨true,3,1,44⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16753 : Ticket.Board ⟨true,7,0,22⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17578 : Ticket.Board ⟨true,9,4,18⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16608 : Ticket.Board ⟨true,6,2,27⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2965 : Ticket.Board ⟨false,1,0,101⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6580 : Ticket.Board ⟨false,6,2,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2580 : Ticket.Board ⟨false,1,0,33⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18354 : Ticket.Board ⟨true,13,4,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3903 : Ticket.Board ⟨false,2,0,61⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7147 : Column false 7 3 33 34 :=
  table_pass (by decide +kernel)

theorem s8437 : Column false 14 1 17 19 :=
  table_pass (by decide +kernel)

theorem s5217 : Ticket.Board ⟨false,3,1,32⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5826 : Ticket.Board ⟨false,5,0,26⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5811 : Ticket.Board ⟨false,5,0,23⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3933 : Ticket.Board ⟨false,2,0,67⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4712 : Ticket.Board ⟨false,3,0,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7190 : Ticket.Board ⟨false,8,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5279 : Ticket.Board ⟨false,3,1,41⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3937 : Ticket.Board ⟨false,2,0,71⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7350 : Ticket.Board ⟨false,9,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7117 : Ticket.Board ⟨false,7,3,20⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5259 : Ticket.Board ⟨false,3,1,38⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8054 : Ticket.Board ⟨false,11,4,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5674 : Ticket.Board ⟨false,4,1,35⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7127 : Ticket.Board ⟨false,7,3,22⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16727 : Ticket.Board ⟨true,7,0,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7755 : Ticket.Board ⟨false,10,2,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7283 : Ticket.Board ⟨false,8,3,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7201 : Ticket.Board ⟨false,8,1,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8184 : Ticket.Board ⟨false,12,5,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8104 : Ticket.Board ⟨false,11,5,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13728 : Ticket.Board ⟨true,2,0,37⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5295 : Ticket.Board ⟨false,3,1,44⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2640 : Ticket.Board ⟨false,1,0,37⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5627 : Ticket.Board ⟨false,4,1,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8260 : Ticket.Board ⟨false,13,2,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5379 : Ticket.Board ⟨false,3,1,57⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s18358 : Ticket.Board ⟨true,13,4,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6965 : Ticket.Board ⟨false,7,2,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15594 : Ticket.Board ⟨true,4,1,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3808 : Ticket.Board ⟨false,2,0,31⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12770 : Ticket.Board ⟨true,1,0,86⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12526 : Ticket.Board ⟨true,1,0,39⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7448 : Ticket.Board ⟨false,9,2,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12835 : Ticket.Board ⟨true,1,0,101⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15640 : Ticket.Board ⟨true,4,1,29⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3885 : Ticket.Board ⟨false,2,0,55⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2980 : Ticket.Board ⟨false,1,0,103⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2512 : Column false 1 0 27 29 :=
  table_pass (by decide +kernel)

theorem s3724 : Column false 2 0 16 17 :=
  table_pass (by decide +kernel)

theorem s5744 : Column false 5 0 8 11 :=
  table_pass (by decide +kernel)

theorem s7348 : Column false 9 1 13 15 :=
  table_pass (by decide +kernel)

theorem s9439 : Column false 28 8 28 58 :=
  table_pass (by decide +kernel)

theorem s9770 : Column false 41 13 41 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9845 : Column false 45 0 45 35 :=
  table_pass (by decide +kernel)

theorem s13700 : Column true 2 0 30 31 :=
  table_pass (by decide +kernel)

theorem s15795 : Column true 5 0 24 26 :=
  table_pass (by decide +kernel)

theorem s17630 : Column true 10 0 10 11 :=
  table_pass (by decide +kernel)

theorem s19486 : Column true 28 12 28 60 :=
  table_pass (by decide +kernel)

theorem s19819 : Column true 42 1 42 37 :=
  table_pass (by decide +kernel)

theorem s19887 : Column true 45 2 45 35 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
