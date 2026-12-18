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
theorem s11395 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11396 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11394 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s11395 s11396

theorem s11398 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11399 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11397 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s11398 s11399

theorem s11393 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [false] :=
  chip_split (by decide +kernel) s11394 s11397

theorem s11402 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11403 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11401 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s11402 s11403

theorem s11405 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11406 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11404 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [true,true] :=
  chip_split (by decide +kernel) s11405 s11406

theorem s11400 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [true] :=
  chip_split (by decide +kernel) s11401 s11404

theorem s11392 : Chip ⟨true,1,0,3⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s11393 s11400

theorem s11407 : Chip ⟨true,1,0,3⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11411 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11412 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11410 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s11411 s11412

theorem s11414 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11415 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11413 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s11414 s11415

theorem s11409 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s11410 s11413

theorem s11418 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11419 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11417 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s11418 s11419

theorem s11421 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11422 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11420 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [true,true] :=
  chip_split (by decide +kernel) s11421 s11422

theorem s11416 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s11417 s11420

theorem s11408 : Chip ⟨true,1,0,3⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s11409 s11416

theorem s11423 : Chip ⟨true,1,0,3⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11391 : Ticket.Board ⟨true,1,0,3⟩ 2 1 :=
  board_join (by decide +kernel) s11392 s11407 s11408 s11423

theorem s1860 : Chip ⟨false,1,0,7⟩ 0 1 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1861 : Chip ⟨false,1,0,7⟩ 0 1 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1859 : Chip ⟨false,1,0,7⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s1860 s1861

theorem s1863 : Chip ⟨false,1,0,7⟩ 0 1 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1864 : Chip ⟨false,1,0,7⟩ 0 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1862 : Chip ⟨false,1,0,7⟩ 0 1 1 2 [true] :=
  chip_split (by decide +kernel) s1863 s1864

theorem s1858 : Chip ⟨false,1,0,7⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s1859 s1862

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1867 : Chip ⟨false,1,0,7⟩ 0 1 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1868 : Chip ⟨false,1,0,7⟩ 0 1 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1866 : Chip ⟨false,1,0,7⟩ 0 1 1 1 [false] :=
  chip_split (by decide +kernel) s1867 s1868

theorem s1870 : Chip ⟨false,1,0,7⟩ 0 1 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1871 : Chip ⟨false,1,0,7⟩ 0 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1869 : Chip ⟨false,1,0,7⟩ 0 1 1 1 [true] :=
  chip_split (by decide +kernel) s1870 s1871

theorem s1865 : Chip ⟨false,1,0,7⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s1866 s1869

theorem s1872 : Chip ⟨false,1,0,7⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1873 : Chip ⟨false,1,0,7⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1857 : Ticket.Board ⟨false,1,0,7⟩ 0 1 :=
  board_join (by decide +kernel) s1858 s1865 s1872 s1873

theorem s12014 : Chip ⟨true,1,0,13⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12015 : Chip ⟨true,1,0,13⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12013 : Chip ⟨true,1,0,13⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s12014 s12015

theorem s12017 : Chip ⟨true,1,0,13⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12018 : Chip ⟨true,1,0,13⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12016 : Chip ⟨true,1,0,13⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s12017 s12018

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12019 : Chip ⟨true,1,0,13⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12020 : Chip ⟨true,1,0,13⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12012 : Ticket.Board ⟨true,1,0,13⟩ 0 1 :=
  board_join (by decide +kernel) s12013 s12016 s12019 s12020

theorem s13256 : Column true 1 0 1201 1217 :=
  table_pass (by decide +kernel)

theorem s14886 : Chip ⟨true,3,1,6⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14887 : Chip ⟨true,3,1,6⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14885 : Chip ⟨true,3,1,6⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s14886 s14887

theorem s14888 : Chip ⟨true,3,1,6⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14890 : Chip ⟨true,3,1,6⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14891 : Chip ⟨true,3,1,6⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14889 : Chip ⟨true,3,1,6⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s14890 s14891

theorem s14892 : Chip ⟨true,3,1,6⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14884 : Ticket.Board ⟨true,3,1,6⟩ 0 1 :=
  board_join (by decide +kernel) s14885 s14888 s14889 s14892

theorem s12259 : Chip ⟨true,1,0,22⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12260 : Chip ⟨true,1,0,22⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12262 : Chip ⟨true,1,0,22⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12263 : Chip ⟨true,1,0,22⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12261 : Chip ⟨true,1,0,22⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s12262 s12263

theorem s12264 : Chip ⟨true,1,0,22⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12258 : Ticket.Board ⟨true,1,0,22⟩ 0 0 :=
  board_join (by decide +kernel) s12259 s12260 s12261 s12264

theorem s3404 : Column false 1 0 1417 1434 :=
  table_pass (by decide +kernel)

theorem s14615 : Column true 2 1 511 529 :=
  table_pass (by decide +kernel)

theorem s3367 : Column false 1 0 926 938 :=
  table_pass (by decide +kernel)

theorem s13001 : Column true 1 0 135 138 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13217 : Column true 1 0 769 778 :=
  table_pass (by decide +kernel)

theorem s5559 : Chip ⟨false,4,1,5⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s5560 : Chip ⟨false,4,1,5⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s5558 : Chip ⟨false,4,1,5⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s5559 s5560

theorem s5562 : Chip ⟨false,4,1,5⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s5563 : Chip ⟨false,4,1,5⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s5561 : Chip ⟨false,4,1,5⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s5562 s5563

theorem s5564 : Chip ⟨false,4,1,5⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5565 : Chip ⟨false,4,1,5⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5557 : Ticket.Board ⟨false,4,1,5⟩ 2 2 :=
  board_join (by decide +kernel) s5558 s5561 s5564 s5565

theorem s4639 : Column false 2 1 343 355 :=
  table_pass (by decide +kernel)

theorem s15860 : Column true 5 0 249 266 :=
  table_pass (by decide +kernel)

theorem s3343 : Column false 1 0 710 718 :=
  table_pass (by decide +kernel)

theorem s14580 : Column true 2 1 183 189 :=
  table_pass (by decide +kernel)

theorem s18568 : Column true 14 7 93 114 :=
  table_pass (by decide +kernel)

theorem s13139 : Column true 1 0 371 374 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12425 : Ticket.Board ⟨true,1,0,31⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17938 : Column true 11 0 94 106 :=
  table_pass (by decide +kernel)

theorem s19018 : Column true 19 7 60 69 :=
  table_pass (by decide +kernel)

theorem s18528 : Column true 14 5 93 112 :=
  table_pass (by decide +kernel)

theorem s15856 : Column true 5 0 194 206 :=
  table_pass (by decide +kernel)

theorem s18333 : Column true 13 3 19 20 :=
  table_pass (by decide +kernel)

theorem s18486 : Column true 14 2 69 81 :=
  table_pass (by decide +kernel)

theorem s18997 : Column true 19 5 48 60 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19262 : Column true 23 8 23 30 :=
  table_pass (by decide +kernel)

theorem s19666 : Column true 34 10 34 49 :=
  table_pass (by decide +kernel)

theorem s6135 : Chip ⟨false,5,2,6⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s6136 : Chip ⟨false,5,2,6⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s6137 : Chip ⟨false,5,2,6⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s6138 : Chip ⟨false,5,2,6⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s6134 : Ticket.Board ⟨false,5,2,6⟩ 0 1 :=
  board_join (by decide +kernel) s6135 s6136 s6137 s6138

theorem s18839 : Column true 17 6 35 39 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18408 : Column true 13 5 110 121 :=
  table_pass (by decide +kernel)

theorem s18298 : Column true 13 1 39 44 :=
  table_pass (by decide +kernel)

theorem s16350 : Column true 5 2 198 205 :=
  table_pass (by decide +kernel)

theorem s18851 : Column true 17 7 35 40 :=
  table_pass (by decide +kernel)

theorem s3960 : Column false 2 0 85 87 :=
  table_pass (by decide +kernel)

theorem s18111 : Column true 11 4 42 45 :=
  table_pass (by decide +kernel)

theorem s19635 : Column true 33 7 42 49 :=
  table_pass (by decide +kernel)

theorem s17979 : Column true 11 1 52 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16765 : Column true 7 0 39 43 :=
  table_pass (by decide +kernel)

theorem s19578 : Column true 31 5 31 41 :=
  table_pass (by decide +kernel)

theorem s7891 : Column false 10 5 101 123 :=
  table_pass (by decide +kernel)

theorem s9016 : Column false 20 3 55 75 :=
  table_pass (by decide +kernel)

theorem s17976 : Column true 11 1 40 44 :=
  table_pass (by decide +kernel)

theorem s15676 : Column true 4 1 95 101 :=
  table_pass (by decide +kernel)

theorem s15458 : Column true 3 1 254 258 :=
  table_pass (by decide +kernel)

theorem s5678 : Column false 4 1 41 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17852 : Column true 10 4 63 69 :=
  table_pass (by decide +kernel)

theorem s8212 : Column false 12 5 111 129 :=
  table_pass (by decide +kernel)

theorem s9564 : Column false 31 15 40 52 :=
  table_pass (by decide +kernel)

theorem s17495 : Column true 9 2 103 110 :=
  table_pass (by decide +kernel)

theorem s4409 : Chip ⟨false,2,1,15⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4410 : Chip ⟨false,2,1,15⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4411 : Chip ⟨false,2,1,15⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4412 : Chip ⟨false,2,1,15⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4408 : Ticket.Board ⟨false,2,1,15⟩ 2 2 :=
  board_join (by decide +kernel) s4409 s4410 s4411 s4412

theorem s8405 : Column false 13 6 17 19 :=
  table_pass (by decide +kernel)

theorem s8530 : Column false 14 7 69 87 :=
  table_pass (by decide +kernel)

theorem s18825 : Column true 17 5 35 40 :=
  table_pass (by decide +kernel)

theorem s6062 : Column false 5 1 43 44 :=
  table_pass (by decide +kernel)

theorem s12090 : Ticket.Board ⟨true,1,0,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16334 : Column true 5 2 103 106 :=
  table_pass (by decide +kernel)

theorem s7911 : Column false 11 0 79 89 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17597 : Column true 9 4 34 35 :=
  table_pass (by decide +kernel)

theorem s18930 : Column true 18 8 21 25 :=
  table_pass (by decide +kernel)

theorem s12776 : Column true 1 0 87 89 :=
  table_pass (by decide +kernel)

theorem s9190 : Column false 23 1 54 66 :=
  table_pass (by decide +kernel)

theorem s18723 : Column true 16 3 37 43 :=
  table_pass (by decide +kernel)

theorem s18218 : Column true 12 3 61 95 :=
  table_pass (by decide +kernel)

theorem s18597 : Column true 15 1 97 103 :=
  table_pass (by decide +kernel)

theorem s4591 : Column false 2 1 99 101 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4010 : Column false 2 0 259 265 :=
  table_pass (by decide +kernel)

theorem s9071 : Column false 21 4 47 54 :=
  table_pass (by decide +kernel)

theorem s9247 : Column false 23 11 28 33 :=
  table_pass (by decide +kernel)

theorem s2653 : Ticket.Board ⟨false,1,0,38⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19461 : Column true 27 13 27 30 :=
  table_pass (by decide +kernel)

theorem s8801 : Column false 17 6 41 47 :=
  table_pass (by decide +kernel)

theorem s9399 : Column false 27 7 32 38 :=
  table_pass (by decide +kernel)

theorem s9312 : Column false 25 7 36 44 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8947 : Column false 19 4 42 50 :=
  table_pass (by decide +kernel)

theorem s9332 : Column false 25 12 29 34 :=
  table_pass (by decide +kernel)

theorem s5740 : Ticket.Board ⟨false,5,0,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5734 : Ticket.Board ⟨false,5,0,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5444 : Column false 3 1 149 152 :=
  table_pass (by decide +kernel)

theorem s6507 : Column false 6 1 69 75 :=
  table_pass (by decide +kernel)

theorem s15070 : Ticket.Board ⟨true,3,1,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8545 : Column false 15 1 26 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6071 : Column false 5 1 60 63 :=
  table_pass (by decide +kernel)

theorem s7167 : Column false 7 3 82 86 :=
  table_pass (by decide +kernel)

theorem s5469 : Column false 3 1 232 236 :=
  table_pass (by decide +kernel)

theorem s5448 : Column false 3 1 160 162 :=
  table_pass (by decide +kernel)

theorem s8383 : Column false 13 5 111 121 :=
  table_pass (by decide +kernel)

theorem s8031 : Column false 11 3 25 26 :=
  table_pass (by decide +kernel)

theorem s6765 : Column false 7 0 29 30 :=
  table_pass (by decide +kernel)

theorem s12603 : Ticket.Board ⟨true,1,0,55⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18199 : Column true 12 1 29 31 :=
  table_pass (by decide +kernel)

theorem s16531 : Ticket.Board ⟨true,6,2,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8813 : Column false 17 7 38 42 :=
  table_pass (by decide +kernel)

theorem s17146 : Column true 7 3 68 70 :=
  table_pass (by decide +kernel)

theorem s6175 : Ticket.Board ⟨false,5,2,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5449 : Column false 3 1 162 165 :=
  table_pass (by decide +kernel)

theorem s8496 : Column false 14 5 27 31 :=
  table_pass (by decide +kernel)

theorem s5085 : Ticket.Board ⟨false,3,1,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16187 : Ticket.Board ⟨true,5,2,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16202 : Ticket.Board ⟨true,5,2,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8510 : Column false 14 6 25 29 :=
  table_pass (by decide +kernel)

theorem s9331 : Column false 25 12 25 29 :=
  table_pass (by decide +kernel)

theorem s17001 : Column true 7 2 51 53 :=
  table_pass (by decide +kernel)

theorem s5090 : Ticket.Board ⟨false,3,1,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7502 : Column false 9 2 63 66 :=
  table_pass (by decide +kernel)

theorem s9092 : Column false 21 7 30 32 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14326 : Ticket.Board ⟨true,2,1,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15592 : Ticket.Board ⟨true,4,1,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7046 : Ticket.Board ⟨false,7,3,8⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7954 : Column false 11 1 57 61 :=
  table_pass (by decide +kernel)

theorem s13740 : Ticket.Board ⟨true,2,0,41⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12743 : Ticket.Board ⟨true,1,0,82⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7308 : Column false 8 3 43 47 :=
  table_pass (by decide +kernel)

theorem s6078 : Column false 5 1 75 76 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4732 : Column false 3 0 31 34 :=
  table_pass (by decide +kernel)

theorem s14444 : Ticket.Board ⟨true,2,1,39⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16692 : Ticket.Board ⟨true,7,0,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6807 : Ticket.Board ⟨false,7,1,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13638 : Ticket.Board ⟨true,2,0,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17532 : Ticket.Board ⟨true,9,4,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5798 : Column false 5 0 20 22 :=
  table_pass (by decide +kernel)

theorem s7491 : Column false 9 2 41 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2811 : Ticket.Board ⟨false,1,0,70⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2292 : Ticket.Board ⟨false,1,0,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15621 : Ticket.Board ⟨true,4,1,23⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17068 : Ticket.Board ⟨true,7,3,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3827 : Ticket.Board ⟨false,2,0,37⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13081 : Column true 1 0 237 238 :=
  table_pass (by decide +kernel)

theorem s2794 : Ticket.Board ⟨false,1,0,67⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17546 : Ticket.Board ⟨true,9,4,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19746 : Column true 38 10 38 44 :=
  table_pass (by decide +kernel)

theorem s16952 : Ticket.Board ⟨true,7,2,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17783 : Ticket.Board ⟨true,10,3,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16843 : Ticket.Board ⟨true,7,1,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5144 : Ticket.Board ⟨false,3,1,22⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13806 : Ticket.Board ⟨true,2,0,61⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16244 : Ticket.Board ⟨true,5,2,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16229 : Ticket.Board ⟨true,5,2,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16238 : Ticket.Board ⟨true,5,2,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9707 : Column false 38 11 38 44 :=
  table_pass (by decide +kernel)

theorem s7425 : Ticket.Board ⟨false,9,2,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6947 : Ticket.Board ⟨false,7,2,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18030 : Ticket.Board ⟨true,11,3,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4510 : Ticket.Board ⟨false,2,1,43⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8286 : Column false 13 3 15 16 :=
  table_pass (by decide +kernel)

theorem s5156 : Ticket.Board ⟨false,3,1,24⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5872 : Column false 5 0 302 308 :=
  table_pass (by decide +kernel)

theorem s16267 : Ticket.Board ⟨true,5,2,27⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7881 : Column false 10 5 19 21 :=
  table_pass (by decide +kernel)

theorem s3877 : Ticket.Board ⟨false,2,0,53⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5975 : Ticket.Board ⟨false,5,1,18⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16472 : Ticket.Board ⟨true,6,1,23⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9473 : Column false 29 7 52 55 :=
  table_pass (by decide +kernel)

theorem s17820 : Ticket.Board ⟨true,10,4,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15923 : Ticket.Board ⟨true,5,1,8⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4423 : Ticket.Board ⟨false,2,1,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3892 : Ticket.Board ⟨false,2,0,59⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7436 : Ticket.Board ⟨false,9,2,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7205 : Ticket.Board ⟨false,8,1,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18409 : Ticket.Board ⟨true,13,6,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15338 : Ticket.Board ⟨true,3,1,52⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16286 : Ticket.Board ⟨true,5,2,31⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3030 : Ticket.Board ⟨false,1,0,113⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5817 : Ticket.Board ⟨false,5,0,23⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5306 : Ticket.Board ⟨false,3,1,45⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6748 : Ticket.Board ⟨false,7,0,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7927 : Ticket.Board ⟨false,11,1,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16579 : Ticket.Board ⟨true,6,2,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6867 : Ticket.Board ⟨false,7,1,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6277 : Ticket.Board ⟨false,5,2,30⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2682 : Ticket.Board ⟨false,1,0,42⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8384 : Ticket.Board ⟨false,13,6,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7584 : Ticket.Board ⟨false,9,4,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5331 : Ticket.Board ⟨false,3,1,49⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7129 : Ticket.Board ⟨false,7,3,22⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16729 : Ticket.Board ⟨true,7,0,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6293 : Ticket.Board ⟨false,5,2,34⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6589 : Ticket.Board ⟨false,6,2,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7213 : Ticket.Board ⟨false,8,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5341 : Ticket.Board ⟨false,3,1,50⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7331 : Ticket.Board ⟨false,9,1,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17107 : Ticket.Board ⟨true,7,3,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6010 : Ticket.Board ⟨false,5,1,24⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6469 : Ticket.Board ⟨false,6,1,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9658 : Column false 36 1 36 43 :=
  table_pass (by decide +kernel)

theorem s9726 : Column false 39 10 39 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9697 : Column false 38 1 38 41 :=
  table_pass (by decide +kernel)

theorem s14468 : Ticket.Board ⟨true,2,1,45⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17996 : Ticket.Board ⟨true,11,2,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16469 : Ticket.Board ⟨true,6,1,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14503 : Ticket.Board ⟨true,2,1,55⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6833 : Ticket.Board ⟨false,7,1,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6865 : Ticket.Board ⟨false,7,1,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2828 : Ticket.Board ⟨false,1,0,73⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17551 : Ticket.Board ⟨true,9,4,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12911 : Ticket.Board ⟨true,1,0,115⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3020 : Ticket.Board ⟨false,1,0,110⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15650 : Ticket.Board ⟨true,4,1,33⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2579 : Column false 1 0 32 33 :=
  table_pass (by decide +kernel)

theorem s3759 : Column false 2 0 18 19 :=
  table_pass (by decide +kernel)

theorem s5755 : Column false 5 0 12 13 :=
  table_pass (by decide +kernel)

theorem s7444 : Column false 9 2 12 13 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9443 : Column false 28 10 28 59 :=
  table_pass (by decide +kernel)

theorem s9778 : Column false 42 0 42 37 :=
  table_pass (by decide +kernel)

theorem s9846 : Column false 45 1 45 35 :=
  table_pass (by decide +kernel)

theorem s13722 : Column true 2 0 36 37 :=
  table_pass (by decide +kernel)

theorem s15806 : Column true 5 0 27 29 :=
  table_pass (by decide +kernel)

theorem s17641 : Column true 10 0 12 13 :=
  table_pass (by decide +kernel)

theorem s19490 : Column true 28 14 28 62 :=
  table_pass (by decide +kernel)

theorem s19820 : Column true 42 2 42 37 :=
  table_pass (by decide +kernel)

theorem s19888 : Column true 45 3 45 35 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
