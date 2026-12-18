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
theorem s14022 : Chip ⟨true,2,1,3⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14026 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14027 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14025 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s14026 s14027

theorem s14029 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14030 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14028 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s14029 s14030

theorem s14024 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [false] :=
  chip_split (by decide +kernel) s14025 s14028

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14033 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14034 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14032 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s14033 s14034

theorem s14035 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14031 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [true] :=
  chip_split (by decide +kernel) s14032 s14035

theorem s14023 : Chip ⟨true,2,1,3⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s14024 s14031

theorem s14039 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14040 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14038 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s14039 s14040

theorem s14042 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14043 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14041 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s14042 s14043

theorem s14037 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [false] :=
  chip_split (by decide +kernel) s14038 s14041

theorem s14046 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14047 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14045 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s14046 s14047

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14048 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14044 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [true] :=
  chip_split (by decide +kernel) s14045 s14048

theorem s14036 : Chip ⟨true,2,1,3⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s14037 s14044

theorem s14049 : Chip ⟨true,2,1,3⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14021 : Ticket.Board ⟨true,2,1,3⟩ 0 2 :=
  board_join (by decide +kernel) s14022 s14023 s14036 s14049

theorem s11342 : Chip ⟨true,1,0,3⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11345 : Chip ⟨true,1,0,3⟩ 1 2 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11346 : Chip ⟨true,1,0,3⟩ 1 2 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11344 : Chip ⟨true,1,0,3⟩ 1 2 1 1 [false] :=
  chip_split (by decide +kernel) s11345 s11346

theorem s11348 : Chip ⟨true,1,0,3⟩ 1 2 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11349 : Chip ⟨true,1,0,3⟩ 1 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11347 : Chip ⟨true,1,0,3⟩ 1 2 1 1 [true] :=
  chip_split (by decide +kernel) s11348 s11349

theorem s11343 : Chip ⟨true,1,0,3⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s11344 s11347

theorem s11352 : Chip ⟨true,1,0,3⟩ 1 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11353 : Chip ⟨true,1,0,3⟩ 1 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11351 : Chip ⟨true,1,0,3⟩ 1 2 2 1 [false] :=
  chip_split (by decide +kernel) s11352 s11353

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11355 : Chip ⟨true,1,0,3⟩ 1 2 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11356 : Chip ⟨true,1,0,3⟩ 1 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11354 : Chip ⟨true,1,0,3⟩ 1 2 2 1 [true] :=
  chip_split (by decide +kernel) s11355 s11356

theorem s11350 : Chip ⟨true,1,0,3⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s11351 s11354

theorem s11357 : Chip ⟨true,1,0,3⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11341 : Ticket.Board ⟨true,1,0,3⟩ 1 2 :=
  board_join (by decide +kernel) s11342 s11343 s11350 s11357

theorem s11867 : Chip ⟨true,1,0,10⟩ 0 2 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11868 : Chip ⟨true,1,0,10⟩ 0 2 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11866 : Chip ⟨true,1,0,10⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s11867 s11868

theorem s11869 : Chip ⟨true,1,0,10⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s11865 : Chip ⟨true,1,0,10⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s11866 s11869

theorem s11870 : Chip ⟨true,1,0,10⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11873 : Chip ⟨true,1,0,10⟩ 0 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11874 : Chip ⟨true,1,0,10⟩ 0 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11872 : Chip ⟨true,1,0,10⟩ 0 2 2 1 [false] :=
  chip_split (by decide +kernel) s11873 s11874

theorem s11875 : Chip ⟨true,1,0,10⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11871 : Chip ⟨true,1,0,10⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s11872 s11875

theorem s11876 : Chip ⟨true,1,0,10⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11864 : Ticket.Board ⟨true,1,0,10⟩ 0 2 :=
  board_join (by decide +kernel) s11865 s11870 s11871 s11876

theorem s14867 : Chip ⟨true,3,1,5⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14868 : Chip ⟨true,3,1,5⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14866 : Chip ⟨true,3,1,5⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s14867 s14868

theorem s14869 : Chip ⟨true,3,1,5⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14871 : Chip ⟨true,3,1,5⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14872 : Chip ⟨true,3,1,5⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14870 : Chip ⟨true,3,1,5⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s14871 s14872

theorem s14873 : Chip ⟨true,3,1,5⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14865 : Ticket.Board ⟨true,3,1,5⟩ 2 2 :=
  board_join (by decide +kernel) s14866 s14869 s14870 s14873

theorem s2243 : Chip ⟨false,1,0,14⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2245 : Chip ⟨false,1,0,14⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2246 : Chip ⟨false,1,0,14⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2244 : Chip ⟨false,1,0,14⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s2245 s2246

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2248 : Chip ⟨false,1,0,14⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2249 : Chip ⟨false,1,0,14⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2247 : Chip ⟨false,1,0,14⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s2248 s2249

theorem s2250 : Chip ⟨false,1,0,14⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2242 : Ticket.Board ⟨false,1,0,14⟩ 2 2 :=
  board_join (by decide +kernel) s2243 s2244 s2247 s2250

theorem s2097 : Chip ⟨false,1,0,11⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2098 : Chip ⟨false,1,0,11⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2096 : Chip ⟨false,1,0,11⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s2097 s2098

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2100 : Chip ⟨false,1,0,11⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2101 : Chip ⟨false,1,0,11⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2099 : Chip ⟨false,1,0,11⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s2100 s2101

theorem s2102 : Chip ⟨false,1,0,11⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2103 : Chip ⟨false,1,0,11⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2095 : Ticket.Board ⟨false,1,0,11⟩ 0 2 :=
  board_join (by decide +kernel) s2096 s2099 s2102 s2103

theorem s13262 : Column true 1 0 1290 1302 :=
  table_pass (by decide +kernel)

theorem s3388 : Column false 1 0 1187 1201 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4038 : Column false 2 0 583 601 :=
  table_pass (by decide +kernel)

theorem s13605 : Chip ⟨true,2,0,13⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13606 : Chip ⟨true,2,0,13⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13607 : Chip ⟨true,2,0,13⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13608 : Chip ⟨true,2,0,13⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13604 : Ticket.Board ⟨true,2,0,13⟩ 2 2 :=
  board_join (by decide +kernel) s13605 s13606 s13607 s13608

theorem s3374 : Column false 1 0 1003 1013 :=
  table_pass (by decide +kernel)

theorem s18001 : Column true 11 2 14 17 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18098 : Column true 11 4 15 18 :=
  table_pass (by decide +kernel)

theorem s15352 : Column true 3 1 56 57 :=
  table_pass (by decide +kernel)

theorem s13930 : Column true 2 0 313 321 :=
  table_pass (by decide +kernel)

theorem s12381 : Chip ⟨true,1,0,29⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12382 : Chip ⟨true,1,0,29⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12383 : Chip ⟨true,1,0,29⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12384 : Chip ⟨true,1,0,29⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12380 : Ticket.Board ⟨true,1,0,29⟩ 0 0 :=
  board_join (by decide +kernel) s12381 s12382 s12383 s12384

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18726 : Column true 16 3 67 87 :=
  table_pass (by decide +kernel)

theorem s19420 : Column true 27 1 45 54 :=
  table_pass (by decide +kernel)

theorem s19161 : Column true 21 10 67 78 :=
  table_pass (by decide +kernel)

theorem s17161 : Column true 7 3 158 169 :=
  table_pass (by decide +kernel)

theorem s18958 : Column true 19 1 56 66 :=
  table_pass (by decide +kernel)

theorem s18328 : Column true 13 2 105 117 :=
  table_pass (by decide +kernel)

theorem s19601 : Column true 31 15 31 40 :=
  table_pass (by decide +kernel)

theorem s17625 : Column true 9 4 134 142 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19647 : Column true 33 13 39 48 :=
  table_pass (by decide +kernel)

theorem s18987 : Column true 19 4 54 65 :=
  table_pass (by decide +kernel)

theorem s18006 : Column true 11 2 22 23 :=
  table_pass (by decide +kernel)

theorem s18347 : Column true 13 3 70 79 :=
  table_pass (by decide +kernel)

theorem s4005 : Column false 2 0 227 233 :=
  table_pass (by decide +kernel)

theorem s19423 : Column true 27 2 35 42 :=
  table_pass (by decide +kernel)

theorem s17153 : Column true 7 3 94 100 :=
  table_pass (by decide +kernel)

theorem s19380 : Column true 26 2 37 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16095 : Column true 5 1 190 198 :=
  table_pass (by decide +kernel)

theorem s18117 : Column true 11 4 73 79 :=
  table_pass (by decide +kernel)

theorem s8112 : Column false 11 5 16 18 :=
  table_pass (by decide +kernel)

theorem s17591 : Column true 9 4 25 26 :=
  table_pass (by decide +kernel)

theorem s16381 : Column true 6 0 101 133 :=
  table_pass (by decide +kernel)

theorem s18543 : Column true 14 6 77 91 :=
  table_pass (by decide +kernel)

theorem s18374 : Column true 13 4 38 41 :=
  table_pass (by decide +kernel)

theorem s19274 : Column true 23 9 62 71 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15472 : Column true 3 1 322 328 :=
  table_pass (by decide +kernel)

theorem s3311 : Column false 1 0 517 521 :=
  table_pass (by decide +kernel)

theorem s18589 : Column true 15 1 46 50 :=
  table_pass (by decide +kernel)

theorem s17286 : Column true 8 3 59 65 :=
  table_pass (by decide +kernel)

theorem s18744 : Column true 16 7 33 41 :=
  table_pass (by decide +kernel)

theorem s18079 : Column true 11 3 74 80 :=
  table_pass (by decide +kernel)

theorem s16657 : Column true 6 2 183 191 :=
  table_pass (by decide +kernel)

theorem s18204 : Column true 12 1 41 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19166 : Column true 22 1 22 35 :=
  table_pass (by decide +kernel)

theorem s9126 : Column false 21 10 67 78 :=
  table_pass (by decide +kernel)

theorem s18470 : Column true 14 1 39 45 :=
  table_pass (by decide +kernel)

theorem s18698 : Column true 15 7 50 54 :=
  table_pass (by decide +kernel)

theorem s7478 : Column false 9 2 21 22 :=
  table_pass (by decide +kernel)

theorem s13681 : Ticket.Board ⟨true,2,0,23⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18279 : Column true 13 0 46 53 :=
  table_pass (by decide +kernel)

theorem s8447 : Column false 14 1 73 87 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3968 : Column false 2 0 103 105 :=
  table_pass (by decide +kernel)

theorem s18078 : Column true 11 3 68 74 :=
  table_pass (by decide +kernel)

theorem s17492 : Column true 9 2 87 91 :=
  table_pass (by decide +kernel)

theorem s18299 : Column true 13 1 44 48 :=
  table_pass (by decide +kernel)

theorem s18068 : Column true 11 3 29 30 :=
  table_pass (by decide +kernel)

theorem s8046 : Column false 11 3 80 88 :=
  table_pass (by decide +kernel)

theorem s8000 : Column false 11 2 99 109 :=
  table_pass (by decide +kernel)

theorem s7999 : Column false 11 2 91 99 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15398 : Column true 3 1 109 110 :=
  table_pass (by decide +kernel)

theorem s5475 : Column false 3 1 258 264 :=
  table_pass (by decide +kernel)

theorem s19270 : Column true 23 9 32 37 :=
  table_pass (by decide +kernel)

theorem s9435 : Column false 28 5 41 56 :=
  table_pass (by decide +kernel)

theorem s18559 : Column true 14 7 25 27 :=
  table_pass (by decide +kernel)

theorem s9148 : Column false 22 5 29 41 :=
  table_pass (by decide +kernel)

theorem s9153 : Column false 22 6 35 43 :=
  table_pass (by decide +kernel)

theorem s17037 : Ticket.Board ⟨true,7,3,8⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7302 : Column false 8 3 29 31 :=
  table_pass (by decide +kernel)

theorem s9127 : Column false 22 0 22 35 :=
  table_pass (by decide +kernel)

theorem s9046 : Column false 21 1 39 44 :=
  table_pass (by decide +kernel)

theorem s7777 : Column false 10 2 111 123 :=
  table_pass (by decide +kernel)

theorem s5088 : Ticket.Board ⟨false,3,1,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7007 : Column false 7 2 33 35 :=
  table_pass (by decide +kernel)

theorem s8847 : Column false 18 2 25 29 :=
  table_pass (by decide +kernel)

theorem s16663 : Column true 6 2 249 257 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15088 : Ticket.Board ⟨true,3,1,16⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8865 : Column false 18 4 57 65 :=
  table_pass (by decide +kernel)

theorem s8895 : Column false 18 8 31 35 :=
  table_pass (by decide +kernel)

theorem s15714 : Ticket.Board ⟨true,5,0,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18602 : Column true 15 2 21 22 :=
  table_pass (by decide +kernel)

theorem s7164 : Column false 7 3 70 74 :=
  table_pass (by decide +kernel)

theorem s8716 : Column false 17 0 23 29 :=
  table_pass (by decide +kernel)

theorem s17599 : Column true 9 4 37 38 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8578 : Column false 15 2 50 54 :=
  table_pass (by decide +kernel)

theorem s15073 : Ticket.Board ⟨true,3,1,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6530 : Ticket.Board ⟨false,6,2,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17846 : Column true 10 4 39 41 :=
  table_pass (by decide +kernel)

theorem s9045 : Column false 21 1 35 39 :=
  table_pass (by decide +kernel)

theorem s8553 : Column false 15 1 52 56 :=
  table_pass (by decide +kernel)

theorem s6167 : Ticket.Board ⟨false,5,2,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6182 : Ticket.Board ⟨false,5,2,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9367 : Column false 26 11 26 33 :=
  table_pass (by decide +kernel)

theorem s6097 : Column false 5 1 132 136 :=
  table_pass (by decide +kernel)

theorem s19136 : Column true 21 8 22 23 :=
  table_pass (by decide +kernel)

theorem s8680 : Column false 16 3 16 19 :=
  table_pass (by decide +kernel)

theorem s16201 : Ticket.Board ⟨true,5,2,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17143 : Column true 7 3 61 64 :=
  table_pass (by decide +kernel)

theorem s5406 : Column false 3 1 90 93 :=
  table_pass (by decide +kernel)

theorem s7504 : Column false 9 2 69 71 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16493 : Column true 6 1 63 65 :=
  table_pass (by decide +kernel)

theorem s17213 : Column true 8 1 51 55 :=
  table_pass (by decide +kernel)

theorem s14421 : Ticket.Board ⟨true,2,1,33⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7486 : Column false 9 2 33 34 :=
  table_pass (by decide +kernel)

theorem s8766 : Column false 17 4 19 21 :=
  table_pass (by decide +kernel)

theorem s8196 : Column false 12 5 27 29 :=
  table_pass (by decide +kernel)

theorem s5414 : Column false 3 1 102 104 :=
  table_pass (by decide +kernel)

theorem s12681 : Ticket.Board ⟨true,1,0,71⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14433 : Ticket.Board ⟨true,2,1,37⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15528 : Ticket.Board ⟨true,4,1,5⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4456 : Ticket.Board ⟨false,2,1,27⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14642 : Ticket.Board ⟨true,3,0,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7278 : Column false 8 3 14 17 :=
  table_pass (by decide +kernel)

theorem s17385 : Ticket.Board ⟨true,9,2,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15175 : Ticket.Board ⟨true,3,1,29⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6376 : Column false 6 0 17 19 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6838 : Column false 7 1 15 17 :=
  table_pass (by decide +kernel)

theorem s8622 : Column false 15 5 26 28 :=
  table_pass (by decide +kernel)

theorem s18545 : Column true 14 6 107 113 :=
  table_pass (by decide +kernel)

theorem s8073 : Column false 11 4 33 34 :=
  table_pass (by decide +kernel)

theorem s7064 : Ticket.Board ⟨false,7,3,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6195 : Ticket.Board ⟨false,5,2,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12788 : Ticket.Board ⟨true,1,0,91⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7523 : Ticket.Board ⟨false,9,4,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5953 : Ticket.Board ⟨false,5,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12809 : Ticket.Board ⟨true,1,0,95⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14478 : Ticket.Board ⟨true,2,1,49⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5170 : Ticket.Board ⟨false,3,1,25⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6213 : Ticket.Board ⟨false,5,2,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12455 : Ticket.Board ⟨true,1,0,33⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17080 : Ticket.Board ⟨true,7,3,16⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2351 : Ticket.Board ⟨false,1,0,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15225 : Ticket.Board ⟨true,3,1,36⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17753 : Column true 10 2 18 21 :=
  table_pass (by decide +kernel)

theorem s12874 : Ticket.Board ⟨true,1,0,109⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17687 : Ticket.Board ⟨true,10,1,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17206 : Column true 8 1 29 31 :=
  table_pass (by decide +kernel)

theorem s17650 : Ticket.Board ⟨true,10,0,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6825 : Ticket.Board ⟨false,7,1,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6819 : Ticket.Board ⟨false,7,1,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16014 : Ticket.Board ⟨true,5,1,27⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15281 : Ticket.Board ⟨true,3,1,45⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2916 : Ticket.Board ⟨false,1,0,89⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13676 : Ticket.Board ⟨true,2,0,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12544 : Ticket.Board ⟨true,1,0,42⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17951 : Ticket.Board ⟨true,11,1,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2992 : Ticket.Board ⟨false,1,0,106⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17916 : Ticket.Board ⟨true,11,0,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5177 : Ticket.Board ⟨false,3,1,26⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3889 : Ticket.Board ⟨false,2,0,55⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17836 : Ticket.Board ⟨true,10,4,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14683 : Ticket.Board ⟨true,3,0,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4703 : Ticket.Board ⟨false,3,0,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8107 : Ticket.Board ⟨false,11,5,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18360 : Ticket.Board ⟨true,13,4,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3072 : Ticket.Board ⟨false,1,0,122⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16747 : Ticket.Board ⟨true,7,0,22⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7463 : Ticket.Board ⟨false,9,2,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5216 : Ticket.Board ⟨false,3,1,32⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3921 : Ticket.Board ⟨false,2,0,65⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5809 : Ticket.Board ⟨false,5,0,23⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3132 : Ticket.Board ⟨false,1,0,134⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18040 : Ticket.Board ⟨true,11,3,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17096 : Ticket.Board ⟨true,7,3,20⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17910 : Ticket.Board ⟨true,11,0,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3083 : Ticket.Board ⟨false,1,0,127⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7566 : Ticket.Board ⟨false,9,4,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3772 : Ticket.Board ⟨false,2,0,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4569 : Ticket.Board ⟨false,2,1,67⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6272 : Ticket.Board ⟨false,5,2,30⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7575 : Ticket.Board ⟨false,9,4,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5946 : Ticket.Board ⟨false,5,1,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18237 : Ticket.Board ⟨true,12,5,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17118 : Ticket.Board ⟨true,7,3,25⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6026 : Ticket.Board ⟨false,5,1,28⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19839 : Column true 42 21 42 48 :=
  table_pass (by decide +kernel)

theorem s6260 : Ticket.Board ⟨false,5,2,27⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8352 : Ticket.Board ⟨false,13,5,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18149 : Ticket.Board ⟨true,11,5,16⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15800 : Ticket.Board ⟨true,5,0,26⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17246 : Ticket.Board ⟨true,8,3,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8213 : Column false 12 5 129 131 :=
  table_pass (by decide +kernel)

theorem s2669 : Ticket.Board ⟨false,1,0,41⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2700 : Ticket.Board ⟨false,1,0,46⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6274 : Ticket.Board ⟨false,5,2,30⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18035 : Ticket.Board ⟨true,11,3,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7969 : Ticket.Board ⟨false,11,2,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16611 : Ticket.Board ⟨true,6,2,27⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13826 : Ticket.Board ⟨true,2,0,67⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13837 : Ticket.Board ⟨true,2,0,71⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2819 : Ticket.Board ⟨false,1,0,71⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12920 : Ticket.Board ⟨true,1,0,118⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12878 : Ticket.Board ⟨true,1,0,109⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5791 : Ticket.Board ⟨false,5,0,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5814 : Ticket.Board ⟨false,5,0,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4572 : Ticket.Board ⟨false,2,1,67⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4436 : Column false 2 1 20 21 :=
  table_pass (by decide +kernel)

theorem s6465 : Column false 6 1 20 23 :=
  table_pass (by decide +kernel)

theorem s8170 : Column false 12 5 12 13 :=
  table_pass (by decide +kernel)

theorem s9669 : Column false 36 12 36 47 :=
  table_pass (by decide +kernel)

theorem s9803 : Column false 43 3 43 36 :=
  table_pass (by decide +kernel)

theorem s9866 : Column false 45 21 45 44 :=
  table_pass (by decide +kernel)

theorem s14453 : Column true 2 1 40 43 :=
  table_pass (by decide +kernel)

theorem s16541 : Column true 6 2 12 13 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18266 : Column true 12 6 12 131 :=
  table_pass (by decide +kernel)

theorem s19712 : Column true 36 15 36 49 :=
  table_pass (by decide +kernel)

theorem s19845 : Column true 43 5 43 37 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
