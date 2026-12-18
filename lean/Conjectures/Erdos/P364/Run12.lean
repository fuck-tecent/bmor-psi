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
theorem s11037 : Chip ⟨true,1,0,2⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11042 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11043 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11041 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s11042 s11043

theorem s11045 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11046 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11044 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s11045 s11046

theorem s11040 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s11041 s11044

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11049 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11050 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11048 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s11049 s11050

theorem s11052 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11053 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11051 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s11052 s11053

theorem s11047 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s11048 s11051

theorem s11039 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false] :=
  chip_split (by decide +kernel) s11040 s11047

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11057 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11058 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11056 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s11057 s11058

theorem s11060 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11061 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11059 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s11060 s11061

theorem s11055 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s11056 s11059

theorem s11064 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11065 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11063 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [false,true,true] :=
  chip_split (by decide +kernel) s11064 s11065

theorem s11066 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11062 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true,true] :=
  chip_split (by decide +kernel) s11063 s11066

theorem s11054 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [true] :=
  chip_split (by decide +kernel) s11055 s11062

theorem s11038 : Chip ⟨true,1,0,2⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s11039 s11054

theorem s11071 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11072 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11070 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s11071 s11072

theorem s11074 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11075 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11073 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s11074 s11075

theorem s11069 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s11070 s11073

theorem s11078 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11079 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11077 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s11078 s11079

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11081 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11082 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11080 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s11081 s11082

theorem s11076 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s11077 s11080

theorem s11068 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s11069 s11076

theorem s11086 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11087 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11085 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s11086 s11087

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11089 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11090 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11088 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s11089 s11090

theorem s11084 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s11085 s11088

theorem s11093 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11094 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11092 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s11093 s11094

theorem s11095 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11091 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true,true] :=
  chip_split (by decide +kernel) s11092 s11095

theorem s11083 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s11084 s11091

theorem s11067 : Chip ⟨true,1,0,2⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s11068 s11083

theorem s11096 : Chip ⟨true,1,0,2⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11036 : Ticket.Board ⟨true,1,0,2⟩ 2 0 :=
  board_join (by decide +kernel) s11037 s11038 s11067 s11096

theorem s13273 : Column true 1 0 1447 1463 :=
  table_pass (by decide +kernel)

theorem s4656 : Column false 2 1 633 655 :=
  table_pass (by decide +kernel)

theorem s13225 : Column true 1 0 835 851 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14981 : Chip ⟨true,3,1,9⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14982 : Chip ⟨true,3,1,9⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14983 : Chip ⟨true,3,1,9⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14984 : Chip ⟨true,3,1,9⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14980 : Ticket.Board ⟨true,3,1,9⟩ 0 0 :=
  board_join (by decide +kernel) s14981 s14982 s14983 s14984

theorem s16118 : Chip ⟨true,5,2,6⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s16119 : Chip ⟨true,5,2,6⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16120 : Chip ⟨true,5,2,6⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16121 : Chip ⟨true,5,2,6⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s16117 : Ticket.Board ⟨true,5,2,6⟩ 0 0 :=
  board_join (by decide +kernel) s16118 s16119 s16120 s16121

theorem s13867 : Column true 2 0 85 87 :=
  table_pass (by decide +kernel)

theorem s3669 : Chip ⟨false,2,0,11⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3671 : Chip ⟨false,2,0,11⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3672 : Chip ⟨false,2,0,11⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3670 : Chip ⟨false,2,0,11⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s3671 s3672

theorem s3674 : Chip ⟨false,2,0,11⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3675 : Chip ⟨false,2,0,11⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3673 : Chip ⟨false,2,0,11⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s3674 s3675

theorem s3676 : Chip ⟨false,2,0,11⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3668 : Ticket.Board ⟨false,2,0,11⟩ 2 2 :=
  board_join (by decide +kernel) s3669 s3670 s3673 s3676

theorem s3348 : Column false 1 0 754 761 :=
  table_pass (by decide +kernel)

theorem s13190 : Column true 1 0 577 583 :=
  table_pass (by decide +kernel)

theorem s18385 : Column true 13 5 13 15 :=
  table_pass (by decide +kernel)

theorem s17788 : Column true 10 3 19 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18829 : Column true 17 5 63 72 :=
  table_pass (by decide +kernel)

theorem s17163 : Column true 7 3 178 190 :=
  table_pass (by decide +kernel)

theorem s17985 : Column true 11 1 93 101 :=
  table_pass (by decide +kernel)

theorem s13928 : Column true 2 0 301 307 :=
  table_pass (by decide +kernel)

theorem s16787 : Column true 7 0 163 178 :=
  table_pass (by decide +kernel)

theorem s16870 : Column true 7 1 29 30 :=
  table_pass (by decide +kernel)

theorem s18624 : Column true 15 3 25 38 :=
  table_pass (by decide +kernel)

theorem s19496 : Column true 29 2 29 37 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16528 : Ticket.Board ⟨true,6,2,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19733 : Column true 37 17 37 50 :=
  table_pass (by decide +kernel)

theorem s14764 : Ticket.Board ⟨true,3,1,4⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16654 : Column true 6 2 155 165 :=
  table_pass (by decide +kernel)

theorem s5019 : Chip ⟨false,3,1,9⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5020 : Chip ⟨false,3,1,9⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5021 : Chip ⟨false,3,1,9⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5022 : Chip ⟨false,3,1,9⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5018 : Ticket.Board ⟨false,3,1,9⟩ 0 1 :=
  board_join (by decide +kernel) s5019 s5020 s5021 s5022

theorem s18498 : Column true 14 3 59 73 :=
  table_pass (by decide +kernel)

theorem s4985 : Chip ⟨false,3,1,8⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4986 : Chip ⟨false,3,1,8⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4987 : Chip ⟨false,3,1,8⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4988 : Chip ⟨false,3,1,8⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4984 : Ticket.Board ⟨false,3,1,8⟩ 0 1 :=
  board_join (by decide +kernel) s4985 s4986 s4987 s4988

theorem s17768 : Column true 10 2 71 81 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16648 : Column true 6 2 117 125 :=
  table_pass (by decide +kernel)

theorem s15427 : Column true 3 1 153 156 :=
  table_pass (by decide +kernel)

theorem s16784 : Column true 7 0 130 139 :=
  table_pass (by decide +kernel)

theorem s18893 : Column true 18 2 63 75 :=
  table_pass (by decide +kernel)

theorem s15484 : Column true 3 1 401 408 :=
  table_pass (by decide +kernel)

theorem s15376 : Column true 3 1 76 77 :=
  table_pass (by decide +kernel)

theorem s18112 : Column true 11 4 45 50 :=
  table_pass (by decide +kernel)

theorem s16097 : Column true 5 1 207 214 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18812 : Column true 17 4 42 46 :=
  table_pass (by decide +kernel)

theorem s16783 : Column true 7 0 118 130 :=
  table_pass (by decide +kernel)

theorem s13733 : Column true 2 0 38 41 :=
  table_pass (by decide +kernel)

theorem s9529 : Column false 31 0 31 46 :=
  table_pass (by decide +kernel)

theorem s8818 : Column false 17 7 75 87 :=
  table_pass (by decide +kernel)

theorem s15683 : Column true 4 1 147 155 :=
  table_pass (by decide +kernel)

theorem s19357 : Column true 25 9 31 35 :=
  table_pass (by decide +kernel)

theorem s6790 : Column false 7 0 157 173 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17012 : Column true 7 2 83 89 :=
  table_pass (by decide +kernel)

theorem s9281 : Column false 24 11 55 69 :=
  table_pass (by decide +kernel)

theorem s7646 : Column false 9 4 158 167 :=
  table_pass (by decide +kernel)

theorem s15075 : Ticket.Board ⟨true,3,1,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17218 : Column true 8 1 75 81 :=
  table_pass (by decide +kernel)

theorem s9035 : Column false 20 9 55 71 :=
  table_pass (by decide +kernel)

theorem s9380 : Column false 27 1 46 56 :=
  table_pass (by decide +kernel)

theorem s9626 : Column false 34 10 34 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9527 : Column false 30 14 45 58 :=
  table_pass (by decide +kernel)

theorem s17152 : Column true 7 3 89 94 :=
  table_pass (by decide +kernel)

theorem s9021 : Column false 20 5 39 57 :=
  table_pass (by decide +kernel)

theorem s13093 : Column true 1 0 265 266 :=
  table_pass (by decide +kernel)

theorem s9628 : Column false 34 12 34 50 :=
  table_pass (by decide +kernel)

theorem s16881 : Column true 7 1 45 46 :=
  table_pass (by decide +kernel)

theorem s15711 : Ticket.Board ⟨true,5,0,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15834 : Column true 5 0 67 71 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18818 : Column true 17 5 17 19 :=
  table_pass (by decide +kernel)

theorem s8043 : Column false 11 3 62 68 :=
  table_pass (by decide +kernel)

theorem s19174 : Column true 22 3 22 29 :=
  table_pass (by decide +kernel)

theorem s19305 : Column true 24 7 24 29 :=
  table_pass (by decide +kernel)

theorem s14697 : Column true 3 0 29 31 :=
  table_pass (by decide +kernel)

theorem s3766 : Ticket.Board ⟨false,2,0,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7505 : Column false 9 2 71 75 :=
  table_pass (by decide +kernel)

theorem s19076 : Column true 21 0 43 65 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8507 : Column false 14 6 19 21 :=
  table_pass (by decide +kernel)

theorem s16502 : Column true 6 1 95 99 :=
  table_pass (by decide +kernel)

theorem s7889 : Column false 10 5 67 81 :=
  table_pass (by decide +kernel)

theorem s6782 : Column false 7 0 79 85 :=
  table_pass (by decide +kernel)

theorem s3265 : Column false 1 0 355 358 :=
  table_pass (by decide +kernel)

theorem s18439 : Column true 13 6 38 41 :=
  table_pass (by decide +kernel)

theorem s9027 : Column false 20 7 37 45 :=
  table_pass (by decide +kernel)

theorem s9411 : Column false 27 10 38 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12615 : Ticket.Board ⟨true,1,0,58⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6898 : Column false 7 1 80 84 :=
  table_pass (by decide +kernel)

theorem s19149 : Column true 21 9 59 77 :=
  table_pass (by decide +kernel)

theorem s18690 : Column true 15 7 29 30 :=
  table_pass (by decide +kernel)

theorem s3279 : Column false 1 0 391 394 :=
  table_pass (by decide +kernel)

theorem s19589 : Column true 31 10 45 53 :=
  table_pass (by decide +kernel)

theorem s8800 : Column false 17 6 37 41 :=
  table_pass (by decide +kernel)

theorem s6645 : Column false 6 2 45 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8509 : Column false 14 6 23 25 :=
  table_pass (by decide +kernel)

theorem s14699 : Column true 3 0 34 35 :=
  table_pass (by decide +kernel)

theorem s7376 : Column false 9 1 28 30 :=
  table_pass (by decide +kernel)

theorem s8656 : Column false 15 7 37 40 :=
  table_pass (by decide +kernel)

theorem s8515 : Column false 14 6 41 47 :=
  table_pass (by decide +kernel)

theorem s8781 : Column false 17 5 19 22 :=
  table_pass (by decide +kernel)

theorem s16375 : Column true 6 0 19 23 :=
  table_pass (by decide +kernel)

theorem s2666 : Ticket.Board ⟨false,1,0,41⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3240 : Column false 1 0 298 299 :=
  table_pass (by decide +kernel)

theorem s5403 : Column false 3 1 86 88 :=
  table_pass (by decide +kernel)

theorem s19125 : Column true 21 7 23 24 :=
  table_pass (by decide +kernel)

theorem s15412 : Column true 3 1 130 132 :=
  table_pass (by decide +kernel)

theorem s5457 : Column false 3 1 185 188 :=
  table_pass (by decide +kernel)

theorem s12671 : Ticket.Board ⟨true,1,0,70⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16914 : Ticket.Board ⟨true,7,2,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6362 : Column false 5 2 301 308 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8223 : Column false 13 0 35 38 :=
  table_pass (by decide +kernel)

theorem s16068 : Column true 5 1 72 75 :=
  table_pass (by decide +kernel)

theorem s17515 : Ticket.Board ⟨true,9,4,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5462 : Column false 3 1 201 205 :=
  table_pass (by decide +kernel)

theorem s5847 : Column false 5 0 67 71 :=
  table_pass (by decide +kernel)

theorem s16544 : Ticket.Board ⟨true,6,2,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16212 : Ticket.Board ⟨true,5,2,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18788 : Column true 17 2 83 91 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16797 : Ticket.Board ⟨true,7,1,8⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8650 : Column false 15 7 26 28 :=
  table_pass (by decide +kernel)

theorem s16107 : Ticket.Board ⟨true,5,2,5⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14449 : Ticket.Board ⟨true,2,1,39⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8294 : Column false 13 3 31 32 :=
  table_pass (by decide +kernel)

theorem s8220 : Column false 13 0 23 29 :=
  table_pass (by decide +kernel)

theorem s3135 : Column false 1 0 138 139 :=
  table_pass (by decide +kernel)

theorem s2750 : Ticket.Board ⟨false,1,0,59⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6925 : Ticket.Board ⟨false,7,2,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6504 : Column false 6 1 63 65 :=
  table_pass (by decide +kernel)

theorem s15982 : Ticket.Board ⟨true,5,1,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7065 : Ticket.Board ⟨false,7,3,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6196 : Ticket.Board ⟨false,5,2,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12789 : Ticket.Board ⟨true,1,0,91⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7524 : Ticket.Board ⟨false,9,4,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7532 : Ticket.Board ⟨false,9,4,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15754 : Ticket.Board ⟨true,5,0,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17552 : Ticket.Board ⟨true,9,4,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18517 : Column true 14 5 17 19 :=
  table_pass (by decide +kernel)

theorem s12832 : Ticket.Board ⟨true,1,0,101⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12454 : Ticket.Board ⟨true,1,0,33⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17079 : Ticket.Board ⟨true,7,3,16⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2349 : Ticket.Board ⟨false,1,0,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15223 : Ticket.Board ⟨true,3,1,36⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3854 : Ticket.Board ⟨false,2,0,43⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12875 : Ticket.Board ⟨true,1,0,109⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14500 : Ticket.Board ⟨true,2,1,55⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12966 : Ticket.Board ⟨true,1,0,130⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s19791 : Column true 40 15 40 45 :=
  table_pass (by decide +kernel)

theorem s17331 : Ticket.Board ⟨true,9,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15286 : Ticket.Board ⟨true,3,1,45⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15997 : Ticket.Board ⟨true,5,1,24⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17403 : Ticket.Board ⟨true,9,2,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13007 : Ticket.Board ⟨true,1,0,142⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13844 : Ticket.Board ⟨true,2,0,73⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16566 : Ticket.Board ⟨true,6,2,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15275 : Ticket.Board ⟨true,3,1,44⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2987 : Ticket.Board ⟨false,1,0,106⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17915 : Ticket.Board ⟨true,11,0,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6422 : Ticket.Board ⟨false,6,1,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7656 : Ticket.Board ⟨false,10,0,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5681 : Column false 4 1 49 51 :=
  table_pass (by decide +kernel)

theorem s16017 : Ticket.Board ⟨true,5,1,28⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15290 : Ticket.Board ⟨true,3,1,46⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8108 : Ticket.Board ⟨false,11,5,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18361 : Ticket.Board ⟨true,13,4,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3073 : Ticket.Board ⟨false,1,0,122⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16748 : Ticket.Board ⟨true,7,0,22⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15337 : Ticket.Board ⟨true,3,1,52⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17955 : Ticket.Board ⟨true,11,1,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7661 : Ticket.Board ⟨false,10,0,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6840 : Ticket.Board ⟨false,7,1,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5645 : Ticket.Board ⟨false,4,1,29⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6742 : Ticket.Board ⟨false,7,0,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7933 : Ticket.Board ⟨false,11,1,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15563 : Ticket.Board ⟨true,4,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8402 : Ticket.Board ⟨false,13,6,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7745 : Ticket.Board ⟨false,10,2,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6371 : Ticket.Board ⟨false,6,0,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4575 : Ticket.Board ⟨false,2,1,67⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7285 : Ticket.Board ⟨false,8,3,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17875 : Ticket.Board ⟨true,10,5,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s19412 : Column true 26 12 61 65 :=
  table_pass (by decide +kernel)

theorem s17679 : Column true 10 0 151 154 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3742 : Ticket.Board ⟨false,2,0,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7468 : Ticket.Board ⟨false,9,2,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6999 : Ticket.Board ⟨false,7,2,26⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8182 : Ticket.Board ⟨false,12,5,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6843 : Ticket.Board ⟨false,7,1,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13726 : Ticket.Board ⟨true,2,0,37⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5293 : Ticket.Board ⟨false,3,1,44⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2638 : Ticket.Board ⟨false,1,0,37⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18424 : Ticket.Board ⟨true,13,6,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4442 : Ticket.Board ⟨false,2,1,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8186 : Ticket.Board ⟨false,12,5,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15585 : Ticket.Board ⟨true,4,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12633 : Ticket.Board ⟨true,1,0,61⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16600 : Ticket.Board ⟨true,6,2,25⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7460 : Ticket.Board ⟨false,9,2,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12749 : Ticket.Board ⟨true,1,0,83⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4473 : Ticket.Board ⟨false,2,1,33⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12793 : Ticket.Board ⟨true,1,0,91⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12866 : Ticket.Board ⟨true,1,0,107⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7931 : Ticket.Board ⟨false,11,1,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12963 : Ticket.Board ⟨true,1,0,130⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4562 : Ticket.Board ⟨false,2,1,57⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3108 : Ticket.Board ⟨false,1,0,131⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4368 : Column false 2 1 10 11 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6421 : Column false 6 1 12 13 :=
  table_pass (by decide +kernel)

theorem s8090 : Column false 11 5 11 12 :=
  table_pass (by decide +kernel)

theorem s9663 : Column false 36 6 36 44 :=
  table_pass (by decide +kernel)

theorem s9794 : Column false 42 16 42 43 :=
  table_pass (by decide +kernel)

theorem s9862 : Column false 45 17 45 41 :=
  table_pass (by decide +kernel)

theorem s14387 : Column true 2 1 20 21 :=
  table_pass (by decide +kernel)

theorem s16453 : Column true 6 1 18 19 :=
  table_pass (by decide +kernel)

theorem s18215 : Column true 12 2 12 129 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19706 : Column true 36 9 36 45 :=
  table_pass (by decide +kernel)

theorem s19841 : Column true 43 1 43 36 :=
  table_pass (by decide +kernel)

theorem s19904 : Column true 45 19 45 43 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
