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
theorem s11098 : Chip ⟨true,1,0,2⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11103 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11104 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11102 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s11103 s11104

theorem s11106 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11107 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11105 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s11106 s11107

theorem s11101 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s11102 s11105

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11110 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11111 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11109 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s11110 s11111

theorem s11113 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11114 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11112 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s11113 s11114

theorem s11108 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s11109 s11112

theorem s11100 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false] :=
  chip_split (by decide +kernel) s11101 s11108

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11118 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11119 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11117 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s11118 s11119

theorem s11121 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11122 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11120 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s11121 s11122

theorem s11116 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s11117 s11120

theorem s11125 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11126 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11124 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [false,true,true] :=
  chip_split (by decide +kernel) s11125 s11126

theorem s11127 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11123 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true,true] :=
  chip_split (by decide +kernel) s11124 s11127

theorem s11115 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [true] :=
  chip_split (by decide +kernel) s11116 s11123

theorem s11099 : Chip ⟨true,1,0,2⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s11100 s11115

theorem s11132 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11133 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11131 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s11132 s11133

theorem s11135 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11136 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11134 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s11135 s11136

theorem s11130 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s11131 s11134

theorem s11139 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11140 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11138 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s11139 s11140

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11142 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11143 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11141 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s11142 s11143

theorem s11137 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s11138 s11141

theorem s11129 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s11130 s11137

theorem s11147 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11148 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11146 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s11147 s11148

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11150 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11151 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11149 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s11150 s11151

theorem s11145 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s11146 s11149

theorem s11154 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11155 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11153 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s11154 s11155

theorem s11156 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11152 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true,true] :=
  chip_split (by decide +kernel) s11153 s11156

theorem s11144 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s11145 s11152

theorem s11128 : Chip ⟨true,1,0,2⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s11129 s11144

theorem s11157 : Chip ⟨true,1,0,2⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11097 : Ticket.Board ⟨true,1,0,2⟩ 2 1 :=
  board_join (by decide +kernel) s11098 s11099 s11128 s11157

theorem s13276 : Column true 1 0 1493 1507 :=
  table_pass (by decide +kernel)

theorem s3402 : Column false 1 0 1390 1403 :=
  table_pass (by decide +kernel)

theorem s4869 : Chip ⟨false,3,1,5⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4871 : Chip ⟨false,3,1,5⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4872 : Chip ⟨false,3,1,5⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4870 : Chip ⟨false,3,1,5⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s4871 s4872

theorem s4874 : Chip ⟨false,3,1,5⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4875 : Chip ⟨false,3,1,5⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4873 : Chip ⟨false,3,1,5⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s4874 s4875

theorem s4876 : Chip ⟨false,3,1,5⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4868 : Ticket.Board ⟨false,3,1,5⟩ 0 2 :=
  board_join (by decide +kernel) s4869 s4870 s4873 s4876

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12356 : Chip ⟨true,1,0,26⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12357 : Chip ⟨true,1,0,26⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12358 : Chip ⟨true,1,0,26⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12359 : Chip ⟨true,1,0,26⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12355 : Ticket.Board ⟨true,1,0,26⟩ 0 2 :=
  board_join (by decide +kernel) s12356 s12357 s12358 s12359

theorem s13587 : Chip ⟨true,2,0,13⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13588 : Chip ⟨true,2,0,13⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13589 : Chip ⟨true,2,0,13⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13590 : Chip ⟨true,2,0,13⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13586 : Ticket.Board ⟨true,2,0,13⟩ 0 2 :=
  board_join (by decide +kernel) s13587 s13588 s13589 s13590

theorem s14913 : Chip ⟨true,3,1,6⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14914 : Chip ⟨true,3,1,6⟩ 1 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14915 : Chip ⟨true,3,1,6⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14916 : Chip ⟨true,3,1,6⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14912 : Ticket.Board ⟨true,3,1,6⟩ 1 2 :=
  board_join (by decide +kernel) s14913 s14914 s14915 s14916

theorem s3366 : Column false 1 0 915 926 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15368 : Column true 3 1 65 66 :=
  table_pass (by decide +kernel)

theorem s19147 : Column true 21 9 21 43 :=
  table_pass (by decide +kernel)

theorem s13038 : Column true 1 0 167 170 :=
  table_pass (by decide +kernel)

theorem s13195 : Column true 1 0 610 614 :=
  table_pass (by decide +kernel)

theorem s3345 : Column false 1 0 730 737 :=
  table_pass (by decide +kernel)

theorem s16905 : Column true 7 1 150 161 :=
  table_pass (by decide +kernel)

theorem s19247 : Column true 23 5 45 54 :=
  table_pass (by decide +kernel)

theorem s19086 : Column true 21 1 59 68 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18526 : Column true 14 5 63 79 :=
  table_pass (by decide +kernel)

theorem s19624 : Column true 33 1 33 42 :=
  table_pass (by decide +kernel)

theorem s14552 : Column true 2 1 99 101 :=
  table_pass (by decide +kernel)

theorem s13929 : Column true 2 0 307 313 :=
  table_pass (by decide +kernel)

theorem s19595 : Column true 31 13 31 41 :=
  table_pass (by decide +kernel)

theorem s15854 : Column true 5 0 173 182 :=
  table_pass (by decide +kernel)

theorem s18984 : Column true 19 4 33 41 :=
  table_pass (by decide +kernel)

theorem s18938 : Column true 18 8 51 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4018 : Column false 2 0 319 329 :=
  table_pass (by decide +kernel)

theorem s16053 : Column true 5 1 43 44 :=
  table_pass (by decide +kernel)

theorem s19555 : Column true 30 10 30 41 :=
  table_pass (by decide +kernel)

theorem s13059 : Column true 1 0 203 205 :=
  table_pass (by decide +kernel)

theorem s19177 : Column true 22 3 53 71 :=
  table_pass (by decide +kernel)

theorem s3959 : Column false 2 0 83 85 :=
  table_pass (by decide +kernel)

theorem s17667 : Column true 10 0 31 37 :=
  table_pass (by decide +kernel)

theorem s3300 : Column false 1 0 469 473 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13884 : Column true 2 0 127 129 :=
  table_pass (by decide +kernel)

theorem s18195 : Column true 12 1 19 21 :=
  table_pass (by decide +kernel)

theorem s8423 : Column false 13 6 101 113 :=
  table_pass (by decide +kernel)

theorem s19307 : Column true 24 7 35 43 :=
  table_pass (by decide +kernel)

theorem s14719 : Column true 3 0 217 235 :=
  table_pass (by decide +kernel)

theorem s18403 : Column true 13 5 60 68 :=
  table_pass (by decide +kernel)

theorem s6359 : Column false 5 2 261 274 :=
  table_pass (by decide +kernel)

theorem s7252 : Column false 8 1 149 167 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13080 : Column true 1 0 235 237 :=
  table_pass (by decide +kernel)

theorem s18247 : Column true 12 5 23 27 :=
  table_pass (by decide +kernel)

theorem s18956 : Column true 19 1 40 45 :=
  table_pass (by decide +kernel)

theorem s9009 : Column false 20 1 47 63 :=
  table_pass (by decide +kernel)

theorem s19250 : Column true 23 6 23 29 :=
  table_pass (by decide +kernel)

theorem s3281 : Column false 1 0 397 399 :=
  table_pass (by decide +kernel)

theorem s8285 : Column false 13 3 13 15 :=
  table_pass (by decide +kernel)

theorem s18523 : Column true 14 5 37 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18334 : Column true 13 3 20 22 :=
  table_pass (by decide +kernel)

theorem s17491 : Column true 9 2 83 87 :=
  table_pass (by decide +kernel)

theorem s8211 : Column false 12 5 99 111 :=
  table_pass (by decide +kernel)

theorem s7179 : Column false 7 3 158 168 :=
  table_pass (by decide +kernel)

theorem s8133 : Column false 11 5 86 96 :=
  table_pass (by decide +kernel)

theorem s3233 : Column false 1 0 281 283 :=
  table_pass (by decide +kernel)

theorem s18160 : Column true 11 5 24 28 :=
  table_pass (by decide +kernel)

theorem s9692 : Column false 37 16 37 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9292 : Column false 25 2 38 46 :=
  table_pass (by decide +kernel)

theorem s8558 : Column false 15 1 80 89 :=
  table_pass (by decide +kernel)

theorem s7407 : Column false 9 1 118 124 :=
  table_pass (by decide +kernel)

theorem s8446 : Column false 14 1 61 73 :=
  table_pass (by decide +kernel)

theorem s6349 : Column false 5 2 174 181 :=
  table_pass (by decide +kernel)

theorem s8632 : Column false 15 5 66 74 :=
  table_pass (by decide +kernel)

theorem s8132 : Column false 11 5 81 86 :=
  table_pass (by decide +kernel)

theorem s18848 : Column true 17 7 24 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9643 : Column false 35 8 35 46 :=
  table_pass (by decide +kernel)

theorem s9199 : Column false 23 3 34 41 :=
  table_pass (by decide +kernel)

theorem s19238 : Column true 23 3 61 68 :=
  table_pass (by decide +kernel)

theorem s8246 : Column false 13 1 47 51 :=
  table_pass (by decide +kernel)

theorem s5491 : Column false 3 1 361 368 :=
  table_pass (by decide +kernel)

theorem s9432 : Column false 28 3 41 56 :=
  table_pass (by decide +kernel)

theorem s17470 : Column true 9 2 34 35 :=
  table_pass (by decide +kernel)

theorem s3312 : Column false 1 0 521 526 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5741 : Ticket.Board ⟨false,5,0,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5735 : Ticket.Board ⟨false,5,0,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17345 : Column true 9 1 34 35 :=
  table_pass (by decide +kernel)

theorem s18371 : Column true 13 4 30 33 :=
  table_pass (by decide +kernel)

theorem s8442 : Column false 14 1 31 35 :=
  table_pass (by decide +kernel)

theorem s4000 : Column false 2 0 201 205 :=
  table_pass (by decide +kernel)

theorem s8701 : Column false 16 7 16 19 :=
  table_pass (by decide +kernel)

theorem s16678 : Column true 6 3 19 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8234 : Column false 13 1 18 19 :=
  table_pass (by decide +kernel)

theorem s7485 : Column false 9 2 30 33 :=
  table_pass (by decide +kernel)

theorem s12585 : Ticket.Board ⟨true,1,0,53⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9511 : Column false 30 7 41 53 :=
  table_pass (by decide +kernel)

theorem s18435 : Column true 13 6 31 34 :=
  table_pass (by decide +kernel)

theorem s6312 : Column false 5 2 51 54 :=
  table_pass (by decide +kernel)

theorem s15406 : Column true 3 1 122 124 :=
  table_pass (by decide +kernel)

theorem s13701 : Ticket.Board ⟨true,2,0,31⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8152 : Column false 12 1 41 47 :=
  table_pass (by decide +kernel)

theorem s6166 : Ticket.Board ⟨false,5,2,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4445 : Ticket.Board ⟨false,2,1,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18494 : Column true 14 3 29 35 :=
  table_pass (by decide +kernel)

theorem s8657 : Column false 15 7 40 42 :=
  table_pass (by decide +kernel)

theorem s5083 : Ticket.Board ⟨false,3,1,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18605 : Column true 15 2 25 26 :=
  table_pass (by decide +kernel)

theorem s8925 : Column false 19 2 29 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9214 : Column false 23 6 23 29 :=
  table_pass (by decide +kernel)

theorem s8574 : Column false 15 2 35 38 :=
  table_pass (by decide +kernel)

theorem s8375 : Column false 13 5 47 51 :=
  table_pass (by decide +kernel)

theorem s5703 : Column false 4 1 125 131 :=
  table_pass (by decide +kernel)

theorem s4609 : Column false 2 1 151 153 :=
  table_pass (by decide +kernel)

theorem s8605 : Column false 15 4 38 41 :=
  table_pass (by decide +kernel)

theorem s7019 : Column false 7 2 57 59 :=
  table_pass (by decide +kernel)

theorem s16070 : Column true 5 1 76 78 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4665 : Ticket.Board ⟨false,3,0,5⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16114 : Ticket.Board ⟨true,5,2,5⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s19282 : Column true 23 11 23 25 :=
  table_pass (by decide +kernel)

theorem s12693 : Ticket.Board ⟨true,1,0,73⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15031 : Ticket.Board ⟨true,3,1,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8692 : Column false 16 5 21 27 :=
  table_pass (by decide +kernel)

theorem s8272 : Column false 13 2 27 29 :=
  table_pass (by decide +kernel)

theorem s14451 : Ticket.Board ⟨true,2,1,39⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19748 : Column true 38 12 38 45 :=
  table_pass (by decide +kernel)

theorem s15153 : Ticket.Board ⟨true,3,1,26⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5095 : Ticket.Board ⟨false,3,1,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15170 : Ticket.Board ⟨true,3,1,28⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15761 : Ticket.Board ⟨true,5,0,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16422 : Ticket.Board ⟨true,6,1,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2805 : Ticket.Board ⟨false,1,0,70⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15954 : Ticket.Board ⟨true,5,1,16⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7902 : Column false 11 0 31 34 :=
  table_pass (by decide +kernel)

theorem s5434 : Column false 3 1 132 133 :=
  table_pass (by decide +kernel)

theorem s5762 : Ticket.Board ⟨false,5,0,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4369 : Ticket.Board ⟨false,2,1,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12810 : Ticket.Board ⟨true,1,0,95⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12892 : Ticket.Board ⟨true,1,0,110⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17963 : Column true 11 1 14 18 :=
  table_pass (by decide +kernel)

theorem s12833 : Ticket.Board ⟨true,1,0,101⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16927 : Ticket.Board ⟨true,7,2,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14381 : Ticket.Board ⟨true,2,1,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17503 : Column true 9 2 170 172 :=
  table_pass (by decide +kernel)

theorem s19793 : Column true 40 17 40 46 :=
  table_pass (by decide +kernel)

theorem s3856 : Ticket.Board ⟨false,2,0,43⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15985 : Ticket.Board ⟨true,5,1,22⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8504 : Column false 14 5 107 112 :=
  table_pass (by decide +kernel)

theorem s16666 : Ticket.Board ⟨true,6,3,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16575 : Ticket.Board ⟨true,6,2,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9679 : Column false 37 3 37 42 :=
  table_pass (by decide +kernel)

theorem s17824 : Ticket.Board ⟨true,10,4,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16668 : Ticket.Board ⟨true,6,3,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17391 : Ticket.Board ⟨true,9,2,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5191 : Ticket.Board ⟨false,3,1,28⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16368 : Ticket.Board ⟨true,6,0,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16243 : Ticket.Board ⟨true,5,2,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18230 : Ticket.Board ⟨true,12,5,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2994 : Ticket.Board ⟨false,1,0,106⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17943 : Ticket.Board ⟨true,11,1,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5175 : Ticket.Board ⟨false,3,1,26⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5807 : Ticket.Board ⟨false,5,0,22⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15178 : Ticket.Board ⟨true,3,1,29⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16847 : Ticket.Board ⟨true,7,1,20⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6691 : Ticket.Board ⟨false,6,3,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2977 : Ticket.Board ⟨false,1,0,103⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18353 : Ticket.Board ⟨true,13,4,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8099 : Ticket.Board ⟨false,11,5,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5233 : Ticket.Board ⟨false,3,1,34⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7693 : Ticket.Board ⟨false,10,1,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6240 : Ticket.Board ⟨false,5,2,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5265 : Ticket.Board ⟨false,3,1,38⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6249 : Ticket.Board ⟨false,5,2,22⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17095 : Ticket.Board ⟨true,7,3,20⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6252 : Ticket.Board ⟨false,5,2,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16292 : Ticket.Board ⟨true,5,2,34⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17908 : Ticket.Board ⟨true,11,0,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3955 : Ticket.Board ⟨false,2,0,73⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7567 : Ticket.Board ⟨false,9,4,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6365 : Ticket.Board ⟨false,6,0,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5657 : Ticket.Board ⟨false,4,1,33⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7592 : Ticket.Board ⟨false,9,4,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6609 : Ticket.Board ⟨false,6,2,25⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14665 : Ticket.Board ⟨true,3,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7967 : Ticket.Board ⟨false,11,2,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2606 : Ticket.Board ⟨false,1,0,34⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18749 : Column true 16 7 99 100 :=
  table_pass (by decide +kernel)

theorem s8263 : Ticket.Board ⟨false,13,2,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15573 : Ticket.Board ⟨true,4,1,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5976 : Ticket.Board ⟨false,5,1,18⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5737 : Ticket.Board ⟨false,5,0,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12251 : Ticket.Board ⟨true,1,0,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6050 : Ticket.Board ⟨false,5,1,31⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9289 : Column false 25 1 60 62 :=
  table_pass (by decide +kernel)

theorem s5999 : Ticket.Board ⟨false,5,1,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2701 : Ticket.Board ⟨false,1,0,46⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6275 : Ticket.Board ⟨false,5,2,30⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7071 : Ticket.Board ⟨false,7,3,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13781 : Ticket.Board ⟨true,2,0,55⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13794 : Ticket.Board ⟨true,2,0,59⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12750 : Ticket.Board ⟨true,1,0,83⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4474 : Ticket.Board ⟨false,2,1,33⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15616 : Ticket.Board ⟨true,4,1,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12867 : Ticket.Board ⟨true,1,0,107⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2660 : Ticket.Board ⟨false,1,0,39⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12932 : Ticket.Board ⟨true,1,0,119⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5813 : Ticket.Board ⟨false,5,0,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3119 : Ticket.Board ⟨false,1,0,133⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4425 : Column false 2 1 18 19 :=
  table_pass (by decide +kernel)

theorem s6454 : Column false 6 1 18 19 :=
  table_pass (by decide +kernel)

theorem s8169 : Column false 12 4 12 130 :=
  table_pass (by decide +kernel)

theorem s9667 : Column false 36 10 36 46 :=
  table_pass (by decide +kernel)

theorem s9802 : Column false 43 2 43 36 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9865 : Column false 45 20 45 44 :=
  table_pass (by decide +kernel)

theorem s14442 : Column true 2 1 38 39 :=
  table_pass (by decide +kernel)

theorem s16530 : Column true 6 2 8 11 :=
  table_pass (by decide +kernel)

theorem s18233 : Column true 12 5 14 15 :=
  table_pass (by decide +kernel)

theorem s19711 : Column true 36 14 36 49 :=
  table_pass (by decide +kernel)

theorem s19844 : Column true 43 4 43 37 :=
  table_pass (by decide +kernel)

theorem s19907 : Column true 45 22 45 45 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
