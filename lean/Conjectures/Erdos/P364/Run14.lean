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
theorem s11159 : Chip ⟨true,1,0,2⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11164 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11165 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11163 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s11164 s11165

theorem s11167 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11168 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11166 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s11167 s11168

theorem s11162 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s11163 s11166

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11171 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11172 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11170 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s11171 s11172

theorem s11174 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11175 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11173 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s11174 s11175

theorem s11169 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s11170 s11173

theorem s11161 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false] :=
  chip_split (by decide +kernel) s11162 s11169

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11179 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11180 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11178 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s11179 s11180

theorem s11182 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11183 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11181 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s11182 s11183

theorem s11177 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s11178 s11181

theorem s11186 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11187 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11185 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [false,true,true] :=
  chip_split (by decide +kernel) s11186 s11187

theorem s11188 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11184 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true,true] :=
  chip_split (by decide +kernel) s11185 s11188

theorem s11176 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [true] :=
  chip_split (by decide +kernel) s11177 s11184

theorem s11160 : Chip ⟨true,1,0,2⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s11161 s11176

theorem s11193 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11194 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11192 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s11193 s11194

theorem s11196 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11197 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11195 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s11196 s11197

theorem s11191 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s11192 s11195

theorem s11200 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11201 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11199 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s11200 s11201

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11203 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11204 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11202 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s11203 s11204

theorem s11198 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s11199 s11202

theorem s11190 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s11191 s11198

theorem s11208 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11209 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11207 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s11208 s11209

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11211 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11212 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11210 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s11211 s11212

theorem s11206 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s11207 s11210

theorem s11215 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11216 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11214 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s11215 s11216

theorem s11217 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11213 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true,true] :=
  chip_split (by decide +kernel) s11214 s11217

theorem s11205 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s11206 s11213

theorem s11189 : Chip ⟨true,1,0,2⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s11190 s11205

theorem s11218 : Chip ⟨true,1,0,2⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11158 : Ticket.Board ⟨true,1,0,2⟩ 2 2 :=
  board_join (by decide +kernel) s11159 s11160 s11189 s11218

theorem s14620 : Column true 2 1 601 621 :=
  table_pass (by decide +kernel)

theorem s3398 : Column false 1 0 1333 1346 :=
  table_pass (by decide +kernel)

theorem s4652 : Column false 2 1 553 571 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12351 : Chip ⟨true,1,0,26⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12352 : Chip ⟨true,1,0,26⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12353 : Chip ⟨true,1,0,26⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12354 : Chip ⟨true,1,0,26⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12350 : Ticket.Board ⟨true,1,0,26⟩ 0 1 :=
  board_join (by decide +kernel) s12351 s12352 s12353 s12354

theorem s13582 : Chip ⟨true,2,0,13⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13583 : Chip ⟨true,2,0,13⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13584 : Chip ⟨true,2,0,13⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13585 : Chip ⟨true,2,0,13⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13581 : Ticket.Board ⟨true,2,0,13⟩ 0 1 :=
  board_join (by decide +kernel) s13582 s13583 s13584 s13585

theorem s14908 : Chip ⟨true,3,1,6⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14909 : Chip ⟨true,3,1,6⟩ 1 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14910 : Chip ⟨true,3,1,6⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14911 : Chip ⟨true,3,1,6⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14907 : Ticket.Board ⟨true,3,1,6⟩ 1 1 :=
  board_join (by decide +kernel) s14908 s14909 s14910 s14911

theorem s3660 : Chip ⟨false,2,0,11⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3662 : Chip ⟨false,2,0,11⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3663 : Chip ⟨false,2,0,11⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3661 : Chip ⟨false,2,0,11⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s3662 s3663

theorem s3665 : Chip ⟨false,2,0,11⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3666 : Chip ⟨false,2,0,11⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3664 : Chip ⟨false,2,0,11⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s3665 s3666

theorem s3667 : Chip ⟨false,2,0,11⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3659 : Ticket.Board ⟨false,2,0,11⟩ 2 1 :=
  board_join (by decide +kernel) s3660 s3661 s3664 s3667

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4027 : Column false 2 0 415 429 :=
  table_pass (by decide +kernel)

theorem s18122 : Column true 11 4 118 133 :=
  table_pass (by decide +kernel)

theorem s3359 : Column false 1 0 851 859 :=
  table_pass (by decide +kernel)

theorem s19593 : Column true 31 12 38 53 :=
  table_pass (by decide +kernel)

theorem s14549 : Column true 2 1 91 93 :=
  table_pass (by decide +kernel)

theorem s15367 : Column true 3 1 64 65 :=
  table_pass (by decide +kernel)

theorem s19587 : Column true 31 9 41 53 :=
  table_pass (by decide +kernel)

theorem s13154 : Column true 1 0 418 421 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16788 : Column true 7 0 178 191 :=
  table_pass (by decide +kernel)

theorem s18671 : Column true 15 5 81 92 :=
  table_pass (by decide +kernel)

theorem s16899 : Column true 7 1 105 113 :=
  table_pass (by decide +kernel)

theorem s17936 : Column true 11 0 74 85 :=
  table_pass (by decide +kernel)

theorem s19273 : Column true 23 9 52 62 :=
  table_pass (by decide +kernel)

theorem s18995 : Column true 19 5 36 42 :=
  table_pass (by decide +kernel)

theorem s3340 : Column false 1 0 689 695 :=
  table_pass (by decide +kernel)

theorem s4621 : Column false 2 1 197 205 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5014 : Chip ⟨false,3,1,9⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5015 : Chip ⟨false,3,1,9⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5016 : Chip ⟨false,3,1,9⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5017 : Chip ⟨false,3,1,9⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5013 : Ticket.Board ⟨false,3,1,9⟩ 0 0 :=
  board_join (by decide +kernel) s5014 s5015 s5016 s5017

theorem s18699 : Column true 15 7 54 60 :=
  table_pass (by decide +kernel)

theorem s16659 : Column true 6 2 201 215 :=
  table_pass (by decide +kernel)

theorem s17802 : Column true 10 3 93 109 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5525 : Chip ⟨false,4,1,5⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5526 : Chip ⟨false,4,1,5⟩ 1 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5527 : Chip ⟨false,4,1,5⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5528 : Chip ⟨false,4,1,5⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5524 : Ticket.Board ⟨false,4,1,5⟩ 1 0 :=
  board_join (by decide +kernel) s5525 s5526 s5527 s5528

theorem s17854 : Column true 10 4 77 87 :=
  table_pass (by decide +kernel)

theorem s18946 : Column true 19 0 34 39 :=
  table_pass (by decide +kernel)

theorem s3161 : Column false 1 0 151 154 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19399 : Column true 26 9 26 41 :=
  table_pass (by decide +kernel)

theorem s18063 : Column true 11 3 22 24 :=
  table_pass (by decide +kernel)

theorem s15455 : Column true 3 1 240 246 :=
  table_pass (by decide +kernel)

theorem s3962 : Column false 2 0 89 91 :=
  table_pass (by decide +kernel)

theorem s7323 : Column false 8 3 169 194 :=
  table_pass (by decide +kernel)

theorem s19035 : Column true 19 9 26 29 :=
  table_pass (by decide +kernel)

theorem s6701 : Column false 6 3 67 97 :=
  table_pass (by decide +kernel)

theorem s7477 : Column false 9 2 19 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18823 : Column true 17 5 28 31 :=
  table_pass (by decide +kernel)

theorem s17358 : Column true 9 1 55 58 :=
  table_pass (by decide +kernel)

theorem s3316 : Column false 1 0 541 545 :=
  table_pass (by decide +kernel)

theorem s6356 : Column false 5 2 230 241 :=
  table_pass (by decide +kernel)

theorem s9314 : Column false 25 7 54 64 :=
  table_pass (by decide +kernel)

theorem s18667 : Column true 15 5 52 56 :=
  table_pass (by decide +kernel)

theorem s8251 : Column false 13 1 80 92 :=
  table_pass (by decide +kernel)

theorem s9575 : Column false 32 9 32 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3319 : Column false 1 0 557 562 :=
  table_pass (by decide +kernel)

theorem s9653 : Column false 35 16 35 46 :=
  table_pass (by decide +kernel)

theorem s6110 : Column false 5 1 214 223 :=
  table_pass (by decide +kernel)

theorem s15464 : Column true 3 1 280 285 :=
  table_pass (by decide +kernel)

theorem s8969 : Column false 19 6 55 65 :=
  table_pass (by decide +kernel)

theorem s16048 : Column true 5 1 32 36 :=
  table_pass (by decide +kernel)

theorem s13895 : Column true 2 0 155 157 :=
  table_pass (by decide +kernel)

theorem s8948 : Column false 19 4 50 58 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16186 : Ticket.Board ⟨true,5,2,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8776 : Column false 17 4 58 67 :=
  table_pass (by decide +kernel)

theorem s9510 : Column false 30 7 30 41 :=
  table_pass (by decide +kernel)

theorem s7637 : Column false 9 4 94 101 :=
  table_pass (by decide +kernel)

theorem s8687 : Column false 16 3 53 65 :=
  table_pass (by decide +kernel)

theorem s7721 : Column false 10 1 89 101 :=
  table_pass (by decide +kernel)

theorem s9198 : Column false 23 3 28 34 :=
  table_pass (by decide +kernel)

theorem s18889 : Column true 18 2 35 39 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9410 : Column false 27 10 31 38 :=
  table_pass (by decide +kernel)

theorem s8689 : Column false 16 3 83 97 :=
  table_pass (by decide +kernel)

theorem s5393 : Column false 3 1 70 72 :=
  table_pass (by decide +kernel)

theorem s7953 : Column false 11 1 52 57 :=
  table_pass (by decide +kernel)

theorem s8287 : Column false 13 3 16 19 :=
  table_pass (by decide +kernel)

theorem s3313 : Column false 1 0 526 530 :=
  table_pass (by decide +kernel)

theorem s13109 : Column true 1 0 301 302 :=
  table_pass (by decide +kernel)

theorem s9486 : Column false 29 11 46 58 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8822 : Column false 17 8 22 27 :=
  table_pass (by decide +kernel)

theorem s6064 : Column false 5 1 46 48 :=
  table_pass (by decide +kernel)

theorem s6896 : Column false 7 1 72 77 :=
  table_pass (by decide +kernel)

theorem s7481 : Column false 9 2 25 26 :=
  table_pass (by decide +kernel)

theorem s8546 : Column false 15 1 29 32 :=
  table_pass (by decide +kernel)

theorem s8485 : Column false 14 4 43 49 :=
  table_pass (by decide +kernel)

theorem s8413 : Column false 13 6 35 38 :=
  table_pass (by decide +kernel)

theorem s18884 : Column true 18 2 18 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14400 : Ticket.Board ⟨true,2,1,27⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2856 : Column false 1 0 78 79 :=
  table_pass (by decide +kernel)

theorem s8453 : Column false 14 2 23 27 :=
  table_pass (by decide +kernel)

theorem s9311 : Column false 25 7 30 36 :=
  table_pass (by decide +kernel)

theorem s5070 : Ticket.Board ⟨false,3,1,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19727 : Column true 37 11 37 45 :=
  table_pass (by decide +kernel)

theorem s9025 : Column false 20 7 25 31 :=
  table_pass (by decide +kernel)

theorem s9186 : Column false 23 1 23 28 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13911 : Column true 2 0 209 211 :=
  table_pass (by decide +kernel)

theorem s9069 : Column false 21 4 35 39 :=
  table_pass (by decide +kernel)

theorem s2698 : Ticket.Board ⟨false,1,0,46⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2667 : Ticket.Board ⟨false,1,0,41⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3985 : Column false 2 0 149 151 :=
  table_pass (by decide +kernel)

theorem s6494 : Column false 6 1 43 45 :=
  table_pass (by decide +kernel)

theorem s19569 : Column true 31 0 42 50 :=
  table_pass (by decide +kernel)

theorem s7483 : Column false 9 2 27 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5587 : Ticket.Board ⟨false,4,1,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16638 : Column true 6 2 75 77 :=
  table_pass (by decide +kernel)

theorem s6771 : Column false 7 0 38 39 :=
  table_pass (by decide +kernel)

theorem s18070 : Column true 11 3 37 38 :=
  table_pass (by decide +kernel)

theorem s7011 : Column false 7 2 39 41 :=
  table_pass (by decide +kernel)

theorem s12708 : Ticket.Board ⟨true,1,0,74⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7867 : Column false 10 4 147 156 :=
  table_pass (by decide +kernel)

theorem s6083 : Column false 5 1 84 87 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2252 : Ticket.Board ⟨false,1,0,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3277 : Column false 1 0 386 389 :=
  table_pass (by decide +kernel)

theorem s6892 : Column false 7 1 60 62 :=
  table_pass (by decide +kernel)

theorem s8972 : Column false 19 7 19 24 :=
  table_pass (by decide +kernel)

theorem s7488 : Column false 9 2 35 37 :=
  table_pass (by decide +kernel)

theorem s8868 : Column false 18 5 18 21 :=
  table_pass (by decide +kernel)

theorem s2718 : Ticket.Board ⟨false,1,0,53⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17377 : Column true 9 1 167 171 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7163 : Column false 7 3 68 70 :=
  table_pass (by decide +kernel)

theorem s5074 : Ticket.Board ⟨false,3,1,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13764 : Ticket.Board ⟨true,2,0,47⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7309 : Column false 8 3 47 49 :=
  table_pass (by decide +kernel)

theorem s12763 : Ticket.Board ⟨true,1,0,85⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4466 : Ticket.Board ⟨false,2,1,31⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6717 : Ticket.Board ⟨false,7,0,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14466 : Ticket.Board ⟨true,2,1,45⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13879 : Column true 2 0 111 113 :=
  table_pass (by decide +kernel)

theorem s14563 : Column true 2 1 125 127 :=
  table_pass (by decide +kernel)

theorem s13774 : Ticket.Board ⟨true,2,0,53⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12859 : Ticket.Board ⟨true,1,0,106⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17941 : Column true 11 0 137 140 :=
  table_pass (by decide +kernel)

theorem s16832 : Ticket.Board ⟨true,7,1,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13780 : Ticket.Board ⟨true,2,0,55⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5151 : Ticket.Board ⟨false,3,1,22⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7194 : Ticket.Board ⟨false,8,1,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9075 : Column false 21 5 21 23 :=
  table_pass (by decide +kernel)

theorem s5137 : Ticket.Board ⟨false,3,1,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13808 : Ticket.Board ⟨true,2,0,61⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19735 : Column true 37 18 49 51 :=
  table_pass (by decide +kernel)

theorem s7431 : Ticket.Board ⟨false,9,2,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16824 : Ticket.Board ⟨true,7,1,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16966 : Ticket.Board ⟨true,7,2,18⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3214 : Column false 1 0 237 238 :=
  table_pass (by decide +kernel)

theorem s16761 : Column true 7 0 33 34 :=
  table_pass (by decide +kernel)

theorem s17563 : Ticket.Board ⟨true,9,4,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12529 : Ticket.Board ⟨true,1,0,39⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15785 : Ticket.Board ⟨true,5,0,23⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5213 : Ticket.Board ⟨false,3,1,30⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6234 : Ticket.Board ⟨false,5,2,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s13018 : Ticket.Board ⟨true,1,0,146⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12978 : Ticket.Board ⟨true,1,0,131⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7145 : Column false 7 3 30 32 :=
  table_pass (by decide +kernel)

theorem s18224 : Ticket.Board ⟨true,12,5,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6425 : Ticket.Board ⟨false,6,1,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3018 : Ticket.Board ⟨false,1,0,110⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16465 : Ticket.Board ⟨true,6,1,23⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2493 : Ticket.Board ⟨false,1,0,26⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14324 : Ticket.Board ⟨true,2,1,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3898 : Ticket.Board ⟨false,2,0,59⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18047 : Ticket.Board ⟨true,11,3,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16035 : Ticket.Board ⟨true,5,1,30⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18410 : Ticket.Board ⟨true,13,6,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18189 : Ticket.Board ⟨true,12,1,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16288 : Ticket.Board ⟨true,5,2,31⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3035 : Ticket.Board ⟨false,1,0,113⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6968 : Ticket.Board ⟨false,7,2,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6011 : Ticket.Board ⟨false,5,1,24⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17116 : Ticket.Board ⟨true,7,3,25⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7826 : Ticket.Board ⟨false,10,4,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15562 : Ticket.Board ⟨true,4,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8401 : Ticket.Board ⟨false,13,6,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7744 : Ticket.Board ⟨false,10,2,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6370 : Ticket.Board ⟨false,6,0,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3121 : Ticket.Board ⟨false,1,0,133⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18044 : Ticket.Board ⟨true,11,3,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6856 : Ticket.Board ⟨false,7,1,20⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5328 : Ticket.Board ⟨false,3,1,48⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7703 : Ticket.Board ⟨false,10,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16220 : Ticket.Board ⟨true,5,2,18⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12537 : Ticket.Board ⟨true,1,0,41⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16979 : Ticket.Board ⟨true,7,2,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7291 : Ticket.Board ⟨false,8,3,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7361 : Ticket.Board ⟨false,9,1,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7784 : Ticket.Board ⟨false,10,3,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6855 : Ticket.Board ⟨false,7,1,20⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9004 : Column false 19 9 85 86 :=
  table_pass (by decide +kernel)

theorem s7413 : Column false 9 1 170 171 :=
  table_pass (by decide +kernel)

theorem s8174 : Ticket.Board ⟨false,12,5,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7829 : Ticket.Board ⟨false,10,4,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4679 : Ticket.Board ⟨false,3,0,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5649 : Ticket.Board ⟨false,4,1,29⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12654 : Ticket.Board ⟨true,1,0,65⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12686 : Ticket.Board ⟨true,1,0,71⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6714 : Ticket.Board ⟨false,7,0,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9772 : Column false 41 15 41 43 :=
  table_pass (by decide +kernel)

theorem s2829 : Ticket.Board ⟨false,1,0,73⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12834 : Ticket.Board ⟨true,1,0,101⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15639 : Ticket.Board ⟨true,4,1,29⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3022 : Ticket.Board ⟨false,1,0,110⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2978 : Ticket.Board ⟨false,1,0,103⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2380 : Column false 1 0 20 21 :=
  table_pass (by decide +kernel)

theorem s3678 : Column false 2 0 12 13 :=
  table_pass (by decide +kernel)

theorem s5722 : Column false 4 2 4 385 :=
  table_pass (by decide +kernel)

theorem s7326 : Column false 9 1 9 10 :=
  table_pass (by decide +kernel)

theorem s9433 : Column false 28 4 28 56 :=
  table_pass (by decide +kernel)

theorem s9768 : Column false 41 11 41 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9843 : Column false 44 21 44 45 :=
  table_pass (by decide +kernel)

theorem s13678 : Column true 2 0 22 23 :=
  table_pass (by decide +kernel)

theorem s15752 : Column true 5 0 15 17 :=
  table_pass (by decide +kernel)

theorem s17535 : Column true 9 4 12 13 :=
  table_pass (by decide +kernel)

theorem s19479 : Column true 28 8 28 58 :=
  table_pass (by decide +kernel)

theorem s19810 : Column true 41 13 41 42 :=
  table_pass (by decide +kernel)

theorem s19885 : Column true 45 0 45 35 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
