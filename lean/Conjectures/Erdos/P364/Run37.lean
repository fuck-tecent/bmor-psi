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
theorem s11253 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11254 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11252 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s11253 s11254

theorem s11256 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11257 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11255 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s11256 s11257

theorem s11251 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s11252 s11255

theorem s11260 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11261 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11259 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s11260 s11261

theorem s11262 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11258 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [true] :=
  chip_split (by decide +kernel) s11259 s11262

theorem s11250 : Chip ⟨true,1,0,3⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s11251 s11258

theorem s11266 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11267 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11265 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s11266 s11267

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11269 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11270 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11268 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s11269 s11270

theorem s11264 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [false] :=
  chip_split (by decide +kernel) s11265 s11268

theorem s11273 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11274 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11272 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s11273 s11274

theorem s11275 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11271 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [true] :=
  chip_split (by decide +kernel) s11272 s11275

theorem s11263 : Chip ⟨true,1,0,3⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s11264 s11271

theorem s11276 : Chip ⟨true,1,0,3⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11277 : Chip ⟨true,1,0,3⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11249 : Ticket.Board ⟨true,1,0,3⟩ 0 1 :=
  board_join (by decide +kernel) s11250 s11263 s11276 s11277

theorem s4081 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4082 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4080 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s4081 s4082

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4084 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4085 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4083 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s4084 s4085

theorem s4079 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s4080 s4083

theorem s4088 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4089 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4087 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s4088 s4089

theorem s4090 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4086 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [true] :=
  chip_split (by decide +kernel) s4087 s4090

theorem s4078 : Chip ⟨false,2,1,3⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s4079 s4086

theorem s4094 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4095 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4093 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s4094 s4095

theorem s4097 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4098 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4096 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s4097 s4098

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4092 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [false] :=
  chip_split (by decide +kernel) s4093 s4096

theorem s4101 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4102 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4100 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s4101 s4102

theorem s4103 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s4099 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [true] :=
  chip_split (by decide +kernel) s4100 s4103

theorem s4091 : Chip ⟨false,2,1,3⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s4092 s4099

theorem s4104 : Chip ⟨false,2,1,3⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4105 : Chip ⟨false,2,1,3⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4077 : Ticket.Board ⟨false,2,1,3⟩ 0 1 :=
  board_join (by decide +kernel) s4078 s4091 s4104 s4105

theorem s12101 : Chip ⟨true,1,0,14⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12103 : Chip ⟨true,1,0,14⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12104 : Chip ⟨true,1,0,14⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12102 : Chip ⟨true,1,0,14⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s12103 s12104

theorem s12106 : Chip ⟨true,1,0,14⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12107 : Chip ⟨true,1,0,14⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12105 : Chip ⟨true,1,0,14⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s12106 s12107

theorem s12108 : Chip ⟨true,1,0,14⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12100 : Ticket.Board ⟨true,1,0,14⟩ 2 1 :=
  board_join (by decide +kernel) s12101 s12102 s12105 s12108

theorem s12171 : Chip ⟨true,1,0,17⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12172 : Chip ⟨true,1,0,17⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12170 : Chip ⟨true,1,0,17⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s12171 s12172

theorem s12173 : Chip ⟨true,1,0,17⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12175 : Chip ⟨true,1,0,17⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12176 : Chip ⟨true,1,0,17⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12174 : Chip ⟨true,1,0,17⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s12175 s12176

theorem s12177 : Chip ⟨true,1,0,17⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12169 : Ticket.Board ⟨true,1,0,17⟩ 2 1 :=
  board_join (by decide +kernel) s12170 s12173 s12174 s12177

theorem s4136 : Chip ⟨false,2,1,3⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4138 : Chip ⟨false,2,1,3⟩ 1 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4139 : Chip ⟨false,2,1,3⟩ 1 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4137 : Chip ⟨false,2,1,3⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s4138 s4139

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4141 : Chip ⟨false,2,1,3⟩ 1 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4142 : Chip ⟨false,2,1,3⟩ 1 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4140 : Chip ⟨false,2,1,3⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s4141 s4142

theorem s4143 : Chip ⟨false,2,1,3⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4135 : Ticket.Board ⟨false,2,1,3⟩ 1 0 :=
  board_join (by decide +kernel) s4136 s4137 s4140 s4143

theorem s13274 : Column true 1 0 1463 1479 :=
  table_pass (by decide +kernel)

theorem s14614 : Column true 2 1 495 511 :=
  table_pass (by decide +kernel)

theorem s4043 : Column false 2 0 687 707 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4797 : Chip ⟨false,3,1,4⟩ 1 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4798 : Chip ⟨false,3,1,4⟩ 1 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4796 : Chip ⟨false,3,1,4⟩ 1 0 1 2 [] :=
  chip_split (by decide +kernel) s4797 s4798

theorem s4800 : Chip ⟨false,3,1,4⟩ 1 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4801 : Chip ⟨false,3,1,4⟩ 1 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4799 : Chip ⟨false,3,1,4⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s4800 s4801

theorem s4802 : Chip ⟨false,3,1,4⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4803 : Chip ⟨false,3,1,4⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4795 : Ticket.Board ⟨false,3,1,4⟩ 1 0 :=
  board_join (by decide +kernel) s4796 s4799 s4802 s4803

theorem s13286 : Chip ⟨true,2,0,3⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13287 : Chip ⟨true,2,0,3⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13288 : Chip ⟨true,2,0,3⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13289 : Chip ⟨true,2,0,3⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13285 : Ticket.Board ⟨true,2,0,3⟩ 0 1 :=
  board_join (by decide +kernel) s13286 s13287 s13288 s13289

theorem s13226 : Column true 1 0 851 859 :=
  table_pass (by decide +kernel)

theorem s18309 : Column true 13 2 14 15 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16477 : Column true 6 1 29 31 :=
  table_pass (by decide +kernel)

theorem s13158 : Column true 1 0 433 437 :=
  table_pass (by decide +kernel)

theorem s18084 : Column true 11 3 124 138 :=
  table_pass (by decide +kernel)

theorem s19514 : Column true 29 8 35 49 :=
  table_pass (by decide +kernel)

theorem s18570 : Column true 15 0 29 53 :=
  table_pass (by decide +kernel)

theorem s3298 : Column false 1 0 461 466 :=
  table_pass (by decide +kernel)

theorem s19582 : Column true 31 7 31 42 :=
  table_pass (by decide +kernel)

theorem s16351 : Column true 5 2 205 214 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19672 : Column true 34 16 34 53 :=
  table_pass (by decide +kernel)

theorem s19687 : Column true 35 12 35 46 :=
  table_pass (by decide +kernel)

theorem s18285 : Column true 13 0 97 110 :=
  table_pass (by decide +kernel)

theorem s2484 : Chip ⟨false,1,0,26⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2485 : Chip ⟨false,1,0,26⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2486 : Chip ⟨false,1,0,26⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2487 : Chip ⟨false,1,0,26⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2483 : Ticket.Board ⟨false,1,0,26⟩ 0 1 :=
  board_join (by decide +kernel) s2484 s2485 s2486 s2487

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2444 : Chip ⟨false,1,0,23⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2445 : Chip ⟨false,1,0,23⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2446 : Chip ⟨false,1,0,23⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2447 : Chip ⟨false,1,0,23⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2443 : Ticket.Board ⟨false,1,0,23⟩ 0 0 :=
  board_join (by decide +kernel) s2444 s2445 s2446 s2447

theorem s18567 : Column true 14 7 75 93 :=
  table_pass (by decide +kernel)

theorem s19516 : Column true 29 9 29 40 :=
  table_pass (by decide +kernel)

theorem s13149 : Column true 1 0 399 403 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17755 : Column true 10 2 23 25 :=
  table_pass (by decide +kernel)

theorem s19132 : Column true 21 7 51 59 :=
  table_pass (by decide +kernel)

theorem s15717 : Ticket.Board ⟨true,5,0,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3320 : Column false 1 0 562 566 :=
  table_pass (by decide +kernel)

theorem s19457 : Column true 27 11 42 50 :=
  table_pass (by decide +kernel)

theorem s19450 : Column true 27 10 31 38 :=
  table_pass (by decide +kernel)

theorem s18023 : Column true 11 2 81 91 :=
  table_pass (by decide +kernel)

theorem s19373 : Column true 26 0 26 37 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18607 : Column true 15 2 27 30 :=
  table_pass (by decide +kernel)

theorem s13064 : Column true 1 0 211 213 :=
  table_pass (by decide +kernel)

theorem s13886 : Column true 2 0 131 133 :=
  table_pass (by decide +kernel)

theorem s18745 : Column true 16 7 41 51 :=
  table_pass (by decide +kernel)

theorem s19339 : Column true 25 4 53 63 :=
  table_pass (by decide +kernel)

theorem s19052 : Column true 20 3 35 43 :=
  table_pass (by decide +kernel)

theorem s19532 : Column true 29 13 51 59 :=
  table_pass (by decide +kernel)

theorem s3168 : Column false 1 0 163 165 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13126 : Column true 1 0 337 341 :=
  table_pass (by decide +kernel)

theorem s17790 : Column true 10 3 23 25 :=
  table_pass (by decide +kernel)

theorem s18277 : Column true 13 0 37 41 :=
  table_pass (by decide +kernel)

theorem s16643 : Column true 6 2 91 95 :=
  table_pass (by decide +kernel)

theorem s9425 : Column false 27 13 50 60 :=
  table_pass (by decide +kernel)

theorem s8960 : Column false 19 5 60 73 :=
  table_pass (by decide +kernel)

theorem s12540 : Ticket.Board ⟨true,1,0,41⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17924 : Column true 11 0 29 31 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8790 : Column false 17 5 60 70 :=
  table_pass (by decide +kernel)

theorem s2519 : Chip ⟨false,1,0,29⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2520 : Chip ⟨false,1,0,29⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2521 : Chip ⟨false,1,0,29⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2522 : Chip ⟨false,1,0,29⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2518 : Ticket.Board ⟨false,1,0,29⟩ 0 1 :=
  board_join (by decide +kernel) s2519 s2520 s2521 s2522

theorem s14721 : Column true 3 0 259 278 :=
  table_pass (by decide +kernel)

theorem s3744 : Chip ⟨false,2,0,17⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3745 : Chip ⟨false,2,0,17⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3746 : Chip ⟨false,2,0,17⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3747 : Chip ⟨false,2,0,17⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3743 : Ticket.Board ⟨false,2,0,17⟩ 2 0 :=
  board_join (by decide +kernel) s3744 s3745 s3746 s3747

theorem s9177 : Column false 22 10 59 75 :=
  table_pass (by decide +kernel)

theorem s18663 : Column true 15 5 34 37 :=
  table_pass (by decide +kernel)

theorem s8049 : Column false 11 3 110 121 :=
  table_pass (by decide +kernel)

theorem s5395 : Column false 3 1 73 74 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8529 : Column false 14 7 55 69 :=
  table_pass (by decide +kernel)

theorem s3199 : Column false 1 0 214 215 :=
  table_pass (by decide +kernel)

theorem s5496 : Column false 3 1 401 409 :=
  table_pass (by decide +kernel)

theorem s15440 : Column true 3 1 186 189 :=
  table_pass (by decide +kernel)

theorem s19181 : Column true 22 4 59 71 :=
  table_pass (by decide +kernel)

theorem s9484 : Column false 29 11 29 36 :=
  table_pass (by decide +kernel)

theorem s7682 : Column false 10 0 101 119 :=
  table_pass (by decide +kernel)

theorem s17361 : Column true 9 1 66 68 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8193 : Column false 12 5 19 21 :=
  table_pass (by decide +kernel)

theorem s7037 : Column false 7 2 141 150 :=
  table_pass (by decide +kernel)

theorem s7775 : Column false 10 2 89 99 :=
  table_pass (by decide +kernel)

theorem s3193 : Column false 1 0 205 206 :=
  table_pass (by decide +kernel)

theorem s2104 : Ticket.Board ⟨false,1,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8335 : Column false 13 4 66 74 :=
  table_pass (by decide +kernel)

theorem s9494 : Column false 29 14 29 34 :=
  table_pass (by decide +kernel)

theorem s6514 : Column false 6 1 99 107 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8166 : Column false 12 3 55 85 :=
  table_pass (by decide +kernel)

theorem s14497 : Column true 2 1 52 55 :=
  table_pass (by decide +kernel)

theorem s7803 : Column false 10 3 51 57 :=
  table_pass (by decide +kernel)

theorem s9248 : Column false 23 11 33 37 :=
  table_pass (by decide +kernel)

theorem s8158 : Column false 12 1 77 85 :=
  table_pass (by decide +kernel)

theorem s7022 : Column false 7 2 63 66 :=
  table_pass (by decide +kernel)

theorem s13905 : Column true 2 0 191 193 :=
  table_pass (by decide +kernel)

theorem s7405 : Column false 9 1 106 111 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7247 : Column false 8 1 85 93 :=
  table_pass (by decide +kernel)

theorem s15400 : Column true 3 1 112 114 :=
  table_pass (by decide +kernel)

theorem s19012 : Column true 19 7 26 29 :=
  table_pass (by decide +kernel)

theorem s19567 : Column true 30 15 30 59 :=
  table_pass (by decide +kernel)

theorem s18688 : Column true 15 7 26 28 :=
  table_pass (by decide +kernel)

theorem s12640 : Ticket.Board ⟨true,1,0,62⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s9235 : Column false 23 9 34 40 :=
  table_pass (by decide +kernel)

theorem s15118 : Ticket.Board ⟨true,3,1,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5451 : Column false 3 1 168 170 :=
  table_pass (by decide +kernel)

theorem s3790 : Ticket.Board ⟨false,2,0,23⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18720 : Column true 16 3 23 25 :=
  table_pass (by decide +kernel)

theorem s14630 : Ticket.Board ⟨true,3,0,5⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6186 : Ticket.Board ⟨false,5,2,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16637 : Column true 6 2 73 75 :=
  table_pass (by decide +kernel)

theorem s18778 : Column true 17 2 22 25 :=
  table_pass (by decide +kernel)

theorem s14412 : Ticket.Board ⟨true,2,1,31⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2165 : Ticket.Board ⟨false,1,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s19718 : Column true 37 2 37 42 :=
  table_pass (by decide +kernel)

theorem s17670 : Column true 10 0 43 47 :=
  table_pass (by decide +kernel)

theorem s19638 : Column true 33 9 33 49 :=
  table_pass (by decide +kernel)

theorem s3429 : Ticket.Board ⟨false,2,0,3⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17522 : Ticket.Board ⟨true,9,4,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2258 : Ticket.Board ⟨false,1,0,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16802 : Ticket.Board ⟨true,7,1,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5459 : Column false 3 1 190 196 :=
  table_pass (by decide +kernel)

theorem s16793 : Ticket.Board ⟨true,7,1,8⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9551 : Column false 31 10 45 53 :=
  table_pass (by decide +kernel)

theorem s9662 : Column false 36 5 36 44 :=
  table_pass (by decide +kernel)

theorem s19725 : Column true 37 9 37 44 :=
  table_pass (by decide +kernel)

theorem s16931 : Ticket.Board ⟨true,7,2,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6408 : Ticket.Board ⟨false,6,1,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8682 : Column false 16 3 23 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8869 : Column false 18 5 21 23 :=
  table_pass (by decide +kernel)

theorem s2730 : Ticket.Board ⟨false,1,0,55⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5106 : Ticket.Board ⟨false,3,1,16⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17814 : Ticket.Board ⟨true,10,4,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5947 : Ticket.Board ⟨false,5,1,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5129 : Ticket.Board ⟨false,3,1,20⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2761 : Ticket.Board ⟨false,1,0,61⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5442 : Column false 3 1 145 146 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12785 : Ticket.Board ⟨true,1,0,89⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4377 : Ticket.Board ⟨false,2,1,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4470 : Ticket.Board ⟨false,2,1,33⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3834 : Ticket.Board ⟨false,2,0,37⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12416 : Ticket.Board ⟨true,1,0,30⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17378 : Ticket.Board ⟨true,9,2,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17241 : Ticket.Board ⟨true,8,3,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5172 : Ticket.Board ⟨false,3,1,25⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13890 : Column true 2 0 141 143 :=
  table_pass (by decide +kernel)

theorem s18451 : Column true 14 0 14 17 :=
  table_pass (by decide +kernel)

theorem s7068 : Ticket.Board ⟨false,7,3,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5145 : Ticket.Board ⟨false,3,1,22⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17318 : Ticket.Board ⟨true,9,1,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16304 : Column true 5 2 41 42 :=
  table_pass (by decide +kernel)

theorem s15987 : Ticket.Board ⟨true,5,1,22⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2859 : Ticket.Board ⟨false,1,0,79⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12962 : Ticket.Board ⟨true,1,0,130⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2938 : Ticket.Board ⟨false,1,0,94⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5620 : Ticket.Board ⟨false,4,1,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2895 : Ticket.Board ⟨false,1,0,85⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15702 : Ticket.Board ⟨true,5,0,6⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18558 : Column true 14 7 23 25 :=
  table_pass (by decide +kernel)

theorem s4522 : Ticket.Board ⟨false,2,1,45⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16437 : Ticket.Board ⟨true,6,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15200 : Ticket.Board ⟨true,3,1,32⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s18421 : Ticket.Board ⟨true,13,6,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2547 : Ticket.Board ⟨false,1,0,30⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14537 : Ticket.Board ⟨true,2,1,69⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8168 : Column false 12 3 119 129 :=
  table_pass (by decide +kernel)

theorem s4526 : Ticket.Board ⟨false,2,1,49⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7788 : Ticket.Board ⟨false,10,3,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16717 : Ticket.Board ⟨true,7,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6956 : Ticket.Board ⟨false,7,2,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15328 : Ticket.Board ⟨true,3,1,50⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12472 : Ticket.Board ⟨true,1,0,34⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2997 : Ticket.Board ⟨false,1,0,107⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8069 : Column false 11 4 23 25 :=
  table_pass (by decide +kernel)

theorem s17452 : Ticket.Board ⟨true,9,2,18⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3920 : Ticket.Board ⟨false,2,0,65⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17811 : Ticket.Board ⟨true,10,4,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16280 : Ticket.Board ⟨true,5,2,31⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3066 : Ticket.Board ⟨false,1,0,119⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14403 : Ticket.Board ⟨true,2,1,27⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7355 : Ticket.Board ⟨false,9,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3942 : Ticket.Board ⟨false,2,0,71⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17655 : Ticket.Board ⟨true,10,0,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5232 : Ticket.Board ⟨false,3,1,34⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17581 : Ticket.Board ⟨true,9,4,18⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8177 : Ticket.Board ⟨false,12,5,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12506 : Ticket.Board ⟨true,1,0,37⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7472 : Ticket.Board ⟨false,9,2,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15778 : Ticket.Board ⟨true,5,0,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5381 : Ticket.Board ⟨false,3,1,57⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7092 : Ticket.Board ⟨false,7,3,16⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7354 : Ticket.Board ⟨false,9,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2256 : Ticket.Board ⟨false,1,0,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8309 : Ticket.Board ⟨false,13,4,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16960 : Ticket.Board ⟨true,7,2,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5615 : Ticket.Board ⟨false,4,1,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8345 : Ticket.Board ⟨false,13,5,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6952 : Ticket.Board ⟨false,7,2,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8763 : Column false 17 3 88 91 :=
  table_pass (by decide +kernel)

theorem s7827 : Ticket.Board ⟨false,10,4,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13759 : Ticket.Board ⟨true,2,0,47⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7893 : Column false 10 5 153 157 :=
  table_pass (by decide +kernel)

theorem s13770 : Ticket.Board ⟨true,2,0,53⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7126 : Ticket.Board ⟨false,7,3,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5670 : Ticket.Board ⟨false,4,1,35⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2552 : Ticket.Board ⟨false,1,0,30⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13849 : Ticket.Board ⟨true,2,0,73⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7418 : Ticket.Board ⟨false,9,2,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7874 : Ticket.Board ⟨false,10,5,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6367 : Ticket.Board ⟨false,6,0,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12974 : Ticket.Board ⟨true,1,0,131⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5825 : Ticket.Board ⟨false,5,0,26⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2781 : Column false 1 0 63 65 :=
  table_pass (by decide +kernel)

theorem s5226 : Column false 3 1 33 34 :=
  table_pass (by decide +kernel)

theorem s6992 : Column false 7 2 24 26 :=
  table_pass (by decide +kernel)

theorem s9258 : Column false 24 2 24 65 :=
  table_pass (by decide +kernel)

theorem s9748 : Column false 40 12 40 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9827 : Column false 44 5 44 36 :=
  table_pass (by decide +kernel)

theorem s12787 : Column true 1 0 90 91 :=
  table_pass (by decide +kernel)

theorem s15268 : Column true 3 1 42 44 :=
  table_pass (by decide +kernel)

theorem s17092 : Column true 7 3 18 20 :=
  table_pass (by decide +kernel)

theorem s19304 : Column true 24 6 24 66 :=
  table_pass (by decide +kernel)

theorem s19792 : Column true 40 16 40 45 :=
  table_pass (by decide +kernel)

theorem s19869 : Column true 44 7 44 37 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
