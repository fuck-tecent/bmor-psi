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
theorem s11282 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11283 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11281 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s11282 s11283

theorem s11285 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11286 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11284 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s11285 s11286

theorem s11280 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s11281 s11284

theorem s11289 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11290 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11288 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s11289 s11290

theorem s11291 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11287 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [true] :=
  chip_split (by decide +kernel) s11288 s11291

theorem s11279 : Chip ⟨true,1,0,3⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s11280 s11287

theorem s11295 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11296 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11294 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s11295 s11296

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11298 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11299 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11297 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s11298 s11299

theorem s11293 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [false] :=
  chip_split (by decide +kernel) s11294 s11297

theorem s11302 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11303 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11301 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s11302 s11303

theorem s11304 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11300 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [true] :=
  chip_split (by decide +kernel) s11301 s11304

theorem s11292 : Chip ⟨true,1,0,3⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s11293 s11300

theorem s11305 : Chip ⟨true,1,0,3⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11306 : Chip ⟨true,1,0,3⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11278 : Ticket.Board ⟨true,1,0,3⟩ 0 2 :=
  board_join (by decide +kernel) s11279 s11292 s11305 s11306

theorem s4110 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4111 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4109 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s4110 s4111

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4113 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4114 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4112 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s4113 s4114

theorem s4108 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s4109 s4112

theorem s4117 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4118 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4116 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s4117 s4118

theorem s4119 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4115 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [true] :=
  chip_split (by decide +kernel) s4116 s4119

theorem s4107 : Chip ⟨false,2,1,3⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s4108 s4115

theorem s4123 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4124 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4122 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s4123 s4124

theorem s4126 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4127 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4125 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s4126 s4127

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4121 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [false] :=
  chip_split (by decide +kernel) s4122 s4125

theorem s4130 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4131 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4129 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s4130 s4131

theorem s4132 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s4128 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [true] :=
  chip_split (by decide +kernel) s4129 s4132

theorem s4120 : Chip ⟨false,2,1,3⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s4121 s4128

theorem s4133 : Chip ⟨false,2,1,3⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4134 : Chip ⟨false,2,1,3⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4106 : Ticket.Board ⟨false,2,1,3⟩ 0 2 :=
  board_join (by decide +kernel) s4107 s4120 s4133 s4134

theorem s12110 : Chip ⟨true,1,0,14⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12112 : Chip ⟨true,1,0,14⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12113 : Chip ⟨true,1,0,14⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12111 : Chip ⟨true,1,0,14⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s12112 s12113

theorem s12115 : Chip ⟨true,1,0,14⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12116 : Chip ⟨true,1,0,14⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12114 : Chip ⟨true,1,0,14⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s12115 s12116

theorem s12117 : Chip ⟨true,1,0,14⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12109 : Ticket.Board ⟨true,1,0,14⟩ 2 2 :=
  board_join (by decide +kernel) s12110 s12111 s12114 s12117

theorem s12180 : Chip ⟨true,1,0,17⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12181 : Chip ⟨true,1,0,17⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12179 : Chip ⟨true,1,0,17⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s12180 s12181

theorem s12182 : Chip ⟨true,1,0,17⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12184 : Chip ⟨true,1,0,17⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12185 : Chip ⟨true,1,0,17⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12183 : Chip ⟨true,1,0,17⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s12184 s12185

theorem s12186 : Chip ⟨true,1,0,17⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12178 : Ticket.Board ⟨true,1,0,17⟩ 2 2 :=
  board_join (by decide +kernel) s12179 s12182 s12183 s12186

theorem s4145 : Chip ⟨false,2,1,3⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4147 : Chip ⟨false,2,1,3⟩ 1 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4148 : Chip ⟨false,2,1,3⟩ 1 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4146 : Chip ⟨false,2,1,3⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s4147 s4148

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4150 : Chip ⟨false,2,1,3⟩ 1 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4151 : Chip ⟨false,2,1,3⟩ 1 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4149 : Chip ⟨false,2,1,3⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s4150 s4151

theorem s4152 : Chip ⟨false,2,1,3⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4144 : Ticket.Board ⟨false,2,1,3⟩ 1 1 :=
  board_join (by decide +kernel) s4145 s4146 s4149 s4152

theorem s13248 : Column true 1 0 1093 1105 :=
  table_pass (by decide +kernel)

theorem s11672 : Chip ⟨true,1,0,6⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11673 : Chip ⟨true,1,0,6⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11674 : Chip ⟨true,1,0,6⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11675 : Chip ⟨true,1,0,6⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11671 : Ticket.Board ⟨true,1,0,6⟩ 0 2 :=
  board_join (by decide +kernel) s11672 s11673 s11674 s11675

theorem s4271 : Chip ⟨false,2,1,7⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4272 : Chip ⟨false,2,1,7⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4270 : Chip ⟨false,2,1,7⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s4271 s4272

theorem s4274 : Chip ⟨false,2,1,7⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4275 : Chip ⟨false,2,1,7⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4273 : Chip ⟨false,2,1,7⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s4274 s4275

theorem s4276 : Chip ⟨false,2,1,7⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4277 : Chip ⟨false,2,1,7⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4269 : Ticket.Board ⟨false,2,1,7⟩ 0 2 :=
  board_join (by decide +kernel) s4270 s4273 s4276 s4277

theorem s4806 : Chip ⟨false,3,1,4⟩ 1 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4807 : Chip ⟨false,3,1,4⟩ 1 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4805 : Chip ⟨false,3,1,4⟩ 1 1 1 2 [] :=
  chip_split (by decide +kernel) s4806 s4807

theorem s4809 : Chip ⟨false,3,1,4⟩ 1 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4810 : Chip ⟨false,3,1,4⟩ 1 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4808 : Chip ⟨false,3,1,4⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s4809 s4810

theorem s4811 : Chip ⟨false,3,1,4⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4812 : Chip ⟨false,3,1,4⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4804 : Ticket.Board ⟨false,3,1,4⟩ 1 1 :=
  board_join (by decide +kernel) s4805 s4808 s4811 s4812

theorem s13291 : Chip ⟨true,2,0,3⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13292 : Chip ⟨true,2,0,3⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13293 : Chip ⟨true,2,0,3⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13294 : Chip ⟨true,2,0,3⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13290 : Ticket.Board ⟨true,2,0,3⟩ 0 2 :=
  board_join (by decide +kernel) s13291 s13292 s13293 s13294

theorem s4031 : Column false 2 0 467 483 :=
  table_pass (by decide +kernel)

theorem s4028 : Column false 2 0 429 443 :=
  table_pass (by decide +kernel)

theorem s13030 : Column true 1 0 155 157 :=
  table_pass (by decide +kernel)

theorem s13940 : Column true 2 0 413 421 :=
  table_pass (by decide +kernel)

theorem s15371 : Column true 3 1 69 70 :=
  table_pass (by decide +kernel)

theorem s19121 : Column true 21 6 21 38 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12458 : Chip ⟨true,1,0,34⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12459 : Chip ⟨true,1,0,34⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12460 : Chip ⟨true,1,0,34⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12461 : Chip ⟨true,1,0,34⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12457 : Ticket.Board ⟨true,1,0,34⟩ 0 0 :=
  board_join (by decide +kernel) s12458 s12459 s12460 s12461

theorem s16099 : Column true 5 1 223 234 :=
  table_pass (by decide +kernel)

theorem s15493 : Column true 3 1 480 490 :=
  table_pass (by decide +kernel)

theorem s13176 : Column true 1 0 509 514 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18081 : Column true 11 3 88 101 :=
  table_pass (by decide +kernel)

theorem s18446 : Column true 13 6 74 83 :=
  table_pass (by decide +kernel)

theorem s17370 : Column true 9 1 107 115 :=
  table_pass (by decide +kernel)

theorem s2479 : Chip ⟨false,1,0,26⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2480 : Chip ⟨false,1,0,26⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2481 : Chip ⟨false,1,0,26⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2482 : Chip ⟨false,1,0,26⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2478 : Ticket.Board ⟨false,1,0,26⟩ 0 0 :=
  board_join (by decide +kernel) s2479 s2480 s2481 s2482

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16379 : Column true 6 0 55 73 :=
  table_pass (by decide +kernel)

theorem s17983 : Column true 11 1 74 84 :=
  table_pass (by decide +kernel)

theorem s19179 : Column true 22 4 35 45 :=
  table_pass (by decide +kernel)

theorem s19609 : Column true 32 5 32 49 :=
  table_pass (by decide +kernel)

theorem s17157 : Column true 7 3 121 129 :=
  table_pass (by decide +kernel)

theorem s4878 : Chip ⟨false,3,1,5⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4879 : Chip ⟨false,3,1,5⟩ 1 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4880 : Chip ⟨false,3,1,5⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4881 : Chip ⟨false,3,1,5⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4877 : Ticket.Board ⟨false,3,1,5⟩ 1 0 :=
  board_join (by decide +kernel) s4878 s4879 s4880 s4881

theorem s15057 : Ticket.Board ⟨true,3,1,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19053 : Column true 20 3 43 59 :=
  table_pass (by decide +kernel)

theorem s18869 : Column true 17 8 58 70 :=
  table_pass (by decide +kernel)

theorem s17977 : Column true 11 1 44 48 :=
  table_pass (by decide +kernel)

theorem s19538 : Column true 30 1 30 41 :=
  table_pass (by decide +kernel)

theorem s5386 : Column false 3 1 61 62 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17021 : Column true 7 2 141 150 :=
  table_pass (by decide +kernel)

theorem s12508 : Ticket.Board ⟨true,1,0,37⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18865 : Column true 17 8 34 39 :=
  table_pass (by decide +kernel)

theorem s16378 : Column true 6 0 41 55 :=
  table_pass (by decide +kernel)

theorem s19311 : Column true 24 9 24 53 :=
  table_pass (by decide +kernel)

theorem s18484 : Column true 14 2 49 57 :=
  table_pass (by decide +kernel)

theorem s5503 : Column false 3 1 469 481 :=
  table_pass (by decide +kernel)

theorem s13073 : Column true 1 0 223 226 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18887 : Column true 18 2 27 31 :=
  table_pass (by decide +kernel)

theorem s17760 : Column true 10 2 35 39 :=
  table_pass (by decide +kernel)

theorem s7253 : Column false 8 1 167 187 :=
  table_pass (by decide +kernel)

theorem s15844 : Column true 5 0 101 106 :=
  table_pass (by decide +kernel)

theorem s18270 : Column true 13 0 19 21 :=
  table_pass (by decide +kernel)

theorem s18833 : Column true 17 6 19 23 :=
  table_pass (by decide +kernel)

theorem s12566 : Ticket.Board ⟨true,1,0,46⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18751 : Column true 17 0 17 22 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18272 : Column true 13 0 22 23 :=
  table_pass (by decide +kernel)

theorem s2514 : Chip ⟨false,1,0,29⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2515 : Chip ⟨false,1,0,29⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2516 : Chip ⟨false,1,0,29⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2517 : Chip ⟨false,1,0,29⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2513 : Ticket.Board ⟨false,1,0,29⟩ 0 0 :=
  board_join (by decide +kernel) s2514 s2515 s2516 s2517

theorem s16079 : Column true 5 1 99 102 :=
  table_pass (by decide +kernel)

theorem s3749 : Chip ⟨false,2,0,17⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3750 : Chip ⟨false,2,0,17⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3751 : Chip ⟨false,2,0,17⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3752 : Chip ⟨false,2,0,17⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3748 : Ticket.Board ⟨false,2,0,17⟩ 2 1 :=
  board_join (by decide +kernel) s3749 s3750 s3751 s3752

theorem s5502 : Column false 3 1 460 469 :=
  table_pass (by decide +kernel)

theorem s17595 : Column true 9 4 31 33 :=
  table_pass (by decide +kernel)

theorem s5871 : Column false 5 0 282 302 :=
  table_pass (by decide +kernel)

theorem s18170 : Column true 11 5 52 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2564 : Chip ⟨false,1,0,31⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2565 : Chip ⟨false,1,0,31⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2566 : Chip ⟨false,1,0,31⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2567 : Chip ⟨false,1,0,31⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2563 : Ticket.Board ⟨false,1,0,31⟩ 2 0 :=
  board_join (by decide +kernel) s2564 s2565 s2566 s2567

theorem s19658 : Column true 34 2 34 46 :=
  table_pass (by decide +kernel)

theorem s19341 : Column true 25 6 25 29 :=
  table_pass (by decide +kernel)

theorem s15443 : Column true 3 1 197 200 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18708 : Column true 16 1 16 19 :=
  table_pass (by decide +kernel)

theorem s16677 : Column true 6 3 17 19 :=
  table_pass (by decide +kernel)

theorem s18076 : Column true 11 3 58 62 :=
  table_pass (by decide +kernel)

theorem s7372 : Column false 9 1 22 23 :=
  table_pass (by decide +kernel)

theorem s3992 : Column false 2 0 173 179 :=
  table_pass (by decide +kernel)

theorem s8773 : Column false 17 4 39 45 :=
  table_pass (by decide +kernel)

theorem s19659 : Column true 34 3 34 46 :=
  table_pass (by decide +kernel)

theorem s4593 : Column false 2 1 103 105 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2105 : Ticket.Board ⟨false,1,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6667 : Column false 6 2 111 119 :=
  table_pass (by decide +kernel)

theorem s18206 : Column true 12 1 51 55 :=
  table_pass (by decide +kernel)

theorem s8498 : Column false 14 5 35 43 :=
  table_pass (by decide +kernel)

theorem s6347 : Column false 5 2 158 165 :=
  table_pass (by decide +kernel)

theorem s3200 : Column false 1 0 215 217 :=
  table_pass (by decide +kernel)

theorem s5876 : Ticket.Board ⟨false,5,1,6⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6075 : Column false 5 1 67 70 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3977 : Column false 2 0 127 129 :=
  table_pass (by decide +kernel)

theorem s17487 : Column true 9 2 67 70 :=
  table_pass (by decide +kernel)

theorem s12852 : Column true 1 0 104 106 :=
  table_pass (by decide +kernel)

theorem s5506 : Column false 3 1 505 513 :=
  table_pass (by decide +kernel)

theorem s4428 : Ticket.Board ⟨false,2,1,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14728 : Column true 3 0 398 418 :=
  table_pass (by decide +kernel)

theorem s13788 : Column true 2 0 56 59 :=
  table_pass (by decide +kernel)

theorem s18505 : Column true 14 4 25 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5857 : Column false 5 0 111 119 :=
  table_pass (by decide +kernel)

theorem s12645 : Ticket.Board ⟨true,1,0,62⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8119 : Column false 11 5 30 34 :=
  table_pass (by decide +kernel)

theorem s13134 : Column true 1 0 359 362 :=
  table_pass (by decide +kernel)

theorem s16321 : Column true 5 2 69 70 :=
  table_pass (by decide +kernel)

theorem s5846 : Column false 5 0 62 67 :=
  table_pass (by decide +kernel)

theorem s6899 : Column false 7 1 84 89 :=
  table_pass (by decide +kernel)

theorem s6772 : Column false 7 0 39 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2909 : Column false 1 0 87 89 :=
  table_pass (by decide +kernel)

theorem s12625 : Ticket.Board ⟨true,1,0,59⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14733 : Column true 3 0 494 512 :=
  table_pass (by decide +kernel)

theorem s5452 : Column false 3 1 170 173 :=
  table_pass (by decide +kernel)

theorem s4278 : Ticket.Board ⟨false,2,1,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8896 : Column false 18 8 35 39 :=
  table_pass (by decide +kernel)

theorem s17927 : Column true 11 0 35 37 :=
  table_pass (by decide +kernel)

theorem s9542 : Column false 31 6 42 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3430 : Ticket.Board ⟨false,2,0,3⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17523 : Ticket.Board ⟨true,9,4,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2259 : Ticket.Board ⟨false,1,0,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16803 : Ticket.Board ⟨true,7,1,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6513 : Column false 6 1 95 99 :=
  table_pass (by decide +kernel)

theorem s16794 : Ticket.Board ⟨true,7,1,8⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3027 : Column false 1 0 111 113 :=
  table_pass (by decide +kernel)

theorem s13033 : Column true 1 0 159 161 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16690 : Column true 6 3 235 258 :=
  table_pass (by decide +kernel)

theorem s16929 : Ticket.Board ⟨true,7,2,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6406 : Ticket.Board ⟨false,6,1,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13745 : Ticket.Board ⟨true,2,0,43⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3806 : Ticket.Board ⟨false,2,0,31⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5746 : Ticket.Board ⟨false,5,0,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7823 : Column false 10 4 12 15 :=
  table_pass (by decide +kernel)

theorem s8273 : Column false 13 2 29 30 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2758 : Ticket.Board ⟨false,1,0,59⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14456 : Ticket.Board ⟨true,2,1,43⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6656 : Column false 6 2 71 73 :=
  table_pass (by decide +kernel)

theorem s17807 : Ticket.Board ⟨true,10,4,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8004 : Column false 11 3 11 13 :=
  table_pass (by decide +kernel)

theorem s2388 : Ticket.Board ⟨false,1,0,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14657 : Ticket.Board ⟨true,3,0,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2843 : Ticket.Board ⟨false,1,0,74⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17249 : Ticket.Board ⟨true,8,3,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16704 : Ticket.Board ⟨true,7,0,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15063 : Ticket.Board ⟨true,3,1,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15979 : Ticket.Board ⟨true,5,1,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7076 : Ticket.Board ⟨false,7,3,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14368 : Ticket.Board ⟨true,2,1,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14653 : Ticket.Board ⟨true,3,0,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5146 : Ticket.Board ⟨false,3,1,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17320 : Ticket.Board ⟨true,9,1,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15265 : Ticket.Board ⟨true,3,1,41⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15217 : Ticket.Board ⟨true,3,1,36⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2863 : Ticket.Board ⟨false,1,0,79⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15105 : Ticket.Board ⟨true,3,1,20⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2939 : Ticket.Board ⟨false,1,0,94⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12991 : Ticket.Board ⟨true,1,0,134⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17073 : Ticket.Board ⟨true,7,3,16⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17323 : Ticket.Board ⟨true,9,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16309 : Column true 5 2 47 49 :=
  table_pass (by decide +kernel)

theorem s16876 : Column true 7 1 37 38 :=
  table_pass (by decide +kernel)

theorem s17066 : Ticket.Board ⟨true,7,3,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5196 : Ticket.Board ⟨false,3,1,29⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6800 : Ticket.Board ⟨false,7,1,8⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2548 : Ticket.Board ⟨false,1,0,30⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14538 : Ticket.Board ⟨true,2,1,69⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18858 : Column true 17 7 91 94 :=
  table_pass (by decide +kernel)

theorem s2955 : Ticket.Board ⟨false,1,0,97⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6245 : Ticket.Board ⟨false,5,2,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16231 : Ticket.Board ⟨true,5,2,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5965 : Ticket.Board ⟨false,5,1,16⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6684 : Ticket.Board ⟨false,6,3,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17737 : Ticket.Board ⟨true,10,2,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3003 : Ticket.Board ⟨false,1,0,107⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16829 : Ticket.Board ⟨true,7,1,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5634 : Ticket.Board ⟨false,4,1,27⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6435 : Ticket.Board ⟨false,6,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3046 : Ticket.Board ⟨false,1,0,115⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7982 : Column false 11 2 23 25 :=
  table_pass (by decide +kernel)

theorem s6602 : Ticket.Board ⟨false,6,2,23⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7340 : Ticket.Board ⟨false,9,1,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5219 : Ticket.Board ⟨false,3,1,32⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14655 : Ticket.Board ⟨true,3,0,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7209 : Ticket.Board ⟨false,8,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8394 : Ticket.Board ⟨false,13,6,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5932 : Ticket.Board ⟨false,5,1,8⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5338 : Ticket.Board ⟨false,3,1,49⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8172 : Ticket.Board ⟨false,12,5,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5301 : Ticket.Board ⟨false,3,1,45⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7261 : Ticket.Board ⟨false,8,3,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6637 : Ticket.Board ⟨false,6,2,29⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18055 : Ticket.Board ⟨true,11,3,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18329 : Column true 13 2 117 119 :=
  table_pass (by decide +kernel)

theorem s13715 : Ticket.Board ⟨true,2,0,35⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7133 : Ticket.Board ⟨false,7,3,25⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15788 : Ticket.Board ⟨true,5,0,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6982 : Ticket.Board ⟨false,7,2,23⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15282 : Ticket.Board ⟨true,3,1,45⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14685 : Ticket.Board ⟨true,3,0,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7135 : Ticket.Board ⟨false,7,3,25⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16402 : Ticket.Board ⟨true,6,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6031 : Ticket.Board ⟨false,5,1,28⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16021 : Ticket.Board ⟨true,5,1,28⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16251 : Ticket.Board ⟨true,5,2,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8020 : Ticket.Board ⟨false,11,3,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12716 : Ticket.Board ⟨true,1,0,77⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2551 : Ticket.Board ⟨false,1,0,30⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13848 : Ticket.Board ⟨true,2,0,73⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7417 : Ticket.Board ⟨false,9,2,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7873 : Ticket.Board ⟨false,10,5,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4721 : Ticket.Board ⟨false,3,0,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12973 : Ticket.Board ⟨true,1,0,131⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5824 : Ticket.Board ⟨false,5,0,26⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2760 : Column false 1 0 60 61 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5215 : Column false 3 1 31 32 :=
  table_pass (by decide +kernel)

theorem s6959 : Column false 7 2 16 17 :=
  table_pass (by decide +kernel)

theorem s9253 : Column false 24 0 24 64 :=
  table_pass (by decide +kernel)

theorem s9747 : Column false 40 11 40 42 :=
  table_pass (by decide +kernel)

theorem s9826 : Column false 44 4 44 36 :=
  table_pass (by decide +kernel)

theorem s12755 : Column true 1 0 84 85 :=
  table_pass (by decide +kernel)

theorem s15247 : Column true 3 1 39 40 :=
  table_pass (by decide +kernel)

theorem s17071 : Column true 7 3 15 16 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19298 : Column true 24 4 24 65 :=
  table_pass (by decide +kernel)

theorem s19790 : Column true 40 14 40 44 :=
  table_pass (by decide +kernel)

theorem s19868 : Column true 44 6 44 36 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
