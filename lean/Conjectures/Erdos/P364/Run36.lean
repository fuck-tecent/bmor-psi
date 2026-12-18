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
theorem s11224 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11225 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11223 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s11224 s11225

theorem s11227 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11228 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11226 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s11227 s11228

theorem s11222 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s11223 s11226

theorem s11231 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11232 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11230 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s11231 s11232

theorem s11233 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11229 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [true] :=
  chip_split (by decide +kernel) s11230 s11233

theorem s11221 : Chip ⟨true,1,0,3⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s11222 s11229

theorem s11237 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11238 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11236 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s11237 s11238

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11240 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11241 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11239 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s11240 s11241

theorem s11235 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [false] :=
  chip_split (by decide +kernel) s11236 s11239

theorem s11244 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11245 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11243 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s11244 s11245

theorem s11246 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11242 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [true] :=
  chip_split (by decide +kernel) s11243 s11246

theorem s11234 : Chip ⟨true,1,0,3⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s11235 s11242

theorem s11247 : Chip ⟨true,1,0,3⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11248 : Chip ⟨true,1,0,3⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11220 : Ticket.Board ⟨true,1,0,3⟩ 0 0 :=
  board_join (by decide +kernel) s11221 s11234 s11247 s11248

theorem s4052 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4053 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4051 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s4052 s4053

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4055 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4056 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4054 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s4055 s4056

theorem s4050 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s4051 s4054

theorem s4059 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4060 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4058 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s4059 s4060

theorem s4061 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4057 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [true] :=
  chip_split (by decide +kernel) s4058 s4061

theorem s4049 : Chip ⟨false,2,1,3⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s4050 s4057

theorem s4065 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4066 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4064 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s4065 s4066

theorem s4068 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4069 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4067 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s4068 s4069

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4063 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [false] :=
  chip_split (by decide +kernel) s4064 s4067

theorem s4072 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4073 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4071 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s4072 s4073

theorem s4074 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s4070 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [true] :=
  chip_split (by decide +kernel) s4071 s4074

theorem s4062 : Chip ⟨false,2,1,3⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s4063 s4070

theorem s4075 : Chip ⟨false,2,1,3⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4076 : Chip ⟨false,2,1,3⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4048 : Ticket.Board ⟨false,2,1,3⟩ 0 0 :=
  board_join (by decide +kernel) s4049 s4062 s4075 s4076

theorem s12092 : Chip ⟨true,1,0,14⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12094 : Chip ⟨true,1,0,14⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12095 : Chip ⟨true,1,0,14⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12093 : Chip ⟨true,1,0,14⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s12094 s12095

theorem s12097 : Chip ⟨true,1,0,14⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12098 : Chip ⟨true,1,0,14⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12096 : Chip ⟨true,1,0,14⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s12097 s12098

theorem s12099 : Chip ⟨true,1,0,14⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12091 : Ticket.Board ⟨true,1,0,14⟩ 2 0 :=
  board_join (by decide +kernel) s12092 s12093 s12096 s12099

theorem s12162 : Chip ⟨true,1,0,17⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12163 : Chip ⟨true,1,0,17⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12161 : Chip ⟨true,1,0,17⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s12162 s12163

theorem s12164 : Chip ⟨true,1,0,17⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12166 : Chip ⟨true,1,0,17⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12167 : Chip ⟨true,1,0,17⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12165 : Chip ⟨true,1,0,17⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s12166 s12167

theorem s12168 : Chip ⟨true,1,0,17⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12160 : Ticket.Board ⟨true,1,0,17⟩ 2 0 :=
  board_join (by decide +kernel) s12161 s12164 s12165 s12168

theorem s1698 : Chip ⟨false,1,0,5⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1700 : Chip ⟨false,1,0,5⟩ 1 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1701 : Chip ⟨false,1,0,5⟩ 1 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1699 : Chip ⟨false,1,0,5⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s1700 s1701

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1703 : Chip ⟨false,1,0,5⟩ 1 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1704 : Chip ⟨false,1,0,5⟩ 1 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1702 : Chip ⟨false,1,0,5⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s1703 s1704

theorem s1705 : Chip ⟨false,1,0,5⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1697 : Ticket.Board ⟨false,1,0,5⟩ 1 2 :=
  board_join (by decide +kernel) s1698 s1699 s1702 s1705

theorem s13960 : Column true 2 0 731 751 :=
  table_pass (by decide +kernel)

theorem s2196 : Chip ⟨false,1,0,14⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2197 : Chip ⟨false,1,0,14⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2195 : Chip ⟨false,1,0,14⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s2196 s2197

theorem s2198 : Chip ⟨false,1,0,14⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2200 : Chip ⟨false,1,0,14⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2201 : Chip ⟨false,1,0,14⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2199 : Chip ⟨false,1,0,14⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s2200 s2201

theorem s2202 : Chip ⟨false,1,0,14⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2194 : Ticket.Board ⟨false,1,0,14⟩ 0 0 :=
  board_join (by decide +kernel) s2195 s2198 s2199 s2202

theorem s3392 : Column false 1 0 1245 1259 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14611 : Column true 2 1 449 465 :=
  table_pass (by decide +kernel)

theorem s13281 : Chip ⟨true,2,0,3⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13282 : Chip ⟨true,2,0,3⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13283 : Chip ⟨true,2,0,3⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13284 : Chip ⟨true,2,0,3⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13280 : Ticket.Board ⟨true,2,0,3⟩ 0 0 :=
  board_join (by decide +kernel) s13281 s13282 s13283 s13284

theorem s13945 : Column true 2 0 467 481 :=
  table_pass (by decide +kernel)

theorem s11888 : Chip ⟨true,1,0,10⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11889 : Chip ⟨true,1,0,10⟩ 1 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11890 : Chip ⟨true,1,0,10⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11891 : Chip ⟨true,1,0,10⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11887 : Ticket.Board ⟨true,1,0,10⟩ 1 2 :=
  board_join (by decide +kernel) s11888 s11889 s11890 s11891

theorem s16194 : Column true 5 2 11 13 :=
  table_pass (by decide +kernel)

theorem s14602 : Column true 2 1 339 349 :=
  table_pass (by decide +kernel)

theorem s14597 : Column true 2 1 289 297 :=
  table_pass (by decide +kernel)

theorem s17461 : Column true 9 2 21 22 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19248 : Column true 23 5 54 66 :=
  table_pass (by decide +kernel)

theorem s4634 : Column false 2 1 287 297 :=
  table_pass (by decide +kernel)

theorem s17966 : Column true 11 1 21 22 :=
  table_pass (by decide +kernel)

theorem s16349 : Column true 5 2 186 198 :=
  table_pass (by decide +kernel)

theorem s15369 : Column true 3 1 66 68 :=
  table_pass (by decide +kernel)

theorem s19506 : Column true 29 5 42 54 :=
  table_pass (by decide +kernel)

theorem s13916 : Column true 2 0 227 231 :=
  table_pass (by decide +kernel)

theorem s13096 : Column true 1 0 271 274 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19041 : Column true 19 9 64 76 :=
  table_pass (by decide +kernel)

theorem s17014 : Column true 7 2 93 99 :=
  table_pass (by decide +kernel)

theorem s19163 : Column true 22 0 31 41 :=
  table_pass (by decide +kernel)

theorem s14709 : Column true 3 0 74 83 :=
  table_pass (by decide +kernel)

theorem s13164 : Column true 1 0 457 461 :=
  table_pass (by decide +kernel)

theorem s19639 : Column true 33 10 33 39 :=
  table_pass (by decide +kernel)

theorem s13900 : Column true 2 0 173 179 :=
  table_pass (by decide +kernel)

theorem s16088 : Column true 5 1 142 148 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13112 : Column true 1 0 307 310 :=
  table_pass (by decide +kernel)

theorem s16352 : Column true 5 2 214 223 :=
  table_pass (by decide +kernel)

theorem s4632 : Column false 2 1 271 279 :=
  table_pass (by decide +kernel)

theorem s18640 : Column true 15 4 30 33 :=
  table_pass (by decide +kernel)

theorem s16782 : Column true 7 0 110 118 :=
  table_pass (by decide +kernel)

theorem s12509 : Ticket.Board ⟨true,1,0,37⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5372 : Column false 3 1 54 56 :=
  table_pass (by decide +kernel)

theorem s13118 : Column true 1 0 319 322 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17843 : Column true 10 4 29 33 :=
  table_pass (by decide +kernel)

theorem s19064 : Column true 20 7 37 45 :=
  table_pass (by decide +kernel)

theorem s17221 : Column true 8 1 99 109 :=
  table_pass (by decide +kernel)

theorem s9646 : Column false 35 11 35 48 :=
  table_pass (by decide +kernel)

theorem s9293 : Column false 25 2 46 59 :=
  table_pass (by decide +kernel)

theorem s9297 : Column false 25 3 42 52 :=
  table_pass (by decide +kernel)

theorem s13091 : Column true 1 0 262 263 :=
  table_pass (by decide +kernel)

theorem s9496 : Column false 29 14 42 54 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8762 : Column false 17 3 76 88 :=
  table_pass (by decide +kernel)

theorem s4620 : Column false 2 1 193 197 :=
  table_pass (by decide +kernel)

theorem s8711 : Column false 16 7 71 93 :=
  table_pass (by decide +kernel)

theorem s8721 : Column false 17 0 62 74 :=
  table_pass (by decide +kernel)

theorem s15902 : Ticket.Board ⟨true,5,1,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4386 : Chip ⟨false,2,1,15⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4387 : Chip ⟨false,2,1,15⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4388 : Chip ⟨false,2,1,15⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4389 : Chip ⟨false,2,1,15⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4385 : Ticket.Board ⟨false,2,1,15⟩ 0 1 :=
  board_join (by decide +kernel) s4386 s4387 s4388 s4389

theorem s17003 : Column true 7 2 54 57 :=
  table_pass (by decide +kernel)

theorem s3289 : Column false 1 0 426 430 :=
  table_pass (by decide +kernel)

theorem s8749 : Column false 17 2 70 81 :=
  table_pass (by decide +kernel)

theorem s18519 : Column true 14 5 21 27 :=
  table_pass (by decide +kernel)

theorem s9218 : Column false 23 6 46 58 :=
  table_pass (by decide +kernel)

theorem s17794 : Column true 10 3 35 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2574 : Chip ⟨false,1,0,31⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2575 : Chip ⟨false,1,0,31⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2576 : Chip ⟨false,1,0,31⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2577 : Chip ⟨false,1,0,31⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2573 : Ticket.Board ⟨false,1,0,31⟩ 2 2 :=
  board_join (by decide +kernel) s2574 s2575 s2576 s2577

theorem s7038 : Column false 7 2 150 159 :=
  table_pass (by decide +kernel)

theorem s19632 : Column true 33 5 42 48 :=
  table_pass (by decide +kernel)

theorem s8887 : Column false 18 7 55 65 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9588 : Column false 33 2 33 42 :=
  table_pass (by decide +kernel)

theorem s8720 : Column false 17 0 53 62 :=
  table_pass (by decide +kernel)

theorem s8636 : Column false 15 6 15 26 :=
  table_pass (by decide +kernel)

theorem s7938 : Column false 11 1 18 20 :=
  table_pass (by decide +kernel)

theorem s8686 : Column false 16 3 41 53 :=
  table_pass (by decide +kernel)

theorem s8664 : Column false 15 7 72 78 :=
  table_pass (by decide +kernel)

theorem s9512 : Column false 30 8 30 39 :=
  table_pass (by decide +kernel)

theorem s13124 : Column true 1 0 334 335 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19080 : Column true 21 1 27 30 :=
  table_pass (by decide +kernel)

theorem s18954 : Column true 19 1 30 33 :=
  table_pass (by decide +kernel)

theorem s16064 : Column true 5 1 64 66 :=
  table_pass (by decide +kernel)

theorem s7861 : Column false 10 4 75 83 :=
  table_pass (by decide +kernel)

theorem s18166 : Column true 11 5 40 42 :=
  table_pass (by decide +kernel)

theorem s9305 : Column false 25 6 25 30 :=
  table_pass (by decide +kernel)

theorem s3204 : Column false 1 0 221 222 :=
  table_pass (by decide +kernel)

theorem s8369 : Column false 13 5 27 30 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3221 : Column false 1 0 254 255 :=
  table_pass (by decide +kernel)

theorem s13904 : Column true 2 0 187 191 :=
  table_pass (by decide +kernel)

theorem s8998 : Column false 19 9 32 37 :=
  table_pass (by decide +kernel)

theorem s3208 : Column false 1 0 227 229 :=
  table_pass (by decide +kernel)

theorem s16374 : Column true 6 0 17 19 :=
  table_pass (by decide +kernel)

theorem s12592 : Ticket.Board ⟨true,1,0,53⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s19652 : Column true 33 15 33 54 :=
  table_pass (by decide +kernel)

theorem s8604 : Column false 15 4 34 38 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9118 : Column false 21 10 27 30 :=
  table_pass (by decide +kernel)

theorem s12644 : Ticket.Board ⟨true,1,0,62⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13130 : Column true 1 0 349 353 :=
  table_pass (by decide +kernel)

theorem s7245 : Column false 8 1 73 79 :=
  table_pass (by decide +kernel)

theorem s6146 : Ticket.Board ⟨false,5,2,6⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7675 : Column false 10 0 31 37 :=
  table_pass (by decide +kernel)

theorem s3220 : Column false 1 0 253 254 :=
  table_pass (by decide +kernel)

theorem s5839 : Column false 5 0 43 46 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8293 : Column false 13 3 28 31 :=
  table_pass (by decide +kernel)

theorem s15422 : Column true 3 1 145 146 :=
  table_pass (by decide +kernel)

theorem s8129 : Column false 11 5 61 66 :=
  table_pass (by decide +kernel)

theorem s6315 : Column false 5 2 57 58 :=
  table_pass (by decide +kernel)

theorem s9453 : Column false 29 0 41 53 :=
  table_pass (by decide +kernel)

theorem s5693 : Column false 4 1 83 87 :=
  table_pass (by decide +kernel)

theorem s18990 : Column true 19 5 19 21 :=
  table_pass (by decide +kernel)

theorem s8051 : Column false 11 3 134 141 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3428 : Ticket.Board ⟨false,2,0,3⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7949 : Column false 11 1 37 40 :=
  table_pass (by decide +kernel)

theorem s7617 : Column false 9 4 38 39 :=
  table_pass (by decide +kernel)

theorem s9688 : Column false 37 12 37 46 :=
  table_pass (by decide +kernel)

theorem s4546 : Column false 2 1 52 55 :=
  table_pass (by decide +kernel)

theorem s15424 : Column true 3 1 148 149 :=
  table_pass (by decide +kernel)

theorem s15943 : Ticket.Board ⟨true,5,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19548 : Column true 30 6 30 53 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2742 : Ticket.Board ⟨false,1,0,58⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15135 : Ticket.Board ⟨true,3,1,24⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16224 : Ticket.Board ⟨true,5,2,18⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8994 : Column false 19 9 22 25 :=
  table_pass (by decide +kernel)

theorem s2772 : Ticket.Board ⟨false,1,0,62⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8468 : Column false 14 3 25 29 :=
  table_pass (by decide +kernel)

theorem s17388 : Ticket.Board ⟨true,9,2,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16923 : Ticket.Board ⟨true,7,2,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7384 : Column false 9 1 40 42 :=
  table_pass (by decide +kernel)

theorem s15818 : Column true 5 0 33 34 :=
  table_pass (by decide +kernel)

theorem s4460 : Ticket.Board ⟨false,2,1,31⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8570 : Column false 15 2 27 29 :=
  table_pass (by decide +kernel)

theorem s5655 : Column false 4 1 30 33 :=
  table_pass (by decide +kernel)

theorem s7058 : Ticket.Board ⟨false,7,3,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5437 : Column false 3 1 136 137 :=
  table_pass (by decide +kernel)

theorem s15725 : Ticket.Board ⟨true,5,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17839 : Column true 10 4 18 21 :=
  table_pass (by decide +kernel)

theorem s18384 : Column true 13 4 117 120 :=
  table_pass (by decide +kernel)

theorem s17243 : Ticket.Board ⟨true,8,3,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6559 : Ticket.Board ⟨false,6,2,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s13795 : Ticket.Board ⟨true,2,0,59⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15957 : Ticket.Board ⟨true,5,1,16⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12448 : Ticket.Board ⟨true,1,0,33⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15229 : Ticket.Board ⟨true,3,1,37⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2906 : Ticket.Board ⟨false,1,0,86⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7414 : Ticket.Board ⟨false,9,2,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14505 : Ticket.Board ⟨true,2,1,55⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15746 : Ticket.Board ⟨true,5,0,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12902 : Ticket.Board ⟨true,1,0,113⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5968 : Ticket.Board ⟨false,5,1,16⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12997 : Ticket.Board ⟨true,1,0,134⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2896 : Ticket.Board ⟨false,1,0,85⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12523 : Ticket.Board ⟨true,1,0,39⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15209 : Ticket.Board ⟨true,3,1,34⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13024 : Ticket.Board ⟨true,1,0,146⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16597 : Ticket.Board ⟨true,6,2,25⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9706 : Column false 38 10 38 44 :=
  table_pass (by decide +kernel)

theorem s18419 : Ticket.Board ⟨true,13,6,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5159 : Ticket.Board ⟨false,3,1,24⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12397 : Ticket.Board ⟨true,1,0,29⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6835 : Ticket.Board ⟨false,7,1,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6922 : Ticket.Board ⟨false,7,2,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6198 : Ticket.Board ⟨false,5,2,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3696 : Ticket.Board ⟨false,2,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17122 : Ticket.Board ⟨true,7,3,25⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17567 : Ticket.Board ⟨true,9,4,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17659 : Ticket.Board ⟨true,10,0,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16976 : Ticket.Board ⟨true,7,2,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15262 : Ticket.Board ⟨true,3,1,41⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17700 : Ticket.Board ⟨true,10,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7270 : Ticket.Board ⟨false,8,3,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5653 : Ticket.Board ⟨false,4,1,29⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16029 : Ticket.Board ⟨true,5,1,30⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7579 : Ticket.Board ⟨false,9,4,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16364 : Ticket.Board ⟨true,6,0,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7272 : Ticket.Board ⟨false,8,3,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17541 : Ticket.Board ⟨true,9,4,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15354 : Ticket.Board ⟨true,3,1,57⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8395 : Ticket.Board ⟨false,13,6,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7923 : Ticket.Board ⟨false,11,1,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5339 : Ticket.Board ⟨false,3,1,49⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8173 : Ticket.Board ⟨false,12,5,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5302 : Ticket.Board ⟨false,3,1,45⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7262 : Ticket.Board ⟨false,8,3,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7367 : Ticket.Board ⟨false,9,1,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18056 : Ticket.Board ⟨true,11,3,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s19861 : Column true 43 21 43 46 :=
  table_pass (by decide +kernel)

theorem s2255 : Ticket.Board ⟨false,1,0,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16738 : Ticket.Board ⟨true,7,0,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5304 : Ticket.Board ⟨false,3,1,45⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16386 : Column true 6 0 251 256 :=
  table_pass (by decide +kernel)

theorem s12578 : Ticket.Board ⟨true,1,0,47⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9503 : Column false 30 2 51 52 :=
  table_pass (by decide +kernel)

theorem s9795 : Column false 42 17 42 44 :=
  table_pass (by decide +kernel)

theorem s7691 : Ticket.Board ⟨false,10,1,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13760 : Ticket.Board ⟨true,2,0,47⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8912 : Column false 19 0 79 81 :=
  table_pass (by decide +kernel)

theorem s13771 : Ticket.Board ⟨true,2,0,53⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8018 : Ticket.Board ⟨false,11,3,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5671 : Ticket.Board ⟨false,4,1,35⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3717 : Ticket.Board ⟨false,2,0,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14523 : Ticket.Board ⟨true,2,1,67⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7419 : Ticket.Board ⟨false,9,2,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12877 : Ticket.Board ⟨true,1,0,109⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2679 : Ticket.Board ⟨false,1,0,42⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4540 : Ticket.Board ⟨false,2,1,51⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3065 : Ticket.Board ⟨false,1,0,119⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2963 : Column false 1 0 98 101 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5508 : Column false 4 1 4 5 :=
  table_pass (by decide +kernel)

theorem s7186 : Column false 8 1 8 9 :=
  table_pass (by decide +kernel)

theorem s9304 : Column false 25 5 25 63 :=
  table_pass (by decide +kernel)

theorem s9759 : Column false 41 2 41 38 :=
  table_pass (by decide +kernel)

theorem s9834 : Column false 44 12 44 39 :=
  table_pass (by decide +kernel)

theorem s13279 : Column true 2 0 2 3 :=
  table_pass (by decide +kernel)

theorem s15590 : Column true 4 1 16 17 :=
  table_pass (by decide +kernel)

theorem s17262 : Column true 8 3 18 19 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19416 : Column true 27 0 27 57 :=
  table_pass (by decide +kernel)

theorem s19801 : Column true 41 4 41 38 :=
  table_pass (by decide +kernel)

theorem s19876 : Column true 44 14 44 40 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
