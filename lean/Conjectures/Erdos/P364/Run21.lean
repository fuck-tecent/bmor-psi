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
theorem s1170 : Chip ⟨false,1,0,2⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1175 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1176 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1174 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s1175 s1176

theorem s1178 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1179 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1177 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s1178 s1179

theorem s1173 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s1174 s1177

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1182 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1183 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1181 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s1182 s1183

theorem s1185 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1186 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1184 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s1185 s1186

theorem s1180 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s1181 s1184

theorem s1172 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false] :=
  chip_split (by decide +kernel) s1173 s1180

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1190 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1191 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1189 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s1190 s1191

theorem s1193 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1194 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1192 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s1193 s1194

theorem s1188 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s1189 s1192

theorem s1197 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1198 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1196 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [false,true,true] :=
  chip_split (by decide +kernel) s1197 s1198

theorem s1199 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1195 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true,true] :=
  chip_split (by decide +kernel) s1196 s1199

theorem s1187 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [true] :=
  chip_split (by decide +kernel) s1188 s1195

theorem s1171 : Chip ⟨false,1,0,2⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s1172 s1187

theorem s1204 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1205 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1203 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s1204 s1205

theorem s1207 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1208 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1206 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s1207 s1208

theorem s1202 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s1203 s1206

theorem s1211 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1212 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1210 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s1211 s1212

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1214 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1215 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1213 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s1214 s1215

theorem s1209 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s1210 s1213

theorem s1201 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s1202 s1209

theorem s1219 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1220 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1218 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s1219 s1220

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1222 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1223 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1221 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s1222 s1223

theorem s1217 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s1218 s1221

theorem s1226 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1227 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1225 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s1226 s1227

theorem s1228 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1224 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true,true] :=
  chip_split (by decide +kernel) s1225 s1228

theorem s1216 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s1217 s1224

theorem s1200 : Chip ⟨false,1,0,2⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s1201 s1216

theorem s1229 : Chip ⟨false,1,0,2⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1169 : Ticket.Board ⟨false,1,0,2⟩ 2 0 :=
  board_join (by decide +kernel) s1170 s1171 s1200 s1229

theorem s12063 : Chip ⟨true,1,0,14⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12064 : Chip ⟨true,1,0,14⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12062 : Chip ⟨true,1,0,14⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s12063 s12064

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12065 : Chip ⟨true,1,0,14⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12067 : Chip ⟨true,1,0,14⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12068 : Chip ⟨true,1,0,14⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12066 : Chip ⟨true,1,0,14⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s12067 s12068

theorem s12069 : Chip ⟨true,1,0,14⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12061 : Ticket.Board ⟨true,1,0,14⟩ 0 0 :=
  board_join (by decide +kernel) s12062 s12065 s12066 s12069

theorem s14293 : Chip ⟨true,2,1,9⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14294 : Chip ⟨true,2,1,9⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14292 : Chip ⟨true,2,1,9⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s14293 s14294

theorem s14296 : Chip ⟨true,2,1,9⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14297 : Chip ⟨true,2,1,9⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14295 : Chip ⟨true,2,1,9⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s14296 s14297

theorem s14298 : Chip ⟨true,2,1,9⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14299 : Chip ⟨true,2,1,9⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14291 : Ticket.Board ⟨true,2,1,9⟩ 2 0 :=
  board_join (by decide +kernel) s14292 s14295 s14298 s14299

theorem s4283 : Chip ⟨false,2,1,7⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4284 : Chip ⟨false,2,1,7⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4282 : Chip ⟨false,2,1,7⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s4283 s4284

theorem s4285 : Chip ⟨false,2,1,7⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4287 : Chip ⟨false,2,1,7⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4288 : Chip ⟨false,2,1,7⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4286 : Chip ⟨false,2,1,7⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s4287 s4288

theorem s4289 : Chip ⟨false,2,1,7⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4281 : Ticket.Board ⟨false,2,1,7⟩ 2 0 :=
  board_join (by decide +kernel) s4282 s4285 s4286 s4289

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14616 : Column true 2 1 529 547 :=
  table_pass (by decide +kernel)

theorem s13234 : Column true 1 0 926 938 :=
  table_pass (by decide +kernel)

theorem s3379 : Column false 1 0 1066 1081 :=
  table_pass (by decide +kernel)

theorem s14607 : Column true 2 1 391 403 :=
  table_pass (by decide +kernel)

theorem s4035 : Column false 2 0 533 551 :=
  table_pass (by decide +kernel)

theorem s13212 : Column true 1 0 730 737 :=
  table_pass (by decide +kernel)

theorem s3363 : Column false 1 0 889 898 :=
  table_pass (by decide +kernel)

theorem s13031 : Column true 1 0 157 158 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4638 : Column false 2 1 333 343 :=
  table_pass (by decide +kernel)

theorem s15364 : Column true 3 1 60 61 :=
  table_pass (by decide +kernel)

theorem s16684 : Column true 6 3 67 95 :=
  table_pass (by decide +kernel)

theorem s17626 : Column true 9 4 142 153 :=
  table_pass (by decide +kernel)

theorem s18988 : Column true 19 4 65 77 :=
  table_pass (by decide +kernel)

theorem s13628 : Chip ⟨true,2,0,17⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13629 : Chip ⟨true,2,0,17⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13630 : Chip ⟨true,2,0,17⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13631 : Chip ⟨true,2,0,17⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13627 : Ticket.Board ⟨true,2,0,17⟩ 0 1 :=
  board_join (by decide +kernel) s13628 s13629 s13630 s13631

theorem s19452 : Column true 27 10 43 54 :=
  table_pass (by decide +kernel)

theorem s15494 : Column true 3 1 490 501 :=
  table_pass (by decide +kernel)

theorem s18460 : Column true 14 0 61 73 :=
  table_pass (by decide +kernel)

theorem s13066 : Column true 1 0 214 215 :=
  table_pass (by decide +kernel)

theorem s19491 : Column true 29 0 29 38 :=
  table_pass (by decide +kernel)

theorem s17715 : Column true 10 1 83 95 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18211 : Column true 12 1 85 95 :=
  table_pass (by decide +kernel)

theorem s19058 : Column true 20 5 39 57 :=
  table_pass (by decide +kernel)

theorem s19070 : Column true 20 9 35 43 :=
  table_pass (by decide +kernel)

theorem s18472 : Column true 14 1 55 67 :=
  table_pass (by decide +kernel)

theorem s18814 : Column true 17 4 55 63 :=
  table_pass (by decide +kernel)

theorem s18594 : Column true 15 1 72 78 :=
  table_pass (by decide +kernel)

theorem s16786 : Column true 7 0 149 163 :=
  table_pass (by decide +kernel)

theorem s17614 : Column true 9 4 67 73 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18496 : Column true 14 3 41 49 :=
  table_pass (by decide +kernel)

theorem s17497 : Column true 9 2 117 125 :=
  table_pass (by decide +kernel)

theorem s19534 : Column true 29 14 34 42 :=
  table_pass (by decide +kernel)

theorem s16504 : Column true 6 1 107 113 :=
  table_pass (by decide +kernel)

theorem s18246 : Column true 12 5 21 23 :=
  table_pass (by decide +kernel)

theorem s19425 : Column true 27 2 50 58 :=
  table_pass (by decide +kernel)

theorem s19649 : Column true 33 14 33 41 :=
  table_pass (by decide +kernel)

theorem s18071 : Column true 11 3 38 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8165 : Column false 12 3 25 55 :=
  table_pass (by decide +kernel)

theorem s17609 : Column true 9 4 53 55 :=
  table_pass (by decide +kernel)

theorem s19117 : Column true 21 5 44 51 :=
  table_pass (by decide +kernel)

theorem s18488 : Column true 14 2 97 110 :=
  table_pass (by decide +kernel)

theorem s17019 : Column true 7 2 126 134 :=
  table_pass (by decide +kernel)

theorem s18483 : Column true 14 2 43 49 :=
  table_pass (by decide +kernel)

theorem s5499 : Column false 3 1 429 438 :=
  table_pass (by decide +kernel)

theorem s18367 : Column true 13 4 21 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3280 : Column false 1 0 394 397 :=
  table_pass (by decide +kernel)

theorem s19106 : Column true 21 4 37 42 :=
  table_pass (by decide +kernel)

theorem s15439 : Column true 3 1 184 186 :=
  table_pass (by decide +kernel)

theorem s9634 : Column false 34 17 34 54 :=
  table_pass (by decide +kernel)

theorem s15463 : Column true 3 1 274 280 :=
  table_pass (by decide +kernel)

theorem s17757 : Column true 10 2 27 29 :=
  table_pass (by decide +kernel)

theorem s18902 : Column true 18 4 47 53 :=
  table_pass (by decide +kernel)

theorem s18165 : Column true 11 5 37 40 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6786 : Column false 7 0 109 118 :=
  table_pass (by decide +kernel)

theorem s5495 : Column false 3 1 393 401 :=
  table_pass (by decide +kernel)

theorem s9180 : Column false 22 11 41 57 :=
  table_pass (by decide +kernel)

theorem s8533 : Column false 15 0 15 31 :=
  table_pass (by decide +kernel)

theorem s18877 : Column true 18 1 27 31 :=
  table_pass (by decide +kernel)

theorem s3990 : Column false 2 0 163 167 :=
  table_pass (by decide +kernel)

theorem s9316 : Column false 25 8 29 38 :=
  table_pass (by decide +kernel)

theorem s5863 : Column false 5 0 163 178 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14705 : Column true 3 0 53 58 :=
  table_pass (by decide +kernel)

theorem s8250 : Column false 13 1 71 80 :=
  table_pass (by decide +kernel)

theorem s9733 : Column false 39 17 39 47 :=
  table_pass (by decide +kernel)

theorem s3814 : Column false 2 0 32 35 :=
  table_pass (by decide +kernel)

theorem s19275 : Column true 23 10 23 30 :=
  table_pass (by decide +kernel)

theorem s6702 : Column false 6 3 97 125 :=
  table_pass (by decide +kernel)

theorem s7950 : Column false 11 1 40 45 :=
  table_pass (by decide +kernel)

theorem s6877 : Column false 7 1 33 34 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8922 : Column false 19 1 69 81 :=
  table_pass (by decide +kernel)

theorem s6164 : Ticket.Board ⟨false,5,2,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8986 : Column false 19 8 30 35 :=
  table_pass (by decide +kernel)

theorem s9505 : Column false 30 4 30 39 :=
  table_pass (by decide +kernel)

theorem s5698 : Column false 4 1 99 103 :=
  table_pass (by decide +kernel)

theorem s8243 : Column false 13 1 35 38 :=
  table_pass (by decide +kernel)

theorem s9151 : Column false 22 6 22 29 :=
  table_pass (by decide +kernel)

theorem s15071 : Ticket.Board ⟨true,3,1,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6351 : Column false 5 2 189 198 :=
  table_pass (by decide +kernel)

theorem s7807 : Column false 10 3 79 91 :=
  table_pass (by decide +kernel)

theorem s14726 : Column true 3 0 362 382 :=
  table_pass (by decide +kernel)

theorem s5851 : Column false 5 0 79 83 :=
  table_pass (by decide +kernel)

theorem s7765 : Column false 10 2 35 39 :=
  table_pass (by decide +kernel)

theorem s16333 : Column true 5 2 101 103 :=
  table_pass (by decide +kernel)

theorem s9474 : Column false 29 8 29 34 :=
  table_pass (by decide +kernel)

theorem s18581 : Column true 15 1 25 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6886 : Column false 7 1 46 50 :=
  table_pass (by decide +kernel)

theorem s6697 : Column false 6 3 23 29 :=
  table_pass (by decide +kernel)

theorem s13702 : Ticket.Board ⟨true,2,0,31⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16634 : Column true 6 2 67 69 :=
  table_pass (by decide +kernel)

theorem s13592 : Ticket.Board ⟨true,2,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4603 : Column false 2 1 129 133 :=
  table_pass (by decide +kernel)

theorem s8852 : Column false 18 2 47 55 :=
  table_pass (by decide +kernel)

theorem s9013 : Column false 20 3 25 31 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15939 : Ticket.Board ⟨true,5,1,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15114 : Ticket.Board ⟨true,3,1,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3231 : Column false 1 0 277 278 :=
  table_pass (by decide +kernel)

theorem s4759 : Column false 3 0 370 386 :=
  table_pass (by decide +kernel)

theorem s9559 : Column false 31 13 48 55 :=
  table_pass (by decide +kernel)

theorem s17349 : Column true 9 1 40 42 :=
  table_pass (by decide +kernel)

theorem s18835 : Column true 17 6 25 26 :=
  table_pass (by decide +kernel)

theorem s7028 : Column false 7 2 86 90 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12703 : Ticket.Board ⟨true,1,0,74⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8540 : Column false 15 1 20 21 :=
  table_pass (by decide +kernel)

theorem s6497 : Column false 6 1 49 51 :=
  table_pass (by decide +kernel)

theorem s8327 : Column false 13 4 33 35 :=
  table_pass (by decide +kernel)

theorem s19330 : Column true 25 2 54 62 :=
  table_pass (by decide +kernel)

theorem s9682 : Column false 37 6 37 43 :=
  table_pass (by decide +kernel)

theorem s7647 : Column false 9 4 167 173 :=
  table_pass (by decide +kernel)

theorem s7620 : Column false 9 4 42 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15732 : Ticket.Board ⟨true,5,0,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17059 : Ticket.Board ⟨true,7,3,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17052 : Ticket.Board ⟨true,7,3,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3812 : Ticket.Board ⟨false,2,0,31⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6079 : Column false 5 1 76 78 :=
  table_pass (by decide +kernel)

theorem s8705 : Column false 16 7 27 29 :=
  table_pass (by decide +kernel)

theorem s8984 : Column false 19 8 26 27 :=
  table_pass (by decide +kernel)

theorem s8052 : Column false 11 4 11 13 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5941 : Ticket.Board ⟨false,5,1,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2804 : Ticket.Board ⟨false,1,0,70⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15953 : Ticket.Board ⟨true,5,1,16⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8913 : Column false 19 1 19 21 :=
  table_pass (by decide +kernel)

theorem s6798 : Ticket.Board ⟨false,7,1,8⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7530 : Ticket.Board ⟨false,9,4,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6119 : Ticket.Board ⟨false,5,2,5⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5607 : Ticket.Board ⟨false,4,1,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14483 : Ticket.Board ⟨true,2,1,49⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16415 : Ticket.Board ⟨true,6,1,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s18028 : Column true 11 2 135 140 :=
  table_pass (by decide +kernel)

theorem s3845 : Ticket.Board ⟨false,2,0,41⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12923 : Ticket.Board ⟨true,1,0,118⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9711 : Column false 38 15 38 47 :=
  table_pass (by decide +kernel)

theorem s6404 : Ticket.Board ⟨false,6,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3196 : Column false 1 0 210 211 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6725 : Ticket.Board ⟨false,7,0,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17776 : Ticket.Board ⟨true,10,3,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16667 : Ticket.Board ⟨true,6,3,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16576 : Ticket.Board ⟨true,6,2,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7548 : Ticket.Board ⟨false,9,4,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17825 : Ticket.Board ⟨true,10,4,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16669 : Ticket.Board ⟨true,6,3,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17392 : Ticket.Board ⟨true,9,2,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18103 : Column true 11 4 23 25 :=
  table_pass (by decide +kernel)

theorem s5629 : Ticket.Board ⟨false,4,1,23⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2923 : Ticket.Board ⟨false,1,0,91⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5730 : Ticket.Board ⟨false,5,0,6⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14527 : Ticket.Board ⟨true,2,1,67⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4687 : Ticket.Board ⟨false,3,0,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2458 : Ticket.Board ⟨false,1,0,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3023 : Ticket.Board ⟨false,1,0,110⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4531 : Ticket.Board ⟨false,2,1,49⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4543 : Ticket.Board ⟨false,2,1,51⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17234 : Ticket.Board ⟨true,8,3,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17732 : Ticket.Board ⟨true,10,2,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5250 : Ticket.Board ⟨false,3,1,37⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16155 : Ticket.Board ⟨true,5,2,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7455 : Ticket.Board ⟨false,9,2,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17779 : Ticket.Board ⟨true,10,3,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17414 : Ticket.Board ⟨true,9,2,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15127 : Ticket.Board ⟨true,3,1,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8102 : Ticket.Board ⟨false,11,5,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7831 : Ticket.Board ⟨false,10,4,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18148 : Ticket.Board ⟨true,11,5,16⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12515 : Ticket.Board ⟨true,1,0,38⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15320 : Ticket.Board ⟨true,3,1,50⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16294 : Ticket.Board ⟨true,5,2,34⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5253 : Ticket.Board ⟨false,3,1,37⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3947 : Ticket.Board ⟨false,2,0,73⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5298 : Ticket.Board ⟨false,3,1,44⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7918 : Ticket.Board ⟨false,11,1,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6625 : Ticket.Board ⟨false,6,2,27⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18236 : Ticket.Board ⟨true,12,5,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15156 : Ticket.Board ⟨true,3,1,26⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8359 : Ticket.Board ⟨false,13,5,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5262 : Ticket.Board ⟨false,3,1,38⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7698 : Ticket.Board ⟨false,10,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12557 : Ticket.Board ⟨true,1,0,43⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6851 : Ticket.Board ⟨false,7,1,20⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15251 : Ticket.Board ⟨true,3,1,40⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15313 : Ticket.Board ⟨true,3,1,49⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5314 : Ticket.Board ⟨false,3,1,46⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17948 : Ticket.Board ⟨true,11,1,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5344 : Ticket.Board ⟨false,3,1,50⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8187 : Ticket.Board ⟨false,12,5,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2385 : Ticket.Board ⟨false,1,0,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16200 : Ticket.Board ⟨true,5,2,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4451 : Ticket.Board ⟨false,2,1,27⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13804 : Ticket.Board ⟨true,2,0,61⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4462 : Ticket.Board ⟨false,2,1,31⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2840 : Ticket.Board ⟨false,1,0,74⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4486 : Ticket.Board ⟨false,2,1,37⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2860 : Ticket.Board ⟨false,1,0,79⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2913 : Ticket.Board ⟨false,1,0,89⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3875 : Ticket.Board ⟨false,2,0,53⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3010 : Ticket.Board ⟨false,1,0,109⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4574 : Ticket.Board ⟨false,2,1,67⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4513 : Column false 2 1 44 45 :=
  table_pass (by decide +kernel)

theorem s6562 : Column false 6 2 14 15 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8669 : Column false 16 0 16 96 :=
  table_pass (by decide +kernel)

theorem s9716 : Column false 39 0 39 40 :=
  table_pass (by decide +kernel)

theorem s9808 : Column false 43 8 43 38 :=
  table_pass (by decide +kernel)

theorem s12129 : Column true 1 0 16 17 :=
  table_pass (by decide +kernel)

theorem s14628 : Column true 3 0 3 5 :=
  table_pass (by decide +kernel)

theorem s16596 : Column true 6 2 24 25 :=
  table_pass (by decide +kernel)

theorem s18728 : Column true 16 4 16 97 :=
  table_pass (by decide +kernel)

theorem s19759 : Column true 39 3 39 40 :=
  table_pass (by decide +kernel)

theorem s19850 : Column true 43 10 43 39 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
