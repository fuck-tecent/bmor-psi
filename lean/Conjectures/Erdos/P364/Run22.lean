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
theorem s1231 : Chip ⟨false,1,0,2⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1236 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1237 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1235 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s1236 s1237

theorem s1239 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1240 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1238 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s1239 s1240

theorem s1234 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s1235 s1238

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1243 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1244 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1242 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s1243 s1244

theorem s1246 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1247 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1245 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s1246 s1247

theorem s1241 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s1242 s1245

theorem s1233 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false] :=
  chip_split (by decide +kernel) s1234 s1241

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1251 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1252 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1250 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s1251 s1252

theorem s1254 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1255 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1253 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s1254 s1255

theorem s1249 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s1250 s1253

theorem s1258 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1259 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1257 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [false,true,true] :=
  chip_split (by decide +kernel) s1258 s1259

theorem s1260 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1256 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true,true] :=
  chip_split (by decide +kernel) s1257 s1260

theorem s1248 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [true] :=
  chip_split (by decide +kernel) s1249 s1256

theorem s1232 : Chip ⟨false,1,0,2⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s1233 s1248

theorem s1265 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1266 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1264 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s1265 s1266

theorem s1268 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1269 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1267 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s1268 s1269

theorem s1263 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s1264 s1267

theorem s1272 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1273 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1271 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s1272 s1273

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1275 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1276 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1274 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s1275 s1276

theorem s1270 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s1271 s1274

theorem s1262 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s1263 s1270

theorem s1280 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1281 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1279 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s1280 s1281

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1283 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1284 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1282 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s1283 s1284

theorem s1278 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s1279 s1282

theorem s1287 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1288 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1286 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s1287 s1288

theorem s1289 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1285 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true,true] :=
  chip_split (by decide +kernel) s1286 s1289

theorem s1277 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s1278 s1285

theorem s1261 : Chip ⟨false,1,0,2⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s1262 s1277

theorem s1290 : Chip ⟨false,1,0,2⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1230 : Ticket.Board ⟨false,1,0,2⟩ 2 1 :=
  board_join (by decide +kernel) s1231 s1232 s1261 s1290

theorem s12072 : Chip ⟨true,1,0,14⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12073 : Chip ⟨true,1,0,14⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12071 : Chip ⟨true,1,0,14⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s12072 s12073

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12074 : Chip ⟨true,1,0,14⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12076 : Chip ⟨true,1,0,14⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12077 : Chip ⟨true,1,0,14⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12075 : Chip ⟨true,1,0,14⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s12076 s12077

theorem s12078 : Chip ⟨true,1,0,14⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12070 : Ticket.Board ⟨true,1,0,14⟩ 0 1 :=
  board_join (by decide +kernel) s12071 s12074 s12075 s12078

theorem s14302 : Chip ⟨true,2,1,9⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14303 : Chip ⟨true,2,1,9⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14301 : Chip ⟨true,2,1,9⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s14302 s14303

theorem s14305 : Chip ⟨true,2,1,9⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14306 : Chip ⟨true,2,1,9⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14304 : Chip ⟨true,2,1,9⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s14305 s14306

theorem s14307 : Chip ⟨true,2,1,9⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14308 : Chip ⟨true,2,1,9⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14300 : Ticket.Board ⟨true,2,1,9⟩ 2 1 :=
  board_join (by decide +kernel) s14301 s14304 s14307 s14308

theorem s4292 : Chip ⟨false,2,1,7⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4293 : Chip ⟨false,2,1,7⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4291 : Chip ⟨false,2,1,7⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s4292 s4293

theorem s4294 : Chip ⟨false,2,1,7⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4296 : Chip ⟨false,2,1,7⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4297 : Chip ⟨false,2,1,7⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4295 : Chip ⟨false,2,1,7⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s4296 s4297

theorem s4298 : Chip ⟨false,2,1,7⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4290 : Ticket.Board ⟨false,2,1,7⟩ 2 1 :=
  board_join (by decide +kernel) s4291 s4294 s4295 s4298

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12283 : Chip ⟨true,1,0,22⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12285 : Chip ⟨true,1,0,22⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12286 : Chip ⟨true,1,0,22⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12284 : Chip ⟨true,1,0,22⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s12285 s12286

theorem s12288 : Chip ⟨true,1,0,22⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12289 : Chip ⟨true,1,0,22⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12287 : Chip ⟨true,1,0,22⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s12288 s12289

theorem s12290 : Chip ⟨true,1,0,22⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12282 : Ticket.Board ⟨true,1,0,22⟩ 2 0 :=
  board_join (by decide +kernel) s12283 s12284 s12287 s12290

theorem s3394 : Column false 1 0 1273 1290 :=
  table_pass (by decide +kernel)

theorem s4649 : Column false 2 1 495 517 :=
  table_pass (by decide +kernel)

theorem s12374 : Chip ⟨true,1,0,26⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12375 : Chip ⟨true,1,0,26⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12376 : Chip ⟨true,1,0,26⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12377 : Chip ⟨true,1,0,26⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12373 : Ticket.Board ⟨true,1,0,26⟩ 2 2 :=
  board_join (by decide +kernel) s12374 s12375 s12376 s12377

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4921 : Chip ⟨false,3,1,6⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4923 : Chip ⟨false,3,1,6⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4924 : Chip ⟨false,3,1,6⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4922 : Chip ⟨false,3,1,6⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s4923 s4924

theorem s4926 : Chip ⟨false,3,1,6⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4927 : Chip ⟨false,3,1,6⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4925 : Chip ⟨false,3,1,6⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s4926 s4927

theorem s4928 : Chip ⟨false,3,1,6⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4920 : Ticket.Board ⟨false,3,1,6⟩ 0 0 :=
  board_join (by decide +kernel) s4921 s4922 s4925 s4928

theorem s3352 : Column false 1 0 785 793 :=
  table_pass (by decide +kernel)

theorem s4032 : Column false 2 0 483 497 :=
  table_pass (by decide +kernel)

theorem s13042 : Column true 1 0 178 179 :=
  table_pass (by decide +kernel)

theorem s18430 : Column true 13 6 17 19 :=
  table_pass (by decide +kernel)

theorem s18193 : Column true 12 1 14 17 :=
  table_pass (by decide +kernel)

theorem s19216 : Column true 22 11 57 75 :=
  table_pass (by decide +kernel)

theorem s17894 : Column true 10 5 99 117 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17678 : Column true 10 0 129 151 :=
  table_pass (by decide +kernel)

theorem s19029 : Column true 19 8 57 66 :=
  table_pass (by decide +kernel)

theorem s18800 : Column true 17 3 76 88 :=
  table_pass (by decide +kernel)

theorem s18843 : Column true 17 6 59 70 :=
  table_pass (by decide +kernel)

theorem s19084 : Column true 21 1 44 51 :=
  table_pass (by decide +kernel)

theorem s16051 : Column true 5 1 40 42 :=
  table_pass (by decide +kernel)

theorem s19095 : Column true 21 2 47 55 :=
  table_pass (by decide +kernel)

theorem s3134 : Column false 1 0 135 138 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19513 : Column true 29 8 29 35 :=
  table_pass (by decide +kernel)

theorem s18845 : Column true 17 6 79 93 :=
  table_pass (by decide +kernel)

theorem s13881 : Column true 2 0 115 119 :=
  table_pass (by decide +kernel)

theorem s19301 : Column true 24 5 41 51 :=
  table_pass (by decide +kernel)

theorem s17022 : Column true 7 2 150 159 :=
  table_pass (by decide +kernel)

theorem s19494 : Column true 29 1 39 48 :=
  table_pass (by decide +kernel)

theorem s18901 : Column true 18 4 35 47 :=
  table_pass (by decide +kernel)

theorem s14557 : Column true 2 1 109 111 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18867 : Column true 17 8 45 51 :=
  table_pass (by decide +kernel)

theorem s18345 : Column true 13 3 56 62 :=
  table_pass (by decide +kernel)

theorem s19428 : Column true 27 4 31 38 :=
  table_pass (by decide +kernel)

theorem s17479 : Column true 9 2 47 50 :=
  table_pass (by decide +kernel)

theorem s14384 : Ticket.Board ⟨true,2,1,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12503 : Ticket.Board ⟨true,1,0,37⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15430 : Column true 3 1 158 161 :=
  table_pass (by decide +kernel)

theorem s13088 : Column true 1 0 254 255 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13180 : Column true 1 0 526 530 :=
  table_pass (by decide +kernel)

theorem s7963 : Column false 11 1 126 138 :=
  table_pass (by decide +kernel)

theorem s7779 : Column false 10 2 137 154 :=
  table_pass (by decide +kernel)

theorem s9577 : Column false 32 11 32 52 :=
  table_pass (by decide +kernel)

theorem s18478 : Column true 14 2 21 23 :=
  table_pass (by decide +kernel)

theorem s16764 : Column true 7 0 38 39 :=
  table_pass (by decide +kernel)

theorem s9323 : Column false 25 9 43 52 :=
  table_pass (by decide +kernel)

theorem s4746 : Column false 3 0 113 131 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18584 : Column true 15 1 30 33 :=
  table_pass (by decide +kernel)

theorem s18539 : Column true 14 6 41 47 :=
  table_pass (by decide +kernel)

theorem s5385 : Column false 3 1 60 61 :=
  table_pass (by decide +kernel)

theorem s7793 : Column false 10 3 19 21 :=
  table_pass (by decide +kernel)

theorem s9236 : Column false 23 9 40 50 :=
  table_pass (by decide +kernel)

theorem s19585 : Column true 31 8 42 52 :=
  table_pass (by decide +kernel)

theorem s8733 : Column false 17 1 60 70 :=
  table_pass (by decide +kernel)

theorem s18922 : Column true 18 7 29 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12030 : Ticket.Board ⟨true,1,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17484 : Column true 9 2 59 62 :=
  table_pass (by decide +kernel)

theorem s6787 : Column false 7 0 118 131 :=
  table_pass (by decide +kernel)

theorem s5486 : Column false 3 1 325 332 :=
  table_pass (by decide +kernel)

theorem s5907 : Chip ⟨false,5,1,7⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5908 : Chip ⟨false,5,1,7⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5909 : Chip ⟨false,5,1,7⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5910 : Chip ⟨false,5,1,7⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5906 : Ticket.Board ⟨false,5,1,7⟩ 0 2 :=
  board_join (by decide +kernel) s5907 s5908 s5909 s5910

theorem s18466 : Column true 14 1 21 23 :=
  table_pass (by decide +kernel)

theorem s15442 : Column true 3 1 194 197 :=
  table_pass (by decide +kernel)

theorem s6521 : Column false 6 1 157 167 :=
  table_pass (by decide +kernel)

theorem s7411 : Column false 9 1 150 159 :=
  table_pass (by decide +kernel)

theorem s18961 : Column true 19 2 19 23 :=
  table_pass (by decide +kernel)

theorem s8336 : Column false 13 4 74 81 :=
  table_pass (by decide +kernel)

theorem s14636 : Ticket.Board ⟨true,3,0,5⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6816 : Column false 7 1 10 12 :=
  table_pass (by decide +kernel)

theorem s8731 : Column false 17 1 46 52 :=
  table_pass (by decide +kernel)

theorem s16777 : Column true 7 0 82 85 :=
  table_pass (by decide +kernel)

theorem s8268 : Column false 13 2 18 21 :=
  table_pass (by decide +kernel)

theorem s3975 : Column false 2 0 119 123 :=
  table_pass (by decide +kernel)

theorem s6163 : Ticket.Board ⟨false,5,2,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8445 : Column false 14 1 51 61 :=
  table_pass (by decide +kernel)

theorem s8457 : Column false 14 2 39 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17145 : Column true 7 3 65 68 :=
  table_pass (by decide +kernel)

theorem s18577 : Column true 15 1 20 21 :=
  table_pass (by decide +kernel)

theorem s8644 : Column false 15 7 18 20 :=
  table_pass (by decide +kernel)

theorem s5483 : Column false 3 1 305 310 :=
  table_pass (by decide +kernel)

theorem s8653 : Column false 15 7 30 33 :=
  table_pass (by decide +kernel)

theorem s8593 : Column false 15 4 17 18 :=
  table_pass (by decide +kernel)

theorem s18572 : Column true 15 0 77 101 :=
  table_pass (by decide +kernel)

theorem s14399 : Ticket.Board ⟨true,2,1,27⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8954 : Column false 19 5 24 29 :=
  table_pass (by decide +kernel)

theorem s17709 : Column true 10 1 43 47 :=
  table_pass (by decide +kernel)

theorem s8840 : Column false 18 1 39 45 :=
  table_pass (by decide +kernel)

theorem s5568 : Ticket.Board ⟨false,4,1,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16539 : Ticket.Board ⟨true,6,2,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5685 : Column false 4 1 57 59 :=
  table_pass (by decide +kernel)

theorem s18251 : Column true 12 5 33 35 :=
  table_pass (by decide +kernel)

theorem s8298 : Column false 13 3 46 50 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16132 : Ticket.Board ⟨true,5,2,6⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7378 : Column false 9 1 31 32 :=
  table_pass (by decide +kernel)

theorem s2668 : Ticket.Board ⟨false,1,0,41⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18455 : Column true 14 0 29 31 :=
  table_pass (by decide +kernel)

theorem s17669 : Column true 10 0 41 43 :=
  table_pass (by decide +kernel)

theorem s7197 : Column false 8 1 10 13 :=
  table_pass (by decide +kernel)

theorem s8884 : Column false 18 7 33 37 :=
  table_pass (by decide +kernel)

theorem s5585 : Ticket.Board ⟨false,4,1,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18436 : Column true 13 6 34 35 :=
  table_pass (by decide +kernel)

theorem s13712 : Ticket.Board ⟨true,2,0,35⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16885 : Column true 7 1 54 56 :=
  table_pass (by decide +kernel)

theorem s3241 : Column false 1 0 299 301 :=
  table_pass (by decide +kernel)

theorem s14422 : Ticket.Board ⟨true,2,1,33⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8879 : Column false 18 7 18 21 :=
  table_pass (by decide +kernel)

theorem s12666 : Ticket.Board ⟨true,1,0,67⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8566 : Column false 15 2 22 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16113 : Ticket.Board ⟨true,5,2,5⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17177 : Ticket.Board ⟨true,8,1,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12692 : Ticket.Board ⟨true,1,0,73⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15030 : Ticket.Board ⟨true,3,1,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14548 : Column true 2 1 89 91 :=
  table_pass (by decide +kernel)

theorem s9715 : Column false 38 19 38 50 :=
  table_pass (by decide +kernel)

theorem s16559 : Ticket.Board ⟨true,6,2,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2736 : Ticket.Board ⟨false,1,0,55⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15116 : Ticket.Board ⟨true,3,1,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12805 : Ticket.Board ⟨true,1,0,94⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12799 : Ticket.Board ⟨true,1,0,94⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16942 : Ticket.Board ⟨true,7,2,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16815 : Ticket.Board ⟨true,7,1,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5767 : Ticket.Board ⟨false,5,0,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16206 : Ticket.Board ⟨true,5,2,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16234 : Ticket.Board ⟨true,5,2,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7538 : Ticket.Board ⟨false,9,4,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13072 : Column true 1 0 222 223 :=
  table_pass (by decide +kernel)

theorem s12860 : Ticket.Board ⟨true,1,0,106⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15186 : Ticket.Board ⟨true,3,1,30⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14961 : Ticket.Board ⟨true,3,1,8⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16558 : Ticket.Board ⟨true,6,2,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2821 : Ticket.Board ⟨false,1,0,71⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3187 : Column false 1 0 195 197 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4483 : Ticket.Board ⟨false,2,1,37⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5143 : Ticket.Board ⟨false,3,1,22⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15776 : Ticket.Board ⟨true,5,0,22⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15992 : Ticket.Board ⟨true,5,1,22⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16714 : Ticket.Board ⟨true,7,0,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16240 : Ticket.Board ⟨true,5,2,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15803 : Ticket.Board ⟨true,5,0,26⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6219 : Ticket.Board ⟨false,5,2,18⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13830 : Ticket.Board ⟨true,2,0,67⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15207 : Ticket.Board ⟨true,3,1,34⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7871 : Ticket.Board ⟨false,10,5,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15250 : Ticket.Board ⟨true,3,1,40⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5963 : Ticket.Board ⟨false,5,1,16⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16605 : Ticket.Board ⟨true,6,2,25⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5187 : Ticket.Board ⟨false,3,1,28⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5832 : Column false 5 0 33 34 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8464 : Column false 14 3 14 17 :=
  table_pass (by decide +kernel)

theorem s7327 : Ticket.Board ⟨false,9,1,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16473 : Ticket.Board ⟨true,6,1,23⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9755 : Column false 40 19 40 48 :=
  table_pass (by decide +kernel)

theorem s16725 : Ticket.Board ⟨true,7,0,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2972 : Ticket.Board ⟨false,1,0,101⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4422 : Ticket.Board ⟨false,2,1,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3052 : Ticket.Board ⟨false,1,0,118⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7435 : Ticket.Board ⟨false,9,2,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7204 : Ticket.Board ⟨false,8,1,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5642 : Ticket.Board ⟨false,4,1,27⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6002 : Ticket.Board ⟨false,5,1,22⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6238 : Ticket.Board ⟨false,5,2,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4566 : Ticket.Board ⟨false,2,1,57⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8030 : Column false 11 3 24 25 :=
  table_pass (by decide +kernel)

theorem s16260 : Ticket.Board ⟨true,5,2,27⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18041 : Ticket.Board ⟨true,11,3,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17097 : Ticket.Board ⟨true,7,3,20⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5275 : Ticket.Board ⟨false,3,1,40⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6880 : Column false 7 1 37 38 :=
  table_pass (by decide +kernel)

theorem s8641 : Column false 15 6 98 105 :=
  table_pass (by decide +kernel)

theorem s9702 : Column false 38 6 38 42 :=
  table_pass (by decide +kernel)

theorem s3122 : Ticket.Board ⟨false,1,0,133⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18045 : Ticket.Board ⟨true,11,3,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6857 : Ticket.Board ⟨false,7,1,20⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5329 : Ticket.Board ⟨false,3,1,48⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7704 : Ticket.Board ⟨false,10,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16221 : Ticket.Board ⟨true,5,2,18⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12538 : Ticket.Board ⟨true,1,0,41⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16980 : Ticket.Board ⟨true,7,2,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7292 : Ticket.Board ⟨false,8,3,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7362 : Ticket.Board ⟨false,9,1,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7785 : Ticket.Board ⟨false,10,3,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15220 : Ticket.Board ⟨true,3,1,36⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7225 : Ticket.Board ⟨false,8,1,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8668 : Column false 15 7 105 106 :=
  table_pass (by decide +kernel)

theorem s4441 : Ticket.Board ⟨false,2,1,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8185 : Ticket.Board ⟨false,12,5,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15584 : Ticket.Board ⟨true,4,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12632 : Ticket.Board ⟨true,1,0,61⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7971 : Ticket.Board ⟨false,11,2,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14513 : Ticket.Board ⟨true,2,1,57⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12718 : Ticket.Board ⟨true,1,0,77⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9442 : Column false 28 9 57 58 :=
  table_pass (by decide +kernel)

theorem s3840 : Ticket.Board ⟨false,2,0,41⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17726 : Ticket.Board ⟨true,10,2,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15638 : Ticket.Board ⟨true,4,1,29⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3021 : Ticket.Board ⟨false,1,0,110⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15651 : Ticket.Board ⟨true,4,1,33⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2634 : Column false 1 0 36 37 :=
  table_pass (by decide +kernel)

theorem s3770 : Column false 2 0 20 21 :=
  table_pass (by decide +kernel)

theorem s5776 : Column false 5 0 15 17 :=
  table_pass (by decide +kernel)

theorem s7521 : Column false 9 3 9 172 :=
  table_pass (by decide +kernel)

theorem s9447 : Column false 28 12 28 60 :=
  table_pass (by decide +kernel)

theorem s9779 : Column false 42 1 42 37 :=
  table_pass (by decide +kernel)

theorem s9847 : Column false 45 2 45 35 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13744 : Column true 2 0 42 43 :=
  table_pass (by decide +kernel)

theorem s15864 : Column true 5 1 5 6 :=
  table_pass (by decide +kernel)

theorem s17652 : Column true 10 0 14 17 :=
  table_pass (by decide +kernel)

theorem s19604 : Column true 32 0 32 48 :=
  table_pass (by decide +kernel)

theorem s19821 : Column true 42 3 42 37 :=
  table_pass (by decide +kernel)

theorem s19889 : Column true 45 4 45 35 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
