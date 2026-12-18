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
theorem s1292 : Chip ⟨false,1,0,2⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1297 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1298 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1296 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s1297 s1298

theorem s1300 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1301 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1299 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s1300 s1301

theorem s1295 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s1296 s1299

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1304 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1305 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1303 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s1304 s1305

theorem s1307 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1308 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1306 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s1307 s1308

theorem s1302 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s1303 s1306

theorem s1294 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false] :=
  chip_split (by decide +kernel) s1295 s1302

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1312 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1313 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1311 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s1312 s1313

theorem s1315 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1316 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1314 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s1315 s1316

theorem s1310 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s1311 s1314

theorem s1319 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1320 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1318 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [false,true,true] :=
  chip_split (by decide +kernel) s1319 s1320

theorem s1321 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1317 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true,true] :=
  chip_split (by decide +kernel) s1318 s1321

theorem s1309 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [true] :=
  chip_split (by decide +kernel) s1310 s1317

theorem s1293 : Chip ⟨false,1,0,2⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s1294 s1309

theorem s1326 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1327 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1325 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s1326 s1327

theorem s1329 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1330 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1328 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s1329 s1330

theorem s1324 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s1325 s1328

theorem s1333 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1334 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1332 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s1333 s1334

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1336 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1337 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1335 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s1336 s1337

theorem s1331 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s1332 s1335

theorem s1323 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s1324 s1331

theorem s1341 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1342 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1340 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s1341 s1342

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1344 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1345 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1343 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s1344 s1345

theorem s1339 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s1340 s1343

theorem s1348 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1349 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s1347 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s1348 s1349

theorem s1350 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1346 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true,true] :=
  chip_split (by decide +kernel) s1347 s1350

theorem s1338 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s1339 s1346

theorem s1322 : Chip ⟨false,1,0,2⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s1323 s1338

theorem s1351 : Chip ⟨false,1,0,2⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1291 : Ticket.Board ⟨false,1,0,2⟩ 2 2 :=
  board_join (by decide +kernel) s1292 s1293 s1322 s1351

theorem s12081 : Chip ⟨true,1,0,14⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12082 : Chip ⟨true,1,0,14⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12080 : Chip ⟨true,1,0,14⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s12081 s12082

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12083 : Chip ⟨true,1,0,14⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12085 : Chip ⟨true,1,0,14⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12086 : Chip ⟨true,1,0,14⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12084 : Chip ⟨true,1,0,14⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s12085 s12086

theorem s12087 : Chip ⟨true,1,0,14⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12079 : Ticket.Board ⟨true,1,0,14⟩ 0 2 :=
  board_join (by decide +kernel) s12080 s12083 s12084 s12087

theorem s14311 : Chip ⟨true,2,1,9⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14312 : Chip ⟨true,2,1,9⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14310 : Chip ⟨true,2,1,9⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s14311 s14312

theorem s14314 : Chip ⟨true,2,1,9⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14315 : Chip ⟨true,2,1,9⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14313 : Chip ⟨true,2,1,9⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s14314 s14315

theorem s14316 : Chip ⟨true,2,1,9⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14317 : Chip ⟨true,2,1,9⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14309 : Ticket.Board ⟨true,2,1,9⟩ 2 2 :=
  board_join (by decide +kernel) s14310 s14313 s14316 s14317

theorem s4301 : Chip ⟨false,2,1,7⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4302 : Chip ⟨false,2,1,7⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4300 : Chip ⟨false,2,1,7⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s4301 s4302

theorem s4303 : Chip ⟨false,2,1,7⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4305 : Chip ⟨false,2,1,7⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4306 : Chip ⟨false,2,1,7⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4304 : Chip ⟨false,2,1,7⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s4305 s4306

theorem s4307 : Chip ⟨false,2,1,7⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4299 : Ticket.Board ⟨false,2,1,7⟩ 2 2 :=
  board_join (by decide +kernel) s4300 s4303 s4304 s4307

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12292 : Chip ⟨true,1,0,22⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12294 : Chip ⟨true,1,0,22⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12295 : Chip ⟨true,1,0,22⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12293 : Chip ⟨true,1,0,22⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s12294 s12295

theorem s12297 : Chip ⟨true,1,0,22⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12298 : Chip ⟨true,1,0,22⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12296 : Chip ⟨true,1,0,22⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s12297 s12298

theorem s12299 : Chip ⟨true,1,0,22⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12291 : Ticket.Board ⟨true,1,0,22⟩ 2 1 :=
  board_join (by decide +kernel) s12292 s12293 s12296 s12299

theorem s13242 : Column true 1 0 1013 1027 :=
  table_pass (by decide +kernel)

theorem s4658 : Column false 2 1 677 699 :=
  table_pass (by decide +kernel)

theorem s12364 : Chip ⟨true,1,0,26⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12365 : Chip ⟨true,1,0,26⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12366 : Chip ⟨true,1,0,26⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12367 : Chip ⟨true,1,0,26⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12363 : Ticket.Board ⟨true,1,0,26⟩ 2 0 :=
  board_join (by decide +kernel) s12364 s12365 s12366 s12367

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13205 : Column true 1 0 674 682 :=
  table_pass (by decide +kernel)

theorem s16290 : Column true 5 2 32 34 :=
  table_pass (by decide +kernel)

theorem s13039 : Column true 1 0 170 173 :=
  table_pass (by decide +kernel)

theorem s3414 : Chip ⟨false,2,0,3⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3415 : Chip ⟨false,2,0,3⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3416 : Chip ⟨false,2,0,3⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3417 : Chip ⟨false,2,0,3⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3413 : Ticket.Board ⟨false,2,0,3⟩ 0 0 :=
  board_join (by decide +kernel) s3414 s3415 s3416 s3417

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13306 : Chip ⟨true,2,0,3⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13307 : Chip ⟨true,2,0,3⟩ 1 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13308 : Chip ⟨true,2,0,3⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13309 : Chip ⟨true,2,0,3⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13305 : Ticket.Board ⟨true,2,0,3⟩ 1 2 :=
  board_join (by decide +kernel) s13306 s13307 s13308 s13309

theorem s15871 : Chip ⟨true,5,1,6⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15872 : Chip ⟨true,5,1,6⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15873 : Chip ⟨true,5,1,6⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15874 : Chip ⟨true,5,1,6⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15870 : Ticket.Board ⟨true,5,1,6⟩ 0 1 :=
  board_join (by decide +kernel) s15871 s15872 s15873 s15874

theorem s13915 : Column true 2 0 221 227 :=
  table_pass (by decide +kernel)

theorem s14716 : Column true 3 0 158 181 :=
  table_pass (by decide +kernel)

theorem s13043 : Column true 1 0 179 181 :=
  table_pass (by decide +kernel)

theorem s18748 : Column true 16 7 75 99 :=
  table_pass (by decide +kernel)

theorem s19440 : Column true 27 7 38 48 :=
  table_pass (by decide +kernel)

theorem s15862 : Column true 5 0 282 302 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17857 : Column true 10 4 107 121 :=
  table_pass (by decide +kernel)

theorem s17374 : Column true 9 1 135 144 :=
  table_pass (by decide +kernel)

theorem s19445 : Column true 27 8 37 43 :=
  table_pass (by decide +kernel)

theorem s18856 : Column true 17 7 67 79 :=
  table_pass (by decide +kernel)

theorem s18798 : Column true 17 3 58 67 :=
  table_pass (by decide +kernel)

theorem s3136 : Column false 1 0 139 141 :=
  table_pass (by decide +kernel)

theorem s17290 : Column true 8 3 87 97 :=
  table_pass (by decide +kernel)

theorem s13882 : Column true 2 0 119 123 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19293 : Column true 24 1 39 53 :=
  table_pass (by decide +kernel)

theorem s13659 : Ticket.Board ⟨true,2,0,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3149 : Column false 1 0 145 146 :=
  table_pass (by decide +kernel)

theorem s18300 : Column true 13 1 48 54 :=
  table_pass (by decide +kernel)

theorem s17498 : Column true 9 2 125 133 :=
  table_pass (by decide +kernel)

theorem s16655 : Column true 6 2 165 173 :=
  table_pass (by decide +kernel)

theorem s18471 : Column true 14 1 45 55 :=
  table_pass (by decide +kernel)

theorem s19101 : Column true 21 4 21 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19140 : Column true 21 8 31 37 :=
  table_pass (by decide +kernel)

theorem s19094 : Column true 21 2 42 47 :=
  table_pass (by decide +kernel)

theorem s8140 : Column false 12 1 12 15 :=
  table_pass (by decide +kernel)

theorem s15384 : Column true 3 1 89 90 :=
  table_pass (by decide +kernel)

theorem s18775 : Column true 17 2 17 19 :=
  table_pass (by decide +kernel)

theorem s18609 : Column true 15 2 31 34 :=
  table_pass (by decide +kernel)

theorem s15679 : Column true 4 1 113 123 :=
  table_pass (by decide +kernel)

theorem s18113 : Column true 11 4 50 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18291 : Column true 13 1 20 22 :=
  table_pass (by decide +kernel)

theorem s8831 : Column false 17 8 78 90 :=
  table_pass (by decide +kernel)

theorem s9533 : Column false 31 2 31 43 :=
  table_pass (by decide +kernel)

theorem s9691 : Column false 37 15 37 48 :=
  table_pass (by decide +kernel)

theorem s19682 : Column true 35 7 35 46 :=
  table_pass (by decide +kernel)

theorem s4458 : Column false 2 1 28 31 :=
  table_pass (by decide +kernel)

theorem s6788 : Column false 7 0 131 143 :=
  table_pass (by decide +kernel)

theorem s16627 : Column true 6 2 49 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8381 : Column false 13 5 87 99 :=
  table_pass (by decide +kernel)

theorem s13102 : Column true 1 0 286 287 :=
  table_pass (by decide +kernel)

theorem s12088 : Ticket.Board ⟨true,1,0,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7607 : Column false 9 4 23 25 :=
  table_pass (by decide +kernel)

theorem s7978 : Column false 11 2 18 19 :=
  table_pass (by decide +kernel)

theorem s15570 : Ticket.Board ⟨true,4,1,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13918 : Column true 2 0 235 239 :=
  table_pass (by decide +kernel)

theorem s17887 : Column true 10 5 37 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5897 : Chip ⟨false,5,1,7⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5898 : Chip ⟨false,5,1,7⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5899 : Chip ⟨false,5,1,7⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5900 : Chip ⟨false,5,1,7⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5896 : Ticket.Board ⟨false,5,1,7⟩ 0 0 :=
  board_join (by decide +kernel) s5897 s5898 s5899 s5900

theorem s16486 : Column true 6 1 49 51 :=
  table_pass (by decide +kernel)

theorem s3971 : Column false 2 0 109 111 :=
  table_pass (by decide +kernel)

theorem s6357 : Column false 5 2 241 250 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19079 : Column true 21 1 24 27 :=
  table_pass (by decide +kernel)

theorem s9229 : Column false 23 8 45 54 :=
  table_pass (by decide +kernel)

theorem s7514 : Column false 9 2 119 126 :=
  table_pass (by decide +kernel)

theorem s7865 : Column false 10 4 117 131 :=
  table_pass (by decide +kernel)

theorem s8379 : Column false 13 5 71 80 :=
  table_pass (by decide +kernel)

theorem s8842 : Column false 18 1 55 67 :=
  table_pass (by decide +kernel)

theorem s18634 : Column true 15 4 22 23 :=
  table_pass (by decide +kernel)

theorem s12120 : Ticket.Board ⟨true,1,0,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9054 : Column false 21 2 30 34 :=
  table_pass (by decide +kernel)

theorem s17598 : Column true 9 4 35 37 :=
  table_pass (by decide +kernel)

theorem s4615 : Column false 2 1 171 175 :=
  table_pass (by decide +kernel)

theorem s3264 : Column false 1 0 353 355 :=
  table_pass (by decide +kernel)

theorem s5078 : Ticket.Board ⟨false,3,1,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7979 : Column false 11 2 19 21 :=
  table_pass (by decide +kernel)

theorem s8218 : Column false 13 0 19 22 :=
  table_pass (by decide +kernel)

theorem s18658 : Column true 15 5 24 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13114 : Column true 1 0 311 313 :=
  table_pass (by decide +kernel)

theorem s4743 : Column false 3 0 82 89 :=
  table_pass (by decide +kernel)

theorem s8473 : Column false 14 3 55 67 :=
  table_pass (by decide +kernel)

theorem s7375 : Column false 9 1 26 28 :=
  table_pass (by decide +kernel)

theorem s3227 : Column false 1 0 266 267 :=
  table_pass (by decide +kernel)

theorem s16399 : Ticket.Board ⟨true,6,1,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6310 : Column false 5 2 49 50 :=
  table_pass (by decide +kernel)

theorem s6882 : Column false 7 1 41 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8629 : Column false 15 5 48 53 :=
  table_pass (by decide +kernel)

theorem s18777 : Column true 17 2 21 22 :=
  table_pass (by decide +kernel)

theorem s15407 : Column true 3 1 124 125 :=
  table_pass (by decide +kernel)

theorem s16635 : Column true 6 2 69 71 :=
  table_pass (by decide +kernel)

theorem s18805 : Column true 17 4 21 22 :=
  table_pass (by decide +kernel)

theorem s2699 : Ticket.Board ⟨false,1,0,46⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8277 : Column false 13 2 47 51 :=
  table_pass (by decide +kernel)

theorem s7509 : Column false 9 2 89 94 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18606 : Column true 15 2 26 27 :=
  table_pass (by decide +kernel)

theorem s18164 : Column true 11 5 36 37 :=
  table_pass (by decide +kernel)

theorem s8635 : Column false 15 5 96 105 :=
  table_pass (by decide +kernel)

theorem s13719 : Ticket.Board ⟨true,2,0,35⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14702 : Column true 3 0 38 41 :=
  table_pass (by decide +kernel)

theorem s16886 : Column true 7 1 56 57 :=
  table_pass (by decide +kernel)

theorem s19623 : Column true 33 0 33 47 :=
  table_pass (by decide +kernel)

theorem s19628 : Column true 33 3 33 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12704 : Ticket.Board ⟨true,1,0,74⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3261 : Column false 1 0 346 347 :=
  table_pass (by decide +kernel)

theorem s2707 : Ticket.Board ⟨false,1,0,47⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2253 : Ticket.Board ⟨false,1,0,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8620 : Column false 15 5 22 24 :=
  table_pass (by decide +kernel)

theorem s3038 : Column false 1 0 114 115 :=
  table_pass (by decide +kernel)

theorem s14439 : Ticket.Board ⟨true,2,1,37⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12218 : Ticket.Board ⟨true,1,0,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2725 : Ticket.Board ⟨false,1,0,53⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16112 : Ticket.Board ⟨true,5,2,5⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16217 : Ticket.Board ⟨true,5,2,18⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5751 : Ticket.Board ⟨false,5,0,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7382 : Column false 9 1 36 38 :=
  table_pass (by decide +kernel)

theorem s15961 : Ticket.Board ⟨true,5,1,16⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9117 : Column false 21 10 26 27 :=
  table_pass (by decide +kernel)

theorem s6924 : Ticket.Board ⟨false,7,2,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5430 : Column false 3 1 126 128 :=
  table_pass (by decide +kernel)

theorem s15980 : Ticket.Board ⟨true,5,1,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6203 : Ticket.Board ⟨false,5,2,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3166 : Column false 1 0 159 161 :=
  table_pass (by decide +kernel)

theorem s16934 : Ticket.Board ⟨true,7,2,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2790 : Ticket.Board ⟨false,1,0,65⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13078 : Column true 1 0 231 233 :=
  table_pass (by decide +kernel)

theorem s5608 : Ticket.Board ⟨false,4,1,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14484 : Ticket.Board ⟨true,2,1,49⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17544 : Ticket.Board ⟨true,9,4,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12831 : Ticket.Board ⟨true,1,0,101⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3181 : Column false 1 0 186 187 :=
  table_pass (by decide +kernel)

theorem s6208 : Ticket.Board ⟨false,5,2,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15765 : Ticket.Board ⟨true,5,0,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12939 : Ticket.Board ⟨true,1,0,122⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16971 : Ticket.Board ⟨true,7,2,18⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5167 : Ticket.Board ⟨false,3,1,25⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17536 : Ticket.Board ⟨true,9,4,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15244 : Ticket.Board ⟨true,3,1,38⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15643 : Ticket.Board ⟨true,4,1,29⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18036 : Ticket.Board ⟨true,11,3,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15287 : Ticket.Board ⟨true,3,1,45⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18464 : Column true 14 1 17 19 :=
  table_pass (by decide +kernel)

theorem s13834 : Ticket.Board ⟨true,2,0,71⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2917 : Ticket.Board ⟨false,1,0,89⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16864 : Ticket.Board ⟨true,7,1,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5185 : Ticket.Board ⟨false,3,1,28⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15653 : Ticket.Board ⟨true,4,1,33⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15703 : Ticket.Board ⟨true,5,0,6⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15271 : Ticket.Board ⟨true,3,1,44⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5174 : Ticket.Board ⟨false,3,1,26⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5806 : Ticket.Board ⟨false,5,0,22⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15177 : Ticket.Board ⟨true,3,1,29⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16846 : Ticket.Board ⟨true,7,1,20⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6690 : Ticket.Board ⟨false,6,3,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2976 : Ticket.Board ⟨false,1,0,103⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s19389 : Column true 26 5 57 61 :=
  table_pass (by decide +kernel)

theorem s2996 : Ticket.Board ⟨false,1,0,107⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4554 : Ticket.Board ⟨false,2,1,55⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6000 : Ticket.Board ⟨false,5,1,22⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6445 : Ticket.Board ⟨false,6,1,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5594 : Ticket.Board ⟨false,4,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6766 : Column false 7 0 30 31 :=
  table_pass (by decide +kernel)

theorem s6023 : Ticket.Board ⟨false,5,1,27⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6177 : Ticket.Board ⟨false,5,2,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6017 : Ticket.Board ⟨false,5,1,27⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12494 : Ticket.Board ⟨true,1,0,35⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18555 : Ticket.Board ⟨true,14,7,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9705 : Column false 38 9 38 43 :=
  table_pass (by decide +kernel)

theorem s7116 : Ticket.Board ⟨false,7,3,20⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5258 : Ticket.Board ⟨false,3,1,38⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6055 : Ticket.Board ⟨false,5,1,31⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7574 : Ticket.Board ⟨false,9,4,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5945 : Ticket.Board ⟨false,5,1,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18188 : Ticket.Board ⟨true,12,1,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6485 : Ticket.Board ⟨false,6,1,25⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15304 : Ticket.Board ⟨true,3,1,48⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s19644 : Column true 33 11 50 51 :=
  table_pass (by decide +kernel)

theorem s7290 : Ticket.Board ⟨false,8,3,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6631 : Ticket.Board ⟨false,6,2,29⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6242 : Ticket.Board ⟨false,5,2,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6853 : Ticket.Board ⟨false,7,1,20⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14370 : Ticket.Board ⟨true,2,1,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9483 : Column false 29 10 55 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16949 : Ticket.Board ⟨true,7,2,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15811 : Ticket.Board ⟨true,5,0,29⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16457 : Ticket.Board ⟨true,6,1,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13673 : Ticket.Board ⟨true,2,0,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2721 : Ticket.Board ⟨false,1,0,53⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7458 : Ticket.Board ⟨false,9,2,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5771 : Ticket.Board ⟨false,5,0,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2797 : Ticket.Board ⟨false,1,0,67⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4419 : Ticket.Board ⟨false,2,1,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2904 : Ticket.Board ⟨false,1,0,86⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7599 : Ticket.Board ⟨false,9,4,18⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7653 : Ticket.Board ⟨false,10,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4552 : Ticket.Board ⟨false,2,1,55⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8388 : Ticket.Board ⟨false,13,6,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4684 : Column false 3 0 8 10 :=
  table_pass (by decide +kernel)

theorem s6617 : Column false 6 2 26 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8833 : Column false 18 0 18 86 :=
  table_pass (by decide +kernel)

theorem s9737 : Column false 40 1 40 39 :=
  table_pass (by decide +kernel)

theorem s9813 : Column false 43 13 43 40 :=
  table_pass (by decide +kernel)

theorem s12446 : Column true 1 0 32 33 :=
  table_pass (by decide +kernel)

theorem s14945 : Column true 3 1 7 8 :=
  table_pass (by decide +kernel)

theorem s16734 : Column true 7 0 18 19 :=
  table_pass (by decide +kernel)

theorem s18917 : Column true 18 6 18 88 :=
  table_pass (by decide +kernel)

theorem s19779 : Column true 40 3 40 39 :=
  table_pass (by decide +kernel)

theorem s19855 : Column true 43 15 43 41 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
