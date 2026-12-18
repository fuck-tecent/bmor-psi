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
theorem s10241 : Chip ⟨true,1,0,1⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s10247 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10248 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10246 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s10247 s10248

theorem s10250 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10251 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10249 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s10250 s10251

theorem s10245 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s10246 s10249

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10254 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10255 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10253 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s10254 s10255

theorem s10257 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10258 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10256 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s10257 s10258

theorem s10252 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s10253 s10256

theorem s10244 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s10245 s10252

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10262 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10263 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10261 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s10262 s10263

theorem s10265 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10266 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10264 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s10265 s10266

theorem s10260 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s10261 s10264

theorem s10269 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10270 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10268 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s10269 s10270

theorem s10271 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10267 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s10268 s10271

theorem s10259 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s10260 s10267

theorem s10243 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false] :=
  chip_split (by decide +kernel) s10244 s10259

theorem s10276 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10277 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10275 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s10276 s10277

theorem s10279 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10280 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10278 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s10279 s10280

theorem s10274 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s10275 s10278

theorem s10283 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10284 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10282 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s10283 s10284

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10285 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10281 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s10282 s10285

theorem s10273 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s10274 s10281

theorem s10286 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10272 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [true] :=
  chip_split (by decide +kernel) s10273 s10286

theorem s10242 : Chip ⟨true,1,0,1⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s10243 s10272

theorem s10292 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10293 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10291 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s10292 s10293

theorem s10295 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10296 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10294 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s10295 s10296

theorem s10290 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s10291 s10294

theorem s10299 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10300 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10298 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s10299 s10300

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10302 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10303 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10301 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s10302 s10303

theorem s10297 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s10298 s10301

theorem s10289 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s10290 s10297

theorem s10307 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10308 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10306 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s10307 s10308

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10310 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10311 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10309 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s10310 s10311

theorem s10305 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s10306 s10309

theorem s10314 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10315 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10313 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s10314 s10315

theorem s10316 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10312 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s10313 s10316

theorem s10304 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s10305 s10312

theorem s10288 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false] :=
  chip_split (by decide +kernel) s10289 s10304

theorem s10321 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10322 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10320 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s10321 s10322

theorem s10324 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10325 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10323 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s10324 s10325

theorem s10319 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s10320 s10323

theorem s10328 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10329 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10327 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s10328 s10329

theorem s10330 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10326 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s10327 s10330

theorem s10318 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s10319 s10326

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10331 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10317 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [true] :=
  chip_split (by decide +kernel) s10318 s10331

theorem s10287 : Chip ⟨true,1,0,1⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s10288 s10317

theorem s10332 : Chip ⟨true,1,0,1⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s10240 : Ticket.Board ⟨true,1,0,1⟩ 1 1 :=
  board_join (by decide +kernel) s10241 s10242 s10287 s10332

theorem s13251 : Column true 1 0 1130 1142 :=
  table_pass (by decide +kernel)

theorem s2138 : Chip ⟨false,1,0,13⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2139 : Chip ⟨false,1,0,13⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2137 : Chip ⟨false,1,0,13⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s2138 s2139

theorem s2141 : Chip ⟨false,1,0,13⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2142 : Chip ⟨false,1,0,13⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2140 : Chip ⟨false,1,0,13⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s2141 s2142

theorem s2143 : Chip ⟨false,1,0,13⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2144 : Chip ⟨false,1,0,13⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2136 : Ticket.Board ⟨false,1,0,13⟩ 0 0 :=
  board_join (by decide +kernel) s2137 s2140 s2143 s2144

theorem s14609 : Column true 2 1 415 435 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13214 : Column true 1 0 745 754 :=
  table_pass (by decide +kernel)

theorem s13486 : Chip ⟨true,2,0,7⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13487 : Chip ⟨true,2,0,7⟩ 1 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13488 : Chip ⟨true,2,0,7⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13489 : Chip ⟨true,2,0,7⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13485 : Ticket.Board ⟨true,2,0,7⟩ 1 0 :=
  board_join (by decide +kernel) s13486 s13487 s13488 s13489

theorem s16618 : Column true 6 2 28 31 :=
  table_pass (by decide +kernel)

theorem s2324 : Chip ⟨false,1,0,19⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2325 : Chip ⟨false,1,0,19⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2323 : Chip ⟨false,1,0,19⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s2324 s2325

theorem s2327 : Chip ⟨false,1,0,19⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2328 : Chip ⟨false,1,0,19⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2326 : Chip ⟨false,1,0,19⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s2327 s2328

theorem s2329 : Chip ⟨false,1,0,19⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2330 : Chip ⟨false,1,0,19⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2322 : Ticket.Board ⟨false,1,0,19⟩ 0 0 :=
  board_join (by decide +kernel) s2323 s2326 s2329 s2330

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14587 : Column true 2 1 223 229 :=
  table_pass (by decide +kernel)

theorem s12404 : Chip ⟨true,1,0,29⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12405 : Chip ⟨true,1,0,29⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12406 : Chip ⟨true,1,0,29⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12407 : Chip ⟨true,1,0,29⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12403 : Ticket.Board ⟨true,1,0,29⟩ 2 1 :=
  board_join (by decide +kernel) s12404 s12405 s12406 s12407

theorem s19671 : Column true 34 15 34 52 :=
  table_pass (by decide +kernel)

theorem s19190 : Column true 22 6 55 72 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14591 : Column true 2 1 247 253 :=
  table_pass (by decide +kernel)

theorem s19492 : Column true 29 0 38 53 :=
  table_pass (by decide +kernel)

theorem s16353 : Column true 5 2 223 234 :=
  table_pass (by decide +kernel)

theorem s17628 : Column true 9 4 162 171 :=
  table_pass (by decide +kernel)

theorem s19253 : Column true 23 6 38 47 :=
  table_pass (by decide +kernel)

theorem s18365 : Column true 13 4 18 19 :=
  table_pass (by decide +kernel)

theorem s18772 : Column true 17 1 60 70 :=
  table_pass (by decide +kernel)

theorem s19348 : Column true 25 7 38 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19039 : Column true 19 9 44 53 :=
  table_pass (by decide +kernel)

theorem s14713 : Column true 3 0 113 130 :=
  table_pass (by decide +kernel)

theorem s12512 : Ticket.Board ⟨true,1,0,38⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15687 : Column true 4 1 185 197 :=
  table_pass (by decide +kernel)

theorem s18566 : Column true 14 7 61 75 :=
  table_pass (by decide +kernel)

theorem s19038 : Column true 19 9 38 44 :=
  table_pass (by decide +kernel)

theorem s12499 : Ticket.Board ⟨true,1,0,35⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18513 : Column true 14 4 67 81 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4623 : Column false 2 1 211 219 :=
  table_pass (by decide +kernel)

theorem s18077 : Column true 11 3 62 68 :=
  table_pass (by decide +kernel)

theorem s17856 : Column true 10 4 95 107 :=
  table_pass (by decide +kernel)

theorem s15829 : Column true 5 0 53 58 :=
  table_pass (by decide +kernel)

theorem s13174 : Column true 1 0 502 505 :=
  table_pass (by decide +kernel)

theorem s19299 : Column true 24 5 24 33 :=
  table_pass (by decide +kernel)

theorem s9111 : Column false 21 9 21 43 :=
  table_pass (by decide +kernel)

theorem s18641 : Column true 15 4 33 35 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14560 : Column true 2 1 117 119 :=
  table_pass (by decide +kernel)

theorem s18939 : Column true 18 8 59 67 :=
  table_pass (by decide +kernel)

theorem s8970 : Column false 19 6 65 77 :=
  table_pass (by decide +kernel)

theorem s19156 : Column true 21 10 37 41 :=
  table_pass (by decide +kernel)

theorem s19667 : Column true 34 11 34 49 :=
  table_pass (by decide +kernel)

theorem s19193 : Column true 22 7 35 45 :=
  table_pass (by decide +kernel)

theorem s19115 : Column true 21 5 35 39 :=
  table_pass (by decide +kernel)

theorem s13686 : Ticket.Board ⟨true,2,0,23⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9224 : Column false 23 7 46 58 :=
  table_pass (by decide +kernel)

theorem s6058 : Column false 5 1 36 39 :=
  table_pass (by decide +kernel)

theorem s15663 : Column true 4 1 53 55 :=
  table_pass (by decide +kernel)

theorem s7778 : Column false 10 2 123 137 :=
  table_pass (by decide +kernel)

theorem s16316 : Column true 5 2 58 59 :=
  table_pass (by decide +kernel)

theorem s19129 : Column true 21 7 34 39 :=
  table_pass (by decide +kernel)

theorem s18991 : Column true 19 5 21 24 :=
  table_pass (by decide +kernel)

theorem s9271 : Column false 24 7 43 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15576 : Ticket.Board ⟨true,4,1,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3234 : Column false 1 0 283 286 :=
  table_pass (by decide +kernel)

theorem s6915 : Column false 7 1 208 220 :=
  table_pass (by decide +kernel)

theorem s18289 : Column true 13 1 18 19 :=
  table_pass (by decide +kernel)

theorem s9084 : Column false 21 5 58 66 :=
  table_pass (by decide +kernel)

theorem s8867 : Column false 18 4 75 87 :=
  table_pass (by decide +kernel)

theorem s16327 : Column true 5 2 82 85 :=
  table_pass (by decide +kernel)

theorem s8443 : Column false 14 1 35 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18994 : Column true 19 5 32 36 :=
  table_pass (by decide +kernel)

theorem s18764 : Column true 17 1 22 24 :=
  table_pass (by decide +kernel)

theorem s6676 : Column false 6 2 183 193 :=
  table_pass (by decide +kernel)

theorem s16910 : Column true 7 1 210 220 :=
  table_pass (by decide +kernel)

theorem s7992 : Column false 11 2 49 54 :=
  table_pass (by decide +kernel)

theorem s7806 : Column false 10 3 71 79 :=
  table_pass (by decide +kernel)

theorem s19675 : Column true 35 0 35 44 :=
  table_pass (by decide +kernel)

theorem s7905 : Column false 11 0 38 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9145 : Column false 22 4 45 59 :=
  table_pass (by decide +kernel)

theorem s5856 : Column false 5 0 106 111 :=
  table_pass (by decide +kernel)

theorem s6165 : Ticket.Board ⟨false,5,2,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8419 : Column false 13 6 65 71 :=
  table_pass (by decide +kernel)

theorem s9101 : Column false 21 8 23 26 :=
  table_pass (by decide +kernel)

theorem s5048 : Ticket.Board ⟨false,3,1,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7795 : Column false 10 3 23 25 :=
  table_pass (by decide +kernel)

theorem s8987 : Column false 19 8 35 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7244 : Column false 8 1 65 73 :=
  table_pass (by decide +kernel)

theorem s7886 : Column false 10 5 39 47 :=
  table_pass (by decide +kernel)

theorem s4432 : Ticket.Board ⟨false,2,1,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9286 : Column false 25 1 32 38 :=
  table_pass (by decide +kernel)

theorem s13691 : Ticket.Board ⟨true,2,0,29⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9051 : Column false 21 2 21 23 :=
  table_pass (by decide +kernel)

theorem s9163 : Column false 22 8 29 35 :=
  table_pass (by decide +kernel)

theorem s18316 : Column true 13 2 27 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9221 : Column false 23 7 28 33 :=
  table_pass (by decide +kernel)

theorem s8592 : Column false 15 4 15 17 :=
  table_pass (by decide +kernel)

theorem s3232 : Column false 1 0 278 281 :=
  table_pass (by decide +kernel)

theorem s9343 : Column false 26 2 49 60 :=
  table_pass (by decide +kernel)

theorem s8883 : Column false 18 7 29 33 :=
  table_pass (by decide +kernel)

theorem s18874 : Column true 18 1 18 21 :=
  table_pass (by decide +kernel)

theorem s14629 : Ticket.Board ⟨true,3,0,5⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16178 : Ticket.Board ⟨true,5,2,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15581 : Ticket.Board ⟨true,4,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16494 : Column true 6 1 65 67 :=
  table_pass (by decide +kernel)

theorem s4757 : Column false 3 0 323 347 :=
  table_pass (by decide +kernel)

theorem s8290 : Column false 13 3 22 23 :=
  table_pass (by decide +kernel)

theorem s15750 : Ticket.Board ⟨true,5,0,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17974 : Column true 11 1 36 37 :=
  table_pass (by decide +kernel)

theorem s16912 : Ticket.Board ⟨true,7,2,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7503 : Column false 9 2 66 69 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9233 : Column false 23 9 26 29 :=
  table_pass (by decide +kernel)

theorem s14428 : Ticket.Board ⟨true,2,1,33⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6650 : Column false 6 2 55 61 :=
  table_pass (by decide +kernel)

theorem s8332 : Column false 13 4 50 53 :=
  table_pass (by decide +kernel)

theorem s17103 : Column true 7 3 21 22 :=
  table_pass (by decide +kernel)

theorem s9732 : Column false 39 16 39 46 :=
  table_pass (by decide +kernel)

theorem s9664 : Column false 36 7 36 45 :=
  table_pass (by decide +kernel)

theorem s12735 : Ticket.Board ⟨true,1,0,82⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15143 : Ticket.Board ⟨true,3,1,25⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5420 : Column false 3 1 110 112 :=
  table_pass (by decide +kernel)

theorem s9590 : Column false 33 3 33 47 :=
  table_pass (by decide +kernel)

theorem s17053 : Ticket.Board ⟨true,7,3,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7490 : Column false 9 2 39 41 :=
  table_pass (by decide +kernel)

theorem s12280 : Ticket.Board ⟨true,1,0,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5438 : Column false 3 1 137 138 :=
  table_pass (by decide +kernel)

theorem s15610 : Ticket.Board ⟨true,4,1,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12764 : Ticket.Board ⟨true,1,0,85⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4467 : Ticket.Board ⟨false,2,1,31⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7388 : Column false 9 1 46 47 :=
  table_pass (by decide +kernel)

theorem s7389 : Column false 9 1 47 48 :=
  table_pass (by decide +kernel)

theorem s19482 : Column true 28 9 53 58 :=
  table_pass (by decide +kernel)

theorem s15706 : Ticket.Board ⟨true,5,0,6⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6917 : Ticket.Board ⟨false,7,2,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6120 : Ticket.Board ⟨false,5,2,5⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17861 : Ticket.Board ⟨true,10,5,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15234 : Ticket.Board ⟨true,3,1,37⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15201 : Ticket.Board ⟨true,3,1,32⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12361 : Ticket.Board ⟨true,1,0,26⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3839 : Ticket.Board ⟨false,2,0,41⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4489 : Ticket.Board ⟨false,2,1,37⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13789 : Ticket.Board ⟨true,2,0,59⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17965 : Column true 11 1 20 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17128 : Column true 7 3 30 32 :=
  table_pass (by decide +kernel)

theorem s2852 : Ticket.Board ⟨false,1,0,77⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17688 : Ticket.Board ⟨true,10,1,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12967 : Ticket.Board ⟨true,1,0,130⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16455 : Ticket.Board ⟨true,6,1,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18532 : Column true 14 6 21 23 :=
  table_pass (by decide +kernel)

theorem s3860 : Ticket.Board ⟨false,2,0,47⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7257 : Ticket.Board ⟨false,8,3,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16594 : Ticket.Board ⟨true,6,2,23⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4520 : Ticket.Board ⟨false,2,1,45⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13846 : Ticket.Board ⟨true,2,0,73⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16241 : Ticket.Board ⟨true,5,2,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14673 : Ticket.Board ⟨true,3,0,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15705 : Ticket.Board ⟨true,5,0,6⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5974 : Ticket.Board ⟨false,5,1,18⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16471 : Ticket.Board ⟨true,6,1,23⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7651 : Ticket.Board ⟨false,10,0,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16039 : Ticket.Board ⟨true,5,1,31⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17906 : Ticket.Board ⟨true,11,0,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5256 : Ticket.Board ⟨false,3,1,37⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2983 : Ticket.Board ⟨false,1,0,103⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17830 : Ticket.Board ⟨true,10,4,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8097 : Ticket.Board ⟨false,11,5,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3015 : Ticket.Board ⟨false,1,0,109⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6592 : Ticket.Board ⟨false,6,2,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16591 : Ticket.Board ⟨true,6,2,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3916 : Ticket.Board ⟨false,2,0,65⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12122 : Ticket.Board ⟨true,1,0,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3927 : Ticket.Board ⟨false,2,0,67⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7089 : Ticket.Board ⟨false,7,3,16⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17432 : Ticket.Board ⟨true,9,2,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5277 : Ticket.Board ⟨false,3,1,40⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3138 : Ticket.Board ⟨false,1,0,142⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7594 : Ticket.Board ⟨false,9,4,18⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6372 : Ticket.Board ⟨false,6,0,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4576 : Ticket.Board ⟨false,2,1,67⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7286 : Ticket.Board ⟨false,8,3,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17876 : Ticket.Board ⟨true,10,5,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s19459 : Column true 27 11 61 62 :=
  table_pass (by decide +kernel)

theorem s15157 : Ticket.Board ⟨true,3,1,26⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2562 : Ticket.Board ⟨false,1,0,31⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s19763 : Column true 39 7 39 41 :=
  table_pass (by decide +kernel)

theorem s8262 : Ticket.Board ⟨false,13,2,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15572 : Ticket.Board ⟨true,4,1,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s19837 : Column true 42 19 42 46 :=
  table_pass (by decide +kernel)

theorem s6241 : Ticket.Board ⟨false,5,2,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7578 : Ticket.Board ⟨false,9,4,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17244 : Ticket.Board ⟨true,8,3,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18227 : Ticket.Board ⟨true,12,5,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6482 : Ticket.Board ⟨false,6,1,25⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2691 : Ticket.Board ⟨false,1,0,43⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17306 : Ticket.Board ⟨true,9,1,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6295 : Ticket.Board ⟨false,5,2,34⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8096 : Ticket.Board ⟨false,11,5,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6944 : Ticket.Board ⟨false,7,2,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13825 : Ticket.Board ⟨true,2,0,67⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13836 : Ticket.Board ⟨true,2,0,71⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2818 : Ticket.Board ⟨false,1,0,71⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2883 : Ticket.Board ⟨false,1,0,83⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2659 : Ticket.Board ⟨false,1,0,39⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12930 : Ticket.Board ⟨true,1,0,119⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3044 : Ticket.Board ⟨false,1,0,115⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3106 : Ticket.Board ⟨false,1,0,131⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4250 : Column false 2 1 4 7 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6399 : Column false 6 1 8 9 :=
  table_pass (by decide +kernel)

theorem s7916 : Column false 11 1 11 12 :=
  table_pass (by decide +kernel)

theorem s9660 : Column false 36 3 36 43 :=
  table_pass (by decide +kernel)

theorem s9792 : Column false 42 14 42 42 :=
  table_pass (by decide +kernel)

theorem s9860 : Column false 45 15 45 40 :=
  table_pass (by decide +kernel)

theorem s14365 : Column true 2 1 16 17 :=
  table_pass (by decide +kernel)

theorem s16431 : Column true 6 1 14 15 :=
  table_pass (by decide +kernel)

theorem s18181 : Column true 12 0 12 128 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19703 : Column true 36 6 36 44 :=
  table_pass (by decide +kernel)

theorem s19834 : Column true 42 16 42 43 :=
  table_pass (by decide +kernel)

theorem s19902 : Column true 45 17 45 41 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
