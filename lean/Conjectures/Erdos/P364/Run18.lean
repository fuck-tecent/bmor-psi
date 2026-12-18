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
theorem s281 : Chip ⟨false,1,0,1⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s287 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s288 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s286 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s287 s288

theorem s290 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s291 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s289 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s290 s291

theorem s285 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s286 s289

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s294 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s295 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s293 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s294 s295

theorem s297 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s298 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s296 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s297 s298

theorem s292 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s293 s296

theorem s284 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s285 s292

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s302 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s303 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s301 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s302 s303

theorem s305 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s306 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s304 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s305 s306

theorem s300 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s301 s304

theorem s309 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s310 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s308 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s309 s310

theorem s311 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s307 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s308 s311

theorem s299 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s300 s307

theorem s283 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false] :=
  chip_split (by decide +kernel) s284 s299

theorem s316 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s317 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s315 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s316 s317

theorem s319 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s320 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s318 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s319 s320

theorem s314 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s315 s318

theorem s323 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s324 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s322 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s323 s324

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s325 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s321 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s322 s325

theorem s313 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s314 s321

theorem s326 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s312 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [true] :=
  chip_split (by decide +kernel) s313 s326

theorem s282 : Chip ⟨false,1,0,1⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s283 s312

theorem s332 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s333 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s331 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s332 s333

theorem s335 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s336 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s334 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s335 s336

theorem s330 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s331 s334

theorem s339 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s340 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s338 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s339 s340

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s342 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s343 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s341 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s342 s343

theorem s337 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s338 s341

theorem s329 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s330 s337

theorem s347 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s348 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s346 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s347 s348

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s350 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s351 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s349 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s350 s351

theorem s345 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s346 s349

theorem s354 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s355 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s353 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s354 s355

theorem s356 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s352 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s353 s356

theorem s344 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s345 s352

theorem s328 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false] :=
  chip_split (by decide +kernel) s329 s344

theorem s361 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s362 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s360 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s361 s362

theorem s364 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s365 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s363 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s364 s365

theorem s359 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s360 s363

theorem s368 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s369 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s367 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s368 s369

theorem s370 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s366 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s367 s370

theorem s358 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s359 s366

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s371 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s357 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [true] :=
  chip_split (by decide +kernel) s358 s371

theorem s327 : Chip ⟨false,1,0,1⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s328 s357

theorem s372 : Chip ⟨false,1,0,1⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s280 : Ticket.Board ⟨false,1,0,1⟩ 1 0 :=
  board_join (by decide +kernel) s281 s282 s327 s372

theorem s14234 : Chip ⟨true,2,1,7⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14235 : Chip ⟨true,2,1,7⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14233 : Chip ⟨true,2,1,7⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s14234 s14235

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14237 : Chip ⟨true,2,1,7⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14238 : Chip ⟨true,2,1,7⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14236 : Chip ⟨true,2,1,7⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s14237 s14238

theorem s14239 : Chip ⟨true,2,1,7⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14240 : Chip ⟨true,2,1,7⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14232 : Ticket.Board ⟨true,2,1,7⟩ 2 0 :=
  board_join (by decide +kernel) s14233 s14236 s14239 s14240

theorem s12132 : Chip ⟨true,1,0,17⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12133 : Chip ⟨true,1,0,17⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12131 : Chip ⟨true,1,0,17⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s12132 s12133

theorem s12135 : Chip ⟨true,1,0,17⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12136 : Chip ⟨true,1,0,17⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12134 : Chip ⟨true,1,0,17⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s12135 s12136

theorem s12137 : Chip ⟨true,1,0,17⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12138 : Chip ⟨true,1,0,17⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12130 : Ticket.Board ⟨true,1,0,17⟩ 0 0 :=
  board_join (by decide +kernel) s12131 s12134 s12137 s12138

theorem s13252 : Column true 1 0 1142 1157 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14618 : Column true 2 1 565 583 :=
  table_pass (by decide +kernel)

theorem s13540 : Chip ⟨true,2,0,11⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13541 : Chip ⟨true,2,0,11⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13542 : Chip ⟨true,2,0,11⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13543 : Chip ⟨true,2,0,11⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13539 : Ticket.Board ⟨true,2,0,11⟩ 0 2 :=
  board_join (by decide +kernel) s13540 s13541 s13542 s13543

theorem s13950 : Column true 2 0 541 555 :=
  table_pass (by decide +kernel)

theorem s14970 : Chip ⟨true,3,1,8⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14971 : Chip ⟨true,3,1,8⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14972 : Chip ⟨true,3,1,8⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14973 : Chip ⟨true,3,1,8⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14969 : Ticket.Board ⟨true,3,1,8⟩ 2 1 :=
  board_join (by decide +kernel) s14970 s14971 s14972 s14973

theorem s13029 : Column true 1 0 154 155 :=
  table_pass (by decide +kernel)

theorem s3361 : Column false 1 0 869 879 :=
  table_pass (by decide +kernel)

theorem s2416 : Chip ⟨false,1,0,22⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2418 : Chip ⟨false,1,0,22⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2419 : Chip ⟨false,1,0,22⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2417 : Chip ⟨false,1,0,22⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s2418 s2419

theorem s2421 : Chip ⟨false,1,0,22⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2422 : Chip ⟨false,1,0,22⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2420 : Chip ⟨false,1,0,22⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s2421 s2422

theorem s2423 : Chip ⟨false,1,0,22⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2415 : Ticket.Board ⟨false,1,0,22⟩ 2 0 :=
  board_join (by decide +kernel) s2416 s2417 s2420 s2423

theorem s3342 : Column false 1 0 703 710 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17338 : Column true 9 1 23 24 :=
  table_pass (by decide +kernel)

theorem s18244 : Column true 12 5 16 19 :=
  table_pass (by decide +kernel)

theorem s16358 : Column true 5 2 279 294 :=
  table_pass (by decide +kernel)

theorem s3317 : Column false 1 0 545 553 :=
  table_pass (by decide +kernel)

theorem s18787 : Column true 17 2 73 83 :=
  table_pass (by decide +kernel)

theorem s14715 : Column true 3 0 143 158 :=
  table_pass (by decide +kernel)

theorem s15820 : Column true 5 0 37 38 :=
  table_pass (by decide +kernel)

theorem s16356 : Column true 5 2 254 265 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18406 : Column true 13 5 86 98 :=
  table_pass (by decide +kernel)

theorem s19634 : Column true 33 7 33 42 :=
  table_pass (by decide +kernel)

theorem s17499 : Column true 9 2 133 141 :=
  table_pass (by decide +kernel)

theorem s18445 : Column true 13 6 67 74 :=
  table_pass (by decide +kernel)

theorem s18262 : Column true 12 5 87 97 :=
  table_pass (by decide +kernel)

theorem s18303 : Column true 13 1 66 75 :=
  table_pass (by decide +kernel)

theorem s19434 : Column true 27 5 37 44 :=
  table_pass (by decide +kernel)

theorem s17156 : Column true 7 3 113 121 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12659 : Column true 1 0 66 67 :=
  table_pass (by decide +kernel)

theorem s17594 : Column true 9 4 30 31 :=
  table_pass (by decide +kernel)

theorem s19028 : Column true 19 8 50 57 :=
  table_pass (by decide +kernel)

theorem s17205 : Column true 8 1 27 29 :=
  table_pass (by decide +kernel)

theorem s19198 : Column true 22 8 33 41 :=
  table_pass (by decide +kernel)

theorem s15452 : Column true 3 1 226 232 :=
  table_pass (by decide +kernel)

theorem s19261 : Column true 23 7 57 69 :=
  table_pass (by decide +kernel)

theorem s6194 : Column false 5 2 11 13 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16075 : Column true 5 1 88 91 :=
  table_pass (by decide +kernel)

theorem s19023 : Column true 19 8 26 29 :=
  table_pass (by decide +kernel)

theorem s18782 : Column true 17 2 34 42 :=
  table_pass (by decide +kernel)

theorem s18712 : Column true 16 1 33 39 :=
  table_pass (by decide +kernel)

theorem s4022 : Column false 2 0 359 371 :=
  table_pass (by decide +kernel)

theorem s4629 : Column false 2 1 249 255 :=
  table_pass (by decide +kernel)

theorem s19137 : Column true 21 8 23 26 :=
  table_pass (by decide +kernel)

theorem s6912 : Column false 7 1 172 185 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8050 : Column false 11 3 121 134 :=
  table_pass (by decide +kernel)

theorem s18924 : Column true 18 7 39 47 :=
  table_pass (by decide +kernel)

theorem s16341 : Column true 5 2 131 139 :=
  table_pass (by decide +kernel)

theorem s8477 : Column false 14 4 14 17 :=
  table_pass (by decide +kernel)

theorem s18005 : Column true 11 2 21 22 :=
  table_pass (by decide +kernel)

theorem s2739 : Column false 1 0 56 58 :=
  table_pass (by decide +kernel)

theorem s18434 : Column true 13 6 29 31 :=
  table_pass (by decide +kernel)

theorem s7409 : Column false 9 1 131 140 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9560 : Column false 31 14 31 42 :=
  table_pass (by decide +kernel)

theorem s5915 : Chip ⟨false,5,1,7⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5916 : Chip ⟨false,5,1,7⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5917 : Chip ⟨false,5,1,7⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5918 : Chip ⟨false,5,1,7⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5914 : Ticket.Board ⟨false,5,1,7⟩ 2 0 :=
  board_join (by decide +kernel) s5915 s5916 s5917 s5918

theorem s13146 : Column true 1 0 391 394 :=
  table_pass (by decide +kernel)

theorem s9630 : Column false 34 14 34 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5388 : Column false 3 1 64 65 :=
  table_pass (by decide +kernel)

theorem s15571 : Ticket.Board ⟨true,4,1,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s9488 : Column false 29 12 35 43 :=
  table_pass (by decide +kernel)

theorem s9228 : Column false 23 8 34 45 :=
  table_pass (by decide +kernel)

theorem s14568 : Column true 2 1 139 141 :=
  table_pass (by decide +kernel)

theorem s8901 : Column false 18 8 63 75 :=
  table_pass (by decide +kernel)

theorem s8747 : Column false 17 2 51 61 :=
  table_pass (by decide +kernel)

theorem s8977 : Column false 19 7 42 50 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3189 : Column false 1 0 199 201 :=
  table_pass (by decide +kernel)

theorem s6170 : Ticket.Board ⟨false,5,2,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9476 : Column false 29 8 46 56 :=
  table_pass (by decide +kernel)

theorem s9404 : Column false 27 8 31 37 :=
  table_pass (by decide +kernel)

theorem s2652 : Ticket.Board ⟨false,1,0,38⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17209 : Column true 8 1 37 39 :=
  table_pass (by decide +kernel)

theorem s7515 : Column false 9 2 126 134 :=
  table_pass (by decide +kernel)

theorem s14571 : Column true 2 1 151 153 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9203 : Column false 23 4 23 31 :=
  table_pass (by decide +kernel)

theorem s14573 : Column true 2 1 157 159 :=
  table_pass (by decide +kernel)

theorem s15396 : Column true 3 1 106 108 :=
  table_pass (by decide +kernel)

theorem s7480 : Column false 9 2 23 25 :=
  table_pass (by decide +kernel)

theorem s6927 : Column false 7 2 10 11 :=
  table_pass (by decide +kernel)

theorem s8456 : Column false 14 2 33 39 :=
  table_pass (by decide +kernel)

theorem s9254 : Column false 24 1 24 31 :=
  table_pass (by decide +kernel)

theorem s6093 : Column false 5 1 115 120 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7715 : Column false 10 1 45 49 :=
  table_pass (by decide +kernel)

theorem s13120 : Column true 1 0 323 326 :=
  table_pass (by decide +kernel)

theorem s7943 : Column false 11 1 25 26 :=
  table_pass (by decide +kernel)

theorem s8926 : Column false 19 2 33 38 :=
  table_pass (by decide +kernel)

theorem s3980 : Column false 2 0 133 137 :=
  table_pass (by decide +kernel)

theorem s16400 : Ticket.Board ⟨true,6,1,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7796 : Column false 10 3 25 29 :=
  table_pass (by decide +kernel)

theorem s7763 : Column false 10 2 29 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5471 : Column false 3 1 240 246 :=
  table_pass (by decide +kernel)

theorem s9521 : Column false 30 12 30 56 :=
  table_pass (by decide +kernel)

theorem s8306 : Column false 13 3 107 119 :=
  table_pass (by decide +kernel)

theorem s17765 : Column true 10 2 53 57 :=
  table_pass (by decide +kernel)

theorem s8848 : Column false 18 2 29 33 :=
  table_pass (by decide +kernel)

theorem s7151 : Column false 7 3 41 42 :=
  table_pass (by decide +kernel)

theorem s4604 : Column false 2 1 133 135 :=
  table_pass (by decide +kernel)

theorem s12619 : Ticket.Board ⟨true,1,0,59⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16491 : Column true 6 1 59 61 :=
  table_pass (by decide +kernel)

theorem s18580 : Column true 15 1 24 25 :=
  table_pass (by decide +kernel)

theorem s4606 : Column false 2 1 139 141 :=
  table_pass (by decide +kernel)

theorem s2686 : Ticket.Board ⟨false,1,0,43⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8204 : Column false 12 5 49 53 :=
  table_pass (by decide +kernel)

theorem s15103 : Ticket.Board ⟨true,3,1,20⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5091 : Ticket.Board ⟨false,3,1,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16417 : Ticket.Board ⟨true,6,1,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16548 : Ticket.Board ⟨true,6,2,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8469 : Column false 14 3 29 35 :=
  table_pass (by decide +kernel)

theorem s12660 : Ticket.Board ⟨true,1,0,67⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8832 : Column false 17 8 90 95 :=
  table_pass (by decide +kernel)

theorem s8565 : Column false 15 2 21 22 :=
  table_pass (by decide +kernel)

theorem s3891 : Column false 2 0 56 59 :=
  table_pass (by decide +kernel)

theorem s14440 : Ticket.Board ⟨true,2,1,37⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8973 : Column false 19 7 24 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15734 : Ticket.Board ⟨true,5,0,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12773 : Ticket.Board ⟨true,1,0,86⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17395 : Ticket.Board ⟨true,9,2,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6804 : Ticket.Board ⟨false,7,1,8⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5435 : Column false 3 1 133 134 :=
  table_pass (by decide +kernel)

theorem s13048 : Column true 1 0 186 187 :=
  table_pass (by decide +kernel)

theorem s7021 : Column false 7 2 62 63 :=
  table_pass (by decide +kernel)

theorem s16941 : Ticket.Board ⟨true,7,2,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16813 : Ticket.Board ⟨true,7,1,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3817 : Ticket.Board ⟨false,2,0,35⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5592 : Ticket.Board ⟨false,4,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8651 : Column false 15 7 28 29 :=
  table_pass (by decide +kernel)

theorem s6797 : Ticket.Board ⟨false,7,1,8⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7529 : Ticket.Board ⟨false,9,4,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4675 : Ticket.Board ⟨false,3,0,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15753 : Ticket.Board ⟨true,5,0,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12890 : Ticket.Board ⟨true,1,0,110⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17864 : Ticket.Board ⟨true,10,5,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12838 : Ticket.Board ⟨true,1,0,101⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2875 : Ticket.Board ⟨false,1,0,82⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12919 : Ticket.Board ⟨true,1,0,118⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5584 : Ticket.Board ⟨false,4,1,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9774 : Column false 41 17 41 45 :=
  table_pass (by decide +kernel)

theorem s12882 : Ticket.Board ⟨true,1,0,109⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15496 : Column true 3 1 510 513 :=
  table_pass (by decide +kernel)

theorem s19395 : Column true 26 7 55 61 :=
  table_pass (by decide +kernel)

theorem s16965 : Ticket.Board ⟨true,7,2,18⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15736 : Ticket.Board ⟨true,5,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13824 : Ticket.Board ⟨true,2,0,67⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16003 : Ticket.Board ⟨true,5,1,24⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5777 : Ticket.Board ⟨false,5,0,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16955 : Ticket.Board ⟨true,7,2,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6441 : Ticket.Board ⟨false,6,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17130 : Column true 7 3 33 34 :=
  table_pass (by decide +kernel)

theorem s18094 : Ticket.Board ⟨true,11,4,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6563 : Ticket.Board ⟨false,6,2,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17411 : Ticket.Board ⟨true,9,2,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2943 : Ticket.Board ⟨false,1,0,95⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16536 : Ticket.Board ⟨true,6,2,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9753 : Column false 40 17 40 46 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16616 : Ticket.Board ⟨true,6,2,27⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17740 : Ticket.Board ⟨true,10,2,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15289 : Ticket.Board ⟨true,3,1,46⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3900 : Ticket.Board ⟨false,2,0,59⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9508 : Column false 30 5 47 53 :=
  table_pass (by decide +kernel)

theorem s17750 : Ticket.Board ⟨true,10,2,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7234 : Column false 8 1 29 31 :=
  table_pass (by decide +kernel)

theorem s5684 : Column false 4 1 55 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17257 : Ticket.Board ⟨true,8,3,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15125 : Ticket.Board ⟨true,3,1,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7346 : Ticket.Board ⟨false,9,1,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6962 : Ticket.Board ⟨false,7,2,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7091 : Ticket.Board ⟨false,7,3,16⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2655 : Ticket.Board ⟨false,1,0,39⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7215 : Ticket.Board ⟨false,8,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3139 : Ticket.Board ⟨false,1,0,142⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7595 : Ticket.Board ⟨false,9,4,18⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17899 : Ticket.Board ⟨true,11,0,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3115 : Ticket.Board ⟨false,1,0,133⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6270 : Ticket.Board ⟨false,5,2,30⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6005 : Ticket.Board ⟨false,5,1,24⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6472 : Ticket.Board ⟨false,6,1,23⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15240 : Ticket.Board ⟨true,3,1,38⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16222 : Ticket.Board ⟨true,5,2,18⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19758 : Column true 39 2 39 40 :=
  table_pass (by decide +kernel)

theorem s8189 : Ticket.Board ⟨false,12,5,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s19498 : Column true 29 2 50 54 :=
  table_pass (by decide +kernel)

theorem s19765 : Column true 39 9 39 42 :=
  table_pass (by decide +kernel)

theorem s16751 : Ticket.Board ⟨true,7,0,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9609 : Column false 33 13 51 52 :=
  table_pass (by decide +kernel)

theorem s5313 : Ticket.Board ⟨false,3,1,46⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15274 : Ticket.Board ⟨true,3,1,44⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7520 : Column false 9 2 171 172 :=
  table_pass (by decide +kernel)

theorem s6633 : Ticket.Board ⟨false,6,2,29⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17423 : Ticket.Board ⟨true,9,2,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12674 : Ticket.Board ⟨true,1,0,70⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12652 : Ticket.Board ⟨true,1,0,65⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6974 : Ticket.Board ⟨false,7,2,18⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3819 : Ticket.Board ⟨false,2,0,35⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12759 : Ticket.Board ⟨true,1,0,85⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6687 : Ticket.Board ⟨false,6,3,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12845 : Ticket.Board ⟨true,1,0,103⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4711 : Ticket.Board ⟨false,3,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2989 : Ticket.Board ⟨false,1,0,106⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3054 : Ticket.Board ⟨false,1,0,118⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3950 : Ticket.Board ⟨false,2,0,73⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3913 : Column false 2 0 62 65 :=
  table_pass (by decide +kernel)

theorem s6216 : Column false 5 2 16 18 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7780 : Column false 10 3 10 11 :=
  table_pass (by decide +kernel)

theorem s9581 : Column false 32 14 32 55 :=
  table_pass (by decide +kernel)

theorem s9788 : Column false 42 10 42 39 :=
  table_pass (by decide +kernel)

theorem s9856 : Column false 45 11 45 37 :=
  table_pass (by decide +kernel)

theorem s14189 : Column true 2 1 4 7 :=
  table_pass (by decide +kernel)

theorem s16387 : Column true 6 1 6 7 :=
  table_pass (by decide +kernel)

theorem s17897 : Column true 11 0 11 13 :=
  table_pass (by decide +kernel)

theorem s19697 : Column true 36 0 36 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19830 : Column true 42 12 42 40 :=
  table_pass (by decide +kernel)

theorem s19898 : Column true 45 13 45 38 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
