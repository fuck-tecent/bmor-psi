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
theorem s10334 : Chip ⟨true,1,0,1⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s10340 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10341 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10339 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s10340 s10341

theorem s10343 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10344 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10342 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s10343 s10344

theorem s10338 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s10339 s10342

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10347 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10348 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10346 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s10347 s10348

theorem s10350 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10351 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10349 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s10350 s10351

theorem s10345 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s10346 s10349

theorem s10337 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s10338 s10345

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10355 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10356 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10354 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s10355 s10356

theorem s10358 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10359 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10357 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s10358 s10359

theorem s10353 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s10354 s10357

theorem s10362 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10363 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10361 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s10362 s10363

theorem s10364 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10360 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s10361 s10364

theorem s10352 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s10353 s10360

theorem s10336 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false] :=
  chip_split (by decide +kernel) s10337 s10352

theorem s10369 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10370 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10368 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s10369 s10370

theorem s10372 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10373 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10371 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s10372 s10373

theorem s10367 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s10368 s10371

theorem s10376 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10377 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10375 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s10376 s10377

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10378 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10374 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s10375 s10378

theorem s10366 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s10367 s10374

theorem s10379 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10365 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [true] :=
  chip_split (by decide +kernel) s10366 s10379

theorem s10335 : Chip ⟨true,1,0,1⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s10336 s10365

theorem s10385 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10386 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10384 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s10385 s10386

theorem s10388 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10389 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10387 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s10388 s10389

theorem s10383 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s10384 s10387

theorem s10392 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10393 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10391 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s10392 s10393

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10395 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10396 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10394 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s10395 s10396

theorem s10390 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s10391 s10394

theorem s10382 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s10383 s10390

theorem s10400 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10401 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10399 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s10400 s10401

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10403 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10404 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10402 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s10403 s10404

theorem s10398 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s10399 s10402

theorem s10407 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10408 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10406 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s10407 s10408

theorem s10409 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10405 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s10406 s10409

theorem s10397 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s10398 s10405

theorem s10381 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false] :=
  chip_split (by decide +kernel) s10382 s10397

theorem s10414 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10415 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10413 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s10414 s10415

theorem s10417 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10418 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10416 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s10417 s10418

theorem s10412 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s10413 s10416

theorem s10421 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10422 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10420 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s10421 s10422

theorem s10423 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10419 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s10420 s10423

theorem s10411 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s10412 s10419

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10424 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10410 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [true] :=
  chip_split (by decide +kernel) s10411 s10424

theorem s10380 : Chip ⟨true,1,0,1⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s10381 s10410

theorem s10425 : Chip ⟨true,1,0,1⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s10333 : Ticket.Board ⟨true,1,0,1⟩ 1 2 :=
  board_join (by decide +kernel) s10334 s10335 s10380 s10425

theorem s14621 : Column true 2 1 621 639 :=
  table_pass (by decide +kernel)

theorem s4040 : Column false 2 0 623 647 :=
  table_pass (by decide +kernel)

theorem s13946 : Column true 2 0 481 493 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12316 : Chip ⟨true,1,0,23⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12317 : Chip ⟨true,1,0,23⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12318 : Chip ⟨true,1,0,23⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12319 : Chip ⟨true,1,0,23⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12315 : Ticket.Board ⟨true,1,0,23⟩ 0 1 :=
  board_join (by decide +kernel) s12316 s12317 s12318 s12319

theorem s13944 : Column true 2 0 455 467 :=
  table_pass (by decide +kernel)

theorem s3353 : Column false 1 0 793 802 :=
  table_pass (by decide +kernel)

theorem s16619 : Column true 6 2 31 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16990 : Column true 7 2 30 31 :=
  table_pass (by decide +kernel)

theorem s13873 : Column true 2 0 97 101 :=
  table_pass (by decide +kernel)

theorem s13162 : Column true 1 0 449 454 :=
  table_pass (by decide +kernel)

theorem s15906 : Chip ⟨true,5,1,7⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15907 : Chip ⟨true,5,1,7⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15908 : Chip ⟨true,5,1,7⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15909 : Chip ⟨true,5,1,7⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15905 : Ticket.Board ⟨true,5,1,7⟩ 2 0 :=
  board_join (by decide +kernel) s15906 s15907 s15908 s15909

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15658 : Column true 4 1 41 45 :=
  table_pass (by decide +kernel)

theorem s17375 : Column true 9 1 144 155 :=
  table_pass (by decide +kernel)

theorem s16093 : Column true 5 1 174 183 :=
  table_pass (by decide +kernel)

theorem s19227 : Column true 23 1 54 67 :=
  table_pass (by decide +kernel)

theorem s19510 : Column true 29 7 29 40 :=
  table_pass (by decide +kernel)

theorem s2472 : Chip ⟨false,1,0,23⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2473 : Chip ⟨false,1,0,23⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2474 : Chip ⟨false,1,0,23⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2475 : Chip ⟨false,1,0,23⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2471 : Ticket.Board ⟨false,1,0,23⟩ 2 2 :=
  board_join (by decide +kernel) s2472 s2473 s2474 s2475

theorem s13095 : Column true 1 0 267 271 :=
  table_pass (by decide +kernel)

theorem s13663 : Ticket.Board ⟨true,2,0,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s19046 : Column true 20 1 39 51 :=
  table_pass (by decide +kernel)

theorem s15478 : Column true 3 1 358 365 :=
  table_pass (by decide +kernel)

theorem s12513 : Ticket.Board ⟨true,1,0,38⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18852 : Column true 17 7 40 46 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18969 : Column true 19 2 70 82 :=
  table_pass (by decide +kernel)

theorem s17220 : Column true 8 1 87 99 :=
  table_pass (by decide +kernel)

theorem s12497 : Ticket.Board ⟨true,1,0,35⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s19142 : Column true 21 8 41 46 :=
  table_pass (by decide +kernel)

theorem s15899 : Ticket.Board ⟨true,5,1,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16683 : Column true 6 3 53 67 :=
  table_pass (by decide +kernel)

theorem s19152 : Column true 21 10 23 27 :=
  table_pass (by decide +kernel)

theorem s18207 : Column true 12 1 55 61 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4626 : Column false 2 1 231 237 :=
  table_pass (by decide +kernel)

theorem s18444 : Column true 13 6 61 67 :=
  table_pass (by decide +kernel)

theorem s18168 : Column true 11 5 45 48 :=
  table_pass (by decide +kernel)

theorem s17855 : Column true 10 4 87 95 :=
  table_pass (by decide +kernel)

theorem s17770 : Column true 10 2 89 99 :=
  table_pass (by decide +kernel)

theorem s18065 : Column true 11 3 25 26 :=
  table_pass (by decide +kernel)

theorem s16081 : Column true 5 1 107 114 :=
  table_pass (by decide +kernel)

theorem s4637 : Column false 2 1 325 333 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16096 : Column true 5 1 198 207 :=
  table_pass (by decide +kernel)

theorem s19032 : Column true 19 9 19 22 :=
  table_pass (by decide +kernel)

theorem s9550 : Column false 31 10 31 45 :=
  table_pass (by decide +kernel)

theorem s13687 : Ticket.Board ⟨true,2,0,23⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6305 : Column false 5 2 42 43 :=
  table_pass (by decide +kernel)

theorem s9531 : Column false 31 1 31 42 :=
  table_pass (by decide +kernel)

theorem s17981 : Column true 11 1 61 69 :=
  table_pass (by decide +kernel)

theorem s15669 : Column true 4 1 71 75 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19417 : Column true 27 1 27 32 :=
  table_pass (by decide +kernel)

theorem s8228 : Column false 13 0 71 83 :=
  table_pass (by decide +kernel)

theorem s5925 : Chip ⟨false,5,1,7⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5926 : Chip ⟨false,5,1,7⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5927 : Chip ⟨false,5,1,7⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5928 : Chip ⟨false,5,1,7⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5924 : Ticket.Board ⟨false,5,1,7⟩ 2 2 :=
  board_join (by decide +kernel) s5925 s5926 s5927 s5928

theorem s6911 : Column false 7 1 161 172 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12561 : Ticket.Board ⟨true,1,0,43⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8192 : Column false 12 5 16 19 :=
  table_pass (by decide +kernel)

theorem s19234 : Column true 23 3 28 32 :=
  table_pass (by decide +kernel)

theorem s6303 : Column false 5 2 39 41 :=
  table_pass (by decide +kernel)

theorem s9028 : Column false 20 7 45 61 :=
  table_pass (by decide +kernel)

theorem s7232 : Column false 8 1 25 27 :=
  table_pass (by decide +kernel)

theorem s18467 : Column true 14 1 23 27 :=
  table_pass (by decide +kernel)

theorem s5487 : Column false 3 1 332 338 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19099 : Column true 21 3 43 62 :=
  table_pass (by decide +kernel)

theorem s9306 : Column false 25 6 30 37 :=
  table_pass (by decide +kernel)

theorem s8936 : Column false 19 3 32 40 :=
  table_pass (by decide +kernel)

theorem s12126 : Ticket.Board ⟨true,1,0,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9460 : Column false 29 3 29 38 :=
  table_pass (by decide +kernel)

theorem s9614 : Column false 33 16 39 46 :=
  table_pass (by decide +kernel)

theorem s8337 : Column false 13 4 81 90 :=
  table_pass (by decide +kernel)

theorem s8785 : Column false 17 5 30 34 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8798 : Column false 17 6 29 34 :=
  table_pass (by decide +kernel)

theorem s5490 : Column false 3 1 354 361 :=
  table_pass (by decide +kernel)

theorem s13111 : Column true 1 0 305 307 :=
  table_pass (by decide +kernel)

theorem s16688 : Column true 6 3 181 209 :=
  table_pass (by decide +kernel)

theorem s18695 : Column true 15 7 38 41 :=
  table_pass (by decide +kernel)

theorem s7633 : Column false 9 4 75 81 :=
  table_pass (by decide +kernel)

theorem s8717 : Column false 17 0 29 35 :=
  table_pass (by decide +kernel)

theorem s8594 : Column false 15 4 18 19 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9162 : Column false 22 8 22 29 :=
  table_pass (by decide +kernel)

theorem s12607 : Ticket.Board ⟨true,1,0,58⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13907 : Column true 2 0 197 199 :=
  table_pass (by decide +kernel)

theorem s2635 : Ticket.Board ⟨false,1,0,37⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15093 : Ticket.Board ⟨true,3,1,18⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13138 : Column true 1 0 370 371 :=
  table_pass (by decide +kernel)

theorem s5399 : Column false 3 1 78 80 :=
  table_pass (by decide +kernel)

theorem s18107 : Column true 11 4 33 34 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13709 : Ticket.Board ⟨true,2,0,31⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8681 : Column false 16 3 19 23 :=
  table_pass (by decide +kernel)

theorem s12596 : Ticket.Board ⟨true,1,0,55⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16633 : Column true 6 2 65 67 :=
  table_pass (by decide +kernel)

theorem s8454 : Column false 14 2 27 31 :=
  table_pass (by decide +kernel)

theorem s9594 : Column false 33 5 42 48 :=
  table_pass (by decide +kernel)

theorem s7236 : Column false 8 1 33 37 :=
  table_pass (by decide +kernel)

theorem s8524 : Column false 14 7 23 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18636 : Column true 15 4 25 26 :=
  table_pass (by decide +kernel)

theorem s6535 : Ticket.Board ⟨false,6,2,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14418 : Ticket.Board ⟨true,2,1,31⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8765 : Column false 17 4 18 19 :=
  table_pass (by decide +kernel)

theorem s7306 : Column false 8 3 37 39 :=
  table_pass (by decide +kernel)

theorem s19694 : Column true 35 16 46 52 :=
  table_pass (by decide +kernel)

theorem s15840 : Column true 5 0 82 83 :=
  table_pass (by decide +kernel)

theorem s7613 : Column false 9 4 33 34 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18097 : Column true 11 4 14 15 :=
  table_pass (by decide +kernel)

theorem s12655 : Ticket.Board ⟨true,1,0,65⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15950 : Ticket.Board ⟨true,5,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18981 : Column true 19 4 23 26 :=
  table_pass (by decide +kernel)

theorem s9687 : Column false 37 11 37 45 :=
  table_pass (by decide +kernel)

theorem s3995 : Column false 2 0 185 187 :=
  table_pass (by decide +kernel)

theorem s13741 : Ticket.Board ⟨true,2,0,41⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3263 : Column false 1 0 349 353 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9600 : Column false 33 9 33 49 :=
  table_pass (by decide +kernel)

theorem s8845 : Column false 18 2 18 23 :=
  table_pass (by decide +kernel)

theorem s12767 : Ticket.Board ⟨true,1,0,86⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12720 : Ticket.Board ⟨true,1,0,77⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6077 : Column false 5 1 72 75 :=
  table_pass (by decide +kernel)

theorem s9654 : Column false 35 16 46 52 :=
  table_pass (by decide +kernel)

theorem s8624 : Column false 15 5 29 32 :=
  table_pass (by decide +kernel)

theorem s8846 : Column false 18 2 23 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12762 : Ticket.Board ⟨true,1,0,85⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2768 : Ticket.Board ⟨false,1,0,61⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5772 : Ticket.Board ⟨false,5,0,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14473 : Ticket.Board ⟨true,2,1,45⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6082 : Column false 5 1 82 84 :=
  table_pass (by decide +kernel)

theorem s16697 : Ticket.Board ⟨true,7,0,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16249 : Ticket.Board ⟨true,5,2,22⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6543 : Ticket.Board ⟨false,6,2,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16570 : Ticket.Board ⟨true,6,2,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12325 : Ticket.Board ⟨true,1,0,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4587 : Column false 2 1 89 91 :=
  table_pass (by decide +kernel)

theorem s5150 : Ticket.Board ⟨false,3,1,22⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7193 : Ticket.Board ⟨false,8,1,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4481 : Ticket.Board ⟨false,2,1,37⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6546 : Ticket.Board ⟨false,6,2,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17186 : Ticket.Board ⟨true,8,1,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12880 : Ticket.Board ⟨true,1,0,109⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7430 : Ticket.Board ⟨false,9,2,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6429 : Ticket.Board ⟨false,6,1,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15245 : Ticket.Board ⟨true,3,1,38⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15735 : Ticket.Board ⟨true,5,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13828 : Ticket.Board ⟨true,2,0,67⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7821 : Ticket.Board ⟨false,10,4,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7876 : Ticket.Board ⟨false,10,5,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15259 : Ticket.Board ⟨true,3,1,41⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7333 : Ticket.Board ⟨false,9,1,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13674 : Ticket.Board ⟨true,2,0,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13017 : Ticket.Board ⟨true,1,0,146⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12977 : Ticket.Board ⟨true,1,0,131⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6304 : Column false 5 2 41 42 :=
  table_pass (by decide +kernel)

theorem s18223 : Ticket.Board ⟨true,12,5,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5179 : Ticket.Board ⟨false,3,1,26⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7543 : Ticket.Board ⟨false,9,4,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16614 : Ticket.Board ⟨true,6,2,27⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17738 : Ticket.Board ⟨true,10,2,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7570 : Ticket.Board ⟨false,9,4,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4696 : Ticket.Board ⟨false,3,0,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7554 : Ticket.Board ⟨false,9,4,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5244 : Ticket.Board ⟨false,3,1,36⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18412 : Ticket.Board ⟨true,13,6,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5285 : Ticket.Board ⟨false,3,1,41⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7782 : Ticket.Board ⟨false,10,3,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5595 : Ticket.Board ⟨false,4,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7672 : Column false 10 0 21 23 :=
  table_pass (by decide +kernel)

theorem s6024 : Ticket.Board ⟨false,5,1,27⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6179 : Ticket.Board ⟨false,5,2,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7824 : Ticket.Board ⟨false,10,4,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13693 : Ticket.Board ⟨true,2,0,29⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3156 : Ticket.Board ⟨false,1,0,146⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5251 : Ticket.Board ⟨false,3,1,37⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3151 : Ticket.Board ⟨false,1,0,146⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4570 : Ticket.Board ⟨false,2,1,67⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7737 : Ticket.Board ⟨false,10,2,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5369 : Ticket.Board ⟨false,3,1,53⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18185 : Ticket.Board ⟨true,12,1,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14413 : Ticket.Board ⟨true,2,1,31⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7368 : Ticket.Board ⟨false,9,1,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6619 : Ticket.Board ⟨false,6,2,27⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5359 : Ticket.Board ⟨false,3,1,52⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5353 : Ticket.Board ⟨false,3,1,52⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7537 : Ticket.Board ⟨false,9,4,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2629 : Ticket.Board ⟨false,1,0,35⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s18130 : Ticket.Board ⟨true,11,5,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6811 : Ticket.Board ⟨false,7,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15273 : Ticket.Board ⟨true,3,1,44⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13750 : Ticket.Board ⟨true,2,0,43⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7366 : Ticket.Board ⟨false,9,1,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16459 : Ticket.Board ⟨true,6,1,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16199 : Ticket.Board ⟨true,5,2,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2723 : Ticket.Board ⟨false,1,0,53⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12685 : Ticket.Board ⟨true,1,0,71⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6713 : Ticket.Board ⟨false,7,0,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9796 : Column false 42 18 42 45 :=
  table_pass (by decide +kernel)

theorem s2830 : Ticket.Board ⟨false,1,0,73⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9696 : Column false 38 0 38 41 :=
  table_pass (by decide +kernel)

theorem s3862 : Ticket.Board ⟨false,2,0,47⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2968 : Ticket.Board ⟨false,1,0,101⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3076 : Ticket.Board ⟨false,1,0,122⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3141 : Ticket.Board ⟨false,1,0,142⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3781 : Column false 2 0 22 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5787 : Column false 5 0 18 19 :=
  table_pass (by decide +kernel)

theorem s7552 : Column false 9 4 12 13 :=
  table_pass (by decide +kernel)

theorem s9451 : Column false 28 14 28 62 :=
  table_pass (by decide +kernel)

theorem s9780 : Column false 42 2 42 37 :=
  table_pass (by decide +kernel)

theorem s9848 : Column false 45 3 45 35 :=
  table_pass (by decide +kernel)

theorem s13755 : Column true 2 0 44 47 :=
  table_pass (by decide +kernel)

theorem s15931 : Column true 5 1 9 12 :=
  table_pass (by decide +kernel)

theorem s17680 : Column true 10 1 10 11 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19606 : Column true 32 2 32 49 :=
  table_pass (by decide +kernel)

theorem s19822 : Column true 42 4 42 37 :=
  table_pass (by decide +kernel)

theorem s19890 : Column true 45 5 45 35 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
