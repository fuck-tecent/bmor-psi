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
theorem s374 : Chip ⟨false,1,0,1⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s380 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s381 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s379 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s380 s381

theorem s383 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s384 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s382 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s383 s384

theorem s378 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s379 s382

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s387 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s388 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s386 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s387 s388

theorem s390 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s391 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s389 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s390 s391

theorem s385 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s386 s389

theorem s377 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s378 s385

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s395 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s396 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s394 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s395 s396

theorem s398 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s399 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s397 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s398 s399

theorem s393 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s394 s397

theorem s402 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s403 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s401 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s402 s403

theorem s404 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s400 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s401 s404

theorem s392 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s393 s400

theorem s376 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false] :=
  chip_split (by decide +kernel) s377 s392

theorem s409 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s410 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s408 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s409 s410

theorem s412 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s413 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s411 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s412 s413

theorem s407 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s408 s411

theorem s416 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s417 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s415 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s416 s417

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s418 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s414 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s415 s418

theorem s406 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s407 s414

theorem s419 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s405 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [true] :=
  chip_split (by decide +kernel) s406 s419

theorem s375 : Chip ⟨false,1,0,1⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s376 s405

theorem s425 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s426 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s424 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s425 s426

theorem s428 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s429 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s427 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s428 s429

theorem s423 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s424 s427

theorem s432 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s433 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s431 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s432 s433

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s435 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s436 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s434 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s435 s436

theorem s430 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s431 s434

theorem s422 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s423 s430

theorem s440 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s441 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s439 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s440 s441

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s443 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s444 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s442 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s443 s444

theorem s438 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s439 s442

theorem s447 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s448 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s446 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s447 s448

theorem s449 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s445 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s446 s449

theorem s437 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s438 s445

theorem s421 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false] :=
  chip_split (by decide +kernel) s422 s437

theorem s454 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s455 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s453 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s454 s455

theorem s457 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s458 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s456 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s457 s458

theorem s452 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s453 s456

theorem s461 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s462 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s460 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s461 s462

theorem s463 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s459 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s460 s463

theorem s451 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s452 s459

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s464 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s450 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [true] :=
  chip_split (by decide +kernel) s451 s464

theorem s420 : Chip ⟨false,1,0,1⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s421 s450

theorem s465 : Chip ⟨false,1,0,1⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s373 : Ticket.Board ⟨false,1,0,1⟩ 1 1 :=
  board_join (by decide +kernel) s374 s375 s420 s465

theorem s14243 : Chip ⟨true,2,1,7⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14244 : Chip ⟨true,2,1,7⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14242 : Chip ⟨true,2,1,7⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s14243 s14244

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14246 : Chip ⟨true,2,1,7⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14247 : Chip ⟨true,2,1,7⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14245 : Chip ⟨true,2,1,7⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s14246 s14247

theorem s14248 : Chip ⟨true,2,1,7⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14249 : Chip ⟨true,2,1,7⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14241 : Ticket.Board ⟨true,2,1,7⟩ 2 1 :=
  board_join (by decide +kernel) s14242 s14245 s14248 s14249

theorem s12141 : Chip ⟨true,1,0,17⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12142 : Chip ⟨true,1,0,17⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12140 : Chip ⟨true,1,0,17⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s12141 s12142

theorem s12144 : Chip ⟨true,1,0,17⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12145 : Chip ⟨true,1,0,17⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12143 : Chip ⟨true,1,0,17⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s12144 s12145

theorem s12146 : Chip ⟨true,1,0,17⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12147 : Chip ⟨true,1,0,17⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12139 : Ticket.Board ⟨true,1,0,17⟩ 0 1 :=
  board_join (by decide +kernel) s12140 s12143 s12146 s12147

theorem s13258 : Column true 1 0 1230 1245 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13957 : Column true 2 0 673 691 :=
  table_pass (by decide +kernel)

theorem s13535 : Chip ⟨true,2,0,11⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13536 : Chip ⟨true,2,0,11⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13537 : Chip ⟨true,2,0,11⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13538 : Chip ⟨true,2,0,11⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13534 : Ticket.Board ⟨true,2,0,11⟩ 0 1 :=
  board_join (by decide +kernel) s13535 s13536 s13537 s13538

theorem s14612 : Column true 2 1 465 479 :=
  table_pass (by decide +kernel)

theorem s14975 : Chip ⟨true,3,1,8⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14976 : Chip ⟨true,3,1,8⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14977 : Chip ⟨true,3,1,8⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14978 : Chip ⟨true,3,1,8⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14974 : Ticket.Board ⟨true,3,1,8⟩ 2 2 :=
  board_join (by decide +kernel) s14975 s14976 s14977 s14978

theorem s13577 : Chip ⟨true,2,0,13⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13578 : Chip ⟨true,2,0,13⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13579 : Chip ⟨true,2,0,13⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13580 : Chip ⟨true,2,0,13⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13576 : Ticket.Board ⟨true,2,0,13⟩ 0 0 :=
  board_join (by decide +kernel) s13577 s13578 s13579 s13580

theorem s13947 : Column true 2 0 493 505 :=
  table_pass (by decide +kernel)

theorem s2434 : Chip ⟨false,1,0,22⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2436 : Chip ⟨false,1,0,22⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2437 : Chip ⟨false,1,0,22⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2435 : Chip ⟨false,1,0,22⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s2436 s2437

theorem s2439 : Chip ⟨false,1,0,22⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2440 : Chip ⟨false,1,0,22⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2438 : Chip ⟨false,1,0,22⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s2439 s2440

theorem s2441 : Chip ⟨false,1,0,22⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2433 : Ticket.Board ⟨false,1,0,22⟩ 2 2 :=
  board_join (by decide +kernel) s2434 s2435 s2438 s2441

theorem s18330 : Column true 13 3 13 15 :=
  table_pass (by decide +kernel)

theorem s3354 : Column false 1 0 802 809 :=
  table_pass (by decide +kernel)

theorem s15657 : Column true 4 1 39 41 :=
  table_pass (by decide +kernel)

theorem s19615 : Column true 32 11 32 52 :=
  table_pass (by decide +kernel)

theorem s16303 : Column true 5 2 39 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12436 : Chip ⟨true,1,0,31⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12437 : Chip ⟨true,1,0,31⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12438 : Chip ⟨true,1,0,31⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12439 : Chip ⟨true,1,0,31⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12435 : Ticket.Board ⟨true,1,0,31⟩ 2 1 :=
  board_join (by decide +kernel) s12436 s12437 s12438 s12439

theorem s13204 : Column true 1 0 670 674 :=
  table_pass (by decide +kernel)

theorem s19047 : Column true 20 1 51 67 :=
  table_pass (by decide +kernel)

theorem s19391 : Column true 26 6 37 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16100 : Column true 5 1 234 244 :=
  table_pass (by decide +kernel)

theorem s19507 : Column true 29 6 29 38 :=
  table_pass (by decide +kernel)

theorem s5032 : Chip ⟨false,3,1,9⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5033 : Chip ⟨false,3,1,9⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5034 : Chip ⟨false,3,1,9⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5035 : Chip ⟨false,3,1,9⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5031 : Ticket.Board ⟨false,3,1,9⟩ 2 0 :=
  board_join (by decide +kernel) s5032 s5033 s5034 s5035

theorem s19203 : Column true 22 9 39 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16087 : Column true 5 1 136 142 :=
  table_pass (by decide +kernel)

theorem s18912 : Column true 18 5 41 49 :=
  table_pass (by decide +kernel)

theorem s18324 : Column true 13 2 63 74 :=
  table_pass (by decide +kernel)

theorem s14288 : Ticket.Board ⟨true,2,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18926 : Column true 18 7 57 67 :=
  table_pass (by decide +kernel)

theorem s16480 : Column true 6 1 35 37 :=
  table_pass (by decide +kernel)

theorem s15449 : Column true 3 1 214 220 :=
  table_pass (by decide +kernel)

theorem s5535 : Chip ⟨false,4,1,5⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5536 : Chip ⟨false,4,1,5⟩ 1 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5537 : Chip ⟨false,4,1,5⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5538 : Chip ⟨false,4,1,5⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5534 : Ticket.Board ⟨false,4,1,5⟩ 1 2 :=
  board_join (by decide +kernel) s5535 s5536 s5537 s5538

theorem s17841 : Column true 10 4 23 27 :=
  table_pass (by decide +kernel)

theorem s18945 : Column true 19 0 29 34 :=
  table_pass (by decide +kernel)

theorem s18967 : Column true 19 2 50 57 :=
  table_pass (by decide +kernel)

theorem s17774 : Column true 10 2 141 154 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15378 : Column true 3 1 78 80 :=
  table_pass (by decide +kernel)

theorem s17490 : Column true 9 2 78 83 :=
  table_pass (by decide +kernel)

theorem s14577 : Column true 2 1 171 175 :=
  table_pass (by decide +kernel)

theorem s19525 : Column true 29 11 46 58 :=
  table_pass (by decide +kernel)

theorem s4011 : Column false 2 0 265 271 :=
  table_pass (by decide +kernel)

theorem s18340 : Column true 13 3 32 35 :=
  table_pass (by decide +kernel)

theorem s8136 : Column false 11 5 117 129 :=
  table_pass (by decide +kernel)

theorem s17967 : Column true 11 1 22 24 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19224 : Column true 23 1 28 34 :=
  table_pass (by decide +kernel)

theorem s18319 : Column true 13 2 35 42 :=
  table_pass (by decide +kernel)

theorem s8230 : Column false 13 0 97 111 :=
  table_pass (by decide +kernel)

theorem s7144 : Column false 7 3 29 30 :=
  table_pass (by decide +kernel)

theorem s17593 : Column true 9 4 27 30 :=
  table_pass (by decide +kernel)

theorem s18390 : Column true 13 5 20 23 :=
  table_pass (by decide +kernel)

theorem s5500 : Column false 3 1 438 450 :=
  table_pass (by decide +kernel)

theorem s9428 : Column false 28 1 28 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13097 : Column true 1 0 274 277 :=
  table_pass (by decide +kernel)

theorem s17359 : Column true 9 1 58 62 :=
  table_pass (by decide +kernel)

theorem s3194 : Column false 1 0 206 209 :=
  table_pass (by decide +kernel)

theorem s3284 : Column false 1 0 407 410 :=
  table_pass (by decide +kernel)

theorem s12032 : Ticket.Board ⟨true,1,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s19662 : Column true 34 6 34 47 :=
  table_pass (by decide +kernel)

theorem s17968 : Column true 11 1 24 25 :=
  table_pass (by decide +kernel)

theorem s9296 : Column false 25 3 32 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9417 : Column false 27 11 40 46 :=
  table_pass (by decide +kernel)

theorem s15710 : Ticket.Board ⟨true,5,0,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16775 : Column true 7 0 71 74 :=
  table_pass (by decide +kernel)

theorem s18587 : Column true 15 1 40 42 :=
  table_pass (by decide +kernel)

theorem s8921 : Column false 19 1 60 69 :=
  table_pass (by decide +kernel)

theorem s15447 : Column true 3 1 209 212 :=
  table_pass (by decide +kernel)

theorem s9193 : Column false 23 2 33 42 :=
  table_pass (by decide +kernel)

theorem s9241 : Column false 23 10 33 39 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8130 : Column false 11 5 66 72 :=
  table_pass (by decide +kernel)

theorem s17035 : Ticket.Board ⟨true,7,3,8⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6909 : Column false 7 1 142 152 :=
  table_pass (by decide +kernel)

theorem s8415 : Column false 13 6 42 49 :=
  table_pass (by decide +kernel)

theorem s2803 : Column false 1 0 68 70 :=
  table_pass (by decide +kernel)

theorem s5480 : Column false 3 1 288 294 :=
  table_pass (by decide +kernel)

theorem s6536 : Ticket.Board ⟨false,6,2,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8861 : Column false 18 4 27 31 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17719 : Column true 10 1 143 154 :=
  table_pass (by decide +kernel)

theorem s16933 : Column true 7 2 12 14 :=
  table_pass (by decide +kernel)

theorem s15086 : Ticket.Board ⟨true,3,1,16⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18643 : Column true 15 4 39 42 :=
  table_pass (by decide +kernel)

theorem s18678 : Column true 15 6 82 98 :=
  table_pass (by decide +kernel)

theorem s5443 : Column false 3 1 146 149 :=
  table_pass (by decide +kernel)

theorem s16891 : Column true 7 1 69 72 :=
  table_pass (by decide +kernel)

theorem s9290 : Column false 25 2 25 30 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18372 : Column true 13 4 33 35 :=
  table_pass (by decide +kernel)

theorem s9164 : Column false 22 8 35 45 :=
  table_pass (by decide +kernel)

theorem s7626 : Column false 9 4 51 54 :=
  table_pass (by decide +kernel)

theorem s5072 : Ticket.Board ⟨false,3,1,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16538 : Ticket.Board ⟨true,6,2,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15417 : Column true 3 1 137 138 :=
  table_pass (by decide +kernel)

theorem s3983 : Column false 2 0 143 145 :=
  table_pass (by decide +kernel)

theorem s18885 : Column true 18 2 23 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8579 : Column false 15 2 54 58 :=
  table_pass (by decide +kernel)

theorem s6181 : Ticket.Board ⟨false,5,2,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6647 : Column false 6 2 49 51 :=
  table_pass (by decide +kernel)

theorem s19196 : Column true 22 8 22 27 :=
  table_pass (by decide +kernel)

theorem s18561 : Column true 14 7 31 33 :=
  table_pass (by decide +kernel)

theorem s16492 : Column true 6 1 61 63 :=
  table_pass (by decide +kernel)

theorem s2692 : Ticket.Board ⟨false,1,0,43⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17356 : Column true 9 1 51 52 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8751 : Column false 17 3 17 20 :=
  table_pass (by decide +kernel)

theorem s8792 : Column false 17 5 86 92 :=
  table_pass (by decide +kernel)

theorem s9039 : Column false 21 0 43 65 :=
  table_pass (by decide +kernel)

theorem s3242 : Column false 1 0 301 302 :=
  table_pass (by decide +kernel)

theorem s14423 : Ticket.Board ⟨true,2,1,33⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8550 : Column false 15 1 41 44 :=
  table_pass (by decide +kernel)

theorem s7054 : Ticket.Board ⟨false,7,3,8⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3256 : Column false 1 0 331 334 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3997 : Column false 2 0 191 193 :=
  table_pass (by decide +kernel)

theorem s12688 : Ticket.Board ⟨true,1,0,71⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15140 : Ticket.Board ⟨true,3,1,24⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8858 : Column false 18 4 21 23 :=
  table_pass (by decide +kernel)

theorem s15733 : Ticket.Board ⟨true,5,0,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7016 : Column false 7 2 51 53 :=
  table_pass (by decide +kernel)

theorem s17396 : Ticket.Board ⟨true,9,2,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9012 : Column false 20 3 20 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6502 : Column false 6 1 59 61 :=
  table_pass (by decide +kernel)

theorem s9450 : Column false 28 13 53 61 :=
  table_pass (by decide +kernel)

theorem s16821 : Ticket.Board ⟨true,7,1,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19618 : Column true 32 13 49 54 :=
  table_pass (by decide +kernel)

theorem s8753 : Column false 17 3 22 23 :=
  table_pass (by decide +kernel)

theorem s2812 : Ticket.Board ⟨false,1,0,70⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4338 : Ticket.Board ⟨false,2,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6329 : Column false 5 2 87 90 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5959 : Ticket.Board ⟨false,5,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12421 : Ticket.Board ⟨true,1,0,30⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17723 : Ticket.Board ⟨true,10,2,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16432 : Ticket.Board ⟨true,6,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14962 : Ticket.Board ⟨true,3,1,8⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12820 : Ticket.Board ⟨true,1,0,97⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15947 : Ticket.Board ⟨true,5,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9713 : Column false 38 17 38 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4487 : Ticket.Board ⟨false,2,1,37⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6553 : Ticket.Board ⟨false,6,2,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15630 : Ticket.Board ⟨true,4,1,27⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16582 : Ticket.Board ⟨true,6,2,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6557 : Ticket.Board ⟨false,6,2,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16826 : Ticket.Board ⟨true,7,1,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2412 : Ticket.Board ⟨false,1,0,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17648 : Ticket.Board ⟨true,10,0,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6823 : Ticket.Board ⟨false,7,1,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15254 : Ticket.Board ⟨true,3,1,40⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15138 : Ticket.Board ⟨true,3,1,24⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13833 : Ticket.Board ⟨true,2,0,71⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7080 : Ticket.Board ⟨false,7,3,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13845 : Ticket.Board ⟨true,2,0,73⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17633 : Ticket.Board ⟨true,10,0,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17949 : Ticket.Board ⟨true,11,1,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3871 : Ticket.Board ⟨false,2,0,53⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15312 : Ticket.Board ⟨true,3,1,49⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16046 : Ticket.Board ⟨true,5,1,31⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7649 : Ticket.Board ⟨false,10,0,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2961 : Ticket.Board ⟨false,1,0,97⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4542 : Ticket.Board ⟨false,2,1,51⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17233 : Ticket.Board ⟨true,8,3,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16984 : Ticket.Board ⟨true,7,2,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7101 : Ticket.Board ⟨false,7,3,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8216 : Column false 13 0 15 17 :=
  table_pass (by decide +kernel)

theorem s6452 : Ticket.Board ⟨false,6,1,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19771 : Column true 39 15 39 46 :=
  table_pass (by decide +kernel)

theorem s7453 : Ticket.Board ⟨false,9,2,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3093 : Ticket.Board ⟨false,1,0,130⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8235 : Column false 13 1 19 20 :=
  table_pass (by decide +kernel)

theorem s16261 : Ticket.Board ⟨true,5,2,27⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17957 : Ticket.Board ⟨true,11,1,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16263 : Ticket.Board ⟨true,5,2,27⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17821 : Ticket.Board ⟨true,10,4,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16859 : Ticket.Board ⟨true,7,1,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7568 : Ticket.Board ⟨false,9,4,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2684 : Ticket.Board ⟨false,1,0,42⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7110 : Ticket.Board ⟨false,7,3,20⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15768 : Ticket.Board ⟨true,5,0,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17572 : Ticket.Board ⟨true,9,4,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5316 : Ticket.Board ⟨false,3,1,46⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18238 : Ticket.Board ⟨true,12,5,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6287 : Ticket.Board ⟨false,5,2,31⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15305 : Ticket.Board ⟨true,3,1,48⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s19559 : Column true 30 11 55 56 :=
  table_pass (by decide +kernel)

theorem s5323 : Ticket.Board ⟨false,3,1,48⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6630 : Ticket.Board ⟨false,6,2,29⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5739 : Ticket.Board ⟨false,5,0,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6211 : Ticket.Board ⟨false,5,2,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s19835 : Column true 42 17 42 44 :=
  table_pass (by decide +kernel)

theorem s5365 : Ticket.Board ⟨false,3,1,53⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6998 : Ticket.Board ⟨false,7,2,26⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5377 : Ticket.Board ⟨false,3,1,57⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18356 : Ticket.Board ⟨true,13,4,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6963 : Ticket.Board ⟨false,7,2,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12664 : Ticket.Board ⟨true,1,0,67⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2776 : Ticket.Board ⟨false,1,0,62⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s19739 : Column true 38 3 38 41 :=
  table_pass (by decide +kernel)

theorem s8254 : Column false 13 1 118 119 :=
  table_pass (by decide +kernel)

theorem s4700 : Ticket.Board ⟨false,3,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6794 : Column false 7 0 219 220 :=
  table_pass (by decide +kernel)

theorem s12941 : Ticket.Board ⟨true,1,0,122⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5804 : Ticket.Board ⟨false,5,0,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4550 : Ticket.Board ⟨false,2,1,55⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6757 : Ticket.Board ⟨false,7,0,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4662 : Column false 3 0 3 5 :=
  table_pass (by decide +kernel)

theorem s6595 : Column false 6 2 22 23 :=
  table_pass (by decide +kernel)

theorem s8700 : Column false 16 6 16 99 :=
  table_pass (by decide +kernel)

theorem s9722 : Column false 39 6 39 41 :=
  table_pass (by decide +kernel)

theorem s9811 : Column false 43 11 43 39 :=
  table_pass (by decide +kernel)

theorem s12344 : Column true 1 0 24 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14671 : Column true 3 0 12 13 :=
  table_pass (by decide +kernel)

theorem s16691 : Column true 7 0 7 10 :=
  table_pass (by decide +kernel)

theorem s18873 : Column true 18 0 18 86 :=
  table_pass (by decide +kernel)

theorem s19777 : Column true 40 1 40 39 :=
  table_pass (by decide +kernel)

theorem s19853 : Column true 43 13 43 40 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
