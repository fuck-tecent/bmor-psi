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
theorem s10432 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10433 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10431 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s10432 s10433

theorem s10435 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10436 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10434 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s10435 s10436

theorem s10430 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s10431 s10434

theorem s10439 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10440 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10438 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s10439 s10440

theorem s10442 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10443 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10441 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s10442 s10443

theorem s10437 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s10438 s10441

theorem s10429 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s10430 s10437

theorem s10447 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10448 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10446 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s10447 s10448

theorem s10450 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10451 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10449 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s10450 s10451

theorem s10445 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s10446 s10449

theorem s10454 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10455 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10453 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s10454 s10455

theorem s10457 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10458 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10456 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true,true,false] :=
  chip_split (by decide +kernel) s10457 s10458

theorem s10452 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s10453 s10456

theorem s10444 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s10445 s10452

theorem s10428 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false] :=
  chip_split (by decide +kernel) s10429 s10444

theorem s10463 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10464 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10462 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s10463 s10464

theorem s10466 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10467 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10465 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s10466 s10467

theorem s10461 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s10462 s10465

theorem s10470 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10471 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10469 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s10470 s10471

theorem s10473 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10474 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10472 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true,false,true] :=
  chip_split (by decide +kernel) s10473 s10474

theorem s10468 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s10469 s10472

theorem s10460 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s10461 s10468

theorem s10478 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10479 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10477 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,false,true,true] :=
  chip_split (by decide +kernel) s10478 s10479

theorem s10480 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10476 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [false,true,true] :=
  chip_split (by decide +kernel) s10477 s10480

theorem s10481 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10475 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true,true] :=
  chip_split (by decide +kernel) s10476 s10481

theorem s10459 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [true] :=
  chip_split (by decide +kernel) s10460 s10475

theorem s10427 : Chip ⟨true,1,0,1⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s10428 s10459

theorem s10482 : Chip ⟨true,1,0,1⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10488 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10489 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10487 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s10488 s10489

theorem s10491 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10492 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10490 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s10491 s10492

theorem s10486 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s10487 s10490

theorem s10495 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10496 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10494 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s10495 s10496

theorem s10498 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10499 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10497 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s10498 s10499

theorem s10493 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s10494 s10497

theorem s10485 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s10486 s10493

theorem s10503 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10504 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10502 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s10503 s10504

theorem s10506 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10507 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10505 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s10506 s10507

theorem s10501 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s10502 s10505

theorem s10510 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10511 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10509 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s10510 s10511

theorem s10513 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10514 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10512 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true,true,false] :=
  chip_split (by decide +kernel) s10513 s10514

theorem s10508 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s10509 s10512

theorem s10500 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s10501 s10508

theorem s10484 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s10485 s10500

theorem s10519 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10520 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10518 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s10519 s10520

theorem s10522 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10523 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10521 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s10522 s10523

theorem s10517 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s10518 s10521

theorem s10526 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10527 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10525 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s10526 s10527

theorem s10529 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10530 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10528 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true,false,true] :=
  chip_split (by decide +kernel) s10529 s10530

theorem s10524 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s10525 s10528

theorem s10516 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s10517 s10524

theorem s10534 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10535 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10533 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,false,true,true] :=
  chip_split (by decide +kernel) s10534 s10535

theorem s10536 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10532 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s10533 s10536

theorem s10537 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10531 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true,true] :=
  chip_split (by decide +kernel) s10532 s10537

theorem s10515 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s10516 s10531

theorem s10483 : Chip ⟨true,1,0,1⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s10484 s10515

theorem s10538 : Chip ⟨true,1,0,1⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10426 : Ticket.Board ⟨true,1,0,1⟩ 2 0 :=
  board_join (by decide +kernel) s10427 s10482 s10483 s10538

theorem s13089 : Column true 1 0 255 258 :=
  table_pass (by decide +kernel)

theorem s18263 : Column true 12 5 97 109 :=
  table_pass (by decide +kernel)

theorem s14569 : Column true 2 1 141 147 :=
  table_pass (by decide +kernel)

theorem s18669 : Column true 15 5 64 73 :=
  table_pass (by decide +kernel)

theorem s19377 : Column true 26 1 39 57 :=
  table_pass (by decide +kernel)

theorem s5003 : Chip ⟨false,3,1,8⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5004 : Chip ⟨false,3,1,8⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5005 : Chip ⟨false,3,1,8⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5006 : Chip ⟨false,3,1,8⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5002 : Ticket.Board ⟨false,3,1,8⟩ 2 1 :=
  board_join (by decide +kernel) s5003 s5004 s5005 s5006

theorem s13051 : Column true 1 0 191 193 :=
  table_pass (by decide +kernel)

theorem s17982 : Column true 11 1 69 74 :=
  table_pass (by decide +kernel)

theorem s16872 : Column true 7 1 32 33 :=
  table_pass (by decide +kernel)

theorem s18620 : Column true 15 2 82 91 :=
  table_pass (by decide +kernel)

theorem s19471 : Column true 28 3 28 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13156 : Column true 1 0 426 430 :=
  table_pass (by decide +kernel)

theorem s16503 : Column true 6 1 99 107 :=
  table_pass (by decide +kernel)

theorem s19114 : Column true 21 5 31 35 :=
  table_pass (by decide +kernel)

theorem s19197 : Column true 22 8 27 33 :=
  table_pass (by decide +kernel)

theorem s18701 : Column true 15 7 65 70 :=
  table_pass (by decide +kernel)

theorem s17149 : Column true 7 3 77 82 :=
  table_pass (by decide +kernel)

theorem s18342 : Column true 13 3 39 46 :=
  table_pass (by decide +kernel)

theorem s3505 : Chip ⟨false,2,0,5⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3506 : Chip ⟨false,2,0,5⟩ 1 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3507 : Chip ⟨false,2,0,5⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3508 : Chip ⟨false,2,0,5⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3504 : Ticket.Board ⟨false,2,0,5⟩ 1 1 :=
  board_join (by decide +kernel) s3505 s3506 s3507 s3508

theorem s3303 : Column false 1 0 482 487 :=
  table_pass (by decide +kernel)

theorem s18734 : Column true 16 5 45 53 :=
  table_pass (by decide +kernel)

theorem s14559 : Column true 2 1 115 117 :=
  table_pass (by decide +kernel)

theorem s19328 : Column true 25 2 38 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8305 : Column false 13 3 94 107 :=
  table_pass (by decide +kernel)

theorem s6874 : Column false 7 1 29 30 :=
  table_pass (by decide +kernel)

theorem s9150 : Column false 22 5 53 71 :=
  table_pass (by decide +kernel)

theorem s18934 : Column true 18 8 31 35 :=
  table_pass (by decide +kernel)

theorem s8940 : Column false 19 3 65 77 :=
  table_pass (by decide +kernel)

theorem s8910 : Column false 19 0 53 66 :=
  table_pass (by decide +kernel)

theorem s12571 : Ticket.Board ⟨true,1,0,46⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7518 : Column false 9 2 151 162 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14390 : Ticket.Board ⟨true,2,1,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3288 : Column false 1 0 421 426 :=
  table_pass (by decide +kernel)

theorem s16312 : Column true 5 2 51 54 :=
  table_pass (by decide +kernel)

theorem s14583 : Column true 2 1 197 201 :=
  table_pass (by decide +kernel)

theorem s8492 : Column false 14 5 14 17 :=
  table_pass (by decide +kernel)

theorem s3243 : Column false 1 0 302 305 :=
  table_pass (by decide +kernel)

theorem s8991 : Column false 19 8 65 75 :=
  table_pass (by decide +kernel)

theorem s3726 : Chip ⟨false,2,0,17⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3727 : Chip ⟨false,2,0,17⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3728 : Chip ⟨false,2,0,17⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3729 : Chip ⟨false,2,0,17⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3725 : Ticket.Board ⟨false,2,0,17⟩ 0 0 :=
  board_join (by decide +kernel) s3726 s3727 s3728 s3729

theorem s8215 : Column false 13 0 13 15 :=
  table_pass (by decide +kernel)

theorem s9440 : Column false 28 9 28 39 :=
  table_pass (by decide +kernel)

theorem s9464 : Column false 29 4 37 46 :=
  table_pass (by decide +kernel)

theorem s19677 : Column true 35 2 35 44 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16630 : Column true 6 2 55 61 :=
  table_pass (by decide +kernel)

theorem s7776 : Column false 10 2 99 111 :=
  table_pass (by decide +kernel)

theorem s11676 : Ticket.Board ⟨true,1,0,6⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9097 : Column false 21 7 58 67 :=
  table_pass (by decide +kernel)

theorem s16687 : Column true 6 3 151 181 :=
  table_pass (by decide +kernel)

theorem s7960 : Column false 11 1 96 105 :=
  table_pass (by decide +kernel)

theorem s3305 : Column false 1 0 493 497 :=
  table_pass (by decide +kernel)

theorem s5707 : Column false 4 1 155 163 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19256 : Column true 23 7 23 28 :=
  table_pass (by decide +kernel)

theorem s19021 : Column true 19 8 19 23 :=
  table_pass (by decide +kernel)

theorem s7027 : Column false 7 2 81 86 :=
  table_pass (by decide +kernel)

theorem s8142 : Column false 12 1 17 19 :=
  table_pass (by decide +kernel)

theorem s15450 : Column true 3 1 220 222 :=
  table_pass (by decide +kernel)

theorem s9301 : Column false 25 4 38 45 :=
  table_pass (by decide +kernel)

theorem s7888 : Column false 10 5 53 67 :=
  table_pass (by decide +kernel)

theorem s3201 : Column false 1 0 217 218 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8827 : Column false 17 8 43 49 :=
  table_pass (by decide +kernel)

theorem s8663 : Column false 15 7 66 72 :=
  table_pass (by decide +kernel)

theorem s9057 : Column false 21 2 43 50 :=
  table_pass (by decide +kernel)

theorem s9234 : Column false 23 9 29 34 :=
  table_pass (by decide +kernel)

theorem s6776 : Column false 7 0 53 57 :=
  table_pass (by decide +kernel)

theorem s3209 : Column false 1 0 229 230 :=
  table_pass (by decide +kernel)

theorem s14576 : Column true 2 1 169 171 :=
  table_pass (by decide +kernel)

theorem s16406 : Ticket.Board ⟨true,6,1,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19151 : Column true 21 10 22 23 :=
  table_pass (by decide +kernel)

theorem s13144 : Column true 1 0 386 389 :=
  table_pass (by decide +kernel)

theorem s19206 : Column true 22 10 22 27 :=
  table_pass (by decide +kernel)

theorem s6780 : Column false 7 0 67 73 :=
  table_pass (by decide +kernel)

theorem s9225 : Column false 23 7 58 69 :=
  table_pass (by decide +kernel)

theorem s18928 : Column true 18 7 79 89 :=
  table_pass (by decide +kernel)

theorem s19633 : Column true 33 6 33 48 :=
  table_pass (by decide +kernel)

theorem s18804 : Column true 17 4 19 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7394 : Column false 9 1 59 63 :=
  table_pass (by decide +kernel)

theorem s3225 : Column false 1 0 263 265 :=
  table_pass (by decide +kernel)

theorem s7170 : Column false 7 3 94 98 :=
  table_pass (by decide +kernel)

theorem s15108 : Ticket.Board ⟨true,3,1,20⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8729 : Column false 17 1 36 40 :=
  table_pass (by decide +kernel)

theorem s12959 : Column true 1 0 128 130 :=
  table_pass (by decide +kernel)

theorem s8771 : Column false 17 4 31 34 :=
  table_pass (by decide +kernel)

theorem s8820 : Column false 17 8 17 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8897 : Column false 18 8 39 43 :=
  table_pass (by decide +kernel)

theorem s8299 : Column false 13 3 50 55 :=
  table_pass (by decide +kernel)

theorem s9612 : Column false 33 15 33 54 :=
  table_pass (by decide +kernel)

theorem s9024 : Column false 20 7 20 25 :=
  table_pass (by decide +kernel)

theorem s17005 : Column true 7 2 59 62 :=
  table_pass (by decide +kernel)

theorem s13725 : Ticket.Board ⟨true,2,0,37⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8241 : Column false 13 1 30 32 :=
  table_pass (by decide +kernel)

theorem s19512 : Column true 29 7 51 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15945 : Ticket.Board ⟨true,5,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3801 : Ticket.Board ⟨false,2,0,29⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14348 : Ticket.Board ⟨true,2,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13753 : Ticket.Board ⟨true,2,0,43⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8036 : Column false 11 3 37 38 :=
  table_pass (by decide +kernel)

theorem s16708 : Ticket.Board ⟨true,7,0,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6547 : Ticket.Board ⟨false,6,2,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12726 : Ticket.Board ⟨true,1,0,79⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17390 : Ticket.Board ⟨true,9,2,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15603 : Ticket.Board ⟨true,4,1,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9509 : Column false 30 6 30 53 :=
  table_pass (by decide +kernel)

theorem s14462 : Ticket.Board ⟨true,2,1,43⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8683 : Column false 16 3 25 29 :=
  table_pass (by decide +kernel)

theorem s9683 : Column false 37 7 37 43 :=
  table_pass (by decide +kernel)

theorem s12783 : Ticket.Board ⟨true,1,0,89⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4375 : Ticket.Board ⟨false,2,1,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2783 : Ticket.Board ⟨false,1,0,65⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2841 : Ticket.Board ⟨false,1,0,74⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17247 : Ticket.Board ⟨true,8,3,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16571 : Ticket.Board ⟨true,6,2,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s13785 : Ticket.Board ⟨true,2,0,55⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5603 : Ticket.Board ⟨false,4,1,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18142 : Ticket.Board ⟨true,11,5,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14373 : Ticket.Board ⟨true,2,1,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15196 : Ticket.Board ⟨true,3,1,32⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6415 : Ticket.Board ⟨false,6,1,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3849 : Ticket.Board ⟨false,2,0,43⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6719 : Ticket.Board ⟨false,7,0,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18126 : Ticket.Board ⟨true,11,5,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s19421 : Column true 27 1 54 57 :=
  table_pass (by decide +kernel)

theorem s12903 : Ticket.Board ⟨true,1,0,113⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5969 : Ticket.Board ⟨false,5,1,16⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12998 : Ticket.Board ⟨true,1,0,134⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2897 : Ticket.Board ⟨false,1,0,85⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12524 : Ticket.Board ⟨true,1,0,39⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15210 : Ticket.Board ⟨true,3,1,34⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13025 : Ticket.Board ⟨true,1,0,146⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16598 : Ticket.Board ⟨true,6,2,25⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12970 : Ticket.Board ⟨true,1,0,131⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15828 : Column true 5 0 51 53 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3714 : Ticket.Board ⟨false,2,0,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14531 : Ticket.Board ⟨true,2,1,69⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7276 : Ticket.Board ⟨false,8,3,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2954 : Ticket.Board ⟨false,1,0,97⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6244 : Ticket.Board ⟨false,5,2,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15815 : Ticket.Board ⟨true,5,0,29⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5966 : Ticket.Board ⟨false,5,1,16⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6685 : Ticket.Board ⟨false,6,3,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12427 : Ticket.Board ⟨true,1,0,31⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3002 : Ticket.Board ⟨false,1,0,107⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16828 : Ticket.Board ⟨true,7,1,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4549 : Ticket.Board ⟨false,2,1,55⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s9724 : Column false 39 8 39 42 :=
  table_pass (by decide +kernel)

theorem s17195 : Ticket.Board ⟨true,8,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16282 : Ticket.Board ⟨true,5,2,31⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3068 : Ticket.Board ⟨false,1,0,119⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15095 : Ticket.Board ⟨true,3,1,18⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8011 : Ticket.Board ⟨false,11,3,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5987 : Ticket.Board ⟨false,5,1,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17653 : Ticket.Board ⟨true,10,0,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8061 : Ticket.Board ⟨false,11,4,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17173 : Ticket.Board ⟨true,8,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17832 : Ticket.Board ⟨true,10,4,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17695 : Ticket.Board ⟨true,10,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16968 : Ticket.Board ⟨true,7,2,18⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8316 : Ticket.Board ⟨false,13,4,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5243 : Ticket.Board ⟨false,3,1,36⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5282 : Ticket.Board ⟨false,3,1,41⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18906 : Column true 18 4 85 87 :=
  table_pass (by decide +kernel)

theorem s4666 : Ticket.Board ⟨false,3,0,5⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6280 : Ticket.Board ⟨false,5,2,31⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3764 : Ticket.Board ⟨false,2,0,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6984 : Ticket.Board ⟨false,7,2,23⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15284 : Ticket.Board ⟨true,3,1,45⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14687 : Ticket.Board ⟨true,3,0,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7137 : Ticket.Board ⟨false,7,3,25⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16404 : Ticket.Board ⟨true,6,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12642 : Ticket.Board ⟨true,1,0,62⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6123 : Ticket.Board ⟨false,5,2,5⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12417 : Ticket.Board ⟨true,1,0,30⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2733 : Ticket.Board ⟨false,1,0,55⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7081 : Ticket.Board ⟨false,7,3,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5727 : Ticket.Board ⟨false,5,0,6⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12782 : Ticket.Board ⟨true,1,0,89⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4496 : Ticket.Board ⟨false,2,1,39⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4507 : Ticket.Board ⟨false,2,1,43⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2680 : Ticket.Board ⟨false,1,0,42⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4541 : Ticket.Board ⟨false,2,1,51⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6744 : Ticket.Board ⟨false,7,0,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3006 : Column false 1 0 108 109 :=
  table_pass (by decide +kernel)

theorem s5567 : Column false 4 1 6 9 :=
  table_pass (by decide +kernel)

theorem s7208 : Column false 8 1 14 15 :=
  table_pass (by decide +kernel)

theorem s9325 : Column false 25 10 25 66 :=
  table_pass (by decide +kernel)

theorem s9760 : Column false 41 3 41 38 :=
  table_pass (by decide +kernel)

theorem s9835 : Column false 44 13 44 39 :=
  table_pass (by decide +kernel)

theorem s13338 : Column true 2 0 4 5 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15601 : Column true 4 1 18 21 :=
  table_pass (by decide +kernel)

theorem s17298 : Column true 8 4 8 194 :=
  table_pass (by decide +kernel)

theorem s19426 : Column true 27 3 27 58 :=
  table_pass (by decide +kernel)

theorem s19802 : Column true 41 5 41 39 :=
  table_pass (by decide +kernel)

theorem s19877 : Column true 44 15 44 41 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
