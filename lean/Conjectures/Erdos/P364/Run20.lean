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
theorem s467 : Chip ⟨false,1,0,1⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s473 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s474 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s472 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s473 s474

theorem s476 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s477 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s475 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s476 s477

theorem s471 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s472 s475

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s480 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s481 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s479 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s480 s481

theorem s483 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s484 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s482 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s483 s484

theorem s478 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s479 s482

theorem s470 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s471 s478

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s488 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s489 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s487 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s488 s489

theorem s491 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s492 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s490 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s491 s492

theorem s486 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s487 s490

theorem s495 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s496 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s494 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s495 s496

theorem s497 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s493 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s494 s497

theorem s485 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s486 s493

theorem s469 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false] :=
  chip_split (by decide +kernel) s470 s485

theorem s502 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s503 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s501 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s502 s503

theorem s505 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s506 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s504 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s505 s506

theorem s500 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s501 s504

theorem s509 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s510 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s508 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s509 s510

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s511 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s507 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s508 s511

theorem s499 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s500 s507

theorem s512 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s498 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [true] :=
  chip_split (by decide +kernel) s499 s512

theorem s468 : Chip ⟨false,1,0,1⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s469 s498

theorem s518 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s519 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s517 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s518 s519

theorem s521 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s522 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s520 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s521 s522

theorem s516 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s517 s520

theorem s525 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s526 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s524 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s525 s526

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s528 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s529 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s527 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s528 s529

theorem s523 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s524 s527

theorem s515 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s516 s523

theorem s533 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s534 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s532 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s533 s534

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s536 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s537 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s535 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s536 s537

theorem s531 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s532 s535

theorem s540 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s541 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s539 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s540 s541

theorem s542 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s538 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s539 s542

theorem s530 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s531 s538

theorem s514 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false] :=
  chip_split (by decide +kernel) s515 s530

theorem s547 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s548 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s546 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s547 s548

theorem s550 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s551 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s549 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s550 s551

theorem s545 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s546 s549

theorem s554 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s555 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s553 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s554 s555

theorem s556 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s552 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s553 s556

theorem s544 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s545 s552

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s557 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s543 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [true] :=
  chip_split (by decide +kernel) s544 s557

theorem s513 : Chip ⟨false,1,0,1⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s514 s543

theorem s558 : Chip ⟨false,1,0,1⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s466 : Ticket.Board ⟨false,1,0,1⟩ 1 2 :=
  board_join (by decide +kernel) s467 s468 s513 s558

theorem s14252 : Chip ⟨true,2,1,7⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14253 : Chip ⟨true,2,1,7⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14251 : Chip ⟨true,2,1,7⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s14252 s14253

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14255 : Chip ⟨true,2,1,7⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14256 : Chip ⟨true,2,1,7⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14254 : Chip ⟨true,2,1,7⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s14255 s14256

theorem s14257 : Chip ⟨true,2,1,7⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14258 : Chip ⟨true,2,1,7⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14250 : Ticket.Board ⟨true,2,1,7⟩ 2 2 :=
  board_join (by decide +kernel) s14251 s14254 s14257 s14258

theorem s12150 : Chip ⟨true,1,0,17⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12151 : Chip ⟨true,1,0,17⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12149 : Chip ⟨true,1,0,17⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s12150 s12151

theorem s12153 : Chip ⟨true,1,0,17⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12154 : Chip ⟨true,1,0,17⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12152 : Chip ⟨true,1,0,17⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s12153 s12154

theorem s12155 : Chip ⟨true,1,0,17⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12156 : Chip ⟨true,1,0,17⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12148 : Ticket.Board ⟨true,1,0,17⟩ 0 2 :=
  board_join (by decide +kernel) s12149 s12152 s12155 s12156

theorem s13257 : Column true 1 0 1217 1230 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12200 : Chip ⟨true,1,0,19⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12201 : Chip ⟨true,1,0,19⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12199 : Chip ⟨true,1,0,19⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s12200 s12201

theorem s12203 : Chip ⟨true,1,0,19⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12204 : Chip ⟨true,1,0,19⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12202 : Chip ⟨true,1,0,19⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s12203 s12204

theorem s12205 : Chip ⟨true,1,0,19⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12206 : Chip ⟨true,1,0,19⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12198 : Ticket.Board ⟨true,1,0,19⟩ 0 1 :=
  board_join (by decide +kernel) s12199 s12202 s12205 s12206

theorem s4044 : Column false 2 0 707 731 :=
  table_pass (by decide +kernel)

theorem s13943 : Column true 2 0 443 455 :=
  table_pass (by decide +kernel)

theorem s13230 : Column true 1 0 889 898 :=
  table_pass (by decide +kernel)

theorem s2274 : Chip ⟨false,1,0,17⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2275 : Chip ⟨false,1,0,17⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2273 : Chip ⟨false,1,0,17⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s2274 s2275

theorem s2277 : Chip ⟨false,1,0,17⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2278 : Chip ⟨false,1,0,17⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2276 : Chip ⟨false,1,0,17⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s2277 s2278

theorem s2279 : Chip ⟨false,1,0,17⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2280 : Chip ⟨false,1,0,17⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2272 : Ticket.Board ⟨false,1,0,17⟩ 0 1 :=
  board_join (by decide +kernel) s2273 s2276 s2279 s2280

theorem s13933 : Column true 2 0 341 353 :=
  table_pass (by decide +kernel)

theorem s17202 : Column true 8 1 21 23 :=
  table_pass (by decide +kernel)

theorem s3341 : Column false 1 0 695 703 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13191 : Column true 1 0 583 589 :=
  table_pass (by decide +kernel)

theorem s3356 : Column false 1 0 817 826 :=
  table_pass (by decide +kernel)

theorem s16866 : Column true 7 1 22 25 :=
  table_pass (by decide +kernel)

theorem s3325 : Column false 1 0 589 595 :=
  table_pass (by decide +kernel)

theorem s19302 : Column true 24 5 51 65 :=
  table_pass (by decide +kernel)

theorem s13202 : Column true 1 0 658 662 :=
  table_pass (by decide +kernel)

theorem s17373 : Column true 9 1 127 135 :=
  table_pass (by decide +kernel)

theorem s18364 : Column true 13 4 17 18 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17884 : Column true 10 5 23 29 :=
  table_pass (by decide +kernel)

theorem s16359 : Column true 5 2 294 306 :=
  table_pass (by decide +kernel)

theorem s6153 : Chip ⟨false,5,2,6⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s6154 : Chip ⟨false,5,2,6⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s6155 : Chip ⟨false,5,2,6⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s6156 : Chip ⟨false,5,2,6⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s6152 : Ticket.Board ⟨false,5,2,6⟩ 2 1 :=
  board_join (by decide +kernel) s6153 s6154 s6155 s6156

theorem s12518 : Ticket.Board ⟨true,1,0,38⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19214 : Column true 22 11 31 45 :=
  table_pass (by decide +kernel)

theorem s11973 : Ticket.Board ⟨true,1,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s18799 : Column true 17 3 67 76 :=
  table_pass (by decide +kernel)

theorem s14431 : Column true 2 1 34 37 :=
  table_pass (by decide +kernel)

theorem s19429 : Column true 27 4 38 45 :=
  table_pass (by decide +kernel)

theorem s19265 : Column true 23 8 45 54 :=
  table_pass (by decide +kernel)

theorem s18977 : Column true 19 3 52 62 :=
  table_pass (by decide +kernel)

theorem s19591 : Column true 31 11 42 54 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7475 : Column false 9 2 16 18 :=
  table_pass (by decide +kernel)

theorem s18468 : Column true 14 1 27 33 :=
  table_pass (by decide +kernel)

theorem s16306 : Column true 5 2 43 45 :=
  table_pass (by decide +kernel)

theorem s18254 : Column true 12 5 39 43 :=
  table_pass (by decide +kernel)

theorem s13177 : Column true 1 0 514 517 :=
  table_pass (by decide +kernel)

theorem s14707 : Column true 3 0 62 70 :=
  table_pass (by decide +kernel)

theorem s19285 : Column true 23 11 34 40 :=
  table_pass (by decide +kernel)

theorem s18842 : Column true 17 6 50 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17018 : Column true 7 2 118 126 :=
  table_pass (by decide +kernel)

theorem s18585 : Column true 15 1 33 37 :=
  table_pass (by decide +kernel)

theorem s18709 : Column true 16 1 19 23 :=
  table_pass (by decide +kernel)

theorem s16896 : Column true 7 1 89 96 :=
  table_pass (by decide +kernel)

theorem s19472 : Column true 28 3 41 56 :=
  table_pass (by decide +kernel)

theorem s18479 : Column true 14 2 23 27 :=
  table_pass (by decide +kernel)

theorem s15460 : Column true 3 1 262 266 :=
  table_pass (by decide +kernel)

theorem s6116 : Column false 5 1 280 292 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18259 : Column true 12 5 63 69 :=
  table_pass (by decide +kernel)

theorem s13912 : Column true 2 0 211 215 :=
  table_pass (by decide +kernel)

theorem s7321 : Column false 8 3 133 151 :=
  table_pass (by decide +kernel)

theorem s19003 : Column true 19 6 31 35 :=
  table_pass (by decide +kernel)

theorem s8087 : Column false 11 4 103 117 :=
  table_pass (by decide +kernel)

theorem s17155 : Column true 7 3 106 113 :=
  table_pass (by decide +kernel)

theorem s19314 : Column true 24 11 24 31 :=
  table_pass (by decide +kernel)

theorem s7866 : Column false 10 4 131 147 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17705 : Column true 10 1 27 31 :=
  table_pass (by decide +kernel)

theorem s18756 : Column true 17 0 37 41 :=
  table_pass (by decide +kernel)

theorem s3296 : Column false 1 0 454 457 :=
  table_pass (by decide +kernel)

theorem s7513 : Column false 9 2 111 119 :=
  table_pass (by decide +kernel)

theorem s9471 : Column false 29 7 29 40 :=
  table_pass (by decide +kernel)

theorem s8433 : Column false 14 0 67 85 :=
  table_pass (by decide +kernel)

theorem s18611 : Column true 15 2 37 39 :=
  table_pass (by decide +kernel)

theorem s18952 : Column true 19 1 21 24 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7319 : Column false 8 3 109 121 :=
  table_pass (by decide +kernel)

theorem s3973 : Column false 2 0 113 115 :=
  table_pass (by decide +kernel)

theorem s6903 : Column false 7 1 102 108 :=
  table_pass (by decide +kernel)

theorem s17133 : Column true 7 3 40 41 :=
  table_pass (by decide +kernel)

theorem s9168 : Column false 22 9 31 39 :=
  table_pass (by decide +kernel)

theorem s4627 : Column false 2 1 237 243 :=
  table_pass (by decide +kernel)

theorem s17929 : Column true 11 0 38 41 :=
  table_pass (by decide +kernel)

theorem s15394 : Column true 3 1 104 105 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4949 : Ticket.Board ⟨false,3,1,6⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8039 : Column false 11 3 46 50 :=
  table_pass (by decide +kernel)

theorem s18979 : Column true 19 3 74 82 :=
  table_pass (by decide +kernel)

theorem s9090 : Column false 21 7 23 26 :=
  table_pass (by decide +kernel)

theorem s7983 : Column false 11 2 25 27 :=
  table_pass (by decide +kernel)

theorem s13128 : Column true 1 0 346 347 :=
  table_pass (by decide +kernel)

theorem s15405 : Column true 3 1 121 122 :=
  table_pass (by decide +kernel)

theorem s13697 : Ticket.Board ⟨true,2,0,29⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8071 : Column false 11 4 27 30 :=
  table_pass (by decide +kernel)

theorem s13135 : Column true 1 0 362 365 :=
  table_pass (by decide +kernel)

theorem s8202 : Column false 12 5 39 43 :=
  table_pass (by decide +kernel)

theorem s19704 : Column true 36 7 36 45 :=
  table_pass (by decide +kernel)

theorem s6090 : Column false 5 1 102 104 :=
  table_pass (by decide +kernel)

theorem s15080 : Ticket.Board ⟨true,3,1,16⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8646 : Column false 15 7 21 22 :=
  table_pass (by decide +kernel)

theorem s18294 : Column true 13 1 26 30 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12602 : Ticket.Board ⟨true,1,0,55⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15402 : Column true 3 1 116 118 :=
  table_pass (by decide +kernel)

theorem s8207 : Column false 12 5 65 71 :=
  table_pass (by decide +kernel)

theorem s8807 : Column false 17 7 17 19 :=
  table_pass (by decide +kernel)

theorem s15084 : Ticket.Board ⟨true,3,1,16⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17282 : Column true 8 3 47 49 :=
  table_pass (by decide +kernel)

theorem s7008 : Column false 7 2 35 37 :=
  table_pass (by decide +kernel)

theorem s6897 : Column false 7 1 77 80 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8640 : Column false 15 6 82 98 :=
  table_pass (by decide +kernel)

theorem s9532 : Column false 31 1 42 50 :=
  table_pass (by decide +kernel)

theorem s12636 : Ticket.Board ⟨true,1,0,61⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18919 : Column true 18 7 21 23 :=
  table_pass (by decide +kernel)

theorem s18604 : Column true 15 2 23 25 :=
  table_pass (by decide +kernel)

theorem s12158 : Ticket.Board ⟨true,1,0,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18753 : Column true 17 0 23 26 :=
  table_pass (by decide +kernel)

theorem s14646 : Ticket.Board ⟨true,3,0,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13731 : Ticket.Board ⟨true,2,0,37⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3869 : Column false 2 0 48 53 :=
  table_pass (by decide +kernel)

theorem s17144 : Column true 7 3 64 65 :=
  table_pass (by decide +kernel)

theorem s8074 : Column false 11 4 34 37 :=
  table_pass (by decide +kernel)

theorem s19770 : Column true 39 14 39 45 :=
  table_pass (by decide +kernel)

theorem s17166 : Column true 7 3 217 221 :=
  table_pass (by decide +kernel)

theorem s4616 : Column false 2 1 175 177 :=
  table_pass (by decide +kernel)

theorem s7618 : Column false 9 4 39 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7492 : Column false 9 2 42 43 :=
  table_pass (by decide +kernel)

theorem s6695 : Column false 6 3 17 19 :=
  table_pass (by decide +kernel)

theorem s8239 : Column false 13 1 24 26 :=
  table_pass (by decide +kernel)

theorem s3081 : Column false 1 0 123 127 :=
  table_pass (by decide +kernel)

theorem s15117 : Ticket.Board ⟨true,3,1,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17918 : Column true 11 0 15 17 :=
  table_pass (by decide +kernel)

theorem s2752 : Ticket.Board ⟨false,1,0,59⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6503 : Column false 6 1 61 63 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17527 : Ticket.Board ⟨true,9,4,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15981 : Ticket.Board ⟨true,5,1,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7063 : Ticket.Board ⟨false,7,3,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8150 : Column false 12 1 35 37 :=
  table_pass (by decide +kernel)

theorem s15614 : Ticket.Board ⟨true,4,1,23⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2788 : Ticket.Board ⟨false,1,0,65⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5952 : Ticket.Board ⟨false,5,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2795 : Ticket.Board ⟨false,1,0,67⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5125 : Ticket.Board ⟨false,3,1,20⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18450 : Column true 13 6 118 121 :=
  table_pass (by decide +kernel)

theorem s5160 : Ticket.Board ⟨false,3,1,24⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18143 : Ticket.Board ⟨true,11,5,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6206 : Ticket.Board ⟨false,5,2,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16445 : Ticket.Board ⟨true,6,1,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15624 : Ticket.Board ⟨true,4,1,27⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5128 : Ticket.Board ⟨false,3,1,20⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7420 : Ticket.Board ⟨false,9,2,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8404 : Column false 13 6 15 17 :=
  table_pass (by decide +kernel)

theorem s16665 : Ticket.Board ⟨true,6,3,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15737 : Ticket.Board ⟨true,5,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6946 : Ticket.Board ⟨false,7,2,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6818 : Ticket.Board ⟨false,7,1,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16013 : Ticket.Board ⟨true,5,1,27⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15280 : Ticket.Board ⟨true,3,1,45⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2912 : Ticket.Board ⟨false,1,0,89⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13675 : Ticket.Board ⟨true,2,0,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12543 : Ticket.Board ⟨true,1,0,42⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17950 : Ticket.Board ⟨true,11,1,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3872 : Ticket.Board ⟨false,2,0,53⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15269 : Ticket.Board ⟨true,3,1,44⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16752 : Ticket.Board ⟨true,7,0,22⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17577 : Ticket.Board ⟨true,9,4,18⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16726 : Ticket.Board ⟨true,7,0,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4536 : Ticket.Board ⟨false,2,1,51⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4701 : Ticket.Board ⟨false,3,0,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3893 : Ticket.Board ⟨false,2,0,59⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s19741 : Column true 38 5 38 42 :=
  table_pass (by decide +kernel)

theorem s16011 : Ticket.Board ⟨true,5,1,27⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16737 : Ticket.Board ⟨true,7,0,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6528 : Column false 6 1 253 257 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17954 : Ticket.Board ⟨true,11,1,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4559 : Ticket.Board ⟨false,2,1,57⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6311 : Column false 5 2 50 51 :=
  table_pass (by decide +kernel)

theorem s15300 : Ticket.Board ⟨true,3,1,48⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18042 : Ticket.Board ⟨true,11,3,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17098 : Ticket.Board ⟨true,7,3,20⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5276 : Ticket.Board ⟨false,3,1,40⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8508 : Column false 14 6 21 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17559 : Ticket.Board ⟨true,9,4,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6447 : Ticket.Board ⟨false,6,1,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8390 : Ticket.Board ⟨false,13,6,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4395 : Ticket.Board ⟨false,2,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17911 : Ticket.Board ⟨true,11,0,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5668 : Ticket.Board ⟨false,4,1,35⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15158 : Ticket.Board ⟨true,3,1,26⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6297 : Ticket.Board ⟨false,5,2,34⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7469 : Ticket.Board ⟨false,9,2,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7000 : Ticket.Board ⟨false,7,2,26⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8183 : Ticket.Board ⟨false,12,5,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6844 : Ticket.Board ⟨false,7,1,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13727 : Ticket.Board ⟨true,2,0,37⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5294 : Ticket.Board ⟨false,3,1,44⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2639 : Ticket.Board ⟨false,1,0,37⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5626 : Ticket.Board ⟨false,4,1,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8259 : Ticket.Board ⟨false,13,2,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5378 : Ticket.Board ⟨false,3,1,57⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18357 : Ticket.Board ⟨true,13,4,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6964 : Ticket.Board ⟨false,7,2,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12665 : Ticket.Board ⟨true,1,0,67⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3807 : Ticket.Board ⟨false,2,0,31⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12769 : Ticket.Board ⟨true,1,0,86⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12525 : Ticket.Board ⟨true,1,0,39⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13860 : Ticket.Board ⟨true,2,0,77⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16839 : Ticket.Board ⟨true,7,1,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7930 : Ticket.Board ⟨false,11,1,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6369 : Ticket.Board ⟨false,6,0,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3917 : Ticket.Board ⟨false,2,0,65⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3929 : Ticket.Board ⟨false,2,0,67⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5100 : Column false 3 1 15 16 :=
  table_pass (by decide +kernel)

theorem s6751 : Column false 7 0 18 19 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9011 : Column false 20 2 20 77 :=
  table_pass (by decide +kernel)

theorem s9742 : Column false 40 6 40 40 :=
  table_pass (by decide +kernel)

theorem s9818 : Column false 43 18 43 44 :=
  table_pass (by decide +kernel)

theorem s12627 : Column true 1 0 60 61 :=
  table_pass (by decide +kernel)

theorem s15132 : Column true 3 1 23 24 :=
  table_pass (by decide +kernel)

theorem s16911 : Column true 7 2 7 9 :=
  table_pass (by decide +kernel)

theorem s19060 : Column true 20 6 20 79 :=
  table_pass (by decide +kernel)

theorem s19784 : Column true 40 8 40 40 :=
  table_pass (by decide +kernel)

theorem s19863 : Column true 44 1 44 35 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
