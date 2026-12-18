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
theorem s10545 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10546 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10544 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s10545 s10546

theorem s10548 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10549 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10547 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s10548 s10549

theorem s10543 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s10544 s10547

theorem s10552 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10553 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10551 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s10552 s10553

theorem s10555 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10556 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10554 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s10555 s10556

theorem s10550 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s10551 s10554

theorem s10542 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s10543 s10550

theorem s10560 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10561 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10559 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s10560 s10561

theorem s10563 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10564 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10562 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s10563 s10564

theorem s10558 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s10559 s10562

theorem s10567 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10568 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10566 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s10567 s10568

theorem s10570 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10571 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10569 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true,true,false] :=
  chip_split (by decide +kernel) s10570 s10571

theorem s10565 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s10566 s10569

theorem s10557 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s10558 s10565

theorem s10541 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false] :=
  chip_split (by decide +kernel) s10542 s10557

theorem s10576 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10577 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10575 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s10576 s10577

theorem s10579 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10580 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10578 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s10579 s10580

theorem s10574 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s10575 s10578

theorem s10583 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10584 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10582 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s10583 s10584

theorem s10586 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10587 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10585 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true,false,true] :=
  chip_split (by decide +kernel) s10586 s10587

theorem s10581 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s10582 s10585

theorem s10573 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s10574 s10581

theorem s10591 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10592 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10590 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,false,true,true] :=
  chip_split (by decide +kernel) s10591 s10592

theorem s10593 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10589 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [false,true,true] :=
  chip_split (by decide +kernel) s10590 s10593

theorem s10594 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10588 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true,true] :=
  chip_split (by decide +kernel) s10589 s10594

theorem s10572 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [true] :=
  chip_split (by decide +kernel) s10573 s10588

theorem s10540 : Chip ⟨true,1,0,1⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s10541 s10572

theorem s10595 : Chip ⟨true,1,0,1⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10601 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10602 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10600 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s10601 s10602

theorem s10604 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10605 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10603 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s10604 s10605

theorem s10599 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s10600 s10603

theorem s10608 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10609 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10607 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s10608 s10609

theorem s10611 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10612 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10610 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s10611 s10612

theorem s10606 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s10607 s10610

theorem s10598 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s10599 s10606

theorem s10616 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10617 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10615 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s10616 s10617

theorem s10619 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10620 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10618 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s10619 s10620

theorem s10614 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s10615 s10618

theorem s10623 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10624 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10622 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s10623 s10624

theorem s10626 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10627 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10625 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true,true,false] :=
  chip_split (by decide +kernel) s10626 s10627

theorem s10621 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s10622 s10625

theorem s10613 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s10614 s10621

theorem s10597 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s10598 s10613

theorem s10632 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10633 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10631 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s10632 s10633

theorem s10635 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10636 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10634 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s10635 s10636

theorem s10630 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s10631 s10634

theorem s10639 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10640 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10638 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s10639 s10640

theorem s10642 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10643 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10641 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true,false,true] :=
  chip_split (by decide +kernel) s10642 s10643

theorem s10637 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s10638 s10641

theorem s10629 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s10630 s10637

theorem s10647 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10648 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10646 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,false,true,true] :=
  chip_split (by decide +kernel) s10647 s10648

theorem s10649 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10645 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s10646 s10649

theorem s10650 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10644 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true,true] :=
  chip_split (by decide +kernel) s10645 s10650

theorem s10628 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s10629 s10644

theorem s10596 : Chip ⟨true,1,0,1⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s10597 s10628

theorem s10651 : Chip ⟨true,1,0,1⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10539 : Ticket.Board ⟨true,1,0,1⟩ 2 1 :=
  board_join (by decide +kernel) s10540 s10595 s10596 s10651

theorem s19468 : Column true 28 1 28 45 :=
  table_pass (by decide +kernel)

theorem s18212 : Column true 12 1 95 107 :=
  table_pass (by decide +kernel)

theorem s18675 : Column true 15 6 26 41 :=
  table_pass (by decide +kernel)

theorem s19385 : Column true 26 4 39 55 :=
  table_pass (by decide +kernel)

theorem s18284 : Column true 13 0 85 97 :=
  table_pass (by decide +kernel)

theorem s17223 : Column true 8 1 119 133 :=
  table_pass (by decide +kernel)

theorem s15858 : Column true 5 0 218 229 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18682 : Column true 15 7 18 20 :=
  table_pass (by decide +kernel)

theorem s19505 : Column true 29 5 29 42 :=
  table_pass (by decide +kernel)

theorem s17713 : Column true 10 1 65 75 :=
  table_pass (by decide +kernel)

theorem s19352 : Column true 25 8 29 38 :=
  table_pass (by decide +kernel)

theorem s19194 : Column true 22 7 45 59 :=
  table_pass (by decide +kernel)

theorem s15467 : Column true 3 1 294 300 :=
  table_pass (by decide +kernel)

theorem s15560 : Ticket.Board ⟨true,4,1,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15823 : Column true 5 0 41 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19316 : Column true 24 11 37 45 :=
  table_pass (by decide +kernel)

theorem s17489 : Column true 9 2 74 78 :=
  table_pass (by decide +kernel)

theorem s5589 : Column false 4 1 12 15 :=
  table_pass (by decide +kernel)

theorem s2021 : Chip ⟨false,1,0,10⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2022 : Chip ⟨false,1,0,10⟩ 1 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2023 : Chip ⟨false,1,0,10⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2024 : Chip ⟨false,1,0,10⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2020 : Ticket.Board ⟨false,1,0,10⟩ 1 2 :=
  board_join (by decide +kernel) s2021 s2022 s2023 s2024

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19502 : Column true 29 4 29 37 :=
  table_pass (by decide +kernel)

theorem s15431 : Column true 3 1 161 164 :=
  table_pass (by decide +kernel)

theorem s18617 : Column true 15 2 62 67 :=
  table_pass (by decide +kernel)

theorem s17796 : Column true 10 3 43 49 :=
  table_pass (by decide +kernel)

theorem s3304 : Column false 1 0 487 493 :=
  table_pass (by decide +kernel)

theorem s18785 : Column true 17 2 54 63 :=
  table_pass (by decide +kernel)

theorem s9472 : Column false 29 7 40 52 :=
  table_pass (by decide +kernel)

theorem s18022 : Column true 11 2 75 81 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19438 : Column true 27 7 27 32 :=
  table_pass (by decide +kernel)

theorem s3171 : Column false 1 0 167 170 :=
  table_pass (by decide +kernel)

theorem s12572 : Ticket.Board ⟨true,1,0,46⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19130 : Column true 21 7 39 46 :=
  table_pass (by decide +kernel)

theorem s9288 : Column false 25 1 47 60 :=
  table_pass (by decide +kernel)

theorem s18950 : Column true 19 0 71 81 :=
  table_pass (by decide +kernel)

theorem s15392 : Column true 3 1 101 102 :=
  table_pass (by decide +kernel)

theorem s7643 : Column false 9 4 133 141 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7003 : Column false 7 2 27 29 :=
  table_pass (by decide +kernel)

theorem s3229 : Column false 1 0 271 274 :=
  table_pass (by decide +kernel)

theorem s7373 : Column false 9 1 23 24 :=
  table_pass (by decide +kernel)

theorem s2601 : Chip ⟨false,1,0,34⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2602 : Chip ⟨false,1,0,34⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2603 : Chip ⟨false,1,0,34⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2604 : Chip ⟨false,1,0,34⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2600 : Ticket.Board ⟨false,1,0,34⟩ 0 2 :=
  board_join (by decide +kernel) s2601 s2602 s2603 s2604

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6764 : Column false 7 0 26 29 :=
  table_pass (by decide +kernel)

theorem s7644 : Column false 9 4 141 150 :=
  table_pass (by decide +kernel)

theorem s17346 : Column true 9 1 35 36 :=
  table_pass (by decide +kernel)

theorem s9468 : Column false 29 6 29 38 :=
  table_pass (by decide +kernel)

theorem s4750 : Column false 3 0 187 205 :=
  table_pass (by decide +kernel)

theorem s18974 : Column true 19 3 32 38 :=
  table_pass (by decide +kernel)

theorem s11677 : Ticket.Board ⟨true,1,0,6⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5680 : Column false 4 1 47 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7004 : Column false 7 2 29 30 :=
  table_pass (by decide +kernel)

theorem s17791 : Column true 10 3 25 29 :=
  table_pass (by decide +kernel)

theorem s9544 : Column false 31 7 41 52 :=
  table_pass (by decide +kernel)

theorem s12581 : Ticket.Board ⟨true,1,0,47⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8225 : Column false 13 0 43 53 :=
  table_pass (by decide +kernel)

theorem s6109 : Column false 5 1 207 214 :=
  table_pass (by decide +kernel)

theorem s8872 : Column false 18 5 33 41 :=
  table_pass (by decide +kernel)

theorem s8160 : Column false 12 1 95 105 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17031 : Ticket.Board ⟨true,7,3,8⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3259 : Column false 1 0 337 341 :=
  table_pass (by decide +kernel)

theorem s7506 : Column false 9 2 75 79 :=
  table_pass (by decide +kernel)

theorem s6102 : Column false 5 1 158 163 :=
  table_pass (by decide +kernel)

theorem s18010 : Column true 11 2 30 31 :=
  table_pass (by decide +kernel)

theorem s8296 : Column false 13 3 35 39 :=
  table_pass (by decide +kernel)

theorem s8608 : Column false 15 4 47 51 :=
  table_pass (by decide +kernel)

theorem s6377 : Column false 6 0 19 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7628 : Column false 9 4 57 59 :=
  table_pass (by decide +kernel)

theorem s4598 : Column false 2 1 115 117 :=
  table_pass (by decide +kernel)

theorem s15397 : Column true 3 1 108 109 :=
  table_pass (by decide +kernel)

theorem s16407 : Ticket.Board ⟨true,6,1,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9006 : Column false 20 1 20 29 :=
  table_pass (by decide +kernel)

theorem s9629 : Column false 34 13 34 51 :=
  table_pass (by decide +kernel)

theorem s15774 : Column true 5 0 20 22 :=
  table_pass (by decide +kernel)

theorem s9620 : Column false 34 4 34 46 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9175 : Column false 22 10 39 47 :=
  table_pass (by decide +kernel)

theorem s9320 : Column false 25 9 25 31 :=
  table_pass (by decide +kernel)

theorem s8837 : Column false 18 1 25 29 :=
  table_pass (by decide +kernel)

theorem s16880 : Column true 7 1 44 45 :=
  table_pass (by decide +kernel)

theorem s6663 : Column false 6 2 91 95 :=
  table_pass (by decide +kernel)

theorem s7799 : Column false 10 3 35 41 :=
  table_pass (by decide +kernel)

theorem s15995 : Column true 5 1 23 24 :=
  table_pass (by decide +kernel)

theorem s8334 : Column false 13 4 62 66 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3596 : Ticket.Board ⟨false,2,0,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7305 : Column false 8 3 35 37 :=
  table_pass (by decide +kernel)

theorem s6902 : Column false 7 1 98 102 :=
  table_pass (by decide +kernel)

theorem s18661 : Column true 15 5 29 32 :=
  table_pass (by decide +kernel)

theorem s16076 : Column true 5 1 91 94 :=
  table_pass (by decide +kernel)

theorem s16679 : Column true 6 3 23 25 :=
  table_pass (by decide +kernel)

theorem s3239 : Column false 1 0 295 298 :=
  table_pass (by decide +kernel)

theorem s8322 : Column false 13 4 21 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8075 : Column false 11 4 37 39 :=
  table_pass (by decide +kernel)

theorem s19398 : Column true 26 8 55 62 :=
  table_pass (by decide +kernel)

theorem s19603 : Column true 31 15 52 57 :=
  table_pass (by decide +kernel)

theorem s9617 : Column false 34 1 34 46 :=
  table_pass (by decide +kernel)

theorem s17175 : Ticket.Board ⟨true,8,1,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12742 : Ticket.Board ⟨true,1,0,82⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15029 : Ticket.Board ⟨true,3,1,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7380 : Column false 9 1 34 35 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9100 : Column false 21 8 22 23 :=
  table_pass (by decide +kernel)

theorem s16710 : Ticket.Board ⟨true,7,0,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6549 : Ticket.Board ⟨false,6,2,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12731 : Ticket.Board ⟨true,1,0,79⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9115 : Column false 21 10 22 23 :=
  table_pass (by decide +kernel)

theorem s17815 : Ticket.Board ⟨true,10,4,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5948 : Ticket.Board ⟨false,5,1,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s19386 : Column true 26 4 55 60 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8601 : Column false 15 4 27 29 :=
  table_pass (by decide +kernel)

theorem s7903 : Column false 11 0 34 35 :=
  table_pass (by decide +kernel)

theorem s15965 : Ticket.Board ⟨true,5,1,18⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4681 : Ticket.Board ⟨false,3,0,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4472 : Ticket.Board ⟨false,2,1,33⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13619 : Ticket.Board ⟨true,2,0,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15771 : Ticket.Board ⟨true,5,0,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17638 : Ticket.Board ⟨true,10,0,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17089 : Ticket.Board ⟨true,7,3,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5441 : Column false 3 1 144 145 :=
  table_pass (by decide +kernel)

theorem s14668 : Ticket.Board ⟨true,3,0,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14372 : Ticket.Board ⟨true,2,1,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15195 : Ticket.Board ⟨true,3,1,32⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6414 : Ticket.Board ⟨false,6,1,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3848 : Ticket.Board ⟨false,2,0,43⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4494 : Ticket.Board ⟨false,2,1,39⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18125 : Ticket.Board ⟨true,11,5,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13819 : Ticket.Board ⟨true,2,0,65⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12960 : Ticket.Board ⟨true,1,0,130⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13811 : Ticket.Board ⟨true,2,0,65⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9438 : Column false 28 7 51 57 :=
  table_pass (by decide +kernel)

theorem s2891 : Ticket.Board ⟨false,1,0,85⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15701 : Ticket.Board ⟨true,5,0,6⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18802 : Column true 17 4 17 18 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12957 : Ticket.Board ⟨true,1,0,127⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17065 : Ticket.Board ⟨true,7,3,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15647 : Ticket.Board ⟨true,4,1,33⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12987 : Ticket.Board ⟨true,1,0,133⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14520 : Ticket.Board ⟨true,2,1,67⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14533 : Ticket.Board ⟨true,2,1,69⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6830 : Ticket.Board ⟨false,7,1,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5199 : Ticket.Board ⟨false,3,1,29⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6199 : Ticket.Board ⟨false,5,2,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5188 : Ticket.Board ⟨false,3,1,28⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7560 : Ticket.Board ⟨false,9,4,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17112 : Ticket.Board ⟨true,7,3,22⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12474 : Ticket.Board ⟨true,1,0,34⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17104 : Ticket.Board ⟨true,7,3,22⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8092 : Ticket.Board ⟨false,11,5,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17450 : Ticket.Board ⟨true,9,2,18⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5205 : Ticket.Board ⟨false,3,1,30⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17812 : Ticket.Board ⟨true,10,4,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17645 : Ticket.Board ⟨true,10,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6603 : Ticket.Board ⟨false,6,2,23⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15924 : Ticket.Board ⟨true,5,1,8⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5220 : Ticket.Board ⟨false,3,1,32⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14656 : Ticket.Board ⟨true,3,0,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7210 : Ticket.Board ⟨false,8,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8396 : Ticket.Board ⟨false,13,6,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7925 : Ticket.Board ⟨false,11,1,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6614 : Ticket.Board ⟨false,6,2,25⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16284 : Ticket.Board ⟨true,5,2,31⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6597 : Ticket.Board ⟨false,6,2,23⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7139 : Ticket.Board ⟨false,7,3,25⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7467 : Ticket.Board ⟨false,9,2,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18501 : Column true 14 3 109 111 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7353 : Ticket.Board ⟨false,9,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13716 : Ticket.Board ⟨true,2,0,35⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7134 : Ticket.Board ⟨false,7,3,25⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15789 : Ticket.Board ⟨true,5,0,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6983 : Ticket.Board ⟨false,7,2,23⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15283 : Ticket.Board ⟨true,3,1,45⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14686 : Ticket.Board ⟨true,3,0,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7136 : Ticket.Board ⟨false,7,3,25⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16403 : Ticket.Board ⟨true,6,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12641 : Ticket.Board ⟨true,1,0,62⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6122 : Ticket.Board ⟨false,5,2,5⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7702 : Ticket.Board ⟨false,10,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7124 : Ticket.Board ⟨false,7,3,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2754 : Ticket.Board ⟨false,1,0,59⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5729 : Ticket.Board ⟨false,5,0,6⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15968 : Ticket.Board ⟨true,5,1,18⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6723 : Ticket.Board ⟨false,7,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5782 : Ticket.Board ⟨false,5,0,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4719 : Ticket.Board ⟨false,3,0,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13009 : Ticket.Board ⟨true,1,0,142⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3919 : Ticket.Board ⟨false,2,0,65⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2696 : Column false 1 0 44 46 :=
  table_pass (by decide +kernel)

theorem s5153 : Column false 3 1 23 24 :=
  table_pass (by decide +kernel)

theorem s6849 : Column false 7 1 18 20 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9030 : Column false 20 8 20 80 :=
  table_pass (by decide +kernel)

theorem s9745 : Column false 40 9 40 41 :=
  table_pass (by decide +kernel)

theorem s9824 : Column false 44 2 44 35 :=
  table_pass (by decide +kernel)

theorem s12712 : Column true 1 0 75 77 :=
  table_pass (by decide +kernel)

theorem s15205 : Column true 3 1 33 34 :=
  table_pass (by decide +kernel)

theorem s17039 : Column true 7 3 9 10 :=
  table_pass (by decide +kernel)

theorem s19290 : Column true 24 0 24 64 :=
  table_pass (by decide +kernel)

theorem s19787 : Column true 40 11 40 42 :=
  table_pass (by decide +kernel)

theorem s19866 : Column true 44 4 44 36 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
