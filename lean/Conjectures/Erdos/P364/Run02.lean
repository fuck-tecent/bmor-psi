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
theorem s10658 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10659 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10657 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s10658 s10659

theorem s10661 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10662 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10660 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s10661 s10662

theorem s10656 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s10657 s10660

theorem s10665 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10666 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10664 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s10665 s10666

theorem s10668 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10669 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10667 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s10668 s10669

theorem s10663 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s10664 s10667

theorem s10655 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s10656 s10663

theorem s10673 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10674 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10672 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s10673 s10674

theorem s10676 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10677 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10675 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s10676 s10677

theorem s10671 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s10672 s10675

theorem s10680 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10681 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10679 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s10680 s10681

theorem s10683 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10684 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10682 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true,true,false] :=
  chip_split (by decide +kernel) s10683 s10684

theorem s10678 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s10679 s10682

theorem s10670 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s10671 s10678

theorem s10654 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false] :=
  chip_split (by decide +kernel) s10655 s10670

theorem s10689 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10690 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10688 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s10689 s10690

theorem s10692 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10693 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10691 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s10692 s10693

theorem s10687 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s10688 s10691

theorem s10696 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10697 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10695 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s10696 s10697

theorem s10699 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10700 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10698 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true,false,true] :=
  chip_split (by decide +kernel) s10699 s10700

theorem s10694 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s10695 s10698

theorem s10686 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s10687 s10694

theorem s10704 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10705 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10703 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,false,true,true] :=
  chip_split (by decide +kernel) s10704 s10705

theorem s10706 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10702 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [false,true,true] :=
  chip_split (by decide +kernel) s10703 s10706

theorem s10707 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10701 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true,true] :=
  chip_split (by decide +kernel) s10702 s10707

theorem s10685 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [true] :=
  chip_split (by decide +kernel) s10686 s10701

theorem s10653 : Chip ⟨true,1,0,1⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s10654 s10685

theorem s10708 : Chip ⟨true,1,0,1⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10714 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10715 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10713 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s10714 s10715

theorem s10717 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10718 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10716 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s10717 s10718

theorem s10712 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s10713 s10716

theorem s10721 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10722 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10720 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s10721 s10722

theorem s10724 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10725 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10723 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s10724 s10725

theorem s10719 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s10720 s10723

theorem s10711 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s10712 s10719

theorem s10729 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10730 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10728 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s10729 s10730

theorem s10732 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10733 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10731 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s10732 s10733

theorem s10727 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s10728 s10731

theorem s10736 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10737 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10735 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s10736 s10737

theorem s10739 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10740 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10738 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true,true,false] :=
  chip_split (by decide +kernel) s10739 s10740

theorem s10734 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s10735 s10738

theorem s10726 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s10727 s10734

theorem s10710 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s10711 s10726

theorem s10745 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10746 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10744 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s10745 s10746

theorem s10748 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10749 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10747 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s10748 s10749

theorem s10743 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s10744 s10747

theorem s10752 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10753 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10751 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s10752 s10753

theorem s10755 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10756 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10754 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true,false,true] :=
  chip_split (by decide +kernel) s10755 s10756

theorem s10750 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s10751 s10754

theorem s10742 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s10743 s10750

theorem s10760 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10761 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10759 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,false,true,true] :=
  chip_split (by decide +kernel) s10760 s10761

theorem s10762 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10758 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s10759 s10762

theorem s10763 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s10757 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true,true] :=
  chip_split (by decide +kernel) s10758 s10763

theorem s10741 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s10742 s10757

theorem s10709 : Chip ⟨true,1,0,1⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s10710 s10741

theorem s10764 : Chip ⟨true,1,0,1⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10652 : Ticket.Board ⟨true,1,0,1⟩ 2 2 :=
  board_join (by decide +kernel) s10653 s10708 s10709 s10764

theorem s19231 : Column true 23 2 46 57 :=
  table_pass (by decide +kernel)

theorem s19146 : Column true 21 8 67 77 :=
  table_pass (by decide +kernel)

theorem s13181 : Column true 1 0 530 535 :=
  table_pass (by decide +kernel)

theorem s18629 : Column true 15 4 15 17 :=
  table_pass (by decide +kernel)

theorem s17803 : Column true 10 3 109 125 :=
  table_pass (by decide +kernel)

theorem s5008 : Chip ⟨false,3,1,8⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5009 : Chip ⟨false,3,1,8⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5010 : Chip ⟨false,3,1,8⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5011 : Chip ⟨false,3,1,8⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5007 : Ticket.Board ⟨false,3,1,8⟩ 2 2 :=
  board_join (by decide +kernel) s5008 s5009 s5010 s5011

theorem s18557 : Column true 14 7 16 23 :=
  table_pass (by decide +kernel)

theorem s16372 : Column true 6 0 8 13 :=
  table_pass (by decide +kernel)

theorem s13160 : Column true 1 0 442 445 :=
  table_pass (by decide +kernel)

theorem s17937 : Column true 11 0 85 94 :=
  table_pass (by decide +kernel)

theorem s16085 : Column true 5 1 126 131 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19419 : Column true 27 1 37 45 :=
  table_pass (by decide +kernel)

theorem s19732 : Column true 37 16 37 49 :=
  table_pass (by decide +kernel)

theorem s15559 : Ticket.Board ⟨true,4,1,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s19230 : Column true 23 2 39 46 :=
  table_pass (by decide +kernel)

theorem s18847 : Column true 17 7 19 24 :=
  table_pass (by decide +kernel)

theorem s18296 : Column true 13 1 32 36 :=
  table_pass (by decide +kernel)

theorem s19540 : Column true 30 2 30 39 :=
  table_pass (by decide +kernel)

theorem s3500 : Chip ⟨false,2,0,5⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3501 : Chip ⟨false,2,0,5⟩ 1 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3502 : Chip ⟨false,2,0,5⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3503 : Chip ⟨false,2,0,5⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3499 : Ticket.Board ⟨false,2,0,5⟩ 1 0 :=
  board_join (by decide +kernel) s3500 s3501 s3502 s3503

theorem s6117 : Column false 5 1 292 307 :=
  table_pass (by decide +kernel)

theorem s16377 : Column true 6 0 31 41 :=
  table_pass (by decide +kernel)

theorem s18975 : Column true 19 3 38 44 :=
  table_pass (by decide +kernel)

theorem s15386 : Column true 3 1 93 94 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3335 : Column false 1 0 658 662 :=
  table_pass (by decide +kernel)

theorem s8506 : Column false 14 6 17 19 :=
  table_pass (by decide +kernel)

theorem s18769 : Column true 17 1 40 46 :=
  table_pass (by decide +kernel)

theorem s6360 : Column false 5 2 274 289 :=
  table_pass (by decide +kernel)

theorem s8584 : Column false 15 2 83 94 :=
  table_pass (by decide +kernel)

theorem s3321 : Column false 1 0 566 571 :=
  table_pass (by decide +kernel)

theorem s12570 : Ticket.Board ⟨true,1,0,46⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18841 : Column true 17 6 46 50 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3237 : Column false 1 0 290 293 :=
  table_pass (by decide +kernel)

theorem s15383 : Column true 3 1 88 89 :=
  table_pass (by decide +kernel)

theorem s7976 : Column false 11 2 14 17 :=
  table_pass (by decide +kernel)

theorem s9605 : Column false 33 11 40 51 :=
  table_pass (by decide +kernel)

theorem s16382 : Column true 6 0 133 161 :=
  table_pass (by decide +kernel)

theorem s9467 : Column false 29 5 42 54 :=
  table_pass (by decide +kernel)

theorem s9368 : Column false 26 11 33 49 :=
  table_pass (by decide +kernel)

theorem s2596 : Chip ⟨false,1,0,34⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2597 : Chip ⟨false,1,0,34⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2598 : Chip ⟨false,1,0,34⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2599 : Chip ⟨false,1,0,34⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2595 : Ticket.Board ⟨false,1,0,34⟩ 0 1 :=
  board_join (by decide +kernel) s2596 s2597 s2598 s2599

theorem s9563 : Column false 31 15 31 40 :=
  table_pass (by decide +kernel)

theorem s8501 : Column false 14 5 61 71 :=
  table_pass (by decide +kernel)

theorem s16768 : Column true 7 0 47 53 :=
  table_pass (by decide +kernel)

theorem s18106 : Column true 11 4 30 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9313 : Column false 25 7 44 54 :=
  table_pass (by decide +kernel)

theorem s6910 : Column false 7 1 152 161 :=
  table_pass (by decide +kernel)

theorem s11678 : Ticket.Board ⟨true,1,0,6⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7143 : Column false 7 3 28 29 :=
  table_pass (by decide +kernel)

theorem s13098 : Column true 1 0 277 278 :=
  table_pass (by decide +kernel)

theorem s8297 : Column false 13 3 39 46 :=
  table_pass (by decide +kernel)

theorem s5865 : Column false 5 0 191 202 :=
  table_pass (by decide +kernel)

theorem s12582 : Ticket.Board ⟨true,1,0,47⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5489 : Column false 3 1 346 354 :=
  table_pass (by decide +kernel)

theorem s7774 : Column false 10 2 79 89 :=
  table_pass (by decide +kernel)

theorem s3762 : Ticket.Board ⟨false,2,0,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6904 : Column false 7 1 108 114 :=
  table_pass (by decide +kernel)

theorem s9070 : Column false 21 4 39 47 :=
  table_pass (by decide +kernel)

theorem s9416 : Column false 27 11 34 40 :=
  table_pass (by decide +kernel)

theorem s6519 : Column false 6 1 135 147 :=
  table_pass (by decide +kernel)

theorem s4596 : Column false 2 1 109 111 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9346 : Column false 26 4 26 39 :=
  table_pass (by decide +kernel)

theorem s15847 : Column true 5 0 118 122 :=
  table_pass (by decide +kernel)

theorem s13901 : Column true 2 0 179 181 :=
  table_pass (by decide +kernel)

theorem s7802 : Column false 10 3 47 51 :=
  table_pass (by decide +kernel)

theorem s4753 : Column false 3 0 241 265 :=
  table_pass (by decide +kernel)

theorem s8975 : Column false 19 7 30 36 :=
  table_pass (by decide +kernel)

theorem s18198 : Column true 12 1 27 29 :=
  table_pass (by decide +kernel)

theorem s3224 : Column false 1 0 262 263 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7235 : Column false 8 1 31 33 :=
  table_pass (by decide +kernel)

theorem s17142 : Column true 7 3 58 61 :=
  table_pass (by decide +kernel)

theorem s7945 : Column false 11 1 29 33 :=
  table_pass (by decide +kernel)

theorem s8377 : Column false 13 5 56 62 :=
  table_pass (by decide +kernel)

theorem s19722 : Column true 37 6 37 43 :=
  table_pass (by decide +kernel)

theorem s9636 : Column false 35 1 35 44 :=
  table_pass (by decide +kernel)

theorem s7956 : Column false 11 1 69 73 :=
  table_pass (by decide +kernel)

theorem s15671 : Column true 4 1 77 81 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8537 : Column false 15 1 15 17 :=
  table_pass (by decide +kernel)

theorem s8122 : Column false 11 5 37 40 :=
  table_pass (by decide +kernel)

theorem s9078 : Column false 21 5 27 31 :=
  table_pass (by decide +kernel)

theorem s18898 : Column true 18 4 23 25 :=
  table_pass (by decide +kernel)

theorem s3595 : Ticket.Board ⟨false,2,0,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16326 : Column true 5 2 81 82 :=
  table_pass (by decide +kernel)

theorem s9540 : Column false 31 5 42 51 :=
  table_pass (by decide +kernel)

theorem s18373 : Column true 13 4 35 38 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18397 : Column true 13 5 35 36 :=
  table_pass (by decide +kernel)

theorem s18145 : Column true 11 5 14 16 :=
  table_pass (by decide +kernel)

theorem s4608 : Column false 2 1 147 151 :=
  table_pass (by decide +kernel)

theorem s7396 : Column false 9 1 67 70 :=
  table_pass (by decide +kernel)

theorem s8424 : Column false 13 6 113 121 :=
  table_pass (by decide +kernel)

theorem s8672 : Column false 16 1 23 27 :=
  table_pass (by decide +kernel)

theorem s8483 : Column false 14 4 33 37 :=
  table_pass (by decide +kernel)

theorem s9689 : Column false 37 13 37 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9712 : Column false 38 16 38 48 :=
  table_pass (by decide +kernel)

theorem s12741 : Ticket.Board ⟨true,1,0,82⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14347 : Ticket.Board ⟨true,2,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13752 : Ticket.Board ⟨true,2,0,43⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16225 : Ticket.Board ⟨true,5,2,18⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16709 : Ticket.Board ⟨true,7,0,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6548 : Ticket.Board ⟨false,6,2,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12730 : Ticket.Board ⟨true,1,0,79⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7946 : Column false 11 1 33 34 :=
  table_pass (by decide +kernel)

theorem s12745 : Ticket.Board ⟨true,1,0,83⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7854 : Column false 10 4 45 47 :=
  table_pass (by decide +kernel)

theorem s7385 : Column false 9 1 42 43 :=
  table_pass (by decide +kernel)

theorem s8796 : Column false 17 6 25 26 :=
  table_pass (by decide +kernel)

theorem s8715 : Column false 17 0 22 23 :=
  table_pass (by decide +kernel)

theorem s15966 : Ticket.Board ⟨true,5,1,18⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4682 : Ticket.Board ⟨false,3,0,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5756 : Ticket.Board ⟨false,5,0,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7020 : Column false 7 2 59 62 :=
  table_pass (by decide +kernel)

theorem s15772 : Ticket.Board ⟨true,5,0,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16702 : Ticket.Board ⟨true,7,0,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13662 : Ticket.Board ⟨true,2,0,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15977 : Ticket.Board ⟨true,5,1,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7074 : Ticket.Board ⟨false,7,3,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14366 : Ticket.Board ⟨true,2,1,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15197 : Ticket.Board ⟨true,3,1,32⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6416 : Ticket.Board ⟨false,6,1,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3850 : Ticket.Board ⟨false,2,0,43⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6720 : Ticket.Board ⟨false,7,0,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18127 : Ticket.Board ⟨true,11,5,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15745 : Ticket.Board ⟨true,5,0,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12901 : Ticket.Board ⟨true,1,0,113⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16577 : Ticket.Board ⟨true,6,2,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16731 : Ticket.Board ⟨true,7,0,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14679 : Ticket.Board ⟨true,3,0,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5612 : Ticket.Board ⟨false,4,1,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13012 : Ticket.Board ⟨true,1,0,142⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12949 : Ticket.Board ⟨true,1,0,127⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15188 : Ticket.Board ⟨true,3,1,30⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12550 : Ticket.Board ⟨true,1,0,42⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9773 : Column false 41 16 41 44 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7442 : Ticket.Board ⟨false,9,2,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18087 : Ticket.Board ⟨true,11,4,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5223 : Ticket.Board ⟨false,3,1,32⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6566 : Ticket.Board ⟨false,6,2,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7061 : Ticket.Board ⟨false,7,3,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s19378 : Column true 26 1 57 60 :=
  table_pass (by decide +kernel)

theorem s17704 : Column true 10 1 25 27 :=
  table_pass (by decide +kernel)

theorem s6683 : Ticket.Board ⟨false,6,3,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15361 : Ticket.Board ⟨true,3,1,57⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17077 : Ticket.Board ⟨true,7,3,16⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16827 : Ticket.Board ⟨true,7,1,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4548 : Ticket.Board ⟨false,2,1,55⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6433 : Ticket.Board ⟨false,6,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3041 : Ticket.Board ⟨false,1,0,115⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6066 : Column false 5 1 50 51 :=
  table_pass (by decide +kernel)

theorem s6012 : Ticket.Board ⟨false,5,1,24⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7338 : Ticket.Board ⟨false,9,1,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8012 : Ticket.Board ⟨false,11,3,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5988 : Ticket.Board ⟨false,5,1,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17654 : Ticket.Board ⟨true,10,0,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5231 : Ticket.Board ⟨false,3,1,34⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17580 : Ticket.Board ⟨true,9,4,18⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17834 : Ticket.Board ⟨true,10,4,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9017 : Column false 20 3 75 78 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16106 : Column true 5 1 307 308 :=
  table_pass (by decide +kernel)

theorem s7281 : Ticket.Board ⟨false,8,3,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6635 : Ticket.Board ⟨false,6,2,29⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7094 : Ticket.Board ⟨false,7,3,16⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s19737 : Column true 38 1 38 41 :=
  table_pass (by decide +kernel)

theorem s13717 : Ticket.Board ⟨true,2,0,35⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8308 : Ticket.Board ⟨false,13,4,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15790 : Ticket.Board ⟨true,5,0,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8342 : Ticket.Board ⟨false,13,5,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15292 : Ticket.Board ⟨true,3,1,46⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15344 : Ticket.Board ⟨true,3,1,53⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8313 : Ticket.Board ⟨false,13,4,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6021 : Ticket.Board ⟨false,5,1,27⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14458 : Ticket.Board ⟨true,2,1,43⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16849 : Ticket.Board ⟨true,7,1,20⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16253 : Ticket.Board ⟨true,5,2,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13793 : Ticket.Board ⟨true,2,0,59⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2753 : Ticket.Board ⟨false,1,0,59⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4688 : Ticket.Board ⟨false,3,0,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s19836 : Column true 42 18 42 45 :=
  table_pass (by decide +kernel)

theorem s4497 : Ticket.Board ⟨false,2,1,39⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4508 : Ticket.Board ⟨false,2,1,43⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3774 : Ticket.Board ⟨false,2,0,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12953 : Ticket.Board ⟨true,1,0,127⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7664 : Ticket.Board ⟨false,10,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2888 : Column false 1 0 84 85 :=
  table_pass (by decide +kernel)

theorem s5320 : Column false 3 1 47 48 :=
  table_pass (by decide +kernel)

theorem s7088 : Column false 7 3 15 16 :=
  table_pass (by decide +kernel)

theorem s9276 : Column false 24 10 24 69 :=
  table_pass (by decide +kernel)

theorem s9756 : Column false 40 20 40 49 :=
  table_pass (by decide +kernel)

theorem s9831 : Column false 44 9 44 37 :=
  table_pass (by decide +kernel)

theorem s12916 : Column true 1 0 116 118 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15498 : Column true 4 1 4 5 :=
  table_pass (by decide +kernel)

theorem s17228 : Column true 8 2 8 193 :=
  table_pass (by decide +kernel)

theorem s19321 : Column true 25 0 25 62 :=
  table_pass (by decide +kernel)

theorem s19798 : Column true 41 1 41 38 :=
  table_pass (by decide +kernel)

theorem s19873 : Column true 44 11 44 38 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
