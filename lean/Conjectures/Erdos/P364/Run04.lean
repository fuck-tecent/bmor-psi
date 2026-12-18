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
theorem s678 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s679 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s677 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s678 s679

theorem s681 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s682 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s680 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s681 s682

theorem s676 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s677 s680

theorem s685 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s686 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s684 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s685 s686

theorem s688 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s689 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s687 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s688 s689

theorem s683 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s684 s687

theorem s675 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s676 s683

theorem s693 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s694 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s692 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s693 s694

theorem s696 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s697 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s695 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s696 s697

theorem s691 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s692 s695

theorem s700 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s701 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s699 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s700 s701

theorem s703 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s704 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s702 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true,true,false] :=
  chip_split (by decide +kernel) s703 s704

theorem s698 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s699 s702

theorem s690 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s691 s698

theorem s674 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false] :=
  chip_split (by decide +kernel) s675 s690

theorem s709 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s710 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s708 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s709 s710

theorem s712 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s713 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s711 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s712 s713

theorem s707 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s708 s711

theorem s716 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s717 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s715 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s716 s717

theorem s719 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s720 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s718 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true,false,true] :=
  chip_split (by decide +kernel) s719 s720

theorem s714 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s715 s718

theorem s706 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s707 s714

theorem s724 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s725 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s723 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,false,true,true] :=
  chip_split (by decide +kernel) s724 s725

theorem s726 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s722 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [false,true,true] :=
  chip_split (by decide +kernel) s723 s726

theorem s727 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s721 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true,true] :=
  chip_split (by decide +kernel) s722 s727

theorem s705 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [true] :=
  chip_split (by decide +kernel) s706 s721

theorem s673 : Chip ⟨false,1,0,1⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s674 s705

theorem s728 : Chip ⟨false,1,0,1⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s734 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s735 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s733 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s734 s735

theorem s737 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s738 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s736 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s737 s738

theorem s732 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s733 s736

theorem s741 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s742 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s740 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s741 s742

theorem s744 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s745 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s743 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s744 s745

theorem s739 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s740 s743

theorem s731 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s732 s739

theorem s749 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s750 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s748 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s749 s750

theorem s752 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s753 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s751 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s752 s753

theorem s747 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s748 s751

theorem s756 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s757 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s755 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s756 s757

theorem s759 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s760 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s758 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true,true,false] :=
  chip_split (by decide +kernel) s759 s760

theorem s754 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s755 s758

theorem s746 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s747 s754

theorem s730 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s731 s746

theorem s765 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s766 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s764 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s765 s766

theorem s768 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s769 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s767 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s768 s769

theorem s763 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s764 s767

theorem s772 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s773 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s771 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s772 s773

theorem s775 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s776 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s774 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true,false,true] :=
  chip_split (by decide +kernel) s775 s776

theorem s770 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s771 s774

theorem s762 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s763 s770

theorem s780 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s781 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s779 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,false,true,true] :=
  chip_split (by decide +kernel) s780 s781

theorem s782 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s778 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s779 s782

theorem s783 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s777 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true,true] :=
  chip_split (by decide +kernel) s778 s783

theorem s761 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s762 s777

theorem s729 : Chip ⟨false,1,0,1⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s730 s761

theorem s784 : Chip ⟨false,1,0,1⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s672 : Ticket.Board ⟨false,1,0,1⟩ 2 1 :=
  board_join (by decide +kernel) s673 s728 s729 s784

theorem s14608 : Column true 2 1 403 415 :=
  table_pass (by decide +kernel)

theorem s13223 : Column true 1 0 817 826 :=
  table_pass (by decide +kernel)

theorem s11883 : Chip ⟨true,1,0,10⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11884 : Chip ⟨true,1,0,10⟩ 1 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11885 : Chip ⟨true,1,0,10⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11886 : Chip ⟨true,1,0,10⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11882 : Ticket.Board ⟨true,1,0,10⟩ 1 1 :=
  board_join (by decide +kernel) s11883 s11884 s11885 s11886

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14692 : Column true 3 0 15 19 :=
  table_pass (by decide +kernel)

theorem s14588 : Column true 2 1 229 235 :=
  table_pass (by decide +kernel)

theorem s15821 : Column true 5 0 38 39 :=
  table_pass (by decide +kernel)

theorem s4025 : Column false 2 0 393 403 :=
  table_pass (by decide +kernel)

theorem s12463 : Chip ⟨true,1,0,34⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12464 : Chip ⟨true,1,0,34⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12465 : Chip ⟨true,1,0,34⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12466 : Chip ⟨true,1,0,34⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12462 : Ticket.Board ⟨true,1,0,34⟩ 0 1 :=
  board_join (by decide +kernel) s12463 s12464 s12465 s12466

theorem s16355 : Column true 5 2 243 254 :=
  table_pass (by decide +kernel)

theorem s18514 : Column true 14 4 81 97 :=
  table_pass (by decide +kernel)

theorem s18447 : Column true 13 6 83 94 :=
  table_pass (by decide +kernel)

theorem s15495 : Column true 3 1 501 510 :=
  table_pass (by decide +kernel)

theorem s19404 : Column true 26 10 43 57 :=
  table_pass (by decide +kernel)

theorem s15370 : Column true 3 1 68 69 :=
  table_pass (by decide +kernel)

theorem s19576 : Column true 31 4 31 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2449 : Chip ⟨false,1,0,23⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2450 : Chip ⟨false,1,0,23⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2451 : Chip ⟨false,1,0,23⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2452 : Chip ⟨false,1,0,23⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2448 : Ticket.Board ⟨false,1,0,23⟩ 0 1 :=
  board_join (by decide +kernel) s2449 s2450 s2451 s2452

theorem s18615 : Column true 15 2 51 57 :=
  table_pass (by decide +kernel)

theorem s15853 : Column true 5 0 159 173 :=
  table_pass (by decide +kernel)

theorem s19093 : Column true 21 2 37 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17366 : Column true 9 1 84 90 :=
  table_pass (by decide +kernel)

theorem s19085 : Column true 21 1 51 59 :=
  table_pass (by decide +kernel)

theorem s15718 : Ticket.Board ⟨true,5,0,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19444 : Column true 27 8 31 37 :=
  table_pass (by decide +kernel)

theorem s18965 : Column true 19 2 35 42 :=
  table_pass (by decide +kernel)

theorem s18459 : Column true 14 0 53 61 :=
  table_pass (by decide +kernel)

theorem s19180 : Column true 22 4 45 59 :=
  table_pass (by decide +kernel)

theorem s16904 : Column true 7 1 141 150 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19219 : Column true 23 0 31 37 :=
  table_pass (by decide +kernel)

theorem s17615 : Column true 9 4 73 79 :=
  table_pass (by decide +kernel)

theorem s16649 : Column true 6 2 125 131 :=
  table_pass (by decide +kernel)

theorem s18732 : Column true 16 5 31 39 :=
  table_pass (by decide +kernel)

theorem s18346 : Column true 13 3 62 70 :=
  table_pass (by decide +kernel)

theorem s18118 : Column true 11 4 79 87 :=
  table_pass (by decide +kernel)

theorem s15476 : Column true 3 1 345 350 :=
  table_pass (by decide +kernel)

theorem s18320 : Column true 13 2 42 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19105 : Column true 21 4 33 37 :=
  table_pass (by decide +kernel)

theorem s15849 : Column true 5 0 131 137 :=
  table_pass (by decide +kernel)

theorem s9548 : Column false 31 9 40 52 :=
  table_pass (by decide +kernel)

theorem s18560 : Column true 14 7 27 31 :=
  table_pass (by decide +kernel)

theorem s8252 : Column false 13 1 92 104 :=
  table_pass (by decide +kernel)

theorem s18564 : Column true 14 7 43 51 :=
  table_pass (by decide +kernel)

theorem s12564 : Ticket.Board ⟨true,1,0,46⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8588 : Column false 15 3 37 56 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19063 : Column true 20 7 31 37 :=
  table_pass (by decide +kernel)

theorem s4391 : Chip ⟨false,2,1,15⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4392 : Chip ⟨false,2,1,15⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4393 : Chip ⟨false,2,1,15⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4394 : Chip ⟨false,2,1,15⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4390 : Ticket.Board ⟨false,2,1,15⟩ 0 2 :=
  board_join (by decide +kernel) s4391 s4392 s4393 s4394

theorem s17769 : Column true 10 2 81 89 :=
  table_pass (by decide +kernel)

theorem s3754 : Chip ⟨false,2,0,17⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3755 : Chip ⟨false,2,0,17⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3756 : Chip ⟨false,2,0,17⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3757 : Chip ⟨false,2,0,17⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3753 : Ticket.Board ⟨false,2,0,17⟩ 2 2 :=
  board_join (by decide +kernel) s3754 s3755 s3756 s3757

theorem s4745 : Column false 3 0 101 113 :=
  table_pass (by decide +kernel)

theorem s16310 : Column true 5 2 49 50 :=
  table_pass (by decide +kernel)

theorem s9469 : Column false 29 6 38 49 :=
  table_pass (by decide +kernel)

theorem s6642 : Column false 6 2 37 39 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17360 : Column true 9 1 62 66 :=
  table_pass (by decide +kernel)

theorem s8233 : Column false 13 1 15 18 :=
  table_pass (by decide +kernel)

theorem s8302 : Column false 13 3 67 76 :=
  table_pass (by decide +kernel)

theorem s6791 : Column false 7 0 173 187 :=
  table_pass (by decide +kernel)

theorem s9142 : Column false 22 3 53 71 :=
  table_pass (by decide +kernel)

theorem s9601 : Column false 33 10 33 39 :=
  table_pass (by decide +kernel)

theorem s9159 : Column false 22 7 39 51 :=
  table_pass (by decide +kernel)

theorem s9274 : Column false 24 9 24 53 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9407 : Column false 27 8 50 60 :=
  table_pass (by decide +kernel)

theorem s9207 : Column false 23 4 57 68 :=
  table_pass (by decide +kernel)

theorem s3210 : Column false 1 0 230 231 :=
  table_pass (by decide +kernel)

theorem s9326 : Column false 25 11 25 32 :=
  table_pass (by decide +kernel)

theorem s9270 : Column false 24 7 35 43 :=
  table_pass (by decide +kernel)

theorem s8826 : Column false 17 8 37 43 :=
  table_pass (by decide +kernel)

theorem s8756 : Column false 17 3 30 34 :=
  table_pass (by decide +kernel)

theorem s8279 : Column false 13 2 57 63 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7314 : Column false 8 3 65 71 :=
  table_pass (by decide +kernel)

theorem s9098 : Column false 21 7 67 76 :=
  table_pass (by decide +kernel)

theorem s7770 : Column false 10 2 51 55 :=
  table_pass (by decide +kernel)

theorem s9674 : Column false 36 17 36 51 :=
  table_pass (by decide +kernel)

theorem s7399 : Column false 9 1 78 82 :=
  table_pass (by decide +kernel)

theorem s7174 : Column false 7 3 118 125 :=
  table_pass (by decide +kernel)

theorem s8206 : Column false 12 5 59 65 :=
  table_pass (by decide +kernel)

theorem s16889 : Column true 7 1 62 65 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8078 : Column false 11 4 43 47 :=
  table_pass (by decide +kernel)

theorem s12593 : Ticket.Board ⟨true,1,0,53⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16490 : Column true 6 1 57 59 :=
  table_pass (by decide +kernel)

theorem s5877 : Ticket.Board ⟨false,5,1,6⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7909 : Column false 11 0 62 70 :=
  table_pass (by decide +kernel)

theorem s16809 : Ticket.Board ⟨true,7,1,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5450 : Column false 3 1 165 168 :=
  table_pass (by decide +kernel)

theorem s8203 : Column false 12 5 43 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6144 : Ticket.Board ⟨false,5,2,6⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6335 : Column false 5 2 103 106 :=
  table_pass (by decide +kernel)

theorem s8695 : Column false 16 5 39 45 :=
  table_pass (by decide +kernel)

theorem s15697 : Column true 4 1 373 385 :=
  table_pass (by decide +kernel)

theorem s19750 : Column true 38 14 38 46 :=
  table_pass (by decide +kernel)

theorem s15586 : Ticket.Board ⟨true,4,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17480 : Column true 9 2 50 51 :=
  table_pass (by decide +kernel)

theorem s17041 : Ticket.Board ⟨true,7,3,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4280 : Ticket.Board ⟨false,2,1,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9119 : Column false 21 10 30 33 :=
  table_pass (by decide +kernel)

theorem s15835 : Column true 5 0 71 73 :=
  table_pass (by decide +kernel)

theorem s18765 : Column true 17 1 24 27 :=
  table_pass (by decide +kernel)

theorem s5416 : Column false 3 1 105 106 :=
  table_pass (by decide +kernel)

theorem s15738 : Ticket.Board ⟨true,5,0,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18920 : Column true 18 7 23 25 :=
  table_pass (by decide +kernel)

theorem s2715 : Ticket.Board ⟨false,1,0,47⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2985 : Column false 1 0 104 106 :=
  table_pass (by decide +kernel)

theorem s6770 : Column false 7 0 37 38 :=
  table_pass (by decide +kernel)

theorem s15944 : Ticket.Board ⟨true,5,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2746 : Ticket.Board ⟨false,1,0,58⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12694 : Ticket.Board ⟨true,1,0,73⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6087 : Column false 5 1 94 96 :=
  table_pass (by decide +kernel)

theorem s5120 : Ticket.Board ⟨false,3,1,18⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8600 : Column false 15 4 26 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3805 : Ticket.Board ⟨false,2,0,31⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5745 : Ticket.Board ⟨false,5,0,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6004 : Column false 5 1 23 24 :=
  table_pass (by decide +kernel)

theorem s16925 : Ticket.Board ⟨true,7,2,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5596 : Ticket.Board ⟨false,4,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9172 : Column false 22 10 22 27 :=
  table_pass (by decide +kernel)

theorem s2763 : Ticket.Board ⟨false,1,0,61⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17809 : Ticket.Board ⟨true,10,4,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12777 : Ticket.Board ⟨true,1,0,89⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7059 : Ticket.Board ⟨false,7,3,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14658 : Ticket.Board ⟨true,3,0,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3832 : Ticket.Board ⟨false,2,0,37⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12414 : Ticket.Board ⟨true,1,0,30⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17639 : Ticket.Board ⟨true,10,0,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17090 : Ticket.Board ⟨true,7,3,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6212 : Ticket.Board ⟨false,5,2,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14667 : Ticket.Board ⟨true,3,0,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15956 : Ticket.Board ⟨true,5,1,16⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12447 : Ticket.Board ⟨true,1,0,33⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5148 : Ticket.Board ⟨false,3,1,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2901 : Ticket.Board ⟨false,1,0,86⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4493 : Ticket.Board ⟨false,2,1,39⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17314 : Ticket.Board ⟨true,9,1,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13818 : Ticket.Board ⟨true,2,0,65⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17417 : Ticket.Board ⟨true,9,2,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13813 : Ticket.Board ⟨true,2,0,65⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16730 : Ticket.Board ⟨true,7,0,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7977 : Column false 11 2 17 18 :=
  table_pass (by decide +kernel)

theorem s15796 : Ticket.Board ⟨true,5,0,26⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13011 : Ticket.Board ⟨true,1,0,142⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4521 : Ticket.Board ⟨false,2,1,45⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16435 : Ticket.Board ⟨true,6,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15198 : Ticket.Board ⟨true,3,1,32⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12988 : Ticket.Board ⟨true,1,0,133⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14521 : Ticket.Board ⟨true,2,1,67⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15880 : Ticket.Board ⟨true,5,1,6⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6836 : Ticket.Board ⟨false,7,1,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5198 : Ticket.Board ⟨false,3,1,29⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7787 : Ticket.Board ⟨false,10,3,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16716 : Ticket.Board ⟨true,7,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6955 : Ticket.Board ⟨false,7,2,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15326 : Ticket.Board ⟨true,3,1,50⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15359 : Ticket.Board ⟨true,3,1,57⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17075 : Ticket.Board ⟨true,7,3,16⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15808 : Ticket.Board ⟨true,5,0,29⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3009 : Ticket.Board ⟨false,1,0,109⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5206 : Ticket.Board ⟨false,3,1,30⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3039 : Ticket.Board ⟨false,1,0,115⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15757 : Ticket.Board ⟨true,5,0,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3061 : Ticket.Board ⟨false,1,0,119⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15926 : Ticket.Board ⟨true,5,1,8⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6221 : Ticket.Board ⟨false,5,2,18⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3146 : Ticket.Board ⟨false,1,0,142⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5271 : Ticket.Board ⟨false,3,1,40⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6861 : Ticket.Board ⟨false,7,1,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5930 : Ticket.Board ⟨false,5,1,8⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6455 : Ticket.Board ⟨false,6,1,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18091 : Ticket.Board ⟨true,11,4,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7473 : Ticket.Board ⟨false,9,2,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15779 : Ticket.Board ⟨true,5,0,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5382 : Ticket.Board ⟨false,3,1,57⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7093 : Ticket.Board ⟨false,7,3,16⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8008 : Ticket.Board ⟨false,11,3,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2257 : Ticket.Board ⟨false,1,0,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8310 : Ticket.Board ⟨false,13,4,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5303 : Ticket.Board ⟨false,3,1,45⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15253 : Ticket.Board ⟨true,3,1,40⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12577 : Ticket.Board ⟨true,1,0,47⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9156 : Column false 22 6 71 72 :=
  table_pass (by decide +kernel)

theorem s9549 : Column false 31 9 52 53 :=
  table_pass (by decide +kernel)

theorem s9266 : Column false 24 5 65 66 :=
  table_pass (by decide +kernel)

theorem s14457 : Ticket.Board ⟨true,2,1,43⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16022 : Ticket.Board ⟨true,5,1,28⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16252 : Ticket.Board ⟨true,5,2,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13792 : Ticket.Board ⟨true,2,0,59⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7083 : Ticket.Board ⟨false,7,3,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2785 : Ticket.Board ⟨false,1,0,65⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14536 : Ticket.Board ⟨true,2,1,69⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2850 : Ticket.Board ⟨false,1,0,77⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2892 : Ticket.Board ⟨false,1,0,85⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2925 : Ticket.Board ⟨false,1,0,91⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12975 : Ticket.Board ⟨true,1,0,131⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7665 : Ticket.Board ⟨false,10,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2920 : Column false 1 0 90 91 :=
  table_pass (by decide +kernel)

theorem s5351 : Column false 3 1 51 52 :=
  table_pass (by decide +kernel)

theorem s7109 : Column false 7 3 18 20 :=
  table_pass (by decide +kernel)

theorem s9283 : Column false 24 12 24 70 :=
  table_pass (by decide +kernel)

theorem s9757 : Column false 41 0 41 38 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9832 : Column false 44 10 44 38 :=
  table_pass (by decide +kernel)

theorem s12937 : Column true 1 0 120 122 :=
  table_pass (by decide +kernel)

theorem s15557 : Column true 4 1 6 9 :=
  table_pass (by decide +kernel)

theorem s17229 : Column true 8 3 8 11 :=
  table_pass (by decide +kernel)

theorem s19340 : Column true 25 5 25 63 :=
  table_pass (by decide +kernel)

theorem s19799 : Column true 41 2 41 38 :=
  table_pass (by decide +kernel)

theorem s19874 : Column true 44 12 44 39 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
