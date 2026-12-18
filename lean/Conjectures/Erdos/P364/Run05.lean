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
theorem s791 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s792 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s790 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s791 s792

theorem s794 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s795 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s793 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s794 s795

theorem s789 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s790 s793

theorem s798 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s799 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s797 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s798 s799

theorem s801 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s802 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s800 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s801 s802

theorem s796 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s797 s800

theorem s788 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s789 s796

theorem s806 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s807 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s805 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s806 s807

theorem s809 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s810 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s808 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s809 s810

theorem s804 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s805 s808

theorem s813 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s814 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s812 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s813 s814

theorem s816 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s817 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s815 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true,true,false] :=
  chip_split (by decide +kernel) s816 s817

theorem s811 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s812 s815

theorem s803 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s804 s811

theorem s787 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false] :=
  chip_split (by decide +kernel) s788 s803

theorem s822 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s823 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s821 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s822 s823

theorem s825 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s826 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s824 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s825 s826

theorem s820 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s821 s824

theorem s829 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s830 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s828 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s829 s830

theorem s832 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s833 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s831 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true,false,true] :=
  chip_split (by decide +kernel) s832 s833

theorem s827 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s828 s831

theorem s819 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s820 s827

theorem s837 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s838 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s836 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,false,true,true] :=
  chip_split (by decide +kernel) s837 s838

theorem s839 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s835 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [false,true,true] :=
  chip_split (by decide +kernel) s836 s839

theorem s840 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s834 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true,true] :=
  chip_split (by decide +kernel) s835 s840

theorem s818 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [true] :=
  chip_split (by decide +kernel) s819 s834

theorem s786 : Chip ⟨false,1,0,1⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s787 s818

theorem s841 : Chip ⟨false,1,0,1⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s847 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s848 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s846 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s847 s848

theorem s850 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s851 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s849 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s850 s851

theorem s845 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s846 s849

theorem s854 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s855 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s853 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s854 s855

theorem s857 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s858 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s856 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s857 s858

theorem s852 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s853 s856

theorem s844 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s845 s852

theorem s862 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s863 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s861 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s862 s863

theorem s865 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s866 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s864 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s865 s866

theorem s860 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s861 s864

theorem s869 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s870 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s868 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s869 s870

theorem s872 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s873 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s871 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true,true,false] :=
  chip_split (by decide +kernel) s872 s873

theorem s867 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s868 s871

theorem s859 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s860 s867

theorem s843 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s844 s859

theorem s878 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s879 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s877 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s878 s879

theorem s881 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s882 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s880 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s881 s882

theorem s876 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s877 s880

theorem s885 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s886 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s884 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s885 s886

theorem s888 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s889 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s887 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true,false,true] :=
  chip_split (by decide +kernel) s888 s889

theorem s883 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s884 s887

theorem s875 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s876 s883

theorem s893 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s894 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,false,true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s892 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,false,true,true] :=
  chip_split (by decide +kernel) s893 s894

theorem s895 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s891 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [false,true,true] :=
  chip_split (by decide +kernel) s892 s895

theorem s896 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s890 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true,true] :=
  chip_split (by decide +kernel) s891 s896

theorem s874 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s875 s890

theorem s842 : Chip ⟨false,1,0,1⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s843 s874

theorem s897 : Chip ⟨false,1,0,1⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s785 : Ticket.Board ⟨false,1,0,1⟩ 2 2 :=
  board_join (by decide +kernel) s786 s841 s842 s897

theorem s4647 : Column false 2 1 457 475 :=
  table_pass (by decide +kernel)

theorem s13003 : Column true 1 0 139 141 :=
  table_pass (by decide +kernel)

theorem s11878 : Chip ⟨true,1,0,10⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11879 : Chip ⟨true,1,0,10⟩ 1 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11880 : Chip ⟨true,1,0,10⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11881 : Chip ⟨true,1,0,10⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11877 : Ticket.Board ⟨true,1,0,10⟩ 1 0 :=
  board_join (by decide +kernel) s11878 s11879 s11880 s11881

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17787 : Column true 10 3 17 19 :=
  table_pass (by decide +kernel)

theorem s17840 : Column true 10 4 21 23 :=
  table_pass (by decide +kernel)

theorem s18350 : Column true 13 3 98 115 :=
  table_pass (by decide +kernel)

theorem s16102 : Column true 5 1 256 268 :=
  table_pass (by decide +kernel)

theorem s12468 : Chip ⟨true,1,0,34⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12469 : Chip ⟨true,1,0,34⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12470 : Chip ⟨true,1,0,34⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12471 : Chip ⟨true,1,0,34⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12467 : Ticket.Board ⟨true,1,0,34⟩ 0 2 :=
  board_join (by decide +kernel) s12468 s12469 s12470 s12471

theorem s17224 : Column true 8 1 133 153 :=
  table_pass (by decide +kernel)

theorem s13141 : Column true 1 0 377 381 :=
  table_pass (by decide +kernel)

theorem s18102 : Column true 11 4 22 23 :=
  table_pass (by decide +kernel)

theorem s14567 : Column true 2 1 135 139 :=
  table_pass (by decide +kernel)

theorem s17160 : Column true 7 3 148 158 :=
  table_pass (by decide +kernel)

theorem s13185 : Column true 1 0 553 557 :=
  table_pass (by decide +kernel)

theorem s13110 : Column true 1 0 302 305 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15067 : Ticket.Board ⟨true,3,1,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19119 : Column true 21 5 58 66 :=
  table_pass (by decide +kernel)

theorem s15659 : Column true 4 1 45 47 :=
  table_pass (by decide +kernel)

theorem s16522 : Ticket.Board ⟨true,6,2,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13074 : Column true 1 0 226 227 :=
  table_pass (by decide +kernel)

theorem s19277 : Column true 23 10 33 39 :=
  table_pass (by decide +kernel)

theorem s15716 : Ticket.Board ⟨true,5,0,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s19065 : Column true 20 7 45 61 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19454 : Column true 27 11 27 32 :=
  table_pass (by decide +kernel)

theorem s18024 : Column true 11 2 91 99 :=
  table_pass (by decide +kernel)

theorem s14703 : Column true 3 0 41 46 :=
  table_pass (by decide +kernel)

theorem s17293 : Column true 8 3 121 133 :=
  table_pass (by decide +kernel)

theorem s19292 : Column true 24 1 31 39 :=
  table_pass (by decide +kernel)

theorem s19439 : Column true 27 7 32 38 :=
  table_pass (by decide +kernel)

theorem s17007 : Column true 7 2 65 67 :=
  table_pass (by decide +kernel)

theorem s18105 : Column true 11 4 27 30 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18391 : Column true 13 5 23 24 :=
  table_pass (by decide +kernel)

theorem s18511 : Column true 14 4 49 57 :=
  table_pass (by decide +kernel)

theorem s16317 : Column true 5 2 59 63 :=
  table_pass (by decide +kernel)

theorem s17210 : Column true 8 1 39 45 :=
  table_pass (by decide +kernel)

theorem s5718 : Column false 4 1 305 325 :=
  table_pass (by decide +kernel)

theorem s13131 : Column true 1 0 353 355 :=
  table_pass (by decide +kernel)

theorem s3314 : Column false 1 0 530 535 :=
  table_pass (by decide +kernel)

theorem s16373 : Column true 6 0 13 17 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17288 : Column true 8 3 71 79 :=
  table_pass (by decide +kernel)

theorem s17891 : Column true 10 5 57 69 :=
  table_pass (by decide +kernel)

theorem s12565 : Ticket.Board ⟨true,1,0,46⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16626 : Column true 6 2 47 49 :=
  table_pass (by decide +kernel)

theorem s18783 : Column true 17 2 42 46 :=
  table_pass (by decide +kernel)

theorem s2524 : Chip ⟨false,1,0,29⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2525 : Chip ⟨false,1,0,29⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2526 : Chip ⟨false,1,0,29⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2527 : Chip ⟨false,1,0,29⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2523 : Ticket.Board ⟨false,1,0,29⟩ 0 2 :=
  board_join (by decide +kernel) s2524 s2525 s2526 s2527

theorem s7519 : Column false 9 2 162 171 :=
  table_pass (by decide +kernel)

theorem s2619 : Chip ⟨false,1,0,34⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2620 : Chip ⟨false,1,0,34⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2621 : Chip ⟨false,1,0,34⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2622 : Chip ⟨false,1,0,34⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2618 : Ticket.Board ⟨false,1,0,34⟩ 2 2 :=
  board_join (by decide +kernel) s2619 s2620 s2621 s2622

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6523 : Column false 6 1 179 191 :=
  table_pass (by decide +kernel)

theorem s6678 : Column false 6 2 203 219 :=
  table_pass (by decide +kernel)

theorem s9395 : Column false 27 5 44 53 :=
  table_pass (by decide +kernel)

theorem s19356 : Column true 25 9 25 31 :=
  table_pass (by decide +kernel)

theorem s2569 : Chip ⟨false,1,0,31⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2570 : Chip ⟨false,1,0,31⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2571 : Chip ⟨false,1,0,31⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2572 : Chip ⟨false,1,0,31⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2568 : Ticket.Board ⟨false,1,0,31⟩ 2 1 :=
  board_join (by decide +kernel) s2569 s2570 s2571 s2572

theorem s9329 : Column false 25 11 47 56 :=
  table_pass (by decide +kernel)

theorem s16995 : Column true 7 2 38 39 :=
  table_pass (by decide +kernel)

theorem s16174 : Ticket.Board ⟨true,5,2,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8432 : Column false 14 0 55 67 :=
  table_pass (by decide +kernel)

theorem s18256 : Column true 12 5 49 53 :=
  table_pass (by decide +kernel)

theorem s6111 : Column false 5 1 223 232 :=
  table_pass (by decide +kernel)

theorem s9337 : Column false 26 0 26 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5398 : Column false 3 1 77 78 :=
  table_pass (by decide +kernel)

theorem s9137 : Column false 22 2 45 59 :=
  table_pass (by decide +kernel)

theorem s19536 : Column true 29 14 54 60 :=
  table_pass (by decide +kernel)

theorem s9547 : Column false 31 9 31 40 :=
  table_pass (by decide +kernel)

theorem s6098 : Column false 5 1 136 140 :=
  table_pass (by decide +kernel)

theorem s9500 : Column false 30 1 41 52 :=
  table_pass (by decide +kernel)

theorem s18632 : Column true 15 4 19 21 :=
  table_pass (by decide +kernel)

theorem s19605 : Column true 32 1 32 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5708 : Column false 4 1 163 173 :=
  table_pass (by decide +kernel)

theorem s18456 : Column true 14 0 31 37 :=
  table_pass (by decide +kernel)

theorem s4597 : Column false 2 1 111 115 :=
  table_pass (by decide +kernel)

theorem s9082 : Column false 21 5 44 51 :=
  table_pass (by decide +kernel)

theorem s8996 : Column false 19 9 26 29 :=
  table_pass (by decide +kernel)

theorem s8295 : Column false 13 3 32 35 :=
  table_pass (by decide +kernel)

theorem s15411 : Column true 3 1 129 130 :=
  table_pass (by decide +kernel)

theorem s3269 : Column false 1 0 365 367 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4426 : Ticket.Board ⟨false,2,1,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17281 : Column true 8 3 43 47 :=
  table_pass (by decide +kernel)

theorem s17761 : Column true 10 2 39 41 :=
  table_pass (by decide +kernel)

theorem s9262 : Column false 24 5 24 33 :=
  table_pass (by decide +kernel)

theorem s8451 : Column false 14 2 19 21 :=
  table_pass (by decide +kernel)

theorem s7883 : Column false 10 5 23 29 :=
  table_pass (by decide +kernel)

theorem s5446 : Column false 3 1 154 157 :=
  table_pass (by decide +kernel)

theorem s6769 : Column false 7 0 34 37 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5028 : Ticket.Board ⟨false,3,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2703 : Ticket.Board ⟨false,1,0,46⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7988 : Column false 11 2 34 37 :=
  table_pass (by decide +kernel)

theorem s8757 : Column false 17 3 34 40 :=
  table_pass (by decide +kernel)

theorem s6184 : Ticket.Board ⟨false,5,2,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12624 : Ticket.Board ⟨true,1,0,59⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6057 : Column false 5 1 32 36 :=
  table_pass (by decide +kernel)

theorem s16069 : Column true 5 1 75 76 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15409 : Column true 3 1 126 128 :=
  table_pass (by decide +kernel)

theorem s16700 : Ticket.Board ⟨true,7,0,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5854 : Column false 5 0 94 101 :=
  table_pass (by decide +kernel)

theorem s15418 : Column true 3 1 138 140 :=
  table_pass (by decide +kernel)

theorem s3238 : Column false 1 0 293 295 :=
  table_pass (by decide +kernel)

theorem s15722 : Ticket.Board ⟨true,5,0,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4671 : Ticket.Board ⟨false,3,0,5⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13724 : Ticket.Board ⟨true,2,0,37⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7714 : Column false 10 1 41 45 :=
  table_pass (by decide +kernel)

theorem s16792 : Ticket.Board ⟨true,7,1,8⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7157 : Column false 7 3 53 56 :=
  table_pass (by decide +kernel)

theorem s8877 : Column false 18 5 79 87 :=
  table_pass (by decide +kernel)

theorem s14346 : Ticket.Board ⟨true,2,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5691 : Column false 4 1 77 81 :=
  table_pass (by decide +kernel)

theorem s5118 : Ticket.Board ⟨false,3,1,18⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16429 : Ticket.Board ⟨true,6,1,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3804 : Ticket.Board ⟨false,2,0,31⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2731 : Ticket.Board ⟨false,1,0,55⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7386 : Column false 9 1 43 44 :=
  table_pass (by decide +kernel)

theorem s12747 : Ticket.Board ⟨true,1,0,83⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2756 : Ticket.Board ⟨false,1,0,59⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14454 : Ticket.Board ⟨true,2,1,43⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13057 : Column true 1 0 201 202 :=
  table_pass (by decide +kernel)

theorem s8726 : Column false 17 1 24 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12778 : Ticket.Board ⟨true,1,0,89⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2387 : Ticket.Board ⟨false,1,0,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8242 : Column false 13 1 32 35 :=
  table_pass (by decide +kernel)

theorem s13618 : Ticket.Board ⟨true,2,0,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15770 : Ticket.Board ⟨true,5,0,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17637 : Ticket.Board ⟨true,10,0,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17088 : Ticket.Board ⟨true,7,3,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7161 : Column false 7 3 64 65 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14669 : Ticket.Board ⟨true,3,0,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19518 : Column true 29 9 52 56 :=
  table_pass (by decide +kernel)

theorem s15212 : Ticket.Board ⟨true,3,1,34⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5147 : Ticket.Board ⟨false,3,1,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2900 : Ticket.Board ⟨false,1,0,86⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4492 : Ticket.Board ⟨false,2,1,39⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17313 : Ticket.Board ⟨true,9,1,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13817 : Ticket.Board ⟨true,2,0,65⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17416 : Ticket.Board ⟨true,9,2,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s13812 : Ticket.Board ⟨true,2,0,65⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12999 : Ticket.Board ⟨true,1,0,134⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4503 : Ticket.Board ⟨false,2,1,43⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3978 : Column false 2 0 129 131 :=
  table_pass (by decide +kernel)

theorem s17960 : Ticket.Board ⟨true,11,1,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16277 : Ticket.Board ⟨true,5,2,30⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16587 : Ticket.Board ⟨true,6,2,23⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15648 : Ticket.Board ⟨true,4,1,33⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12989 : Ticket.Board ⟨true,1,0,133⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14522 : Ticket.Board ⟨true,2,1,67⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15881 : Ticket.Board ⟨true,5,1,6⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6829 : Ticket.Board ⟨false,7,1,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6920 : Ticket.Board ⟨false,7,2,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7789 : Ticket.Board ⟨false,10,3,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16718 : Ticket.Board ⟨true,7,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6957 : Ticket.Board ⟨false,7,2,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19745 : Column true 38 9 38 43 :=
  table_pass (by decide +kernel)

theorem s7564 : Ticket.Board ⟨false,9,4,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3004 : Ticket.Board ⟨false,1,0,107⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8091 : Ticket.Board ⟨false,11,5,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5635 : Ticket.Board ⟨false,4,1,27⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3099 : Ticket.Board ⟨false,1,0,130⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17194 : Ticket.Board ⟨true,8,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16281 : Ticket.Board ⟨true,5,2,31⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3067 : Ticket.Board ⟨false,1,0,119⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15094 : Ticket.Board ⟨true,3,1,18⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7357 : Ticket.Board ⟨false,9,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5986 : Ticket.Board ⟨false,5,1,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15355 : Ticket.Board ⟨true,3,1,57⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8060 : Ticket.Board ⟨false,11,4,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17172 : Ticket.Board ⟨true,8,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6615 : Ticket.Board ⟨false,6,2,25⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16285 : Ticket.Board ⟨true,5,2,31⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6598 : Ticket.Board ⟨false,6,2,23⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7140 : Ticket.Board ⟨false,7,3,25⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17453 : Ticket.Board ⟨true,9,2,18⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18960 : Column true 19 1 78 81 :=
  table_pass (by decide +kernel)

theorem s19860 : Column true 43 20 43 46 :=
  table_pass (by decide +kernel)

theorem s12567 : Ticket.Board ⟨true,1,0,46⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16739 : Ticket.Board ⟨true,7,0,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5305 : Ticket.Board ⟨false,3,1,45⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14675 : Ticket.Board ⟨true,3,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7437 : Ticket.Board ⟨false,9,2,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9734 : Column false 39 18 39 48 :=
  table_pass (by decide +kernel)

theorem s9191 : Column false 23 1 66 67 :=
  table_pass (by decide +kernel)

theorem s7690 : Ticket.Board ⟨false,10,1,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12643 : Ticket.Board ⟨true,1,0,62⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6124 : Ticket.Board ⟨false,5,2,5⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12418 : Ticket.Board ⟨true,1,0,30⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2734 : Ticket.Board ⟨false,1,0,55⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7082 : Ticket.Board ⟨false,7,3,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5728 : Ticket.Board ⟨false,5,0,6⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15967 : Ticket.Board ⟨true,5,1,18⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6722 : Ticket.Board ⟨false,7,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5781 : Ticket.Board ⟨false,5,0,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3776 : Ticket.Board ⟨false,2,0,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13008 : Ticket.Board ⟨true,1,0,142⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3918 : Ticket.Board ⟨false,2,0,65⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2665 : Column false 1 0 40 41 :=
  table_pass (by decide +kernel)

theorem s5122 : Column false 3 1 19 20 :=
  table_pass (by decide +kernel)

theorem s6827 : Column false 7 1 13 14 :=
  table_pass (by decide +kernel)

theorem s9023 : Column false 20 6 20 79 :=
  table_pass (by decide +kernel)

theorem s9744 : Column false 40 8 40 40 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9823 : Column false 44 1 44 35 :=
  table_pass (by decide +kernel)

theorem s12691 : Column true 1 0 72 73 :=
  table_pass (by decide +kernel)

theorem s15194 : Column true 3 1 31 32 :=
  table_pass (by decide +kernel)

theorem s17028 : Column true 7 3 7 8 :=
  table_pass (by decide +kernel)

theorem s19074 : Column true 20 10 20 82 :=
  table_pass (by decide +kernel)

theorem s19786 : Column true 40 10 40 41 :=
  table_pass (by decide +kernel)

theorem s19865 : Column true 44 3 44 36 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
