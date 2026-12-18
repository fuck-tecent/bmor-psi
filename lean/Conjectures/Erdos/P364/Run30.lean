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
theorem s10906 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10907 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10905 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s10906 s10907

theorem s10909 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10910 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10908 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s10909 s10910

theorem s10904 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s10905 s10908

theorem s10913 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10914 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10912 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s10913 s10914

theorem s10915 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10911 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s10912 s10915

theorem s10903 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [false] :=
  chip_split (by decide +kernel) s10904 s10911

theorem s10919 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10920 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10918 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s10919 s10920

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10921 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10917 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s10918 s10921

theorem s10922 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10916 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [true] :=
  chip_split (by decide +kernel) s10917 s10922

theorem s10902 : Chip ⟨true,1,0,2⟩ 1 0 1 2 [] :=
  chip_split (by decide +kernel) s10903 s10916

theorem s10927 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10928 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10926 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s10927 s10928

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10930 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10931 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10929 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s10930 s10931

theorem s10925 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s10926 s10929

theorem s10934 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10935 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10933 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s10934 s10935

theorem s10936 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10932 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s10933 s10936

theorem s10924 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [false] :=
  chip_split (by decide +kernel) s10925 s10932

theorem s10940 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10941 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10939 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s10940 s10941

theorem s10942 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10938 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s10939 s10942

theorem s10943 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10937 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [true] :=
  chip_split (by decide +kernel) s10938 s10943

theorem s10923 : Chip ⟨true,1,0,2⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s10924 s10937

theorem s10944 : Chip ⟨true,1,0,2⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s10945 : Chip ⟨true,1,0,2⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s10901 : Ticket.Board ⟨true,1,0,2⟩ 1 0 :=
  board_join (by decide +kernel) s10902 s10923 s10944 s10945

theorem s11893 : Chip ⟨true,1,0,10⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11896 : Chip ⟨true,1,0,10⟩ 2 0 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11897 : Chip ⟨true,1,0,10⟩ 2 0 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11895 : Chip ⟨true,1,0,10⟩ 2 0 1 1 [false] :=
  chip_split (by decide +kernel) s11896 s11897

theorem s11899 : Chip ⟨true,1,0,10⟩ 2 0 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11900 : Chip ⟨true,1,0,10⟩ 2 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11898 : Chip ⟨true,1,0,10⟩ 2 0 1 1 [true] :=
  chip_split (by decide +kernel) s11899 s11900

theorem s11894 : Chip ⟨true,1,0,10⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s11895 s11898

theorem s11903 : Chip ⟨true,1,0,10⟩ 2 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11904 : Chip ⟨true,1,0,10⟩ 2 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11902 : Chip ⟨true,1,0,10⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s11903 s11904

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11906 : Chip ⟨true,1,0,10⟩ 2 0 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11907 : Chip ⟨true,1,0,10⟩ 2 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11905 : Chip ⟨true,1,0,10⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s11906 s11907

theorem s11901 : Chip ⟨true,1,0,10⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s11902 s11905

theorem s11908 : Chip ⟨true,1,0,10⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11892 : Ticket.Board ⟨true,1,0,10⟩ 2 0 :=
  board_join (by decide +kernel) s11893 s11894 s11901 s11908

theorem s11547 : Chip ⟨true,1,0,5⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11549 : Chip ⟨true,1,0,5⟩ 1 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11550 : Chip ⟨true,1,0,5⟩ 1 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11548 : Chip ⟨true,1,0,5⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s11549 s11550

theorem s11552 : Chip ⟨true,1,0,5⟩ 1 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11553 : Chip ⟨true,1,0,5⟩ 1 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11551 : Chip ⟨true,1,0,5⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s11552 s11553

theorem s11554 : Chip ⟨true,1,0,5⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11546 : Ticket.Board ⟨true,1,0,5⟩ 1 0 :=
  board_join (by decide +kernel) s11547 s11548 s11551 s11554

theorem s4894 : Chip ⟨false,3,1,5⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4895 : Chip ⟨false,3,1,5⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4893 : Chip ⟨false,3,1,5⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s4894 s4895

theorem s4897 : Chip ⟨false,3,1,5⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4898 : Chip ⟨false,3,1,5⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4896 : Chip ⟨false,3,1,5⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s4897 s4898

theorem s4899 : Chip ⟨false,3,1,5⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4900 : Chip ⟨false,3,1,5⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4892 : Ticket.Board ⟨false,3,1,5⟩ 2 0 :=
  board_join (by decide +kernel) s4893 s4896 s4899 s4900

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4823 : Chip ⟨false,3,1,4⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4825 : Chip ⟨false,3,1,4⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4826 : Chip ⟨false,3,1,4⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4824 : Chip ⟨false,3,1,4⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s4825 s4826

theorem s4828 : Chip ⟨false,3,1,4⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4829 : Chip ⟨false,3,1,4⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4827 : Chip ⟨false,3,1,4⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s4828 s4829

theorem s4830 : Chip ⟨false,3,1,4⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4822 : Ticket.Board ⟨false,3,1,4⟩ 2 0 :=
  board_join (by decide +kernel) s4823 s4824 s4827 s4830

theorem s15531 : Chip ⟨true,4,1,5⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s15532 : Chip ⟨true,4,1,5⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s15530 : Chip ⟨true,4,1,5⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s15531 s15532

theorem s15533 : Chip ⟨true,4,1,5⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15535 : Chip ⟨true,4,1,5⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s15536 : Chip ⟨true,4,1,5⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s15534 : Chip ⟨true,4,1,5⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s15535 s15536

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15537 : Chip ⟨true,4,1,5⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15529 : Ticket.Board ⟨true,4,1,5⟩ 2 0 :=
  board_join (by decide +kernel) s15530 s15533 s15534 s15537

theorem s3386 : Column false 1 0 1157 1171 :=
  table_pass (by decide +kernel)

theorem s4659 : Column false 2 1 699 727 :=
  table_pass (by decide +kernel)

theorem s13600 : Chip ⟨true,2,0,13⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13601 : Chip ⟨true,2,0,13⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13602 : Chip ⟨true,2,0,13⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13603 : Chip ⟨true,2,0,13⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13599 : Ticket.Board ⟨true,2,0,13⟩ 2 1 :=
  board_join (by decide +kernel) s13600 s13601 s13602 s13603

theorem s13865 : Column true 2 0 78 83 :=
  table_pass (by decide +kernel)

theorem s1910 : Chip ⟨false,1,0,7⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1912 : Chip ⟨false,1,0,7⟩ 1 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1913 : Chip ⟨false,1,0,7⟩ 1 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1911 : Chip ⟨false,1,0,7⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s1912 s1913

theorem s1915 : Chip ⟨false,1,0,7⟩ 1 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1916 : Chip ⟨false,1,0,7⟩ 1 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1914 : Chip ⟨false,1,0,7⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s1915 s1916

theorem s1917 : Chip ⟨false,1,0,7⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1909 : Ticket.Board ⟨false,1,0,7⟩ 1 2 :=
  board_join (by decide +kernel) s1910 s1911 s1914 s1917

theorem s15365 : Column true 3 1 61 62 :=
  table_pass (by decide +kernel)

theorem s3627 : Chip ⟨false,2,0,11⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3628 : Chip ⟨false,2,0,11⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3630 : Chip ⟨false,2,0,11⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3631 : Chip ⟨false,2,0,11⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3629 : Chip ⟨false,2,0,11⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s3630 s3631

theorem s3632 : Chip ⟨false,2,0,11⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3626 : Ticket.Board ⟨false,2,0,11⟩ 0 0 :=
  board_join (by decide +kernel) s3627 s3628 s3629 s3632

theorem s4642 : Column false 2 1 381 393 :=
  table_pass (by decide +kernel)

theorem s14350 : Chip ⟨true,2,1,15⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14351 : Chip ⟨true,2,1,15⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14352 : Chip ⟨true,2,1,15⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14353 : Chip ⟨true,2,1,15⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14349 : Ticket.Board ⟨true,2,1,15⟩ 2 0 :=
  board_join (by decide +kernel) s14350 s14351 s14352 s14353

theorem s17939 : Column true 11 0 106 119 :=
  table_pass (by decide +kernel)

theorem s18830 : Column true 17 5 72 88 :=
  table_pass (by decide +kernel)

theorem s18998 : Column true 19 5 60 74 :=
  table_pass (by decide +kernel)

theorem s19558 : Column true 30 11 41 55 :=
  table_pass (by decide +kernel)

theorem s3333 : Column false 1 0 643 649 :=
  table_pass (by decide +kernel)

theorem s5515 : Chip ⟨false,4,1,5⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5516 : Chip ⟨false,4,1,5⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5517 : Chip ⟨false,4,1,5⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5518 : Chip ⟨false,4,1,5⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5514 : Ticket.Board ⟨false,4,1,5⟩ 0 1 :=
  board_join (by decide +kernel) s5515 s5516 s5517 s5518

theorem s19465 : Column true 27 13 49 57 :=
  table_pass (by decide +kernel)

theorem s13188 : Column true 1 0 566 571 :=
  table_pass (by decide +kernel)

theorem s13919 : Column true 2 0 239 247 :=
  table_pass (by decide +kernel)

theorem s16527 : Ticket.Board ⟨true,6,2,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18304 : Column true 13 1 75 86 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19406 : Column true 26 11 26 35 :=
  table_pass (by decide +kernel)

theorem s17367 : Column true 9 1 90 96 :=
  table_pass (by decide +kernel)

theorem s19430 : Column true 27 4 45 53 :=
  table_pass (by decide +kernel)

theorem s19244 : Column true 23 5 23 30 :=
  table_pass (by decide +kernel)

theorem s17676 : Column true 10 0 91 107 :=
  table_pass (by decide +kernel)

theorem s16080 : Column true 5 1 102 107 :=
  table_pass (by decide +kernel)

theorem s18890 : Column true 18 2 39 45 :=
  table_pass (by decide +kernel)

theorem s18280 : Column true 13 0 53 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18323 : Column true 13 2 57 63 :=
  table_pass (by decide +kernel)

theorem s18312 : Column true 13 2 18 21 :=
  table_pass (by decide +kernel)

theorem s19654 : Column true 33 16 39 46 :=
  table_pass (by decide +kernel)

theorem s19475 : Column true 28 5 41 56 :=
  table_pass (by decide +kernel)

theorem s18684 : Column true 15 7 21 22 :=
  table_pass (by decide +kernel)

theorem s16092 : Column true 5 1 167 174 :=
  table_pass (by decide +kernel)

theorem s17793 : Column true 10 3 31 35 :=
  table_pass (by decide +kernel)

theorem s17147 : Column true 7 3 70 74 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16342 : Column true 5 2 139 145 :=
  table_pass (by decide +kernel)

theorem s19233 : Column true 23 3 23 28 :=
  table_pass (by decide +kernel)

theorem s13142 : Column true 1 0 381 383 :=
  table_pass (by decide +kernel)

theorem s18278 : Column true 13 0 41 46 :=
  table_pass (by decide +kernel)

theorem s3318 : Column false 1 0 553 557 :=
  table_pass (by decide +kernel)

theorem s6527 : Column false 6 1 233 253 :=
  table_pass (by decide +kernel)

theorem s18767 : Column true 17 1 31 36 :=
  table_pass (by decide +kernel)

theorem s18119 : Column true 11 4 87 94 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13083 : Column true 1 0 239 241 :=
  table_pass (by decide +kernel)

theorem s8949 : Column false 19 4 58 69 :=
  table_pass (by decide +kernel)

theorem s13680 : Ticket.Board ⟨true,2,0,23⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13136 : Column true 1 0 365 367 :=
  table_pass (by decide +kernel)

theorem s15466 : Column true 3 1 289 294 :=
  table_pass (by decide +kernel)

theorem s18465 : Column true 14 1 19 21 :=
  table_pass (by decide +kernel)

theorem s9434 : Column false 28 5 28 41 :=
  table_pass (by decide +kernel)

theorem s8777 : Column false 17 4 67 79 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4588 : Column false 2 1 91 93 :=
  table_pass (by decide +kernel)

theorem s9449 : Column false 28 13 39 53 :=
  table_pass (by decide +kernel)

theorem s18510 : Column true 14 4 43 49 :=
  table_pass (by decide +kernel)

theorem s18677 : Column true 15 6 59 82 :=
  table_pass (by decide +kernel)

theorem s18601 : Column true 15 2 19 21 :=
  table_pass (by decide +kernel)

theorem s16875 : Column true 7 1 36 37 :=
  table_pass (by decide +kernel)

theorem s6679 : Column false 6 2 219 231 :=
  table_pass (by decide +kernel)

theorem s6103 : Column false 5 1 163 171 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18803 : Column true 17 4 18 19 :=
  table_pass (by decide +kernel)

theorem s8803 : Column false 17 6 53 62 :=
  table_pass (by decide +kernel)

theorem s3307 : Column false 1 0 502 505 :=
  table_pass (by decide +kernel)

theorem s8661 : Column false 15 7 56 61 :=
  table_pass (by decide +kernel)

theorem s9423 : Column false 27 13 37 42 :=
  table_pass (by decide +kernel)

theorem s5861 : Column false 5 0 143 154 :=
  table_pass (by decide +kernel)

theorem s9295 : Column false 25 3 25 32 :=
  table_pass (by decide +kernel)

theorem s9194 : Column false 23 2 42 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9179 : Column false 22 11 29 41 :=
  table_pass (by decide +kernel)

theorem s9044 : Column false 21 1 30 35 :=
  table_pass (by decide +kernel)

theorem s7030 : Column false 7 2 95 101 :=
  table_pass (by decide +kernel)

theorem s6085 : Column false 5 1 88 91 :=
  table_pass (by decide +kernel)

theorem s18086 : Column true 11 4 11 13 :=
  table_pass (by decide +kernel)

theorem s13133 : Column true 1 0 358 359 :=
  table_pass (by decide +kernel)

theorem s8908 : Column false 19 0 34 41 :=
  table_pass (by decide +kernel)

theorem s5402 : Column false 3 1 85 86 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6378 : Column false 6 0 29 37 :=
  table_pass (by decide +kernel)

theorem s18962 : Column true 19 2 23 27 :=
  table_pass (by decide +kernel)

theorem s14405 : Ticket.Board ⟨true,2,1,27⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3979 : Column false 2 0 131 133 :=
  table_pass (by decide +kernel)

theorem s8684 : Column false 16 3 29 33 :=
  table_pass (by decide +kernel)

theorem s7884 : Column false 10 5 29 33 :=
  table_pass (by decide +kernel)

theorem s8082 : Column false 11 4 66 70 :=
  table_pass (by decide +kernel)

theorem s6532 : Ticket.Board ⟨false,6,2,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3230 : Column false 1 0 274 277 :=
  table_pass (by decide +kernel)

theorem s8516 : Column false 14 6 47 55 :=
  table_pass (by decide +kernel)

theorem s9310 : Column false 25 7 25 30 :=
  table_pass (by decide +kernel)

theorem s6168 : Ticket.Board ⟨false,5,2,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17351 : Column true 9 1 43 44 :=
  table_pass (by decide +kernel)

theorem s4439 : Ticket.Board ⟨false,2,1,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3986 : Column false 2 0 151 155 :=
  table_pass (by decide +kernel)

theorem s7165 : Column false 7 3 74 77 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6072 : Column false 5 1 63 64 :=
  table_pass (by decide +kernel)

theorem s16495 : Column true 6 1 67 69 :=
  table_pass (by decide +kernel)

theorem s2688 : Ticket.Board ⟨false,1,0,43⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16639 : Column true 6 2 77 79 :=
  table_pass (by decide +kernel)

theorem s15415 : Column true 3 1 134 136 :=
  table_pass (by decide +kernel)

theorem s8799 : Column false 17 6 34 37 :=
  table_pass (by decide +kernel)

theorem s19597 : Column true 31 13 50 55 :=
  table_pass (by decide +kernel)

theorem s7158 : Column false 7 3 56 58 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18639 : Column true 15 4 29 30 :=
  table_pass (by decide +kernel)

theorem s15593 : Ticket.Board ⟨true,4,1,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7047 : Ticket.Board ⟨false,7,3,8⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18438 : Column true 13 6 37 38 :=
  table_pass (by decide +kernel)

theorem s4614 : Column false 2 1 169 171 :=
  table_pass (by decide +kernel)

theorem s3262 : Column false 1 0 347 349 :=
  table_pass (by decide +kernel)

theorem s13868 : Column true 2 0 87 89 :=
  table_pass (by decide +kernel)

theorem s7852 : Column false 10 4 39 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12766 : Ticket.Board ⟨true,1,0,86⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12719 : Ticket.Board ⟨true,1,0,77⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17386 : Ticket.Board ⟨true,9,2,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15176 : Ticket.Board ⟨true,3,1,29⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s9680 : Column false 37 4 37 42 :=
  table_pass (by decide +kernel)

theorem s16820 : Ticket.Board ⟨true,7,1,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7800 : Column false 10 3 41 43 :=
  table_pass (by decide +kernel)

theorem s5943 : Ticket.Board ⟨false,5,1,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5431 : Column false 3 1 128 129 :=
  table_pass (by decide +kernel)

theorem s6402 : Ticket.Board ⟨false,6,1,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s9456 : Column false 29 1 48 53 :=
  table_pass (by decide +kernel)

theorem s8591 : Column false 15 3 92 103 :=
  table_pass (by decide +kernel)

theorem s4478 : Ticket.Board ⟨false,2,1,33⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2382 : Ticket.Board ⟨false,1,0,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9231 : Column false 23 8 66 70 :=
  table_pass (by decide +kernel)

theorem s17548 : Ticket.Board ⟨true,9,4,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6269 : Column false 5 2 28 30 :=
  table_pass (by decide +kernel)

theorem s14488 : Ticket.Board ⟨true,2,1,51⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16944 : Ticket.Board ⟨true,7,2,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12924 : Ticket.Board ⟨true,1,0,118⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15766 : Ticket.Board ⟨true,5,0,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12865 : Ticket.Board ⟨true,1,0,107⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5127 : Ticket.Board ⟨false,3,1,20⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6726 : Ticket.Board ⟨false,7,0,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17777 : Ticket.Board ⟨true,10,3,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14661 : Ticket.Board ⟨true,3,0,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7426 : Ticket.Board ⟨false,9,2,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6941 : Ticket.Board ⟨false,7,2,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14393 : Ticket.Board ⟨true,2,1,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4509 : Ticket.Board ⟨false,2,1,43⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7937 : Column false 11 1 14 18 :=
  table_pass (by decide +kernel)

theorem s5155 : Ticket.Board ⟨false,3,1,24⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15318 : Ticket.Board ⟨true,3,1,49⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17101 : Ticket.Board ⟨true,7,3,20⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3720 : Ticket.Board ⟨false,2,0,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5624 : Ticket.Board ⟨false,4,1,23⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2949 : Ticket.Board ⟨false,1,0,95⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17636 : Ticket.Board ⟨true,10,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15348 : Ticket.Board ⟨true,3,1,53⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17457 : Ticket.Board ⟨true,9,2,18⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9751 : Column false 40 15 40 45 :=
  table_pass (by decide +kernel)

theorem s7105 : Ticket.Board ⟨false,7,3,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4415 : Ticket.Board ⟨false,2,1,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17829 : Ticket.Board ⟨true,10,4,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5246 : Ticket.Board ⟨false,3,1,36⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3014 : Ticket.Board ⟨false,1,0,109⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5287 : Ticket.Board ⟨false,3,1,41⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16589 : Ticket.Board ⟨true,6,2,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3914 : Ticket.Board ⟨false,2,0,65⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7727 : Ticket.Board ⟨false,10,2,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17431 : Ticket.Board ⟨true,9,2,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2662 : Ticket.Board ⟨false,1,0,39⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17519 : Ticket.Board ⟨true,9,4,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6586 : Ticket.Board ⟨false,6,2,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6188 : Ticket.Board ⟨false,5,2,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16817 : Ticket.Board ⟨true,7,1,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3778 : Ticket.Board ⟨false,2,0,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7112 : Ticket.Board ⟨false,7,3,20⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6053 : Ticket.Board ⟨false,5,1,31⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17571 : Ticket.Board ⟨true,9,4,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17903 : Ticket.Board ⟨true,11,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5312 : Ticket.Board ⟨false,3,1,46⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5349 : Ticket.Board ⟨false,3,1,50⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7123 : Ticket.Board ⟨false,7,3,22⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16275 : Ticket.Board ⟨true,5,2,30⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17657 : Ticket.Board ⟨true,10,0,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6262 : Ticket.Board ⟨false,5,2,27⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7835 : Ticket.Board ⟨false,10,4,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6611 : Ticket.Board ⟨false,6,2,25⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7223 : Ticket.Board ⟨false,8,1,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9749 : Column false 40 13 40 43 :=
  table_pass (by decide +kernel)

theorem s7294 : Ticket.Board ⟨false,8,3,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3787 : Ticket.Board ⟨false,2,0,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12620 : Ticket.Board ⟨true,1,0,59⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6931 : Ticket.Board ⟨false,7,2,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4452 : Ticket.Board ⟨false,2,1,27⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16612 : Ticket.Board ⟨true,6,2,27⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6831 : Ticket.Board ⟨false,7,1,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6863 : Ticket.Board ⟨false,7,1,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2584 : Ticket.Board ⟨false,1,0,33⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17549 : Ticket.Board ⟨true,9,4,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12899 : Ticket.Board ⟨true,1,0,113⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2991 : Ticket.Board ⟨false,1,0,106⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13020 : Ticket.Board ⟨true,1,0,146⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3153 : Ticket.Board ⟨false,1,0,146⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3825 : Column false 2 0 36 37 :=
  table_pass (by decide +kernel)

theorem s5940 : Column false 5 1 9 12 :=
  table_pass (by decide +kernel)

theorem s7659 : Column false 10 0 12 13 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9570 : Column false 32 4 32 49 :=
  table_pass (by decide +kernel)

theorem s9783 : Column false 42 5 42 38 :=
  table_pass (by decide +kernel)

theorem s9851 : Column false 45 6 45 35 :=
  table_pass (by decide +kernel)

theorem s13810 : Column true 2 0 62 65 :=
  table_pass (by decide +kernel)

theorem s16027 : Column true 5 1 29 30 :=
  table_pass (by decide +kernel)

theorem s17742 : Column true 10 2 16 17 :=
  table_pass (by decide +kernel)

theorem s19612 : Column true 32 8 32 50 :=
  table_pass (by decide +kernel)

theorem s19825 : Column true 42 7 42 38 :=
  table_pass (by decide +kernel)

theorem s19893 : Column true 45 8 45 36 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
