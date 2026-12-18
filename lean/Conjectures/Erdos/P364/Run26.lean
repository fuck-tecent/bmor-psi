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
theorem s10861 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10862 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10860 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s10861 s10862

theorem s10864 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10865 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10863 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s10864 s10865

theorem s10859 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s10860 s10863

theorem s10868 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10869 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10867 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s10868 s10869

theorem s10870 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10866 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s10867 s10870

theorem s10858 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s10859 s10866

theorem s10874 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10875 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10873 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s10874 s10875

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10876 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10872 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s10873 s10876

theorem s10877 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10871 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [true] :=
  chip_split (by decide +kernel) s10872 s10877

theorem s10857 : Chip ⟨true,1,0,2⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s10858 s10871

theorem s10878 : Chip ⟨true,1,0,2⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s10883 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10884 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10882 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s10883 s10884

theorem s10886 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10887 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10885 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s10886 s10887

theorem s10881 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s10882 s10885

theorem s10890 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10891 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10889 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s10890 s10891

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10892 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10888 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s10889 s10892

theorem s10880 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [false] :=
  chip_split (by decide +kernel) s10881 s10888

theorem s10896 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10897 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10895 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s10896 s10897

theorem s10898 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10894 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s10895 s10898

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10899 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10893 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [true] :=
  chip_split (by decide +kernel) s10894 s10899

theorem s10879 : Chip ⟨true,1,0,2⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s10880 s10893

theorem s10900 : Chip ⟨true,1,0,2⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s10856 : Ticket.Board ⟨true,1,0,2⟩ 0 2 :=
  board_join (by decide +kernel) s10857 s10878 s10879 s10900

theorem s3549 : Chip ⟨false,2,0,5⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3552 : Chip ⟨false,2,0,5⟩ 2 2 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s3553 : Chip ⟨false,2,0,5⟩ 2 2 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3551 : Chip ⟨false,2,0,5⟩ 2 2 1 1 [false] :=
  chip_split (by decide +kernel) s3552 s3553

theorem s3555 : Chip ⟨false,2,0,5⟩ 2 2 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s3556 : Chip ⟨false,2,0,5⟩ 2 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s3554 : Chip ⟨false,2,0,5⟩ 2 2 1 1 [true] :=
  chip_split (by decide +kernel) s3555 s3556

theorem s3550 : Chip ⟨false,2,0,5⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s3551 s3554

theorem s3559 : Chip ⟨false,2,0,5⟩ 2 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s3560 : Chip ⟨false,2,0,5⟩ 2 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s3558 : Chip ⟨false,2,0,5⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s3559 s3560

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3562 : Chip ⟨false,2,0,5⟩ 2 2 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s3563 : Chip ⟨false,2,0,5⟩ 2 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s3561 : Chip ⟨false,2,0,5⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s3562 s3563

theorem s3557 : Chip ⟨false,2,0,5⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s3558 s3561

theorem s3564 : Chip ⟨false,2,0,5⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3548 : Ticket.Board ⟨false,2,0,5⟩ 2 2 :=
  board_join (by decide +kernel) s3549 s3550 s3557 s3564

theorem s13477 : Chip ⟨true,2,0,7⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13479 : Chip ⟨true,2,0,7⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13480 : Chip ⟨true,2,0,7⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13478 : Chip ⟨true,2,0,7⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s13479 s13480

theorem s13482 : Chip ⟨true,2,0,7⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13483 : Chip ⟨true,2,0,7⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13481 : Chip ⟨true,2,0,7⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s13482 s13483

theorem s13484 : Chip ⟨true,2,0,7⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13476 : Ticket.Board ⟨true,2,0,7⟩ 0 2 :=
  board_join (by decide +kernel) s13477 s13478 s13481 s13484

theorem s11759 : Chip ⟨true,1,0,7⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11761 : Chip ⟨true,1,0,7⟩ 1 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11762 : Chip ⟨true,1,0,7⟩ 1 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11760 : Chip ⟨true,1,0,7⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s11761 s11762

theorem s11764 : Chip ⟨true,1,0,7⟩ 1 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11765 : Chip ⟨true,1,0,7⟩ 1 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11763 : Chip ⟨true,1,0,7⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s11764 s11765

theorem s11766 : Chip ⟨true,1,0,7⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11758 : Ticket.Board ⟨true,1,0,7⟩ 1 0 :=
  board_join (by decide +kernel) s11759 s11760 s11763 s11766

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13245 : Column true 1 0 1051 1066 :=
  table_pass (by decide +kernel)

theorem s2205 : Chip ⟨false,1,0,14⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2206 : Chip ⟨false,1,0,14⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2204 : Chip ⟨false,1,0,14⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s2205 s2206

theorem s2207 : Chip ⟨false,1,0,14⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2209 : Chip ⟨false,1,0,14⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2210 : Chip ⟨false,1,0,14⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2208 : Chip ⟨false,1,0,14⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s2209 s2210

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2211 : Chip ⟨false,1,0,14⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2203 : Ticket.Board ⟨false,1,0,14⟩ 0 1 :=
  board_join (by decide +kernel) s2204 s2207 s2208 s2211

theorem s4655 : Column false 2 1 611 633 :=
  table_pass (by decide +kernel)

theorem s4815 : Chip ⟨false,3,1,4⟩ 1 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4816 : Chip ⟨false,3,1,4⟩ 1 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4814 : Chip ⟨false,3,1,4⟩ 1 2 1 2 [] :=
  chip_split (by decide +kernel) s4815 s4816

theorem s4818 : Chip ⟨false,3,1,4⟩ 1 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4819 : Chip ⟨false,3,1,4⟩ 1 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4817 : Chip ⟨false,3,1,4⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s4818 s4819

theorem s4820 : Chip ⟨false,3,1,4⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4821 : Chip ⟨false,3,1,4⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4813 : Ticket.Board ⟨false,3,1,4⟩ 1 2 :=
  board_join (by decide +kernel) s4814 s4817 s4820 s4821

theorem s3368 : Column false 1 0 938 949 :=
  table_pass (by decide +kernel)

theorem s14605 : Column true 2 1 369 379 :=
  table_pass (by decide +kernel)

theorem s13198 : Column true 1 0 629 635 :=
  table_pass (by decide +kernel)

theorem s2406 : Chip ⟨false,1,0,22⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2407 : Chip ⟨false,1,0,22⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2409 : Chip ⟨false,1,0,22⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2410 : Chip ⟨false,1,0,22⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2408 : Chip ⟨false,1,0,22⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s2409 s2410

theorem s2411 : Chip ⟨false,1,0,22⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2405 : Ticket.Board ⟨false,1,0,22⟩ 0 2 :=
  board_join (by decide +kernel) s2406 s2407 s2408 s2411

theorem s13931 : Column true 2 0 321 331 :=
  table_pass (by decide +kernel)

theorem s3355 : Column false 1 0 809 817 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13646 : Chip ⟨true,2,0,17⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13647 : Chip ⟨true,2,0,17⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13648 : Chip ⟨true,2,0,17⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13649 : Chip ⟨true,2,0,17⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13645 : Ticket.Board ⟨true,2,0,17⟩ 2 1 :=
  board_join (by decide +kernel) s13646 s13647 s13648 s13649

theorem s13085 : Column true 1 0 247 251 :=
  table_pass (by decide +kernel)

theorem s18156 : Column true 11 5 17 20 :=
  table_pass (by decide +kernel)

theorem s13171 : Column true 1 0 487 493 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13148 : Column true 1 0 397 399 :=
  table_pass (by decide +kernel)

theorem s18499 : Column true 14 3 73 89 :=
  table_pass (by decide +kernel)

theorem s4021 : Column false 2 0 349 359 :=
  table_pass (by decide +kernel)

theorem s18194 : Column true 12 1 17 19 :=
  table_pass (by decide +kernel)

theorem s2489 : Chip ⟨false,1,0,26⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2490 : Chip ⟨false,1,0,26⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2491 : Chip ⟨false,1,0,26⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2492 : Chip ⟨false,1,0,26⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2488 : Ticket.Board ⟨false,1,0,26⟩ 0 2 :=
  board_join (by decide +kernel) s2489 s2490 s2491 s2492

theorem s2454 : Chip ⟨false,1,0,23⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2455 : Chip ⟨false,1,0,23⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2456 : Chip ⟨false,1,0,23⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2457 : Chip ⟨false,1,0,23⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2453 : Ticket.Board ⟨false,1,0,23⟩ 0 2 :=
  board_join (by decide +kernel) s2454 s2455 s2456 s2457

theorem s18647 : Column true 15 4 54 59 :=
  table_pass (by decide +kernel)

theorem s18377 : Column true 13 4 50 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19533 : Column true 29 14 29 34 :=
  table_pass (by decide +kernel)

theorem s17800 : Column true 10 3 69 79 :=
  table_pass (by decide +kernel)

theorem s19116 : Column true 21 5 39 44 :=
  table_pass (by decide +kernel)

theorem s18073 : Column true 11 3 46 50 :=
  table_pass (by decide +kernel)

theorem s19317 : Column true 24 11 45 55 :=
  table_pass (by decide +kernel)

theorem s12493 : Ticket.Board ⟨true,1,0,35⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17154 : Column true 7 3 100 106 :=
  table_pass (by decide +kernel)

theorem s19111 : Column true 21 5 21 24 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19773 : Column true 39 17 39 47 :=
  table_pass (by decide +kernel)

theorem s18827 : Column true 17 5 44 52 :=
  table_pass (by decide +kernel)

theorem s2016 : Chip ⟨false,1,0,10⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2017 : Chip ⟨false,1,0,10⟩ 1 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2018 : Chip ⟨false,1,0,10⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2019 : Chip ⟨false,1,0,10⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2015 : Ticket.Board ⟨false,1,0,10⟩ 1 1 :=
  board_join (by decide +kernel) s2016 s2017 s2018 s2019

theorem s19410 : Column true 26 12 35 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19370 : Column true 25 12 38 47 :=
  table_pass (by decide +kernel)

theorem s16510 : Column true 6 1 153 161 :=
  table_pass (by decide +kernel)

theorem s19598 : Column true 31 14 31 39 :=
  table_pass (by decide +kernel)

theorem s16894 : Column true 7 1 80 84 :=
  table_pass (by decide +kernel)

theorem s5830 : Column false 5 0 27 31 :=
  table_pass (by decide +kernel)

theorem s19131 : Column true 21 7 46 51 :=
  table_pass (by decide +kernel)

theorem s19286 : Column true 23 11 40 48 :=
  table_pass (by decide +kernel)

theorem s8002 : Column false 11 2 123 135 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9655 : Column false 35 17 35 46 :=
  table_pass (by decide +kernel)

theorem s6913 : Column false 7 1 185 196 :=
  table_pass (by decide +kernel)

theorem s9735 : Column false 39 19 39 49 :=
  table_pass (by decide +kernel)

theorem s12541 : Ticket.Board ⟨true,1,0,41⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18879 : Column true 18 1 35 41 :=
  table_pass (by decide +kernel)

theorem s9412 : Column false 27 10 43 54 :=
  table_pass (by decide +kernel)

theorem s7412 : Column false 9 1 159 170 :=
  table_pass (by decide +kernel)

theorem s18880 : Column true 18 1 41 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17798 : Column true 10 3 55 61 :=
  table_pass (by decide +kernel)

theorem s9437 : Column false 28 7 28 51 :=
  table_pass (by decide +kernel)

theorem s2591 : Chip ⟨false,1,0,34⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2592 : Chip ⟨false,1,0,34⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2593 : Chip ⟨false,1,0,34⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2594 : Chip ⟨false,1,0,34⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2590 : Ticket.Board ⟨false,1,0,34⟩ 0 0 :=
  board_join (by decide +kernel) s2591 s2592 s2593 s2594

theorem s7640 : Column false 9 4 111 118 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3293 : Column false 1 0 442 445 :=
  table_pass (by decide +kernel)

theorem s15666 : Column true 4 1 59 63 :=
  table_pass (by decide +kernel)

theorem s3970 : Column false 2 0 107 109 :=
  table_pass (by decide +kernel)

theorem s2558 : Ticket.Board ⟨false,1,0,31⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16175 : Ticket.Board ⟨true,5,2,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17711 : Column true 10 1 51 59 :=
  table_pass (by decide +kernel)

theorem s8610 : Column false 15 4 55 61 :=
  table_pass (by decide +kernel)

theorem s7031 : Column false 7 2 101 107 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8919 : Column false 19 1 42 49 :=
  table_pass (by decide +kernel)

theorem s7940 : Column false 11 1 21 22 :=
  table_pass (by decide +kernel)

theorem s8247 : Column false 13 1 51 58 :=
  table_pass (by decide +kernel)

theorem s18687 : Column true 15 7 25 26 :=
  table_pass (by decide +kernel)

theorem s18013 : Column true 11 2 34 37 :=
  table_pass (by decide +kernel)

theorem s3761 : Ticket.Board ⟨false,2,0,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s19724 : Column true 37 8 37 44 :=
  table_pass (by decide +kernel)

theorem s8710 : Column false 16 7 59 71 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7958 : Column false 11 1 81 88 :=
  table_pass (by decide +kernel)

theorem s7033 : Column false 7 2 113 119 :=
  table_pass (by decide +kernel)

theorem s8155 : Column false 12 1 55 61 :=
  table_pass (by decide +kernel)

theorem s7639 : Column false 9 4 106 111 :=
  table_pass (by decide +kernel)

theorem s8330 : Column false 13 4 41 45 :=
  table_pass (by decide +kernel)

theorem s7851 : Column false 10 4 35 39 :=
  table_pass (by decide +kernel)

theorem s16328 : Column true 5 2 85 87 :=
  table_pass (by decide +kernel)

theorem s8942 : Column false 19 4 19 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9278 : Column false 24 11 31 37 :=
  table_pass (by decide +kernel)

theorem s19436 : Column true 27 5 53 58 :=
  table_pass (by decide +kernel)

theorem s8674 : Column false 16 1 33 39 :=
  table_pass (by decide +kernel)

theorem s18971 : Column true 19 3 22 25 :=
  table_pass (by decide +kernel)

theorem s19033 : Column true 19 9 22 25 :=
  table_pass (by decide +kernel)

theorem s8156 : Column false 12 1 61 67 :=
  table_pass (by decide +kernel)

theorem s12639 : Ticket.Board ⟨true,1,0,62⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17926 : Column true 11 0 34 35 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8426 : Column false 14 0 17 19 :=
  table_pass (by decide +kernel)

theorem s5029 : Ticket.Board ⟨false,3,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2705 : Ticket.Board ⟨false,1,0,46⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7860 : Column false 10 4 69 75 :=
  table_pass (by decide +kernel)

theorem s8523 : Column false 14 7 19 23 :=
  table_pass (by decide +kernel)

theorem s9053 : Column false 21 2 26 30 :=
  table_pass (by decide +kernel)

theorem s18822 : Column true 17 5 27 28 :=
  table_pass (by decide +kernel)

theorem s3594 : Ticket.Board ⟨false,2,0,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14411 : Ticket.Board ⟨true,2,1,31⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2164 : Ticket.Board ⟨false,1,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16698 : Ticket.Board ⟨true,7,0,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6375 : Column false 6 0 13 17 :=
  table_pass (by decide +kernel)

theorem s8549 : Column false 15 1 38 41 :=
  table_pass (by decide +kernel)

theorem s1811 : Ticket.Board ⟨false,1,0,6⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15740 : Ticket.Board ⟨true,5,0,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8823 : Column false 17 8 27 30 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17284 : Column true 8 3 53 55 :=
  table_pass (by decide +kernel)

theorem s7168 : Column false 7 3 86 89 :=
  table_pass (by decide +kernel)

theorem s19088 : Column true 21 2 21 22 :=
  table_pass (by decide +kernel)

theorem s19267 : Column true 23 8 66 70 :=
  table_pass (by decide +kernel)

theorem s3800 : Ticket.Board ⟨false,2,0,29⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3794 : Ticket.Board ⟨false,2,0,29⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7857 : Column false 10 4 53 57 :=
  table_pass (by decide +kernel)

theorem s5119 : Ticket.Board ⟨false,3,1,18⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8326 : Column false 13 4 30 33 :=
  table_pass (by decide +kernel)

theorem s2773 : Ticket.Board ⟨false,1,0,62⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2729 : Ticket.Board ⟨false,1,0,55⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5105 : Ticket.Board ⟨false,3,1,16⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17813 : Ticket.Board ⟨true,10,4,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5598 : Ticket.Board ⟨false,4,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5131 : Ticket.Board ⟨false,3,1,20⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4459 : Ticket.Board ⟨false,2,1,31⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7241 : Column false 8 1 51 55 :=
  table_pass (by decide +kernel)

theorem s6505 : Column false 6 1 65 67 :=
  table_pass (by decide +kernel)

theorem s6125 : Ticket.Board ⟨false,5,2,5⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5757 : Ticket.Board ⟨false,5,0,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15724 : Ticket.Board ⟨true,5,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8735 : Column false 17 1 87 91 :=
  table_pass (by decide +kernel)

theorem s17383 : Ticket.Board ⟨true,9,2,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13784 : Ticket.Board ⟨true,2,0,55⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5602 : Ticket.Board ⟨false,4,1,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3179 : Column false 1 0 183 185 :=
  table_pass (by decide +kernel)

theorem s17664 : Column true 10 0 21 23 :=
  table_pass (by decide +kernel)

theorem s15213 : Ticket.Board ⟨true,3,1,34⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18706 : Column true 15 7 104 106 :=
  table_pass (by decide +kernel)

theorem s2899 : Ticket.Board ⟨false,1,0,86⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2848 : Ticket.Board ⟨false,1,0,77⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17312 : Ticket.Board ⟨true,9,1,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7264 : Ticket.Board ⟨false,8,3,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15936 : Ticket.Board ⟨true,5,1,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3867 : Ticket.Board ⟨false,2,0,47⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17562 : Ticket.Board ⟨true,9,4,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7231 : Column false 8 1 23 25 :=
  table_pass (by decide +kernel)

theorem s17325 : Ticket.Board ⟨true,9,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15211 : Ticket.Board ⟨true,3,1,34⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12955 : Ticket.Board ⟨true,1,0,127⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16599 : Ticket.Board ⟨true,6,2,25⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12971 : Ticket.Board ⟨true,1,0,131⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18064 : Column true 11 3 24 25 :=
  table_pass (by decide +kernel)

theorem s3715 : Ticket.Board ⟨false,2,0,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14532 : Ticket.Board ⟨true,2,1,69⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6828 : Ticket.Board ⟨false,7,1,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15349 : Ticket.Board ⟨true,3,1,53⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6200 : Ticket.Board ⟨false,5,2,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5189 : Ticket.Board ⟨false,3,1,28⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7561 : Ticket.Board ⟨false,9,4,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17568 : Ticket.Board ⟨true,9,4,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17735 : Ticket.Board ⟨true,10,2,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17105 : Ticket.Board ⟨true,7,3,22⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8093 : Ticket.Board ⟨false,11,5,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17451 : Ticket.Board ⟨true,9,2,18⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6434 : Ticket.Board ⟨false,6,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3045 : Ticket.Board ⟨false,1,0,115⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7709 : Column false 10 1 25 27 :=
  table_pass (by decide +kernel)

theorem s6013 : Ticket.Board ⟨false,5,1,24⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7339 : Ticket.Board ⟨false,9,1,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8013 : Ticket.Board ⟨false,11,3,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7816 : Ticket.Board ⟨false,10,4,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5662 : Ticket.Board ⟨false,4,1,33⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5230 : Ticket.Board ⟨false,3,1,34⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17174 : Ticket.Board ⟨true,8,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17833 : Ticket.Board ⟨true,10,4,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17697 : Ticket.Board ⟨true,10,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16970 : Ticket.Board ⟨true,7,2,18⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15231 : Ticket.Board ⟨true,3,1,37⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5242 : Ticket.Board ⟨false,3,1,36⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15325 : Ticket.Board ⟨true,3,1,50⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8736 : Column false 17 2 17 18 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12569 : Ticket.Board ⟨true,1,0,46⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7132 : Ticket.Board ⟨false,7,3,25⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13616 : Ticket.Board ⟨true,2,0,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5617 : Ticket.Board ⟨false,4,1,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8347 : Ticket.Board ⟨false,13,5,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6954 : Ticket.Board ⟨false,7,2,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8312 : Ticket.Board ⟨false,13,4,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6020 : Ticket.Board ⟨false,5,1,27⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8357 : Ticket.Board ⟨false,13,5,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17995 : Ticket.Board ⟨true,11,2,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7701 : Ticket.Board ⟨false,10,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5750 : Ticket.Board ⟨false,5,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12738 : Ticket.Board ⟨true,1,0,82⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3719 : Ticket.Board ⟨false,2,0,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14525 : Ticket.Board ⟨true,2,1,67⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12857 : Ticket.Board ⟨true,1,0,106⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2893 : Ticket.Board ⟨false,1,0,85⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2926 : Ticket.Board ⟨false,1,0,91⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12984 : Ticket.Board ⟨true,1,0,133⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3064 : Ticket.Board ⟨false,1,0,119⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2952 : Column false 1 0 96 97 :=
  table_pass (by decide +kernel)

theorem s5507 : Column false 4 0 4 384 :=
  table_pass (by decide +kernel)

theorem s7185 : Column false 8 0 8 192 :=
  table_pass (by decide +kernel)

theorem s9284 : Column false 25 0 25 62 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9758 : Column false 41 1 41 38 :=
  table_pass (by decide +kernel)

theorem s9833 : Column false 44 11 44 38 :=
  table_pass (by decide +kernel)

theorem s12980 : Column true 1 0 132 133 :=
  table_pass (by decide +kernel)

theorem s15568 : Column true 4 1 10 11 :=
  table_pass (by decide +kernel)

theorem s17240 : Column true 8 3 12 13 :=
  table_pass (by decide +kernel)

theorem s19361 : Column true 25 10 25 66 :=
  table_pass (by decide +kernel)

theorem s19800 : Column true 41 3 41 38 :=
  table_pass (by decide +kernel)

theorem s19875 : Column true 44 13 44 39 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
