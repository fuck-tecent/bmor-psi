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
theorem s10996 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10997 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10995 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s10996 s10997

theorem s10999 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11000 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10998 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s10999 s11000

theorem s10994 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s10995 s10998

theorem s11003 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11004 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11002 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s11003 s11004

theorem s11005 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11001 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s11002 s11005

theorem s10993 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [false] :=
  chip_split (by decide +kernel) s10994 s11001

theorem s11009 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11010 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11008 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s11009 s11010

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11011 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11007 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s11008 s11011

theorem s11012 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11006 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [true] :=
  chip_split (by decide +kernel) s11007 s11012

theorem s10992 : Chip ⟨true,1,0,2⟩ 1 2 1 2 [] :=
  chip_split (by decide +kernel) s10993 s11006

theorem s11017 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11018 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11016 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s11017 s11018

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11020 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11021 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11019 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s11020 s11021

theorem s11015 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s11016 s11019

theorem s11024 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11025 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11023 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s11024 s11025

theorem s11026 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11022 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s11023 s11026

theorem s11014 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [false] :=
  chip_split (by decide +kernel) s11015 s11022

theorem s11030 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11031 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11029 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s11030 s11031

theorem s11032 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11028 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s11029 s11032

theorem s11033 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11027 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [true] :=
  chip_split (by decide +kernel) s11028 s11033

theorem s11013 : Chip ⟨true,1,0,2⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s11014 s11027

theorem s11034 : Chip ⟨true,1,0,2⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11035 : Chip ⟨true,1,0,2⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s10991 : Ticket.Board ⟨true,1,0,2⟩ 1 2 :=
  board_join (by decide +kernel) s10992 s11013 s11034 s11035

theorem s11927 : Chip ⟨true,1,0,10⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11930 : Chip ⟨true,1,0,10⟩ 2 2 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11931 : Chip ⟨true,1,0,10⟩ 2 2 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11929 : Chip ⟨true,1,0,10⟩ 2 2 1 1 [false] :=
  chip_split (by decide +kernel) s11930 s11931

theorem s11933 : Chip ⟨true,1,0,10⟩ 2 2 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11934 : Chip ⟨true,1,0,10⟩ 2 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11932 : Chip ⟨true,1,0,10⟩ 2 2 1 1 [true] :=
  chip_split (by decide +kernel) s11933 s11934

theorem s11928 : Chip ⟨true,1,0,10⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s11929 s11932

theorem s11937 : Chip ⟨true,1,0,10⟩ 2 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11938 : Chip ⟨true,1,0,10⟩ 2 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11936 : Chip ⟨true,1,0,10⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s11937 s11938

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11940 : Chip ⟨true,1,0,10⟩ 2 2 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11941 : Chip ⟨true,1,0,10⟩ 2 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11939 : Chip ⟨true,1,0,10⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s11940 s11941

theorem s11935 : Chip ⟨true,1,0,10⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s11936 s11939

theorem s11942 : Chip ⟨true,1,0,10⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11926 : Ticket.Board ⟨true,1,0,10⟩ 2 2 :=
  board_join (by decide +kernel) s11927 s11928 s11935 s11942

theorem s11565 : Chip ⟨true,1,0,5⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11567 : Chip ⟨true,1,0,5⟩ 1 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11568 : Chip ⟨true,1,0,5⟩ 1 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11566 : Chip ⟨true,1,0,5⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s11567 s11568

theorem s11570 : Chip ⟨true,1,0,5⟩ 1 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11571 : Chip ⟨true,1,0,5⟩ 1 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11569 : Chip ⟨true,1,0,5⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s11570 s11571

theorem s11572 : Chip ⟨true,1,0,5⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11564 : Ticket.Board ⟨true,1,0,5⟩ 1 2 :=
  board_join (by decide +kernel) s11565 s11566 s11569 s11572

theorem s4912 : Chip ⟨false,3,1,5⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4913 : Chip ⟨false,3,1,5⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4911 : Chip ⟨false,3,1,5⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s4912 s4913

theorem s4915 : Chip ⟨false,3,1,5⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4916 : Chip ⟨false,3,1,5⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4914 : Chip ⟨false,3,1,5⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s4915 s4916

theorem s4917 : Chip ⟨false,3,1,5⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4918 : Chip ⟨false,3,1,5⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4910 : Ticket.Board ⟨false,3,1,5⟩ 2 2 :=
  board_join (by decide +kernel) s4911 s4914 s4917 s4918

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4841 : Chip ⟨false,3,1,4⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4843 : Chip ⟨false,3,1,4⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4844 : Chip ⟨false,3,1,4⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4842 : Chip ⟨false,3,1,4⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s4843 s4844

theorem s4846 : Chip ⟨false,3,1,4⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4847 : Chip ⟨false,3,1,4⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4845 : Chip ⟨false,3,1,4⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s4846 s4847

theorem s4848 : Chip ⟨false,3,1,4⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4840 : Ticket.Board ⟨false,3,1,4⟩ 2 2 :=
  board_join (by decide +kernel) s4841 s4842 s4845 s4848

theorem s15549 : Chip ⟨true,4,1,5⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s15550 : Chip ⟨true,4,1,5⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s15548 : Chip ⟨true,4,1,5⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s15549 s15550

theorem s15551 : Chip ⟨true,4,1,5⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15553 : Chip ⟨true,4,1,5⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s15554 : Chip ⟨true,4,1,5⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s15552 : Chip ⟨true,4,1,5⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s15553 s15554

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15555 : Chip ⟨true,4,1,5⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15547 : Ticket.Board ⟨true,4,1,5⟩ 2 2 :=
  board_join (by decide +kernel) s15548 s15551 s15552 s15555

theorem s13275 : Column true 1 0 1479 1493 :=
  table_pass (by decide +kernel)

theorem s3400 : Column false 1 0 1361 1374 :=
  table_pass (by decide +kernel)

theorem s13595 : Chip ⟨true,2,0,13⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13596 : Chip ⟨true,2,0,13⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13597 : Chip ⟨true,2,0,13⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13598 : Chip ⟨true,2,0,13⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13594 : Ticket.Board ⟨true,2,0,13⟩ 2 0 :=
  board_join (by decide +kernel) s13595 s13596 s13597 s13598

theorem s4360 : Chip ⟨false,2,1,9⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4361 : Chip ⟨false,2,1,9⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4359 : Chip ⟨false,2,1,9⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s4360 s4361

theorem s4362 : Chip ⟨false,2,1,9⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4364 : Chip ⟨false,2,1,9⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4365 : Chip ⟨false,2,1,9⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4363 : Chip ⟨false,2,1,9⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s4364 s4365

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4366 : Chip ⟨false,2,1,9⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4358 : Ticket.Board ⟨false,2,1,9⟩ 2 2 :=
  board_join (by decide +kernel) s4359 s4362 s4363 s4366

theorem s3360 : Column false 1 0 859 869 :=
  table_pass (by decide +kernel)

theorem s18267 : Column true 13 0 13 15 :=
  table_pass (by decide +kernel)

theorem s3641 : Chip ⟨false,2,0,11⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3642 : Chip ⟨false,2,0,11⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3644 : Chip ⟨false,2,0,11⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3645 : Chip ⟨false,2,0,11⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3643 : Chip ⟨false,2,0,11⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s3644 s3645

theorem s3646 : Chip ⟨false,2,0,11⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3640 : Ticket.Board ⟨false,2,0,11⟩ 0 2 :=
  board_join (by decide +kernel) s3641 s3642 s3643 s3646

theorem s14596 : Column true 2 1 281 289 :=
  table_pass (by decide +kernel)

theorem s14355 : Chip ⟨true,2,1,15⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14356 : Chip ⟨true,2,1,15⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14357 : Chip ⟨true,2,1,15⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14358 : Chip ⟨true,2,1,15⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14354 : Ticket.Board ⟨true,2,1,15⟩ 2 1 :=
  board_join (by decide +kernel) s14355 s14356 s14357 s14358

theorem s19221 : Column true 23 0 47 62 :=
  table_pass (by decide +kernel)

theorem s18905 : Column true 18 4 71 85 :=
  table_pass (by decide +kernel)

theorem s18672 : Column true 15 5 92 104 :=
  table_pass (by decide +kernel)

theorem s13143 : Column true 1 0 383 386 :=
  table_pass (by decide +kernel)

theorem s16308 : Column true 5 2 46 47 :=
  table_pass (by decide +kernel)

theorem s5510 : Chip ⟨false,4,1,5⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5511 : Chip ⟨false,4,1,5⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5512 : Chip ⟨false,4,1,5⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5513 : Chip ⟨false,4,1,5⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5509 : Ticket.Board ⟨false,4,1,5⟩ 0 0 :=
  board_join (by decide +kernel) s5510 s5511 s5512 s5513

theorem s13182 : Column true 1 0 535 541 :=
  table_pass (by decide +kernel)

theorem s16515 : Column true 6 1 201 213 :=
  table_pass (by decide +kernel)

theorem s19364 : Column true 25 11 38 47 :=
  table_pass (by decide +kernel)

theorem s18976 : Column true 19 3 44 52 :=
  table_pass (by decide +kernel)

theorem s18927 : Column true 18 7 67 79 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18854 : Column true 17 7 52 60 :=
  table_pass (by decide +kernel)

theorem s19016 : Column true 19 7 44 52 :=
  table_pass (by decide +kernel)

theorem s19455 : Column true 27 11 32 37 :=
  table_pass (by decide +kernel)

theorem s19441 : Column true 27 7 48 57 :=
  table_pass (by decide +kernel)

theorem s18936 : Column true 18 8 39 45 :=
  table_pass (by decide +kernel)

theorem s15375 : Column true 3 1 74 76 :=
  table_pass (by decide +kernel)

theorem s18524 : Column true 14 5 43 53 :=
  table_pass (by decide +kernel)

theorem s3160 : Column false 1 0 147 151 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19091 : Column true 21 2 27 33 :=
  table_pass (by decide +kernel)

theorem s3301 : Column false 1 0 473 479 :=
  table_pass (by decide +kernel)

theorem s13172 : Column true 1 0 493 497 :=
  table_pass (by decide +kernel)

theorem s19359 : Column true 25 9 43 50 :=
  table_pass (by decide +kernel)

theorem s18796 : Column true 17 3 40 47 :=
  table_pass (by decide +kernel)

theorem s19418 : Column true 27 1 32 37 :=
  table_pass (by decide +kernel)

theorem s19027 : Column true 19 8 42 50 :=
  table_pass (by decide +kernel)

theorem s18482 : Column true 14 2 37 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18711 : Column true 16 1 27 33 :=
  table_pass (by decide +kernel)

theorem s19001 : Column true 19 6 23 26 :=
  table_pass (by decide +kernel)

theorem s18731 : Column true 16 5 27 31 :=
  table_pass (by decide +kernel)

theorem s18913 : Column true 18 5 49 57 :=
  table_pass (by decide +kernel)

theorem s19376 : Column true 26 1 26 39 :=
  table_pass (by decide +kernel)

theorem s19369 : Column true 25 12 34 38 :=
  table_pass (by decide +kernel)

theorem s9195 : Column false 23 2 49 59 :=
  table_pass (by decide +kernel)

theorem s15461 : Column true 3 1 266 270 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19157 : Column true 21 10 41 46 :=
  table_pass (by decide +kernel)

theorem s6112 : Column false 5 1 232 243 :=
  table_pass (by decide +kernel)

theorem s6301 : Column false 5 2 35 38 :=
  table_pass (by decide +kernel)

theorem s17342 : Column true 9 1 30 31 :=
  table_pass (by decide +kernel)

theorem s9132 : Column false 22 1 47 63 :=
  table_pass (by decide +kernel)

theorem s9250 : Column false 23 11 46 58 :=
  table_pass (by decide +kernel)

theorem s19656 : Column true 34 0 34 46 :=
  table_pass (by decide +kernel)

theorem s6520 : Column false 6 1 147 157 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17466 : Column true 9 2 27 29 :=
  table_pass (by decide +kernel)

theorem s9349 : Column false 26 5 26 41 :=
  table_pass (by decide +kernel)

theorem s6675 : Column false 6 2 171 183 :=
  table_pass (by decide +kernel)

theorem s9169 : Column false 22 9 39 51 :=
  table_pass (by decide +kernel)

theorem s9287 : Column false 25 1 38 47 :=
  table_pass (by decide +kernel)

theorem s15445 : Column true 3 1 204 206 :=
  table_pass (by decide +kernel)

theorem s13546 : Ticket.Board ⟨true,2,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3188 : Column false 1 0 197 199 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9001 : Column false 19 9 50 58 :=
  table_pass (by decide +kernel)

theorem s18935 : Column true 18 8 35 39 :=
  table_pass (by decide +kernel)

theorem s8957 : Column false 19 5 36 42 :=
  table_pass (by decide +kernel)

theorem s12798 : Column true 1 0 92 94 :=
  table_pass (by decide +kernel)

theorem s17036 : Ticket.Board ⟨true,7,3,8⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8665 : Column false 15 7 78 85 :=
  table_pass (by decide +kernel)

theorem s9495 : Column false 29 14 34 42 :=
  table_pass (by decide +kernel)

theorem s4948 : Ticket.Board ⟨false,3,1,6⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9454 : Column false 29 1 29 39 :=
  table_pass (by decide +kernel)

theorem s7171 : Column false 7 3 98 102 :=
  table_pass (by decide +kernel)

theorem s3998 : Column false 2 0 193 197 :=
  table_pass (by decide +kernel)

theorem s19048 : Column true 20 1 67 77 :=
  table_pass (by decide +kernel)

theorem s6660 : Column false 6 2 79 83 :=
  table_pass (by decide +kernel)

theorem s18685 : Column true 15 7 22 24 :=
  table_pass (by decide +kernel)

theorem s4752 : Column false 3 0 223 241 :=
  table_pass (by decide +kernel)

theorem s8209 : Column false 12 5 81 89 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16319 : Column true 5 2 66 67 :=
  table_pass (by decide +kernel)

theorem s8639 : Column false 15 6 59 82 :=
  table_pass (by decide +kernel)

theorem s5842 : Column false 5 0 51 57 :=
  table_pass (by decide +kernel)

theorem s19627 : Column true 33 2 42 47 :=
  table_pass (by decide +kernel)

theorem s8728 : Column false 17 1 31 36 :=
  table_pass (by decide +kernel)

theorem s6879 : Column false 7 1 36 37 :=
  table_pass (by decide +kernel)

theorem s15074 : Ticket.Board ⟨true,3,1,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7908 : Column false 11 0 58 62 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16632 : Column true 6 2 63 65 :=
  table_pass (by decide +kernel)

theorem s9209 : Column false 23 5 30 36 :=
  table_pass (by decide +kernel)

theorem s8982 : Column false 19 8 19 23 :=
  table_pass (by decide +kernel)

theorem s17973 : Column true 11 1 34 36 :=
  table_pass (by decide +kernel)

theorem s6180 : Ticket.Board ⟨false,5,2,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5410 : Column false 3 1 97 98 :=
  table_pass (by decide +kernel)

theorem s9216 : Column false 23 6 34 38 :=
  table_pass (by decide +kernel)

theorem s5084 : Ticket.Board ⟨false,3,1,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8906 : Column false 19 0 23 29 :=
  table_pass (by decide +kernel)

theorem s2694 : Ticket.Board ⟨false,1,0,43⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13720 : Ticket.Board ⟨true,2,0,35⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8541 : Column false 15 1 21 22 :=
  table_pass (by decide +kernel)

theorem s13713 : Ticket.Board ⟨true,2,0,35⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15419 : Column true 3 1 140 141 :=
  table_pass (by decide +kernel)

theorem s8850 : Column false 18 2 37 41 :=
  table_pass (by decide +kernel)

theorem s8471 : Column false 14 3 41 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17516 : Ticket.Board ⟨true,9,4,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8154 : Column false 12 1 51 55 :=
  table_pass (by decide +kernel)

theorem s15839 : Column true 5 0 79 82 :=
  table_pass (by decide +kernel)

theorem s16543 : Ticket.Board ⟨true,6,2,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9272 : Column false 24 7 59 67 :=
  table_pass (by decide +kernel)

theorem s17170 : Ticket.Board ⟨true,8,1,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9303 : Column false 25 4 57 63 :=
  table_pass (by decide +kernel)

theorem s16807 : Ticket.Board ⟨true,7,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16428 : Ticket.Board ⟨true,6,1,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15181 : Ticket.Board ⟨true,3,1,29⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6802 : Ticket.Board ⟨false,7,1,8⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8971 : Column false 19 6 77 83 :=
  table_pass (by decide +kernel)

theorem s17273 : Column true 8 3 20 25 :=
  table_pass (by decide +kernel)

theorem s8455 : Column false 14 2 31 33 :=
  table_pass (by decide +kernel)

theorem s15760 : Ticket.Board ⟨true,5,0,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15166 : Ticket.Board ⟨true,3,1,28⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8952 : Column false 19 5 19 21 :=
  table_pass (by decide +kernel)

theorem s17303 : Ticket.Board ⟨true,9,1,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6658 : Column false 6 2 75 77 :=
  table_pass (by decide +kernel)

theorem s19205 : Column true 22 9 67 74 :=
  table_pass (by decide +kernel)

theorem s16554 : Ticket.Board ⟨true,6,2,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12854 : Ticket.Board ⟨true,1,0,106⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7622 : Column false 9 4 45 46 :=
  table_pass (by decide +kernel)

theorem s12884 : Ticket.Board ⟨true,1,0,110⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17084 : Ticket.Board ⟨true,7,3,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6419 : Ticket.Board ⟨false,6,1,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6930 : Ticket.Board ⟨false,7,2,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12850 : Ticket.Board ⟨true,1,0,103⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9708 : Column false 38 12 38 45 :=
  table_pass (by decide +kernel)

theorem s17188 : Ticket.Board ⟨true,8,1,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5203 : Ticket.Board ⟨false,3,1,29⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4595 : Column false 2 1 107 109 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9709 : Column false 38 13 38 45 :=
  table_pass (by decide +kernel)

theorem s9245 : Column false 23 10 69 72 :=
  table_pass (by decide +kernel)

theorem s16963 : Ticket.Board ⟨true,7,2,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17330 : Ticket.Board ⟨true,9,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15285 : Ticket.Board ⟨true,3,1,45⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16670 : Ticket.Board ⟨true,6,3,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17393 : Ticket.Board ⟨true,9,2,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7084 : Ticket.Board ⟨false,7,3,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5631 : Ticket.Board ⟨false,4,1,23⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6730 : Ticket.Board ⟨false,7,0,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12981 : Ticket.Board ⟨true,1,0,133⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5625 : Ticket.Board ⟨false,4,1,23⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5788 : Ticket.Board ⟨false,5,0,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13668 : Ticket.Board ⟨true,2,0,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16023 : Ticket.Board ⟨true,5,1,28⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16007 : Ticket.Board ⟨true,5,1,27⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17991 : Ticket.Board ⟨true,11,2,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7006 : Column false 7 2 31 33 :=
  table_pass (by decide +kernel)

theorem s17734 : Ticket.Board ⟨true,10,2,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6575 : Ticket.Board ⟨false,6,2,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18085 : Column true 11 3 138 141 :=
  table_pass (by decide +kernel)

theorem s7457 : Ticket.Board ⟨false,9,2,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17781 : Ticket.Board ⟨true,10,3,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17256 : Ticket.Board ⟨true,8,3,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7662 : Ticket.Board ⟨false,10,0,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6841 : Ticket.Board ⟨false,7,1,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5646 : Ticket.Board ⟨false,4,1,29⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6743 : Ticket.Board ⟨false,7,0,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7934 : Ticket.Board ⟨false,11,1,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9731 : Column false 39 15 39 46 :=
  table_pass (by decide +kernel)

theorem s6866 : Ticket.Board ⟨false,7,1,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6276 : Ticket.Board ⟨false,5,2,30⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4717 : Ticket.Board ⟨false,3,0,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6754 : Ticket.Board ⟨false,7,0,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7590 : Ticket.Board ⟨false,9,4,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5333 : Ticket.Board ⟨false,3,1,49⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8022 : Ticket.Board ⟨false,11,3,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15335 : Ticket.Board ⟨true,3,1,52⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5291 : Ticket.Board ⟨false,3,1,44⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5363 : Ticket.Board ⟨false,3,1,53⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6038 : Ticket.Board ⟨false,5,1,30⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6478 : Ticket.Board ⟨false,6,1,25⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5376 : Ticket.Board ⟨false,3,1,57⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6994 : Ticket.Board ⟨false,7,2,26⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17315 : Ticket.Board ⟨true,9,1,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14436 : Ticket.Board ⟨true,2,1,37⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6232 : Ticket.Board ⟨false,5,2,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16948 : Ticket.Board ⟨true,7,2,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12600 : Ticket.Board ⟨true,1,0,55⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5934 : Ticket.Board ⟨false,5,1,8⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7751 : Ticket.Board ⟨false,10,2,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12706 : Ticket.Board ⟨true,1,0,74⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2775 : Ticket.Board ⟨false,1,0,62⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18573 : Column true 15 0 101 103 :=
  table_pass (by decide +kernel)

theorem s9459 : Column false 29 2 53 54 :=
  table_pass (by decide +kernel)

theorem s12546 : Ticket.Board ⟨true,1,0,42⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12847 : Ticket.Board ⟨true,1,0,103⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2936 : Ticket.Board ⟨false,1,0,94⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12965 : Ticket.Board ⟨true,1,0,130⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5812 : Ticket.Board ⟨false,5,0,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3118 : Ticket.Board ⟨false,1,0,133⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4414 : Column false 2 1 16 17 :=
  table_pass (by decide +kernel)

theorem s6443 : Column false 6 1 16 17 :=
  table_pass (by decide +kernel)

theorem s8163 : Column false 12 2 12 129 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9666 : Column false 36 9 36 45 :=
  table_pass (by decide +kernel)

theorem s9801 : Column false 43 1 43 36 :=
  table_pass (by decide +kernel)

theorem s9864 : Column false 45 19 45 43 :=
  table_pass (by decide +kernel)

theorem s14420 : Column true 2 1 32 33 :=
  table_pass (by decide +kernel)

theorem s16519 : Column true 6 2 6 7 :=
  table_pass (by decide +kernel)

theorem s18222 : Column true 12 5 12 13 :=
  table_pass (by decide +kernel)

theorem s19709 : Column true 36 12 36 47 :=
  table_pass (by decide +kernel)

theorem s19843 : Column true 43 3 43 36 :=
  table_pass (by decide +kernel)

theorem s19906 : Column true 45 21 45 44 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
