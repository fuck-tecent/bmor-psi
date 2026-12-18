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
theorem s904 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s905 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s903 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s904 s905

theorem s907 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s908 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s906 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s907 s908

theorem s902 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s903 s906

theorem s911 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s912 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s910 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s911 s912

theorem s913 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s909 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s910 s913

theorem s901 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s902 s909

theorem s917 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s918 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s916 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s917 s918

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s919 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s915 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s916 s919

theorem s920 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s914 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [true] :=
  chip_split (by decide +kernel) s915 s920

theorem s900 : Chip ⟨false,1,0,2⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s901 s914

theorem s921 : Chip ⟨false,1,0,2⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s926 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s927 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s925 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s926 s927

theorem s929 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s930 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s928 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s929 s930

theorem s924 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s925 s928

theorem s933 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s934 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s932 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s933 s934

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s935 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s931 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s932 s935

theorem s923 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [false] :=
  chip_split (by decide +kernel) s924 s931

theorem s939 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s940 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s938 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s939 s940

theorem s941 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s937 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s938 s941

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s942 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s936 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [true] :=
  chip_split (by decide +kernel) s937 s942

theorem s922 : Chip ⟨false,1,0,2⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s923 s936

theorem s943 : Chip ⟨false,1,0,2⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s899 : Ticket.Board ⟨false,1,0,2⟩ 0 0 :=
  board_join (by decide +kernel) s900 s921 s922 s943

theorem s13408 : Chip ⟨true,2,0,5⟩ 2 0 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s13409 : Chip ⟨true,2,0,5⟩ 2 0 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13407 : Chip ⟨true,2,0,5⟩ 2 0 1 2 [false] :=
  chip_split (by decide +kernel) s13408 s13409

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13411 : Chip ⟨true,2,0,5⟩ 2 0 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s13412 : Chip ⟨true,2,0,5⟩ 2 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s13410 : Chip ⟨true,2,0,5⟩ 2 0 1 2 [true] :=
  chip_split (by decide +kernel) s13411 s13412

theorem s13406 : Chip ⟨true,2,0,5⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s13407 s13410

theorem s13415 : Chip ⟨true,2,0,5⟩ 2 0 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s13416 : Chip ⟨true,2,0,5⟩ 2 0 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13414 : Chip ⟨true,2,0,5⟩ 2 0 1 1 [false] :=
  chip_split (by decide +kernel) s13415 s13416

theorem s13418 : Chip ⟨true,2,0,5⟩ 2 0 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13419 : Chip ⟨true,2,0,5⟩ 2 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s13417 : Chip ⟨true,2,0,5⟩ 2 0 1 1 [true] :=
  chip_split (by decide +kernel) s13418 s13419

theorem s13413 : Chip ⟨true,2,0,5⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s13414 s13417

theorem s13420 : Chip ⟨true,2,0,5⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13421 : Chip ⟨true,2,0,5⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13405 : Ticket.Board ⟨true,2,0,5⟩ 2 0 :=
  board_join (by decide +kernel) s13406 s13413 s13420 s13421

theorem s13502 : Chip ⟨true,2,0,7⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13503 : Chip ⟨true,2,0,7⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13501 : Chip ⟨true,2,0,7⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s13502 s13503

theorem s13505 : Chip ⟨true,2,0,7⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13506 : Chip ⟨true,2,0,7⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13504 : Chip ⟨true,2,0,7⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s13505 s13506

theorem s13507 : Chip ⟨true,2,0,7⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13508 : Chip ⟨true,2,0,7⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13500 : Ticket.Board ⟨true,2,0,7⟩ 2 0 :=
  board_join (by decide +kernel) s13501 s13504 s13507 s13508

theorem s14795 : Chip ⟨true,3,1,5⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14796 : Chip ⟨true,3,1,5⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14794 : Chip ⟨true,3,1,5⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s14795 s14796

theorem s14798 : Chip ⟨true,3,1,5⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14799 : Chip ⟨true,3,1,5⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14797 : Chip ⟨true,3,1,5⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s14798 s14799

theorem s14800 : Chip ⟨true,3,1,5⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14801 : Chip ⟨true,3,1,5⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14793 : Ticket.Board ⟨true,3,1,5⟩ 0 0 :=
  board_join (by decide +kernel) s14794 s14797 s14800 s14801

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11768 : Chip ⟨true,1,0,7⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11770 : Chip ⟨true,1,0,7⟩ 1 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11771 : Chip ⟨true,1,0,7⟩ 1 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11769 : Chip ⟨true,1,0,7⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s11770 s11771

theorem s11773 : Chip ⟨true,1,0,7⟩ 1 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11774 : Chip ⟨true,1,0,7⟩ 1 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11772 : Chip ⟨true,1,0,7⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s11773 s11774

theorem s11775 : Chip ⟨true,1,0,7⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11767 : Ticket.Board ⟨true,1,0,7⟩ 1 1 :=
  board_join (by decide +kernel) s11768 s11769 s11772 s11775

theorem s12230 : Chip ⟨true,1,0,19⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12231 : Chip ⟨true,1,0,19⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12229 : Chip ⟨true,1,0,19⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s12230 s12231

theorem s12232 : Chip ⟨true,1,0,19⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12234 : Chip ⟨true,1,0,19⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12235 : Chip ⟨true,1,0,19⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12233 : Chip ⟨true,1,0,19⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s12234 s12235

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12236 : Chip ⟨true,1,0,19⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12228 : Ticket.Board ⟨true,1,0,19⟩ 2 1 :=
  board_join (by decide +kernel) s12229 s12232 s12233 s12236

theorem s3587 : Chip ⟨false,2,0,7⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s3588 : Chip ⟨false,2,0,7⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s3586 : Chip ⟨false,2,0,7⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s3587 s3588

theorem s3589 : Chip ⟨false,2,0,7⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3591 : Chip ⟨false,2,0,7⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3592 : Chip ⟨false,2,0,7⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3590 : Chip ⟨false,2,0,7⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s3591 s3592

theorem s3593 : Chip ⟨false,2,0,7⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3585 : Ticket.Board ⟨false,2,0,7⟩ 0 2 :=
  board_join (by decide +kernel) s3586 s3589 s3590 s3593

theorem s13948 : Column true 2 0 505 521 :=
  table_pass (by decide +kernel)

theorem s13209 : Column true 1 0 703 710 :=
  table_pass (by decide +kernel)

theorem s2313 : Chip ⟨false,1,0,17⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2314 : Chip ⟨false,1,0,17⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2312 : Chip ⟨false,1,0,17⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s2313 s2314

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2315 : Chip ⟨false,1,0,17⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2317 : Chip ⟨false,1,0,17⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2318 : Chip ⟨false,1,0,17⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2316 : Chip ⟨false,1,0,17⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s2317 s2318

theorem s2319 : Chip ⟨false,1,0,17⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2311 : Ticket.Board ⟨false,1,0,17⟩ 2 2 :=
  board_join (by decide +kernel) s2312 s2315 s2316 s2319

theorem s1892 : Chip ⟨false,1,0,7⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1894 : Chip ⟨false,1,0,7⟩ 1 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1895 : Chip ⟨false,1,0,7⟩ 1 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1893 : Chip ⟨false,1,0,7⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s1894 s1895

theorem s1897 : Chip ⟨false,1,0,7⟩ 1 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1898 : Chip ⟨false,1,0,7⟩ 1 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1896 : Chip ⟨false,1,0,7⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s1897 s1898

theorem s1899 : Chip ⟨false,1,0,7⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1891 : Ticket.Board ⟨false,1,0,7⟩ 1 0 :=
  board_join (by decide +kernel) s1892 s1893 s1896 s1899

theorem s13037 : Column true 1 0 166 167 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14601 : Column true 2 1 331 339 :=
  table_pass (by decide +kernel)

theorem s13941 : Column true 2 0 421 433 :=
  table_pass (by decide +kernel)

theorem s17895 : Column true 10 5 117 141 :=
  table_pass (by decide +kernel)

theorem s13641 : Chip ⟨true,2,0,17⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13642 : Chip ⟨true,2,0,17⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13643 : Chip ⟨true,2,0,17⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13644 : Chip ⟨true,2,0,17⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13640 : Ticket.Board ⟨true,2,0,17⟩ 2 0 :=
  board_join (by decide +kernel) s13641 s13642 s13643 s13644

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14693 : Column true 3 0 19 22 :=
  table_pass (by decide +kernel)

theorem s15374 : Column true 3 1 73 74 :=
  table_pass (by decide +kernel)

theorem s14594 : Column true 2 1 267 273 :=
  table_pass (by decide +kernel)

theorem s18948 : Column true 19 0 47 61 :=
  table_pass (by decide +kernel)

theorem s19474 : Column true 28 5 28 41 :=
  table_pass (by decide +kernel)

theorem s19590 : Column true 31 11 31 42 :=
  table_pass (by decide +kernel)

theorem s18815 : Column true 17 4 63 75 :=
  table_pass (by decide +kernel)

theorem s3685 : Chip ⟨false,2,0,13⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3686 : Chip ⟨false,2,0,13⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3687 : Chip ⟨false,2,0,13⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3688 : Chip ⟨false,2,0,13⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3684 : Ticket.Board ⟨false,2,0,13⟩ 0 1 :=
  board_join (by decide +kernel) s3685 s3686 s3687 s3688

theorem s19523 : Column true 29 11 29 36 :=
  table_pass (by decide +kernel)

theorem s19446 : Column true 27 8 43 51 :=
  table_pass (by decide +kernel)

theorem s18904 : Column true 18 4 61 71 :=
  table_pass (by decide +kernel)

theorem s18654 : Column true 15 5 15 17 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18844 : Column true 17 6 70 79 :=
  table_pass (by decide +kernel)

theorem s4883 : Chip ⟨false,3,1,5⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4884 : Chip ⟨false,3,1,5⟩ 1 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4885 : Chip ⟨false,3,1,5⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4886 : Chip ⟨false,3,1,5⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4882 : Ticket.Board ⟨false,3,1,5⟩ 1 1 :=
  board_join (by decide +kernel) s4883 s4884 s4885 s4886

theorem s15481 : Column true 3 1 380 386 :=
  table_pass (by decide +kernel)

theorem s13077 : Column true 1 0 230 231 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16871 : Column true 7 1 30 32 :=
  table_pass (by decide +kernel)

theorem s17287 : Column true 8 3 65 71 :=
  table_pass (by decide +kernel)

theorem s18443 : Column true 13 6 55 61 :=
  table_pass (by decide +kernel)

theorem s7606 : Column false 9 4 22 23 :=
  table_pass (by decide +kernel)

theorem s16760 : Column true 7 0 31 33 :=
  table_pass (by decide +kernel)

theorem s2011 : Chip ⟨false,1,0,10⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2012 : Chip ⟨false,1,0,10⟩ 1 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2013 : Chip ⟨false,1,0,10⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2014 : Chip ⟨false,1,0,10⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2010 : Ticket.Board ⟨false,1,0,10⟩ 1 0 :=
  board_join (by decide +kernel) s2011 s2012 s2013 s2014

theorem s16307 : Column true 5 2 45 46 :=
  table_pass (by decide +kernel)

theorem s19239 : Column true 23 4 23 31 :=
  table_pass (by decide +kernel)

theorem s18302 : Column true 13 1 60 66 :=
  table_pass (by decide +kernel)

theorem s18881 : Column true 18 1 49 59 :=
  table_pass (by decide +kernel)

theorem s16082 : Column true 5 1 114 118 :=
  table_pass (by decide +kernel)

theorem s19024 : Column true 19 8 29 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6914 : Column false 7 1 196 208 :=
  table_pass (by decide +kernel)

theorem s4747 : Column false 3 0 131 146 :=
  table_pass (by decide +kernel)

theorem s3315 : Column false 1 0 535 541 :=
  table_pass (by decide +kernel)

theorem s8282 : Column false 13 2 81 95 :=
  table_pass (by decide +kernel)

theorem s8929 : Column false 19 2 53 63 :=
  table_pass (by decide +kernel)

theorem s3966 : Column false 2 0 97 101 :=
  table_pass (by decide +kernel)

theorem s14389 : Ticket.Board ⟨true,2,1,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8634 : Column false 15 5 84 96 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15903 : Ticket.Board ⟨true,5,1,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15462 : Column true 3 1 270 274 :=
  table_pass (by decide +kernel)

theorem s3176 : Column false 1 0 179 181 :=
  table_pass (by decide +kernel)

theorem s16192 : Ticket.Board ⟨true,5,2,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8382 : Column false 13 5 99 111 :=
  table_pass (by decide +kernel)

theorem s6526 : Column false 6 1 217 233 :=
  table_pass (by decide +kernel)

theorem s16653 : Column true 6 2 149 155 :=
  table_pass (by decide +kernel)

theorem s3180 : Column false 1 0 185 186 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7036 : Column false 7 2 134 141 :=
  table_pass (by decide +kernel)

theorem s9586 : Column false 33 1 33 42 :=
  table_pass (by decide +kernel)

theorem s2559 : Ticket.Board ⟨false,1,0,31⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7959 : Column false 11 1 88 96 :=
  table_pass (by decide +kernel)

theorem s7371 : Column false 9 1 20 22 :=
  table_pass (by decide +kernel)

theorem s8266 : Column false 13 2 15 17 :=
  table_pass (by decide +kernel)

theorem s5476 : Column false 3 1 264 269 :=
  table_pass (by decide +kernel)

theorem s9352 : Column false 26 6 37 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18896 : Column true 18 4 18 21 :=
  table_pass (by decide +kernel)

theorem s18603 : Column true 15 2 22 23 :=
  table_pass (by decide +kernel)

theorem s8662 : Column false 15 7 61 66 :=
  table_pass (by decide +kernel)

theorem s8085 : Column false 11 4 85 93 :=
  table_pass (by decide +kernel)

theorem s2645 : Ticket.Board ⟨false,1,0,38⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6677 : Column false 6 2 193 203 :=
  table_pass (by decide +kernel)

theorem s17030 : Ticket.Board ⟨true,7,3,8⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4630 : Column false 2 1 255 261 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8696 : Column false 16 5 45 53 :=
  table_pass (by decide +kernel)

theorem s8885 : Column false 18 7 37 45 :=
  table_pass (by decide +kernel)

theorem s8924 : Column false 19 2 23 29 :=
  table_pass (by decide +kernel)

theorem s8758 : Column false 17 3 40 47 :=
  table_pass (by decide +kernel)

theorem s8406 : Column false 13 6 19 21 :=
  table_pass (by decide +kernel)

theorem s8487 : Column false 14 4 55 63 :=
  table_pass (by decide +kernel)

theorem s6089 : Column false 5 1 99 102 :=
  table_pass (by decide +kernel)

theorem s7859 : Column false 10 4 63 69 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4427 : Ticket.Board ⟨false,2,1,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9327 : Column false 25 11 32 38 :=
  table_pass (by decide +kernel)

theorem s13140 : Column true 1 0 374 377 :=
  table_pass (by decide +kernel)

theorem s5879 : Ticket.Board ⟨false,5,1,6⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5840 : Column false 5 0 46 47 :=
  table_pass (by decide +kernel)

theorem s5837 : Column false 5 0 41 42 :=
  table_pass (by decide +kernel)

theorem s7148 : Column false 7 3 34 38 :=
  table_pass (by decide +kernel)

theorem s9269 : Column false 24 7 29 35 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6145 : Ticket.Board ⟨false,5,2,6⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8224 : Column false 13 0 38 43 :=
  table_pass (by decide +kernel)

theorem s18908 : Column true 18 5 21 23 :=
  table_pass (by decide +kernel)

theorem s7499 : Column false 9 2 55 58 :=
  table_pass (by decide +kernel)

theorem s6185 : Ticket.Board ⟨false,5,2,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15588 : Ticket.Board ⟨true,4,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2223 : Ticket.Board ⟨false,1,0,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14410 : Ticket.Board ⟨true,2,1,31⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2163 : Ticket.Board ⟨false,1,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8367 : Column false 13 5 24 26 :=
  table_pass (by decide +kernel)

theorem s7184 : Column false 7 3 213 221 :=
  table_pass (by decide +kernel)

theorem s17477 : Column true 9 2 45 46 :=
  table_pass (by decide +kernel)

theorem s1809 : Ticket.Board ⟨false,1,0,6⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6512 : Column false 6 1 91 95 :=
  table_pass (by decide +kernel)

theorem s4670 : Ticket.Board ⟨false,3,0,5⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s13723 : Ticket.Board ⟨true,2,0,37⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19124 : Column true 21 7 21 23 :=
  table_pass (by decide +kernel)

theorem s6332 : Column false 5 2 94 97 :=
  table_pass (by decide +kernel)

theorem s6074 : Column false 5 1 66 67 :=
  table_pass (by decide +kernel)

theorem s13742 : Ticket.Board ⟨true,2,0,41⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18167 : Column true 11 5 42 45 :=
  table_pass (by decide +kernel)

theorem s8769 : Column false 17 4 25 27 :=
  table_pass (by decide +kernel)

theorem s8742 : Column false 17 2 27 30 :=
  table_pass (by decide +kernel)

theorem s3270 : Column false 1 0 367 370 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5141 : Ticket.Board ⟨false,3,1,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12725 : Ticket.Board ⟨true,1,0,79⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8568 : Column false 15 2 25 26 :=
  table_pass (by decide +kernel)

theorem s8567 : Column false 15 2 23 25 :=
  table_pass (by decide +kernel)

theorem s6923 : Ticket.Board ⟨false,7,2,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14461 : Ticket.Board ⟨true,2,1,43⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5694 : Column false 4 1 87 89 :=
  table_pass (by decide +kernel)

theorem s6202 : Ticket.Board ⟨false,5,2,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12784 : Ticket.Board ⟨true,1,0,89⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4376 : Ticket.Board ⟨false,2,1,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2784 : Ticket.Board ⟨false,1,0,65⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2842 : Ticket.Board ⟨false,1,0,74⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17248 : Ticket.Board ⟨true,8,3,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16572 : Ticket.Board ⟨true,6,2,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13786 : Ticket.Board ⟨true,2,0,55⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13885 : Column true 2 0 129 131 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18141 : Ticket.Board ⟨true,11,5,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16450 : Ticket.Board ⟨true,6,1,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15214 : Ticket.Board ⟨true,3,1,34⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15227 : Ticket.Board ⟨true,3,1,37⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18133 : Ticket.Board ⟨true,11,5,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2847 : Ticket.Board ⟨false,1,0,77⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15219 : Ticket.Board ⟨true,3,1,36⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7263 : Ticket.Board ⟨false,8,3,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15935 : Ticket.Board ⟨true,5,1,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3866 : Ticket.Board ⟨false,2,0,47⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16732 : Ticket.Board ⟨true,7,0,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14680 : Ticket.Board ⟨true,3,0,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5613 : Ticket.Board ⟨false,4,1,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13013 : Ticket.Board ⟨true,1,0,142⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12950 : Ticket.Board ⟨true,1,0,127⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15189 : Ticket.Board ⟨true,3,1,30⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12551 : Ticket.Board ⟨true,1,0,42⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17409 : Ticket.Board ⟨true,9,2,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7441 : Ticket.Board ⟨false,9,2,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7329 : Ticket.Board ⟨false,9,1,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s9524 : Column false 30 13 51 57 :=
  table_pass (by decide +kernel)

theorem s4525 : Ticket.Board ⟨false,2,1,49⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6246 : Ticket.Board ⟨false,5,2,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16232 : Ticket.Board ⟨true,5,2,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5967 : Ticket.Board ⟨false,5,1,16⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s18417 : Ticket.Board ⟨true,13,6,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17736 : Ticket.Board ⟨true,10,2,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17106 : Ticket.Board ⟨true,7,3,22⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6878 : Column false 7 1 34 36 :=
  table_pass (by decide +kernel)

theorem s5636 : Ticket.Board ⟨false,4,1,27⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3100 : Ticket.Board ⟨false,1,0,130⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17196 : Ticket.Board ⟨true,8,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15756 : Ticket.Board ⟨true,5,0,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7580 : Ticket.Board ⟨false,9,4,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14402 : Ticket.Board ⟨true,2,1,27⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7929 : Ticket.Board ⟨false,11,1,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3944 : Ticket.Board ⟨false,2,0,71⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5664 : Ticket.Board ⟨false,4,1,33⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6266 : Ticket.Board ⟨false,5,2,27⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18550 : Ticket.Board ⟨true,14,7,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8179 : Ticket.Board ⟨false,12,5,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18090 : Ticket.Board ⟨true,11,4,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7471 : Ticket.Board ⟨false,9,2,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15232 : Ticket.Board ⟨true,3,1,37⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5380 : Ticket.Board ⟨false,3,1,57⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s19760 : Column true 39 4 39 40 :=
  table_pass (by decide +kernel)

theorem s8009 : Ticket.Board ⟨false,11,3,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4667 : Ticket.Board ⟨false,3,0,5⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6281 : Ticket.Board ⟨false,5,2,31⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3765 : Ticket.Board ⟨false,2,0,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8344 : Ticket.Board ⟨false,13,5,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15294 : Ticket.Board ⟨true,3,1,46⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15346 : Ticket.Board ⟨true,3,1,53⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17443 : Ticket.Board ⟨true,9,2,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9446 : Column false 28 11 59 60 :=
  table_pass (by decide +kernel)

theorem s6030 : Ticket.Board ⟨false,5,1,28⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16020 : Ticket.Board ⟨true,5,1,28⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12676 : Ticket.Board ⟨true,1,0,70⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7125 : Ticket.Board ⟨false,7,3,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12740 : Ticket.Board ⟨true,1,0,82⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7114 : Ticket.Board ⟨false,7,3,20⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14534 : Ticket.Board ⟨true,2,1,69⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3842 : Ticket.Board ⟨false,2,0,41⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5780 : Ticket.Board ⟨false,5,0,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3775 : Ticket.Board ⟨false,2,0,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12954 : Ticket.Board ⟨true,1,0,127⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3063 : Ticket.Board ⟨false,1,0,119⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2867 : Column false 1 0 80 82 :=
  table_pass (by decide +kernel)

theorem s5289 : Column false 3 1 42 44 :=
  table_pass (by decide +kernel)

theorem s7067 : Column false 7 3 11 13 :=
  table_pass (by decide +kernel)

theorem s9273 : Column false 24 8 24 67 :=
  table_pass (by decide +kernel)

theorem s9754 : Column false 40 18 40 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9830 : Column false 44 8 44 37 :=
  table_pass (by decide +kernel)

theorem s12873 : Column true 1 0 108 109 :=
  table_pass (by decide +kernel)

theorem s15497 : Column true 4 0 4 384 :=
  table_pass (by decide +kernel)

theorem s17190 : Column true 8 1 14 15 :=
  table_pass (by decide +kernel)

theorem s19320 : Column true 24 12 24 70 :=
  table_pass (by decide +kernel)

theorem s19797 : Column true 41 0 41 38 :=
  table_pass (by decide +kernel)

theorem s19872 : Column true 44 10 44 38 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
