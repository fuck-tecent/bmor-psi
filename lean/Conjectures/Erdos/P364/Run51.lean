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
theorem s11463 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11464 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11462 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s11463 s11464

theorem s11466 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11467 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11465 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s11466 s11467

theorem s11461 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s11462 s11465

theorem s11470 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11471 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11469 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s11470 s11471

theorem s11472 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11468 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [true] :=
  chip_split (by decide +kernel) s11469 s11472

theorem s11460 : Chip ⟨true,1,0,5⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s11461 s11468

theorem s11476 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11477 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11475 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s11476 s11477

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11479 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11480 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11478 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s11479 s11480

theorem s11474 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [false] :=
  chip_split (by decide +kernel) s11475 s11478

theorem s11483 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11484 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11482 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s11483 s11484

theorem s11485 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11481 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [true] :=
  chip_split (by decide +kernel) s11482 s11485

theorem s11473 : Chip ⟨true,1,0,5⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s11474 s11481

theorem s11486 : Chip ⟨true,1,0,5⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11487 : Chip ⟨true,1,0,5⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11459 : Ticket.Board ⟨true,1,0,5⟩ 0 0 :=
  board_join (by decide +kernel) s11460 s11473 s11486 s11487

theorem s4166 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4167 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4165 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s4166 s4167

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4169 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4170 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4168 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s4169 s4170

theorem s4164 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [false] :=
  chip_split (by decide +kernel) s4165 s4168

theorem s4173 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4174 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4172 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s4173 s4174

theorem s4175 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4171 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [true] :=
  chip_split (by decide +kernel) s4172 s4175

theorem s4163 : Chip ⟨false,2,1,3⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s4164 s4171

theorem s4176 : Chip ⟨false,2,1,3⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4180 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4181 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4179 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s4180 s4181

theorem s4183 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4184 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4182 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s4183 s4184

theorem s4178 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s4179 s4182

theorem s4187 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4188 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4186 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s4187 s4188

theorem s4189 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s4185 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s4186 s4189

theorem s4177 : Chip ⟨false,2,1,3⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s4178 s4185

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4190 : Chip ⟨false,2,1,3⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4162 : Ticket.Board ⟨false,2,1,3⟩ 2 0 :=
  board_join (by decide +kernel) s4163 s4176 s4177 s4190

theorem s1921 : Chip ⟨false,1,0,7⟩ 2 0 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1922 : Chip ⟨false,1,0,7⟩ 2 0 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1920 : Chip ⟨false,1,0,7⟩ 2 0 1 2 [false] :=
  chip_split (by decide +kernel) s1921 s1922

theorem s1924 : Chip ⟨false,1,0,7⟩ 2 0 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1925 : Chip ⟨false,1,0,7⟩ 2 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1923 : Chip ⟨false,1,0,7⟩ 2 0 1 2 [true] :=
  chip_split (by decide +kernel) s1924 s1925

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1919 : Chip ⟨false,1,0,7⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s1920 s1923

theorem s1926 : Chip ⟨false,1,0,7⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1929 : Chip ⟨false,1,0,7⟩ 2 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1930 : Chip ⟨false,1,0,7⟩ 2 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1928 : Chip ⟨false,1,0,7⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s1929 s1930

theorem s1932 : Chip ⟨false,1,0,7⟩ 2 0 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1933 : Chip ⟨false,1,0,7⟩ 2 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1931 : Chip ⟨false,1,0,7⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s1932 s1933

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1927 : Chip ⟨false,1,0,7⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s1928 s1931

theorem s1934 : Chip ⟨false,1,0,7⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1918 : Ticket.Board ⟨false,1,0,7⟩ 2 0 :=
  board_join (by decide +kernel) s1919 s1926 s1927 s1934

theorem s12035 : Chip ⟨true,1,0,13⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12036 : Chip ⟨true,1,0,13⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12034 : Chip ⟨true,1,0,13⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s12035 s12036

theorem s12037 : Chip ⟨true,1,0,13⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12039 : Chip ⟨true,1,0,13⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12040 : Chip ⟨true,1,0,13⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12038 : Chip ⟨true,1,0,13⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s12039 s12040

theorem s12041 : Chip ⟨true,1,0,13⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12033 : Ticket.Board ⟨true,1,0,13⟩ 2 0 :=
  board_join (by decide +kernel) s12034 s12037 s12038 s12041

theorem s13398 : Chip ⟨true,2,0,5⟩ 1 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s13399 : Chip ⟨true,2,0,5⟩ 1 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s13397 : Chip ⟨true,2,0,5⟩ 1 2 1 2 [] :=
  chip_split (by decide +kernel) s13398 s13399

theorem s13400 : Chip ⟨true,2,0,5⟩ 1 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13402 : Chip ⟨true,2,0,5⟩ 1 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13403 : Chip ⟨true,2,0,5⟩ 1 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13401 : Chip ⟨true,2,0,5⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s13402 s13403

theorem s13404 : Chip ⟨true,2,0,5⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13396 : Ticket.Board ⟨true,2,0,5⟩ 1 2 :=
  board_join (by decide +kernel) s13397 s13400 s13401 s13404

theorem s11698 : Chip ⟨true,1,0,6⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11700 : Chip ⟨true,1,0,6⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11701 : Chip ⟨true,1,0,6⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11699 : Chip ⟨true,1,0,6⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s11700 s11701

theorem s11703 : Chip ⟨true,1,0,6⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11704 : Chip ⟨true,1,0,6⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11702 : Chip ⟨true,1,0,6⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s11703 s11704

theorem s11705 : Chip ⟨true,1,0,6⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11697 : Ticket.Board ⟨true,1,0,6⟩ 2 2 :=
  board_join (by decide +kernel) s11698 s11699 s11702 s11705

theorem s13959 : Column true 2 0 709 731 :=
  table_pass (by decide +kernel)

theorem s3396 : Column false 1 0 1302 1317 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4860 : Chip ⟨false,3,1,5⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4862 : Chip ⟨false,3,1,5⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4863 : Chip ⟨false,3,1,5⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4861 : Chip ⟨false,3,1,5⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s4862 s4863

theorem s4865 : Chip ⟨false,3,1,5⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4866 : Chip ⟨false,3,1,5⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4864 : Chip ⟨false,3,1,5⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s4865 s4866

theorem s4867 : Chip ⟨false,3,1,5⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4859 : Ticket.Board ⟨false,3,1,5⟩ 0 1 :=
  board_join (by decide +kernel) s4860 s4861 s4864 s4867

theorem s4034 : Column false 2 0 511 533 :=
  table_pass (by decide +kernel)

theorem s4036 : Column false 2 0 551 565 :=
  table_pass (by decide +kernel)

theorem s13197 : Column true 1 0 622 629 :=
  table_pass (by decide +kernel)

theorem s2363 : Chip ⟨false,1,0,19⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2364 : Chip ⟨false,1,0,19⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2362 : Chip ⟨false,1,0,19⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s2363 s2364

theorem s2365 : Chip ⟨false,1,0,19⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2367 : Chip ⟨false,1,0,19⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2368 : Chip ⟨false,1,0,19⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2366 : Chip ⟨false,1,0,19⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s2367 s2368

theorem s2369 : Chip ⟨false,1,0,19⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2361 : Ticket.Board ⟨false,1,0,19⟩ 2 1 :=
  board_join (by decide +kernel) s2362 s2365 s2366 s2369

theorem s3419 : Chip ⟨false,2,0,3⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3420 : Chip ⟨false,2,0,3⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3421 : Chip ⟨false,2,0,3⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3422 : Chip ⟨false,2,0,3⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3418 : Ticket.Board ⟨false,2,0,3⟩ 0 1 :=
  board_join (by decide +kernel) s3419 s3420 s3421 s3422

theorem s17335 : Column true 9 1 19 20 :=
  table_pass (by decide +kernel)

theorem s15020 : Chip ⟨true,3,1,10⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15021 : Chip ⟨true,3,1,10⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15022 : Chip ⟨true,3,1,10⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15023 : Chip ⟨true,3,1,10⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15019 : Ticket.Board ⟨true,3,1,10⟩ 0 1 :=
  board_join (by decide +kernel) s15020 s15021 s15022 s15023

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18816 : Column true 17 4 75 87 :=
  table_pass (by decide +kernel)

theorem s14590 : Column true 2 1 241 247 :=
  table_pass (by decide +kernel)

theorem s17858 : Column true 10 4 121 141 :=
  table_pass (by decide +kernel)

theorem s19620 : Column true 32 15 32 49 :=
  table_pass (by decide +kernel)

theorem s18871 : Column true 17 8 82 94 :=
  table_pass (by decide +kernel)

theorem s18363 : Column true 13 4 15 17 :=
  table_pass (by decide +kernel)

theorem s3708 : Chip ⟨false,2,0,13⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3709 : Chip ⟨false,2,0,13⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3710 : Chip ⟨false,2,0,13⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3711 : Chip ⟨false,2,0,13⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3707 : Ticket.Board ⟨false,2,0,13⟩ 2 2 :=
  board_join (by decide +kernel) s3708 s3709 s3710 s3711

theorem s14714 : Column true 3 0 130 143 :=
  table_pass (by decide +kernel)

theorem s5037 : Chip ⟨false,3,1,9⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5038 : Chip ⟨false,3,1,9⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5039 : Chip ⟨false,3,1,9⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5040 : Chip ⟨false,3,1,9⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5036 : Ticket.Board ⟨false,3,1,9⟩ 2 1 :=
  board_join (by decide +kernel) s5037 s5038 s5039 s5040

theorem s4579 : Column false 2 1 68 71 :=
  table_pass (by decide +kernel)

theorem s19254 : Column true 23 6 47 59 :=
  table_pass (by decide +kernel)

theorem s17017 : Column true 7 2 111 118 :=
  table_pass (by decide +kernel)

theorem s18344 : Column true 13 3 50 56 :=
  table_pass (by decide +kernel)

theorem s17463 : Column true 9 2 23 25 :=
  table_pass (by decide +kernel)

theorem s15491 : Column true 3 1 461 469 :=
  table_pass (by decide +kernel)

theorem s19322 : Column true 25 1 25 32 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18953 : Column true 19 1 24 30 :=
  table_pass (by decide +kernel)

theorem s19268 : Column true 23 9 23 28 :=
  table_pass (by decide +kernel)

theorem s19118 : Column true 21 5 51 58 :=
  table_pass (by decide +kernel)

theorem s19185 : Column true 22 5 55 71 :=
  table_pass (by decide +kernel)

theorem s18725 : Column true 16 3 55 67 :=
  table_pass (by decide +kernel)

theorem s19069 : Column true 20 9 25 35 :=
  table_pass (by decide +kernel)

theorem s18318 : Column true 13 2 30 35 :=
  table_pass (by decide +kernel)

theorem s18797 : Column true 17 3 47 58 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19078 : Column true 21 1 21 24 :=
  table_pass (by decide +kernel)

theorem s19014 : Column true 19 7 32 38 :=
  table_pass (by decide +kernel)

theorem s18322 : Column true 13 2 51 57 :=
  table_pass (by decide +kernel)

theorem s16642 : Column true 6 2 87 91 :=
  table_pass (by decide +kernel)

theorem s16776 : Column true 7 0 74 82 :=
  table_pass (by decide +kernel)

theorem s19138 : Column true 21 8 26 29 :=
  table_pass (by decide +kernel)

theorem s18859 : Column true 17 8 17 21 :=
  table_pass (by decide +kernel)

theorem s17978 : Column true 11 1 48 52 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18376 : Column true 13 4 45 50 :=
  table_pass (by decide +kernel)

theorem s18009 : Column true 11 2 26 30 :=
  table_pass (by decide +kernel)

theorem s16499 : Column true 6 1 83 87 :=
  table_pass (by decide +kernel)

theorem s9302 : Column false 25 4 45 57 :=
  table_pass (by decide +kernel)

theorem s14565 : Column true 2 1 129 133 :=
  table_pass (by decide +kernel)

theorem s9340 : Column false 26 1 41 60 :=
  table_pass (by decide +kernel)

theorem s19187 : Column true 22 6 29 35 :=
  table_pass (by decide +kernel)

theorem s3191 : Column false 1 0 202 203 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17208 : Column true 8 1 33 37 :=
  table_pass (by decide +kernel)

theorem s16182 : Ticket.Board ⟨true,5,2,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5494 : Column false 3 1 384 393 :=
  table_pass (by decide +kernel)

theorem s15569 : Ticket.Board ⟨true,4,1,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9502 : Column false 30 2 39 51 :=
  table_pass (by decide +kernel)

theorem s8789 : Column false 17 5 51 60 :=
  table_pass (by decide +kernel)

theorem s7249 : Column false 8 1 105 117 :=
  table_pass (by decide +kernel)

theorem s9571 : Column false 32 5 32 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3202 : Column false 1 0 218 219 :=
  table_pass (by decide +kernel)

theorem s18536 : Column true 14 6 31 35 :=
  table_pass (by decide +kernel)

theorem s18642 : Column true 15 4 35 39 :=
  table_pass (by decide +kernel)

theorem s8817 : Column false 17 7 64 75 :=
  table_pass (by decide +kernel)

theorem s8866 : Column false 18 4 65 75 :=
  table_pass (by decide +kernel)

theorem s3308 : Column false 1 0 505 509 :=
  table_pass (by decide +kernel)

theorem s8613 : Column false 15 4 73 79 :=
  table_pass (by decide +kernel)

theorem s8080 : Column false 11 4 55 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9019 : Column false 20 5 20 29 :=
  table_pass (by decide +kernel)

theorem s7719 : Column false 10 1 71 81 :=
  table_pass (by decide +kernel)

theorem s4947 : Ticket.Board ⟨false,3,1,6⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7408 : Column false 9 1 124 131 :=
  table_pass (by decide +kernel)

theorem s18807 : Column true 17 4 25 27 :=
  table_pass (by decide +kernel)

theorem s7497 : Column false 9 2 50 53 :=
  table_pass (by decide +kernel)

theorem s8555 : Column false 15 1 61 66 :=
  table_pass (by decide +kernel)

theorem s18781 : Column true 17 2 31 34 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15087 : Ticket.Board ⟨true,3,1,16⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8194 : Column false 12 5 21 23 :=
  table_pass (by decide +kernel)

theorem s5467 : Column false 3 1 222 226 :=
  table_pass (by decide +kernel)

theorem s16065 : Column true 5 1 66 67 :=
  table_pass (by decide +kernel)

theorem s18522 : Column true 14 5 33 37 :=
  table_pass (by decide +kernel)

theorem s6065 : Column false 5 1 48 50 :=
  table_pass (by decide +kernel)

theorem s6313 : Column false 5 2 54 55 :=
  table_pass (by decide +kernel)

theorem s17471 : Column true 9 2 35 37 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6703 : Column false 6 3 125 155 :=
  table_pass (by decide +kernel)

theorem s8828 : Column false 17 8 49 55 :=
  table_pass (by decide +kernel)

theorem s5082 : Ticket.Board ⟨false,3,1,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5704 : Column false 4 1 131 141 :=
  table_pass (by decide +kernel)

theorem s16077 : Column true 5 1 94 96 :=
  table_pass (by decide +kernel)

theorem s6646 : Column false 6 2 47 49 :=
  table_pass (by decide +kernel)

theorem s15085 : Ticket.Board ⟨true,3,1,16⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8889 : Column false 18 7 77 89 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4437 : Ticket.Board ⟨false,2,1,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15425 : Column true 3 1 149 150 :=
  table_pass (by decide +kernel)

theorem s18163 : Column true 11 5 34 36 :=
  table_pass (by decide +kernel)

theorem s8167 : Column false 12 3 85 119 :=
  table_pass (by decide +kernel)

theorem s12634 : Ticket.Board ⟨true,1,0,61⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8575 : Column false 15 2 38 41 :=
  table_pass (by decide +kernel)

theorem s17212 : Column true 8 1 49 51 :=
  table_pass (by decide +kernel)

theorem s15102 : Ticket.Board ⟨true,3,1,20⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9036 : Column false 20 9 71 81 :=
  table_pass (by decide +kernel)

theorem s12256 : Ticket.Board ⟨true,1,0,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8525 : Column false 14 7 27 31 :=
  table_pass (by decide +kernel)

theorem s9595 : Column false 33 6 33 48 :=
  table_pass (by decide +kernel)

theorem s7674 : Column false 10 0 29 31 :=
  table_pass (by decide +kernel)

theorem s8123 : Column false 11 5 40 42 :=
  table_pass (by decide +kernel)

theorem s15151 : Ticket.Board ⟨true,3,1,25⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12687 : Ticket.Board ⟨true,1,0,71⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16269 : Column true 5 2 28 30 :=
  table_pass (by decide +kernel)

theorem s15144 : Ticket.Board ⟨true,3,1,25⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6500 : Column false 6 1 55 57 :=
  table_pass (by decide +kernel)

theorem s13871 : Column true 2 0 93 95 :=
  table_pass (by decide +kernel)

theorem s5421 : Column false 3 1 112 114 :=
  table_pass (by decide +kernel)

theorem s2737 : Ticket.Board ⟨false,1,0,55⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5692 : Column false 4 1 81 83 :=
  table_pass (by decide +kernel)

theorem s15960 : Ticket.Board ⟨true,5,1,16⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19815 : Column true 41 18 41 46 :=
  table_pass (by decide +kernel)

theorem s5428 : Column false 3 1 124 125 :=
  table_pass (by decide +kernel)

theorem s17526 : Ticket.Board ⟨true,9,4,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13065 : Column true 1 0 213 214 :=
  table_pass (by decide +kernel)

theorem s8200 : Column false 12 5 35 37 :=
  table_pass (by decide +kernel)

theorem s18002 : Column true 11 2 17 18 :=
  table_pass (by decide +kernel)

theorem s15615 : Ticket.Board ⟨true,4,1,23⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2789 : Ticket.Board ⟨false,1,0,65⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7534 : Ticket.Board ⟨false,9,4,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17868 : Ticket.Board ⟨true,10,5,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15783 : Ticket.Board ⟨true,5,0,22⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12827 : Ticket.Board ⟨true,1,0,97⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2815 : Ticket.Board ⟨false,1,0,71⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2869 : Ticket.Board ⟨false,1,0,82⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2831 : Ticket.Board ⟨false,1,0,73⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5165 : Ticket.Board ⟨false,3,1,25⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15625 : Ticket.Board ⟨true,4,1,27⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5201 : Ticket.Board ⟨false,3,1,29⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7416 : Ticket.Board ⟨false,9,2,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14643 : Ticket.Board ⟨true,3,0,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9498 : Column false 30 0 30 52 :=
  table_pass (by decide +kernel)

theorem s16961 : Ticket.Board ⟨true,7,2,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2885 : Ticket.Board ⟨false,1,0,83⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3859 : Ticket.Board ⟨false,2,0,47⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8505 : Column false 14 6 14 17 :=
  table_pass (by decide +kernel)

theorem s16426 : Ticket.Board ⟨true,6,1,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2911 : Ticket.Board ⟨false,1,0,89⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6736 : Ticket.Board ⟨false,7,0,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7814 : Ticket.Board ⟨false,10,4,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16742 : Ticket.Board ⟨true,7,0,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9074 : Column false 21 4 70 74 :=
  table_pass (by decide +kernel)

theorem s4686 : Ticket.Board ⟨false,3,0,10⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13857 : Ticket.Board ⟨true,2,0,77⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5799 : Ticket.Board ⟨false,5,0,22⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17558 : Ticket.Board ⟨true,9,4,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2495 : Ticket.Board ⟨false,1,0,26⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15341 : Ticket.Board ⟨true,3,1,53⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3056 : Ticket.Board ⟨false,1,0,118⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16856 : Ticket.Board ⟨true,7,1,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17743 : Ticket.Board ⟨true,10,2,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16297 : Ticket.Board ⟨true,5,2,34⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18240 : Ticket.Board ⟨true,12,5,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17185 : Ticket.Board ⟨true,8,1,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3029 : Ticket.Board ⟨false,1,0,113⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5816 : Ticket.Board ⟨false,5,0,23⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17694 : Ticket.Board ⟨true,10,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4714 : Ticket.Board ⟨false,3,0,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7192 : Ticket.Board ⟨false,8,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5281 : Ticket.Board ⟨false,3,1,41⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18553 : Ticket.Board ⟨true,14,7,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7602 : Ticket.Board ⟨false,9,4,18⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17898 : Ticket.Board ⟨true,11,0,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3111 : Ticket.Board ⟨false,1,0,131⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4396 : Ticket.Board ⟨false,2,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17912 : Ticket.Board ⟨true,11,0,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5669 : Ticket.Board ⟨false,4,1,35⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17043 : Ticket.Board ⟨true,7,3,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6298 : Ticket.Board ⟨false,5,2,34⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7470 : Ticket.Board ⟨false,9,2,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7001 : Ticket.Board ⟨false,7,2,26⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7220 : Ticket.Board ⟨false,8,1,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9704 : Column false 38 8 38 43 :=
  table_pass (by decide +kernel)

theorem s17109 : Ticket.Board ⟨true,7,3,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7577 : Ticket.Board ⟨false,9,4,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6471 : Ticket.Board ⟨false,6,1,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9797 : Column false 42 19 42 46 :=
  table_pass (by decide +kernel)

theorem s8175 : Ticket.Board ⟨false,12,5,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12610 : Ticket.Board ⟨true,1,0,58⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2386 : Ticket.Board ⟨false,1,0,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7072 : Ticket.Board ⟨false,7,3,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17086 : Ticket.Board ⟨true,7,3,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5659 : Ticket.Board ⟨false,4,1,33⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5769 : Ticket.Board ⟨false,5,0,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12761 : Ticket.Board ⟨true,1,0,85⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9632 : Column false 34 15 51 52 :=
  table_pass (by decide +kernel)

theorem s2903 : Ticket.Board ⟨false,1,0,86⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7598 : Ticket.Board ⟨false,9,4,18⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5803 : Ticket.Board ⟨false,5,0,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3012 : Ticket.Board ⟨false,1,0,109⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6756 : Ticket.Board ⟨false,7,0,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4557 : Column false 2 1 56 57 :=
  table_pass (by decide +kernel)

theorem s6584 : Column false 6 2 20 21 :=
  table_pass (by decide +kernel)

theorem s8690 : Column false 16 4 16 97 :=
  table_pass (by decide +kernel)

theorem s9719 : Column false 39 3 39 40 :=
  table_pass (by decide +kernel)

theorem s9810 : Column false 43 10 43 39 :=
  table_pass (by decide +kernel)

theorem s12247 : Column true 1 0 20 21 :=
  table_pass (by decide +kernel)

theorem s14650 : Column true 3 0 8 10 :=
  table_pass (by decide +kernel)

theorem s16664 : Column true 6 3 6 7 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18750 : Column true 16 8 16 100 :=
  table_pass (by decide +kernel)

theorem s19776 : Column true 40 0 40 39 :=
  table_pass (by decide +kernel)

theorem s19852 : Column true 43 12 43 40 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
