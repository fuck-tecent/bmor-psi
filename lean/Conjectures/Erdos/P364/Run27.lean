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
theorem s11362 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11363 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11361 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s11362 s11363

theorem s11365 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11366 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11364 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s11365 s11366

theorem s11360 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [false] :=
  chip_split (by decide +kernel) s11361 s11364

theorem s11369 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11370 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11368 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s11369 s11370

theorem s11372 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11373 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11371 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [true,true] :=
  chip_split (by decide +kernel) s11372 s11373

theorem s11367 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [true] :=
  chip_split (by decide +kernel) s11368 s11371

theorem s11359 : Chip ⟨true,1,0,3⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s11360 s11367

theorem s11374 : Chip ⟨true,1,0,3⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11378 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11379 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11377 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s11378 s11379

theorem s11381 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11382 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11380 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s11381 s11382

theorem s11376 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [false] :=
  chip_split (by decide +kernel) s11377 s11380

theorem s11385 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11386 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11384 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s11385 s11386

theorem s11388 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [false,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11389 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [true,true,true] :=
  chip_cruise (by decide +kernel)

theorem s11387 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [true,true] :=
  chip_split (by decide +kernel) s11388 s11389

theorem s11383 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [true] :=
  chip_split (by decide +kernel) s11384 s11387

theorem s11375 : Chip ⟨true,1,0,3⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s11376 s11383

theorem s11390 : Chip ⟨true,1,0,3⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11358 : Ticket.Board ⟨true,1,0,3⟩ 2 0 :=
  board_join (by decide +kernel) s11359 s11374 s11375 s11390

theorem s1843 : Chip ⟨false,1,0,7⟩ 0 0 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1844 : Chip ⟨false,1,0,7⟩ 0 0 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1842 : Chip ⟨false,1,0,7⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s1843 s1844

theorem s1846 : Chip ⟨false,1,0,7⟩ 0 0 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1847 : Chip ⟨false,1,0,7⟩ 0 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1845 : Chip ⟨false,1,0,7⟩ 0 0 1 2 [true] :=
  chip_split (by decide +kernel) s1846 s1847

theorem s1841 : Chip ⟨false,1,0,7⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s1842 s1845

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1850 : Chip ⟨false,1,0,7⟩ 0 0 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1851 : Chip ⟨false,1,0,7⟩ 0 0 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1849 : Chip ⟨false,1,0,7⟩ 0 0 1 1 [false] :=
  chip_split (by decide +kernel) s1850 s1851

theorem s1853 : Chip ⟨false,1,0,7⟩ 0 0 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1854 : Chip ⟨false,1,0,7⟩ 0 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1852 : Chip ⟨false,1,0,7⟩ 0 0 1 1 [true] :=
  chip_split (by decide +kernel) s1853 s1854

theorem s1848 : Chip ⟨false,1,0,7⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s1849 s1852

theorem s1855 : Chip ⟨false,1,0,7⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1856 : Chip ⟨false,1,0,7⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1840 : Ticket.Board ⟨false,1,0,7⟩ 0 0 :=
  board_join (by decide +kernel) s1841 s1848 s1855 s1856

theorem s12005 : Chip ⟨true,1,0,13⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12006 : Chip ⟨true,1,0,13⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12004 : Chip ⟨true,1,0,13⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s12005 s12006

theorem s12008 : Chip ⟨true,1,0,13⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12009 : Chip ⟨true,1,0,13⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12007 : Chip ⟨true,1,0,13⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s12008 s12009

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12010 : Chip ⟨true,1,0,13⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12011 : Chip ⟨true,1,0,13⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12003 : Ticket.Board ⟨true,1,0,13⟩ 0 0 :=
  board_join (by decide +kernel) s12004 s12007 s12010 s12011

theorem s13255 : Column true 1 0 1187 1201 :=
  table_pass (by decide +kernel)

theorem s14895 : Chip ⟨true,3,1,6⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14896 : Chip ⟨true,3,1,6⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14894 : Chip ⟨true,3,1,6⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s14895 s14896

theorem s14897 : Chip ⟨true,3,1,6⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14899 : Chip ⟨true,3,1,6⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14900 : Chip ⟨true,3,1,6⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14898 : Chip ⟨true,3,1,6⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s14899 s14900

theorem s14901 : Chip ⟨true,3,1,6⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14893 : Ticket.Board ⟨true,3,1,6⟩ 0 2 :=
  board_join (by decide +kernel) s14894 s14897 s14898 s14901

theorem s12266 : Chip ⟨true,1,0,22⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12267 : Chip ⟨true,1,0,22⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12269 : Chip ⟨true,1,0,22⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12270 : Chip ⟨true,1,0,22⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12268 : Chip ⟨true,1,0,22⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s12269 s12270

theorem s12271 : Chip ⟨true,1,0,22⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12265 : Ticket.Board ⟨true,1,0,22⟩ 0 1 :=
  board_join (by decide +kernel) s12266 s12267 s12268 s12271

theorem s4657 : Column false 2 1 655 677 :=
  table_pass (by decide +kernel)

theorem s4660 : Column false 2 1 727 747 :=
  table_pass (by decide +kernel)

theorem s14991 : Chip ⟨true,3,1,9⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14992 : Chip ⟨true,3,1,9⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14993 : Chip ⟨true,3,1,9⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14994 : Chip ⟨true,3,1,9⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14990 : Ticket.Board ⟨true,3,1,9⟩ 0 2 :=
  board_join (by decide +kernel) s14991 s14992 s14993 s14994

theorem s16128 : Chip ⟨true,5,2,6⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s16129 : Chip ⟨true,5,2,6⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16130 : Chip ⟨true,5,2,6⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16131 : Chip ⟨true,5,2,6⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s16127 : Ticket.Board ⟨true,5,2,6⟩ 0 2 :=
  board_join (by decide +kernel) s16128 s16129 s16130 s16131

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13016 : Column true 1 0 145 146 :=
  table_pass (by decide +kernel)

theorem s5550 : Chip ⟨false,4,1,5⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s5551 : Chip ⟨false,4,1,5⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s5549 : Chip ⟨false,4,1,5⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s5550 s5551

theorem s5553 : Chip ⟨false,4,1,5⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s5554 : Chip ⟨false,4,1,5⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s5552 : Chip ⟨false,4,1,5⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s5553 s5554

theorem s5555 : Chip ⟨false,4,1,5⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5556 : Chip ⟨false,4,1,5⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5548 : Ticket.Board ⟨false,4,1,5⟩ 2 1 :=
  board_join (by decide +kernel) s5549 s5552 s5555 s5556

theorem s18288 : Column true 13 1 15 18 :=
  table_pass (by decide +kernel)

theorem s18179 : Column true 11 5 120 133 :=
  table_pass (by decide +kernel)

theorem s17940 : Column true 11 0 119 137 :=
  table_pass (by decide +kernel)

theorem s18681 : Column true 15 7 17 18 :=
  table_pass (by decide +kernel)

theorem s18759 : Column true 17 0 59 70 :=
  table_pass (by decide +kernel)

theorem s16517 : Column true 6 1 227 245 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12426 : Ticket.Board ⟨true,1,0,31⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18619 : Column true 15 2 74 82 :=
  table_pass (by decide +kernel)

theorem s18461 : Column true 14 0 73 93 :=
  table_pass (by decide +kernel)

theorem s19279 : Column true 23 10 46 57 :=
  table_pass (by decide +kernel)

theorem s18531 : Column true 14 6 19 21 :=
  table_pass (by decide +kernel)

theorem s17773 : Column true 10 2 125 141 :=
  table_pass (by decide +kernel)

theorem s13069 : Column true 1 0 218 219 :=
  table_pass (by decide +kernel)

theorem s17225 : Column true 8 1 153 169 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14762 : Ticket.Board ⟨true,3,1,4⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s19343 : Column true 25 6 35 43 :=
  table_pass (by decide +kernel)

theorem s6130 : Chip ⟨false,5,2,6⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s6131 : Chip ⟨false,5,2,6⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s6132 : Chip ⟨false,5,2,6⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s6133 : Chip ⟨false,5,2,6⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s6129 : Ticket.Board ⟨false,5,2,6⟩ 0 0 :=
  board_join (by decide +kernel) s6130 s6131 s6132 s6133

theorem s19668 : Column true 34 12 34 50 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4990 : Chip ⟨false,3,1,8⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4991 : Chip ⟨false,3,1,8⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4992 : Chip ⟨false,3,1,8⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4993 : Chip ⟨false,3,1,8⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4989 : Ticket.Board ⟨false,3,1,8⟩ 0 2 :=
  board_join (by decide +kernel) s4990 s4991 s4992 s4993

theorem s19057 : Column true 20 5 29 39 :=
  table_pass (by decide +kernel)

theorem s18101 : Column true 11 4 21 22 :=
  table_pass (by decide +kernel)

theorem s17464 : Column true 9 2 25 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18739 : Column true 16 7 16 19 :=
  table_pass (by decide +kernel)

theorem s19463 : Column true 27 13 36 41 :=
  table_pass (by decide +kernel)

theorem s17369 : Column true 9 1 102 107 :=
  table_pass (by decide +kernel)

theorem s3510 : Chip ⟨false,2,0,5⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3511 : Chip ⟨false,2,0,5⟩ 1 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3512 : Chip ⟨false,2,0,5⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3513 : Chip ⟨false,2,0,5⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3509 : Ticket.Board ⟨false,2,0,5⟩ 1 2 :=
  board_join (by decide +kernel) s3510 s3511 s3512 s3513

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16343 : Column true 5 2 145 151 :=
  table_pass (by decide +kernel)

theorem s5677 : Column false 4 1 36 41 :=
  table_pass (by decide +kernel)

theorem s17291 : Column true 8 3 97 109 :=
  table_pass (by decide +kernel)

theorem s14562 : Column true 2 1 121 125 :=
  table_pass (by decide +kernel)

theorem s3167 : Column false 1 0 161 163 :=
  table_pass (by decide +kernel)

theorem s15662 : Column true 4 1 51 53 :=
  table_pass (by decide +kernel)

theorem s18832 : Column true 17 6 17 19 :=
  table_pass (by decide +kernel)

theorem s17467 : Column true 9 2 29 30 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7670 : Column false 10 0 14 19 :=
  table_pass (by decide +kernel)

theorem s9445 : Column false 28 11 39 59 :=
  table_pass (by decide +kernel)

theorem s3183 : Column false 1 0 190 191 :=
  table_pass (by decide +kernel)

theorem s14720 : Column true 3 0 235 259 :=
  table_pass (by decide +kernel)

theorem s15436 : Column true 3 1 174 177 :=
  table_pass (by decide +kernel)

theorem s8698 : Column false 16 5 65 83 :=
  table_pass (by decide +kernel)

theorem s17890 : Column true 10 5 51 57 :=
  table_pass (by decide +kernel)

theorem s9406 : Column false 27 8 42 50 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9591 : Column false 33 4 33 41 :=
  table_pass (by decide +kernel)

theorem s9374 : Column false 26 13 26 45 :=
  table_pass (by decide +kernel)

theorem s12559 : Ticket.Board ⟨true,1,0,43⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7808 : Column false 10 3 91 107 :=
  table_pass (by decide +kernel)

theorem s8612 : Column false 15 4 66 73 :=
  table_pass (by decide +kernel)

theorem s3182 : Column false 1 0 187 190 :=
  table_pass (by decide +kernel)

theorem s16060 : Column true 5 1 54 55 :=
  table_pass (by decide +kernel)

theorem s16897 : Column true 7 1 96 101 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3254 : Column false 1 0 326 329 :=
  table_pass (by decide +kernel)

theorem s15388 : Column true 3 1 96 97 :=
  table_pass (by decide +kernel)

theorem s13545 : Ticket.Board ⟨true,2,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8761 : Column false 17 3 67 76 :=
  table_pass (by decide +kernel)

theorem s18630 : Column true 15 4 17 18 :=
  table_pass (by decide +kernel)

theorem s9377 : Column false 27 1 27 33 :=
  table_pass (by decide +kernel)

theorem s18180 : Column true 11 5 133 142 :=
  table_pass (by decide +kernel)

theorem s2651 : Ticket.Board ⟨false,1,0,38⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9032 : Column false 20 9 25 35 :=
  table_pass (by decide +kernel)

theorem s7374 : Column false 9 1 24 26 :=
  table_pass (by decide +kernel)

theorem s8815 : Column false 17 7 48 55 :=
  table_pass (by decide +kernel)

theorem s4480 : Column false 2 1 34 37 :=
  table_pass (by decide +kernel)

theorem s8927 : Column false 19 2 38 45 :=
  table_pass (by decide +kernel)

theorem s16323 : Column true 5 2 75 78 :=
  table_pass (by decide +kernel)

theorem s6317 : Column false 5 2 59 63 :=
  table_pass (by decide +kernel)

theorem s2626 : Ticket.Board ⟨false,1,0,35⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9625 : Column false 34 9 34 48 :=
  table_pass (by decide +kernel)

theorem s9298 : Column false 25 3 52 62 :=
  table_pass (by decide +kernel)

theorem s8853 : Column false 18 2 55 65 :=
  table_pass (by decide +kernel)

theorem s5482 : Column false 3 1 300 305 :=
  table_pass (by decide +kernel)

theorem s5397 : Column false 3 1 76 77 :=
  table_pass (by decide +kernel)

theorem s9222 : Column false 23 7 33 37 :=
  table_pass (by decide +kernel)

theorem s9525 : Column false 30 14 30 37 :=
  table_pass (by decide +kernel)

theorem s6322 : Column false 5 2 70 75 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15082 : Ticket.Board ⟨true,3,1,16⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17606 : Column true 9 4 46 47 :=
  table_pass (by decide +kernel)

theorem s3216 : Column false 1 0 239 241 :=
  table_pass (by decide +kernel)

theorem s8267 : Column false 13 2 17 18 :=
  table_pass (by decide +kernel)

theorem s7149 : Column false 7 3 38 40 :=
  table_pass (by decide +kernel)

theorem s13909 : Column true 2 0 203 205 :=
  table_pass (by decide +kernel)

theorem s17215 : Column true 8 1 59 63 :=
  table_pass (by decide +kernel)

theorem s5473 : Column false 3 1 250 254 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8479 : Column false 14 4 21 25 :=
  table_pass (by decide +kernel)

theorem s6068 : Column false 5 1 52 54 :=
  table_pass (by decide +kernel)

theorem s17478 : Column true 9 2 46 47 :=
  table_pass (by decide +kernel)

theorem s16918 : Ticket.Board ⟨true,7,2,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6938 : Column false 7 2 12 14 :=
  table_pass (by decide +kernel)

theorem s7393 : Column false 9 1 56 59 :=
  table_pass (by decide +kernel)

theorem s18691 : Column true 15 7 30 32 :=
  table_pass (by decide +kernel)

theorem s8366 : Column false 13 5 23 24 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13714 : Ticket.Board ⟨true,2,0,35⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18202 : Column true 12 1 35 37 :=
  table_pass (by decide +kernel)

theorem s8754 : Column false 17 3 23 26 :=
  table_pass (by decide +kernel)

theorem s9414 : Column false 27 11 27 30 :=
  table_pass (by decide +kernel)

theorem s14320 : Ticket.Board ⟨true,2,1,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12668 : Ticket.Board ⟨true,1,0,67⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18774 : Column true 17 1 87 91 :=
  table_pass (by decide +kernel)

theorem s16542 : Ticket.Board ⟨true,6,2,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6334 : Column false 5 2 101 103 :=
  table_pass (by decide +kernel)

theorem s17169 : Ticket.Board ⟨true,8,1,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7853 : Column false 10 4 41 45 :=
  table_pass (by decide +kernel)

theorem s17507 : Ticket.Board ⟨true,9,4,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5699 : Column false 4 1 103 107 :=
  table_pass (by decide +kernel)

theorem s16560 : Ticket.Board ⟨true,6,2,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3092 : Column false 1 0 128 130 :=
  table_pass (by decide +kernel)

theorem s15155 : Ticket.Board ⟨true,3,1,26⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13762 : Ticket.Board ⟨true,2,0,47⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8767 : Column false 17 4 21 22 :=
  table_pass (by decide +kernel)

theorem s7387 : Column false 9 1 44 46 :=
  table_pass (by decide +kernel)

theorem s17231 : Ticket.Board ⟨true,8,3,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s19751 : Column true 38 15 38 47 :=
  table_pass (by decide +kernel)

theorem s6401 : Ticket.Board ⟨false,6,1,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8201 : Column false 12 5 37 39 :=
  table_pass (by decide +kernel)

theorem s16935 : Ticket.Board ⟨true,7,2,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4476 : Ticket.Board ⟨false,2,1,33⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s19478 : Column true 28 7 51 57 :=
  table_pass (by decide +kernel)

theorem s2799 : Ticket.Board ⟨false,1,0,67⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12886 : Ticket.Board ⟨true,1,0,110⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12828 : Ticket.Board ⟨true,1,0,97⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2816 : Ticket.Board ⟨false,1,0,71⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3837 : Ticket.Board ⟨false,2,0,41⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2833 : Ticket.Board ⟨false,1,0,73⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6552 : Ticket.Board ⟨false,6,2,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12870 : Ticket.Board ⟨true,1,0,107⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16245 : Ticket.Board ⟨true,5,2,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s19501 : Column true 29 3 50 54 :=
  table_pass (by decide +kernel)

theorem s14645 : Ticket.Board ⟨true,3,0,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16672 : Ticket.Board ⟨true,6,3,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15792 : Ticket.Board ⟨true,5,0,23⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6940 : Ticket.Board ⟨false,7,2,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14392 : Ticket.Board ⟨true,2,1,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4505 : Ticket.Board ⟨false,2,1,43⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7758 : Column false 10 2 18 21 :=
  table_pass (by decide +kernel)

theorem s5154 : Ticket.Board ⟨false,3,1,24⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15317 : Ticket.Board ⟨true,3,1,49⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17100 : Ticket.Board ⟨true,7,3,20⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2555 : Ticket.Board ⟨false,1,0,30⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5623 : Ticket.Board ⟨false,4,1,23⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2948 : Ticket.Board ⟨false,1,0,95⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17635 : Ticket.Board ⟨true,10,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15347 : Ticket.Board ⟨true,3,1,53⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17456 : Ticket.Board ⟨true,9,2,18⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6063 : Column false 5 1 44 46 :=
  table_pass (by decide +kernel)

theorem s17252 : Ticket.Board ⟨true,8,3,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19529 : Column true 29 12 55 58 :=
  table_pass (by decide +kernel)

theorem s17831 : Ticket.Board ⟨true,10,4,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8098 : Ticket.Board ⟨false,11,5,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4553 : Ticket.Board ⟨false,2,1,55⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6593 : Ticket.Board ⟨false,6,2,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17953 : Ticket.Board ⟨true,11,1,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4558 : Ticket.Board ⟨false,2,1,57⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7688 : Ticket.Board ⟨false,10,1,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3932 : Ticket.Board ⟨false,2,0,67⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2661 : Ticket.Board ⟨false,1,0,39⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17518 : Ticket.Board ⟨true,9,4,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6585 : Ticket.Board ⟨false,6,2,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18549 : Ticket.Board ⟨true,14,7,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8006 : Ticket.Board ⟨false,11,3,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16366 : Ticket.Board ⟨true,6,0,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6758 : Ticket.Board ⟨false,7,0,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7841 : Ticket.Board ⟨false,10,4,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5368 : Ticket.Board ⟨false,3,1,53⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18184 : Ticket.Board ⟨true,12,1,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s19009 : Column true 19 6 82 83 :=
  table_pass (by decide +kernel)

theorem s2560 : Ticket.Board ⟨false,1,0,31⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5263 : Ticket.Board ⟨false,3,1,38⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7699 : Ticket.Board ⟨false,10,1,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12558 : Ticket.Board ⟨true,1,0,43⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6852 : Ticket.Board ⟨false,7,1,20⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15252 : Ticket.Board ⟨true,3,1,40⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15314 : Ticket.Board ⟨true,3,1,49⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5315 : Ticket.Board ⟨false,3,1,46⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s18226 : Ticket.Board ⟨true,12,5,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5345 : Ticket.Board ⟨false,3,1,50⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9799 : Column false 42 21 42 48 :=
  table_pass (by decide +kernel)

theorem s2384 : Ticket.Board ⟨false,1,0,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13672 : Ticket.Board ⟨true,2,0,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16602 : Ticket.Board ⟨true,6,2,25⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13805 : Ticket.Board ⟨true,2,0,61⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4464 : Ticket.Board ⟨false,2,1,31⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3830 : Ticket.Board ⟨false,2,0,37⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4699 : Ticket.Board ⟨false,3,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2862 : Ticket.Board ⟨false,1,0,79⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12900 : Ticket.Board ⟨true,1,0,113⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3873 : Ticket.Board ⟨false,2,0,53⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13021 : Ticket.Board ⟨true,1,0,146⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3154 : Ticket.Board ⟨false,1,0,146⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3847 : Column false 2 0 42 43 :=
  table_pass (by decide +kernel)

theorem s5972 : Column false 5 1 17 18 :=
  table_pass (by decide +kernel)

theorem s7685 : Column false 10 1 10 11 :=
  table_pass (by decide +kernel)

theorem s9572 : Column false 32 6 32 50 :=
  table_pass (by decide +kernel)

theorem s9784 : Column false 42 6 42 38 :=
  table_pass (by decide +kernel)

theorem s9852 : Column false 45 7 45 36 :=
  table_pass (by decide +kernel)

theorem s13821 : Column true 2 0 66 67 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16173 : Column true 5 2 8 9 :=
  table_pass (by decide +kernel)

theorem s17775 : Column true 10 3 10 11 :=
  table_pass (by decide +kernel)

theorem s19614 : Column true 32 10 32 52 :=
  table_pass (by decide +kernel)

theorem s19826 : Column true 42 8 42 39 :=
  table_pass (by decide +kernel)

theorem s19894 : Column true 45 9 45 36 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
