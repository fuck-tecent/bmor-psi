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
theorem s10816 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10817 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10815 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s10816 s10817

theorem s10819 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10820 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10818 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s10819 s10820

theorem s10814 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s10815 s10818

theorem s10823 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10824 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10822 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s10823 s10824

theorem s10825 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10821 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s10822 s10825

theorem s10813 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s10814 s10821

theorem s10829 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10830 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10828 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s10829 s10830

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10831 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10827 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s10828 s10831

theorem s10832 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10826 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [true] :=
  chip_split (by decide +kernel) s10827 s10832

theorem s10812 : Chip ⟨true,1,0,2⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s10813 s10826

theorem s10833 : Chip ⟨true,1,0,2⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s10838 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10839 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10837 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s10838 s10839

theorem s10841 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10842 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10840 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s10841 s10842

theorem s10836 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s10837 s10840

theorem s10845 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10846 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10844 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s10845 s10846

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10847 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10843 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s10844 s10847

theorem s10835 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [false] :=
  chip_split (by decide +kernel) s10836 s10843

theorem s10851 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10852 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10850 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s10851 s10852

theorem s10853 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10849 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s10850 s10853

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10854 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10848 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [true] :=
  chip_split (by decide +kernel) s10849 s10854

theorem s10834 : Chip ⟨true,1,0,2⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s10835 s10848

theorem s10855 : Chip ⟨true,1,0,2⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s10811 : Ticket.Board ⟨true,1,0,2⟩ 0 1 :=
  board_join (by decide +kernel) s10812 s10833 s10834 s10855

theorem s3532 : Chip ⟨false,2,0,5⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3535 : Chip ⟨false,2,0,5⟩ 2 1 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s3536 : Chip ⟨false,2,0,5⟩ 2 1 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3534 : Chip ⟨false,2,0,5⟩ 2 1 1 1 [false] :=
  chip_split (by decide +kernel) s3535 s3536

theorem s3538 : Chip ⟨false,2,0,5⟩ 2 1 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s3539 : Chip ⟨false,2,0,5⟩ 2 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s3537 : Chip ⟨false,2,0,5⟩ 2 1 1 1 [true] :=
  chip_split (by decide +kernel) s3538 s3539

theorem s3533 : Chip ⟨false,2,0,5⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s3534 s3537

theorem s3542 : Chip ⟨false,2,0,5⟩ 2 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s3543 : Chip ⟨false,2,0,5⟩ 2 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s3541 : Chip ⟨false,2,0,5⟩ 2 1 2 1 [false] :=
  chip_split (by decide +kernel) s3542 s3543

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3545 : Chip ⟨false,2,0,5⟩ 2 1 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s3546 : Chip ⟨false,2,0,5⟩ 2 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s3544 : Chip ⟨false,2,0,5⟩ 2 1 2 1 [true] :=
  chip_split (by decide +kernel) s3545 s3546

theorem s3540 : Chip ⟨false,2,0,5⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s3541 s3544

theorem s3547 : Chip ⟨false,2,0,5⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3531 : Ticket.Board ⟨false,2,0,5⟩ 2 1 :=
  board_join (by decide +kernel) s3532 s3533 s3540 s3547

theorem s13468 : Chip ⟨true,2,0,7⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13470 : Chip ⟨true,2,0,7⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13471 : Chip ⟨true,2,0,7⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13469 : Chip ⟨true,2,0,7⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s13470 s13471

theorem s13473 : Chip ⟨true,2,0,7⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s13474 : Chip ⟨true,2,0,7⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13472 : Chip ⟨true,2,0,7⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s13473 s13474

theorem s13475 : Chip ⟨true,2,0,7⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13467 : Ticket.Board ⟨true,2,0,7⟩ 0 1 :=
  board_join (by decide +kernel) s13468 s13469 s13472 s13475

theorem s14625 : Column true 2 1 703 731 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13249 : Column true 1 0 1105 1117 :=
  table_pass (by decide +kernel)

theorem s2214 : Chip ⟨false,1,0,14⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2215 : Chip ⟨false,1,0,14⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2213 : Chip ⟨false,1,0,14⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s2214 s2215

theorem s2216 : Chip ⟨false,1,0,14⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2218 : Chip ⟨false,1,0,14⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2219 : Chip ⟨false,1,0,14⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2217 : Chip ⟨false,1,0,14⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s2218 s2219

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2220 : Chip ⟨false,1,0,14⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2212 : Ticket.Board ⟨false,1,0,14⟩ 0 2 :=
  board_join (by decide +kernel) s2213 s2216 s2217 s2220

theorem s3397 : Column false 1 0 1317 1333 :=
  table_pass (by decide +kernel)

theorem s14606 : Column true 2 1 379 391 :=
  table_pass (by decide +kernel)

theorem s2295 : Chip ⟨false,1,0,17⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2296 : Chip ⟨false,1,0,17⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2294 : Chip ⟨false,1,0,17⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s2295 s2296

theorem s2297 : Chip ⟨false,1,0,17⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2299 : Chip ⟨false,1,0,17⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2300 : Chip ⟨false,1,0,17⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2298 : Chip ⟨false,1,0,17⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s2299 s2300

theorem s2301 : Chip ⟨false,1,0,17⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2293 : Ticket.Board ⟨false,1,0,17⟩ 2 0 :=
  board_join (by decide +kernel) s2294 s2297 s2298 s2301

theorem s13210 : Column true 1 0 710 718 :=
  table_pass (by decide +kernel)

theorem s13199 : Column true 1 0 635 643 :=
  table_pass (by decide +kernel)

theorem s2399 : Chip ⟨false,1,0,22⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2400 : Chip ⟨false,1,0,22⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2402 : Chip ⟨false,1,0,22⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2403 : Chip ⟨false,1,0,22⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2401 : Chip ⟨false,1,0,22⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s2402 s2403

theorem s2404 : Chip ⟨false,1,0,22⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2398 : Ticket.Board ⟨false,1,0,22⟩ 0 1 :=
  board_join (by decide +kernel) s2399 s2400 s2401 s2404

theorem s4636 : Column false 2 1 309 325 :=
  table_pass (by decide +kernel)

theorem s13168 : Column true 1 0 473 479 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12481 : Chip ⟨true,1,0,34⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12482 : Chip ⟨true,1,0,34⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12483 : Chip ⟨true,1,0,34⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12484 : Chip ⟨true,1,0,34⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12480 : Ticket.Board ⟨true,1,0,34⟩ 2 1 :=
  board_join (by decide +kernel) s12481 s12482 s12483 s12484

theorem s17754 : Column true 10 2 21 23 :=
  table_pass (by decide +kernel)

theorem s14550 : Column true 2 1 93 97 :=
  table_pass (by decide +kernel)

theorem s13061 : Column true 1 0 206 209 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17624 : Column true 9 4 125 134 :=
  table_pass (by decide +kernel)

theorem s15689 : Column true 4 1 209 227 :=
  table_pass (by decide +kernel)

theorem s18527 : Column true 14 5 79 93 :=
  table_pass (by decide +kernel)

theorem s15487 : Column true 3 1 426 434 :=
  table_pass (by decide +kernel)

theorem s18121 : Column true 11 4 105 118 :=
  table_pass (by decide +kernel)

theorem s4998 : Chip ⟨false,3,1,8⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4999 : Chip ⟨false,3,1,8⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5000 : Chip ⟨false,3,1,8⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5001 : Chip ⟨false,3,1,8⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4997 : Ticket.Board ⟨false,3,1,8⟩ 2 0 :=
  board_join (by decide +kernel) s4998 s4999 s5000 s5001

theorem s19210 : Column true 22 10 49 63 :=
  table_pass (by decide +kernel)

theorem s13157 : Column true 1 0 430 433 :=
  table_pass (by decide +kernel)

theorem s18159 : Column true 11 5 22 24 :=
  table_pass (by decide +kernel)

theorem s18618 : Column true 15 2 67 74 :=
  table_pass (by decide +kernel)

theorem s18025 : Column true 11 2 99 109 :=
  table_pass (by decide +kernel)

theorem s19596 : Column true 31 13 41 50 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13121 : Column true 1 0 326 329 :=
  table_pass (by decide +kernel)

theorem s13060 : Column true 1 0 205 206 :=
  table_pass (by decide +kernel)

theorem s18457 : Column true 14 0 37 43 :=
  table_pass (by decide +kernel)

theorem s19334 : Column true 25 3 51 62 :=
  table_pass (by decide +kernel)

theorem s18703 : Column true 15 7 77 84 :=
  table_pass (by decide +kernel)

theorem s15453 : Column true 3 1 232 236 :=
  table_pass (by decide +kernel)

theorem s12510 : Ticket.Board ⟨true,1,0,37⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15688 : Column true 4 1 197 209 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18592 : Column true 15 1 60 65 :=
  table_pass (by decide +kernel)

theorem s14592 : Column true 2 1 253 259 :=
  table_pass (by decide +kernel)

theorem s13906 : Column true 2 0 193 197 :=
  table_pass (by decide +kernel)

theorem s19565 : Column true 30 14 37 45 :=
  table_pass (by decide +kernel)

theorem s7880 : Column false 10 5 17 19 :=
  table_pass (by decide +kernel)

theorem s8318 : Column false 13 4 15 17 :=
  table_pass (by decide +kernel)

theorem s15437 : Column true 3 1 177 181 :=
  table_pass (by decide +kernel)

theorem s18343 : Column true 13 3 46 50 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8520 : Column false 14 6 85 103 :=
  table_pass (by decide +kernel)

theorem s9475 : Column false 29 8 34 46 :=
  table_pass (by decide +kernel)

theorem s8490 : Column false 14 4 87 103 :=
  table_pass (by decide +kernel)

theorem s14395 : Ticket.Board ⟨true,2,1,21⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5716 : Column false 4 1 267 287 :=
  table_pass (by decide +kernel)

theorem s15904 : Ticket.Board ⟨true,5,1,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16900 : Column true 7 1 113 117 :=
  table_pass (by decide +kernel)

theorem s8338 : Column false 13 4 90 101 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6107 : Column false 5 1 188 198 :=
  table_pass (by decide +kernel)

theorem s17673 : Column true 10 0 61 71 :=
  table_pass (by decide +kernel)

theorem s19577 : Column true 31 4 42 51 :=
  table_pass (by decide +kernel)

theorem s3290 : Column false 1 0 430 433 :=
  table_pass (by decide +kernel)

theorem s19679 : Column true 35 4 35 45 :=
  table_pass (by decide +kernel)

theorem s3299 : Column false 1 0 466 469 :=
  table_pass (by decide +kernel)

theorem s7862 : Column false 10 4 83 93 :=
  table_pass (by decide +kernel)

theorem s9383 : Column false 27 2 35 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13113 : Column true 1 0 310 311 :=
  table_pass (by decide +kernel)

theorem s18441 : Column true 13 6 46 50 :=
  table_pass (by decide +kernel)

theorem s8134 : Column false 11 5 96 106 :=
  table_pass (by decide +kernel)

theorem s9345 : Column false 26 3 39 60 :=
  table_pass (by decide +kernel)

theorem s18307 : Column true 13 1 110 119 :=
  table_pass (by decide +kernel)

theorem s8618 : Column false 15 5 17 21 :=
  table_pass (by decide +kernel)

theorem s9596 : Column false 33 7 33 40 :=
  table_pass (by decide +kernel)

theorem s18578 : Column true 15 1 21 22 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12574 : Ticket.Board ⟨true,1,0,47⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2646 : Ticket.Board ⟨false,1,0,38⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3994 : Column false 2 0 181 185 :=
  table_pass (by decide +kernel)

theorem s17029 : Ticket.Board ⟨true,7,3,8⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9334 : Column false 25 12 38 47 :=
  table_pass (by decide +kernel)

theorem s3275 : Column false 1 0 381 383 :=
  table_pass (by decide +kernel)

theorem s8519 : Column false 14 6 73 85 :=
  table_pass (by decide +kernel)

theorem s7242 : Column false 8 1 55 59 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8066 : Column false 11 4 19 21 :=
  table_pass (by decide +kernel)

theorem s8730 : Column false 17 1 40 46 :=
  table_pass (by decide +kernel)

theorem s7390 : Column false 9 1 48 51 :=
  table_pass (by decide +kernel)

theorem s9364 : Column false 26 10 33 43 :=
  table_pass (by decide +kernel)

theorem s7997 : Column false 11 2 75 81 :=
  table_pass (by decide +kernel)

theorem s9480 : Column false 29 10 29 34 :=
  table_pass (by decide +kernel)

theorem s8439 : Column false 14 1 21 25 :=
  table_pass (by decide +kernel)

theorem s8855 : Column false 18 2 77 86 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5052 : Ticket.Board ⟨false,3,1,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9220 : Column false 23 7 23 28 :=
  table_pass (by decide +kernel)

theorem s16810 : Ticket.Board ⟨true,7,1,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13129 : Column true 1 0 347 349 :=
  table_pass (by decide +kernel)

theorem s15120 : Ticket.Board ⟨true,3,1,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8127 : Column false 11 5 54 58 :=
  table_pass (by decide +kernel)

theorem s2704 : Ticket.Board ⟨false,1,0,46⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16385 : Column true 6 0 221 251 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6081 : Column false 5 1 79 82 :=
  table_pass (by decide +kernel)

theorem s6671 : Column false 6 2 139 145 :=
  table_pass (by decide +kernel)

theorem s18317 : Column true 13 2 29 30 :=
  table_pass (by decide +kernel)

theorem s2222 : Ticket.Board ⟨false,1,0,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17048 : Ticket.Board ⟨true,7,3,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15672 : Column true 4 1 81 83 :=
  table_pass (by decide +kernel)

theorem s4760 : Column false 3 0 386 406 :=
  table_pass (by decide +kernel)

theorem s6323 : Column false 5 2 75 78 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15416 : Column true 3 1 136 137 :=
  table_pass (by decide +kernel)

theorem s18660 : Column true 15 5 28 29 :=
  table_pass (by decide +kernel)

theorem s15723 : Ticket.Board ⟨true,5,0,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16325 : Column true 5 2 79 81 :=
  table_pass (by decide +kernel)

theorem s2713 : Ticket.Board ⟨false,1,0,47⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4611 : Column false 2 1 157 159 :=
  table_pass (by decide +kernel)

theorem s8480 : Column false 14 4 25 27 :=
  table_pass (by decide +kernel)

theorem s4762 : Column false 3 0 422 443 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2748 : Ticket.Board ⟨false,1,0,58⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2741 : Ticket.Board ⟨false,1,0,58⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15134 : Ticket.Board ⟨true,3,1,24⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8197 : Column false 12 5 29 31 :=
  table_pass (by decide +kernel)

theorem s6652 : Column false 6 2 63 65 :=
  table_pass (by decide +kernel)

theorem s7619 : Column false 9 4 41 42 :=
  table_pass (by decide +kernel)

theorem s6501 : Column false 6 1 57 59 :=
  table_pass (by decide +kernel)

theorem s8892 : Column false 18 8 25 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15602 : Ticket.Board ⟨true,4,1,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2757 : Ticket.Board ⟨false,1,0,59⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14455 : Ticket.Board ⟨true,2,1,43⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5440 : Column false 3 1 141 144 :=
  table_pass (by decide +kernel)

theorem s6657 : Column false 6 2 73 75 :=
  table_pass (by decide +kernel)

theorem s15964 : Ticket.Board ⟨true,5,1,18⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4680 : Ticket.Board ⟨false,3,0,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4471 : Ticket.Board ⟨false,2,1,33⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13617 : Ticket.Board ⟨true,2,0,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9089 : Column false 21 7 21 23 :=
  table_pass (by decide +kernel)

theorem s17382 : Ticket.Board ⟨true,9,2,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15064 : Ticket.Board ⟨true,3,1,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5601 : Ticket.Board ⟨false,4,1,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18489 : Column true 14 3 14 17 :=
  table_pass (by decide +kernel)

theorem s14374 : Ticket.Board ⟨true,2,1,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14651 : Ticket.Board ⟨true,3,0,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6412 : Ticket.Board ⟨false,6,1,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18131 : Ticket.Board ⟨true,11,5,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15266 : Ticket.Board ⟨true,3,1,41⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15218 : Ticket.Board ⟨true,3,1,36⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2865 : Ticket.Board ⟨false,1,0,79⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15107 : Ticket.Board ⟨true,3,1,20⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3865 : Ticket.Board ⟨false,2,0,47⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12993 : Ticket.Board ⟨true,1,0,134⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2889 : Ticket.Board ⟨false,1,0,85⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5614 : Ticket.Board ⟨false,4,1,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5979 : Ticket.Board ⟨false,5,1,18⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13023 : Ticket.Board ⟨true,1,0,146⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16588 : Ticket.Board ⟨true,6,2,23⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5195 : Ticket.Board ⟨false,3,1,29⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9798 : Column false 42 20 42 47 :=
  table_pass (by decide +kernel)

theorem s18007 : Column true 11 2 23 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18088 : Ticket.Board ⟨true,11,4,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5224 : Ticket.Board ⟨false,3,1,32⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6567 : Ticket.Board ⟨false,6,2,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7062 : Ticket.Board ⟨false,7,3,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15813 : Ticket.Board ⟨true,5,0,29⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7050 : Ticket.Board ⟨false,7,3,8⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18415 : Ticket.Board ⟨true,13,6,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17661 : Ticket.Board ⟨true,10,0,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16978 : Ticket.Board ⟨true,7,2,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15807 : Ticket.Board ⟨true,5,0,29⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3008 : Ticket.Board ⟨false,1,0,109⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7269 : Ticket.Board ⟨false,8,3,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5652 : Ticket.Board ⟨false,4,1,29⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16028 : Ticket.Board ⟨true,5,1,30⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6604 : Ticket.Board ⟨false,6,2,23⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16363 : Ticket.Board ⟨true,6,0,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7271 : Ticket.Board ⟨false,8,3,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17540 : Ticket.Board ⟨true,9,4,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15353 : Ticket.Board ⟨true,3,1,57⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6862 : Ticket.Board ⟨false,7,1,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5931 : Ticket.Board ⟨false,5,1,8⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5337 : Ticket.Board ⟨false,3,1,49⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8171 : Ticket.Board ⟨false,12,5,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5300 : Ticket.Board ⟨false,3,1,45⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7260 : Ticket.Board ⟨false,8,3,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6636 : Ticket.Board ⟨false,6,2,29⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18054 : Ticket.Board ⟨true,11,3,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8010 : Ticket.Board ⟨false,11,3,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4668 : Ticket.Board ⟨false,3,0,5⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6282 : Ticket.Board ⟨false,5,2,31⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13614 : Ticket.Board ⟨true,2,0,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14677 : Ticket.Board ⟨true,3,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7439 : Ticket.Board ⟨false,9,2,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9260 : Column false 24 3 59 65 :=
  table_pass (by decide +kernel)

theorem s8779 : Column false 17 4 91 92 :=
  table_pass (by decide +kernel)

theorem s7828 : Ticket.Board ⟨false,10,4,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13761 : Ticket.Board ⟨true,2,0,47⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9720 : Column false 39 4 39 40 :=
  table_pass (by decide +kernel)

theorem s13772 : Ticket.Board ⟨true,2,0,53⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8019 : Ticket.Board ⟨false,11,3,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5672 : Ticket.Board ⟨false,4,1,35⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3718 : Ticket.Board ⟨false,2,0,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14524 : Ticket.Board ⟨true,2,1,67⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12856 : Ticket.Board ⟨true,1,0,106⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15629 : Ticket.Board ⟨true,4,1,27⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2681 : Ticket.Board ⟨false,1,0,42⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12952 : Ticket.Board ⟨true,1,0,127⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7663 : Ticket.Board ⟨false,10,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2845 : Column false 1 0 75 77 :=
  table_pass (by decide +kernel)

theorem s5268 : Column false 3 1 39 40 :=
  table_pass (by decide +kernel)

theorem s7056 : Column false 7 3 9 10 :=
  table_pass (by decide +kernel)

theorem s9267 : Column false 24 6 24 66 :=
  table_pass (by decide +kernel)

theorem s9752 : Column false 40 16 40 45 :=
  table_pass (by decide +kernel)

theorem s9829 : Column false 44 7 44 37 :=
  table_pass (by decide +kernel)

theorem s12830 : Column true 1 0 98 101 :=
  table_pass (by decide +kernel)

theorem s15330 : Column true 3 1 51 52 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17168 : Column true 8 1 8 9 :=
  table_pass (by decide +kernel)

theorem s19313 : Column true 24 10 24 69 :=
  table_pass (by decide +kernel)

theorem s19796 : Column true 40 20 40 49 :=
  table_pass (by decide +kernel)

theorem s19871 : Column true 44 9 44 37 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
