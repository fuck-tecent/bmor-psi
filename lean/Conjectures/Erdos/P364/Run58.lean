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
theorem s13993 : Chip ⟨true,2,1,3⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13997 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s13998 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s13996 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s13997 s13998

theorem s14000 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14001 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s13999 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s14000 s14001

theorem s13995 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [false] :=
  chip_split (by decide +kernel) s13996 s13999

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14004 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14005 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14003 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s14004 s14005

theorem s14006 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14002 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [true] :=
  chip_split (by decide +kernel) s14003 s14006

theorem s13994 : Chip ⟨true,2,1,3⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s13995 s14002

theorem s14010 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14011 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14009 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [false,false] :=
  chip_split (by decide +kernel) s14010 s14011

theorem s14013 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14014 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14012 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [true,false] :=
  chip_split (by decide +kernel) s14013 s14014

theorem s14008 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [false] :=
  chip_split (by decide +kernel) s14009 s14012

theorem s14017 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14018 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14016 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [false,true] :=
  chip_split (by decide +kernel) s14017 s14018

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14019 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14015 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [true] :=
  chip_split (by decide +kernel) s14016 s14019

theorem s14007 : Chip ⟨true,2,1,3⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s14008 s14015

theorem s14020 : Chip ⟨true,2,1,3⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13992 : Ticket.Board ⟨true,2,1,3⟩ 0 1 :=
  board_join (by decide +kernel) s13993 s13994 s14007 s14020

theorem s11325 : Chip ⟨true,1,0,3⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11328 : Chip ⟨true,1,0,3⟩ 1 1 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11329 : Chip ⟨true,1,0,3⟩ 1 1 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11327 : Chip ⟨true,1,0,3⟩ 1 1 1 1 [false] :=
  chip_split (by decide +kernel) s11328 s11329

theorem s11331 : Chip ⟨true,1,0,3⟩ 1 1 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11332 : Chip ⟨true,1,0,3⟩ 1 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11330 : Chip ⟨true,1,0,3⟩ 1 1 1 1 [true] :=
  chip_split (by decide +kernel) s11331 s11332

theorem s11326 : Chip ⟨true,1,0,3⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s11327 s11330

theorem s11335 : Chip ⟨true,1,0,3⟩ 1 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11336 : Chip ⟨true,1,0,3⟩ 1 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11334 : Chip ⟨true,1,0,3⟩ 1 1 2 1 [false] :=
  chip_split (by decide +kernel) s11335 s11336

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11338 : Chip ⟨true,1,0,3⟩ 1 1 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11339 : Chip ⟨true,1,0,3⟩ 1 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11337 : Chip ⟨true,1,0,3⟩ 1 1 2 1 [true] :=
  chip_split (by decide +kernel) s11338 s11339

theorem s11333 : Chip ⟨true,1,0,3⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s11334 s11337

theorem s11340 : Chip ⟨true,1,0,3⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11324 : Ticket.Board ⟨true,1,0,3⟩ 1 1 :=
  board_join (by decide +kernel) s11325 s11326 s11333 s11340

theorem s11854 : Chip ⟨true,1,0,10⟩ 0 1 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11855 : Chip ⟨true,1,0,10⟩ 0 1 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11853 : Chip ⟨true,1,0,10⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s11854 s11855

theorem s11856 : Chip ⟨true,1,0,10⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s11852 : Chip ⟨true,1,0,10⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s11853 s11856

theorem s11857 : Chip ⟨true,1,0,10⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11860 : Chip ⟨true,1,0,10⟩ 0 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11861 : Chip ⟨true,1,0,10⟩ 0 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11859 : Chip ⟨true,1,0,10⟩ 0 1 2 1 [false] :=
  chip_split (by decide +kernel) s11860 s11861

theorem s11862 : Chip ⟨true,1,0,10⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11858 : Chip ⟨true,1,0,10⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s11859 s11862

theorem s11863 : Chip ⟨true,1,0,10⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11851 : Ticket.Board ⟨true,1,0,10⟩ 0 1 :=
  board_join (by decide +kernel) s11852 s11857 s11858 s11863

theorem s14858 : Chip ⟨true,3,1,5⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14859 : Chip ⟨true,3,1,5⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14857 : Chip ⟨true,3,1,5⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s14858 s14859

theorem s14860 : Chip ⟨true,3,1,5⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14862 : Chip ⟨true,3,1,5⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14863 : Chip ⟨true,3,1,5⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14861 : Chip ⟨true,3,1,5⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s14862 s14863

theorem s14864 : Chip ⟨true,3,1,5⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14856 : Ticket.Board ⟨true,3,1,5⟩ 2 1 :=
  board_join (by decide +kernel) s14857 s14860 s14861 s14864

theorem s2234 : Chip ⟨false,1,0,14⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2236 : Chip ⟨false,1,0,14⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2237 : Chip ⟨false,1,0,14⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2235 : Chip ⟨false,1,0,14⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s2236 s2237

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2239 : Chip ⟨false,1,0,14⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2240 : Chip ⟨false,1,0,14⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2238 : Chip ⟨false,1,0,14⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s2239 s2240

theorem s2241 : Chip ⟨false,1,0,14⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2233 : Ticket.Board ⟨false,1,0,14⟩ 2 1 :=
  board_join (by decide +kernel) s2234 s2235 s2238 s2241

theorem s2088 : Chip ⟨false,1,0,11⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2089 : Chip ⟨false,1,0,11⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2087 : Chip ⟨false,1,0,11⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s2088 s2089

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2091 : Chip ⟨false,1,0,11⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2092 : Chip ⟨false,1,0,11⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2090 : Chip ⟨false,1,0,11⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s2091 s2092

theorem s2093 : Chip ⟨false,1,0,11⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2094 : Chip ⟨false,1,0,11⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2086 : Ticket.Board ⟨false,1,0,11⟩ 0 1 :=
  board_join (by decide +kernel) s2087 s2090 s2093 s2094

theorem s13264 : Column true 1 0 1317 1333 :=
  table_pass (by decide +kernel)

theorem s3389 : Column false 1 0 1201 1217 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13228 : Column true 1 0 869 879 :=
  table_pass (by decide +kernel)

theorem s16136 : Chip ⟨true,5,2,6⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s16137 : Chip ⟨true,5,2,6⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16138 : Chip ⟨true,5,2,6⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16139 : Chip ⟨true,5,2,6⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s16135 : Ticket.Board ⟨true,5,2,6⟩ 2 0 :=
  board_join (by decide +kernel) s16136 s16137 s16138 s16139

theorem s14218 : Chip ⟨true,2,1,7⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14219 : Chip ⟨true,2,1,7⟩ 1 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14220 : Chip ⟨true,2,1,7⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14221 : Chip ⟨true,2,1,7⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14217 : Ticket.Board ⟨true,2,1,7⟩ 1 0 :=
  board_join (by decide +kernel) s14218 s14219 s14220 s14221

theorem s3357 : Column false 1 0 826 835 :=
  table_pass (by decide +kernel)

theorem s13173 : Column true 1 0 497 502 :=
  table_pass (by decide +kernel)

theorem s13936 : Column true 2 0 373 383 :=
  table_pass (by decide +kernel)

theorem s13034 : Column true 1 0 161 163 :=
  table_pass (by decide +kernel)

theorem s15025 : Chip ⟨true,3,1,10⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15026 : Chip ⟨true,3,1,10⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15027 : Chip ⟨true,3,1,10⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15028 : Chip ⟨true,3,1,10⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15024 : Ticket.Board ⟨true,3,1,10⟩ 0 2 :=
  board_join (by decide +kernel) s15025 s15026 s15027 s15028

theorem s18306 : Column true 13 1 96 110 :=
  table_pass (by decide +kernel)

theorem s18968 : Column true 19 2 57 70 :=
  table_pass (by decide +kernel)

theorem s12431 : Chip ⟨true,1,0,31⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12432 : Chip ⟨true,1,0,31⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12433 : Chip ⟨true,1,0,31⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12434 : Chip ⟨true,1,0,31⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12430 : Ticket.Board ⟨true,1,0,31⟩ 2 0 :=
  board_join (by decide +kernel) s12431 s12432 s12433 s12434

theorem s13633 : Chip ⟨true,2,0,17⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13634 : Chip ⟨true,2,0,17⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13635 : Chip ⟨true,2,0,17⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13636 : Chip ⟨true,2,0,17⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13632 : Ticket.Board ⟨true,2,0,17⟩ 0 2 :=
  board_join (by decide +kernel) s13633 s13634 s13635 s13636

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18326 : Column true 13 2 81 94 :=
  table_pass (by decide +kernel)

theorem s18959 : Column true 19 1 66 78 :=
  table_pass (by decide +kernel)

theorem s18786 : Column true 17 2 63 73 :=
  table_pass (by decide +kernel)

theorem s19019 : Column true 19 7 69 81 :=
  table_pass (by decide +kernel)

theorem s18462 : Column true 14 0 93 110 :=
  table_pass (by decide +kernel)

theorem s19613 : Column true 32 9 32 51 :=
  table_pass (by decide +kernel)

theorem s18260 : Column true 12 5 69 79 :=
  table_pass (by decide +kernel)

theorem s19345 : Column true 25 6 53 63 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18542 : Column true 14 6 65 77 :=
  table_pass (by decide +kernel)

theorem s14289 : Ticket.Board ⟨true,2,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17771 : Column true 10 2 99 111 :=
  table_pass (by decide +kernel)

theorem s18894 : Column true 18 2 75 86 :=
  table_pass (by decide +kernel)

theorem s4015 : Column false 2 0 295 303 :=
  table_pass (by decide +kernel)

theorem s15843 : Column true 5 0 93 101 :=
  table_pass (by decide +kernel)

theorem s19017 : Column true 19 7 52 60 :=
  table_pass (by decide +kernel)

theorem s4009 : Column false 2 0 253 259 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17716 : Column true 10 1 95 107 :=
  table_pass (by decide +kernel)

theorem s19089 : Column true 21 2 22 25 :=
  table_pass (by decide +kernel)

theorem s14385 : Ticket.Board ⟨true,2,1,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s13071 : Column true 1 0 221 222 :=
  table_pass (by decide +kernel)

theorem s18504 : Column true 14 4 21 25 :=
  table_pass (by decide +kernel)

theorem s19387 : Column true 26 5 26 39 :=
  table_pass (by decide +kernel)

theorem s6114 : Column false 5 1 252 267 :=
  table_pass (by decide +kernel)

theorem s8980 : Column false 19 7 68 80 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18900 : Column true 18 4 29 35 :=
  table_pass (by decide +kernel)

theorem s16993 : Column true 7 2 35 37 :=
  table_pass (by decide +kernel)

theorem s18398 : Column true 13 5 36 39 :=
  table_pass (by decide +kernel)

theorem s19646 : Column true 33 13 33 39 :=
  table_pass (by decide +kernel)

theorem s4618 : Column false 2 1 183 189 :=
  table_pass (by decide +kernel)

theorem s8778 : Column false 17 4 79 91 :=
  table_pass (by decide +kernel)

theorem s15459 : Column true 3 1 258 262 :=
  table_pass (by decide +kernel)

theorem s18993 : Column true 19 5 29 32 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15076 : Ticket.Board ⟨true,3,1,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8137 : Column false 11 5 129 141 :=
  table_pass (by decide +kernel)

theorem s6381 : Column false 6 0 77 103 :=
  table_pass (by decide +kernel)

theorem s8920 : Column false 19 1 49 60 :=
  table_pass (by decide +kernel)

theorem s12089 : Ticket.Board ⟨true,1,0,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8638 : Column false 15 6 41 59 :=
  table_pass (by decide +kernel)

theorem s18336 : Column true 13 3 23 24 :=
  table_pass (by decide +kernel)

theorem s19466 : Column true 27 13 57 64 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8280 : Column false 13 2 63 74 :=
  table_pass (by decide +kernel)

theorem s16500 : Column true 6 1 87 91 :=
  table_pass (by decide +kernel)

theorem s17486 : Column true 9 2 65 67 :=
  table_pass (by decide +kernel)

theorem s8961 : Column false 19 5 73 83 :=
  table_pass (by decide +kernel)

theorem s5709 : Column false 4 1 173 183 :=
  table_pass (by decide +kernel)

theorem s4590 : Column false 2 1 97 99 :=
  table_pass (by decide +kernel)

theorem s19212 : Column true 22 11 22 27 :=
  table_pass (by decide +kernel)

theorem s8586 : Column false 15 3 15 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9379 : Column false 27 1 40 46 :=
  table_pass (by decide +kernel)

theorem s17132 : Column true 7 3 38 40 :=
  table_pass (by decide +kernel)

theorem s9058 : Column false 21 2 50 57 :=
  table_pass (by decide +kernel)

theorem s9149 : Column false 22 5 41 53 :=
  table_pass (by decide +kernel)

theorem s9641 : Column false 35 6 35 45 :=
  table_pass (by decide +kernel)

theorem s18475 : Column true 14 1 97 110 :=
  table_pass (by decide +kernel)

theorem s8935 : Column false 19 3 28 32 :=
  table_pass (by decide +kernel)

theorem s5860 : Column false 5 0 137 143 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18074 : Column true 11 3 50 53 :=
  table_pass (by decide +kernel)

theorem s8034 : Column false 11 3 29 33 :=
  table_pass (by decide +kernel)

theorem s2624 : Ticket.Board ⟨false,1,0,35⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5859 : Column false 5 0 129 137 :=
  table_pass (by decide +kernel)

theorem s18819 : Column true 17 5 19 22 :=
  table_pass (by decide +kernel)

theorem s18743 : Column true 16 7 29 33 :=
  table_pass (by decide +kernel)

theorem s3285 : Column false 1 0 410 413 :=
  table_pass (by decide +kernel)

theorem s18295 : Column true 13 1 30 32 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15408 : Column true 3 1 125 126 :=
  table_pass (by decide +kernel)

theorem s9093 : Column false 21 7 32 38 :=
  table_pass (by decide +kernel)

theorem s17671 : Column true 10 0 47 53 :=
  table_pass (by decide +kernel)

theorem s19504 : Column true 29 4 46 54 :=
  table_pass (by decide +kernel)

theorem s4995 : Ticket.Board ⟨false,3,1,8⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9536 : Column false 31 3 41 50 :=
  table_pass (by decide +kernel)

theorem s16324 : Column true 5 2 78 79 :=
  table_pass (by decide +kernel)

theorem s9538 : Column false 31 4 42 51 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19729 : Column true 37 13 37 47 :=
  table_pass (by decide +kernel)

theorem s7018 : Column false 7 2 54 57 :=
  table_pass (by decide +kernel)

theorem s16134 : Ticket.Board ⟨true,5,2,6⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17896 : Column true 10 5 141 157 :=
  table_pass (by decide +kernel)

theorem s3226 : Column false 1 0 265 266 :=
  table_pass (by decide +kernel)

theorem s12618 : Ticket.Board ⟨true,1,0,59⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16920 : Ticket.Board ⟨true,7,2,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12948 : Column true 1 0 123 127 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6648 : Column false 6 2 51 53 :=
  table_pass (by decide +kernel)

theorem s8292 : Column false 13 3 24 28 :=
  table_pass (by decide +kernel)

theorem s6511 : Column false 6 1 87 91 :=
  table_pass (by decide +kernel)

theorem s8427 : Column false 14 0 19 23 :=
  table_pass (by decide +kernel)

theorem s13002 : Column true 1 0 138 139 :=
  table_pass (by decide +kernel)

theorem s5688 : Column false 4 1 65 67 :=
  table_pass (by decide +kernel)

theorem s12709 : Ticket.Board ⟨true,1,0,74⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6900 : Column false 7 1 89 92 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16329 : Column true 5 2 87 90 :=
  table_pass (by decide +kernel)

theorem s8145 : Column false 12 1 25 27 :=
  table_pass (by decide +kernel)

theorem s9777 : Column false 41 20 41 48 :=
  table_pass (by decide +kernel)

theorem s17176 : Ticket.Board ⟨true,8,1,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14634 : Ticket.Board ⟨true,3,0,5⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5426 : Column false 3 1 121 122 :=
  table_pass (by decide +kernel)

theorem s17506 : Ticket.Board ⟨true,9,4,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14641 : Ticket.Board ⟨true,3,0,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6258 : Column false 5 2 23 27 :=
  table_pass (by decide +kernel)

theorem s17384 : Ticket.Board ⟨true,9,2,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15174 : Ticket.Board ⟨true,3,1,29⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4733 : Column false 3 0 34 35 :=
  table_pass (by decide +kernel)

theorem s7713 : Column false 10 1 39 41 :=
  table_pass (by decide +kernel)

theorem s19749 : Column true 38 13 38 45 :=
  table_pass (by decide +kernel)

theorem s16421 : Ticket.Board ⟨true,6,1,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8795 : Column false 17 6 23 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14467 : Ticket.Board ⟨true,2,1,45⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12796 : Ticket.Board ⟨true,1,0,91⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16439 : Ticket.Board ⟨true,6,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2836 : Ticket.Board ⟨false,1,0,74⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17728 : Ticket.Board ⟨true,10,2,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17062 : Ticket.Board ⟨true,7,3,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16830 : Ticket.Board ⟨true,7,1,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13778 : Ticket.Board ⟨true,2,0,55⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16360 : Column true 5 2 306 308 :=
  table_pass (by decide +kernel)

theorem s6929 : Ticket.Board ⟨false,7,2,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12848 : Ticket.Board ⟨true,1,0,103⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18137 : Ticket.Board ⟨true,11,5,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12940 : Ticket.Board ⟨true,1,0,122⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16972 : Ticket.Board ⟨true,7,2,18⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6224 : Ticket.Board ⟨false,5,2,18⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5181 : Ticket.Board ⟨false,3,1,26⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3647 : Ticket.Board ⟨false,2,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15637 : Ticket.Board ⟨true,4,1,29⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2880 : Ticket.Board ⟨false,1,0,83⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12935 : Ticket.Board ⟨true,1,0,119⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3976 : Column false 2 0 123 127 :=
  table_pass (by decide +kernel)

theorem s13839 : Ticket.Board ⟨true,2,0,71⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7078 : Ticket.Board ⟨false,7,3,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6235 : Ticket.Board ⟨false,5,2,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13019 : Ticket.Board ⟨true,1,0,146⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15652 : Ticket.Board ⟨true,4,1,33⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7794 : Column false 10 3 21 23 :=
  table_pass (by decide +kernel)

theorem s18225 : Ticket.Board ⟨true,12,5,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6426 : Ticket.Board ⟨false,6,1,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3019 : Ticket.Board ⟨false,1,0,110⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16466 : Ticket.Board ⟨true,6,1,23⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2494 : Ticket.Board ⟨false,1,0,26⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14325 : Ticket.Board ⟨true,2,1,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3899 : Ticket.Board ⟨false,2,0,59⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18048 : Ticket.Board ⟨true,11,3,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16036 : Ticket.Board ⟨true,5,1,30⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18411 : Ticket.Board ⟨true,13,6,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18191 : Ticket.Board ⟨true,12,1,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17184 : Ticket.Board ⟨true,8,1,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3028 : Ticket.Board ⟨false,1,0,113⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5815 : Ticket.Board ⟨false,5,0,23⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17693 : Ticket.Board ⟨true,10,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4713 : Ticket.Board ⟨false,3,0,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7191 : Ticket.Board ⟨false,8,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5280 : Ticket.Board ⟨false,3,1,41⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3938 : Ticket.Board ⟨false,2,0,71⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8007 : Ticket.Board ⟨false,11,3,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16367 : Ticket.Board ⟨true,6,0,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6759 : Ticket.Board ⟨false,7,0,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7842 : Ticket.Board ⟨false,10,4,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6624 : Ticket.Board ⟨false,6,2,27⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18235 : Ticket.Board ⟨true,12,5,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14415 : Ticket.Board ⟨true,2,1,31⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8358 : Ticket.Board ⟨false,13,5,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5261 : Ticket.Board ⟨false,3,1,38⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7697 : Ticket.Board ⟨false,10,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12556 : Ticket.Board ⟨true,1,0,43⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6850 : Ticket.Board ⟨false,7,1,20⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19594 : Column true 31 12 53 55 :=
  table_pass (by decide +kernel)

theorem s15799 : Ticket.Board ⟨true,5,0,26⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17245 : Ticket.Board ⟨true,8,3,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18228 : Ticket.Board ⟨true,12,5,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5997 : Ticket.Board ⟨false,5,1,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12611 : Ticket.Board ⟨true,1,0,58⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4372 : Ticket.Board ⟨false,2,1,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7921 : Ticket.Board ⟨false,11,1,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13783 : Ticket.Board ⟨true,2,0,55⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s18139 : Ticket.Board ⟨true,11,5,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15606 : Ticket.Board ⟨true,4,1,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5759 : Ticket.Board ⟨false,5,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15618 : Ticket.Board ⟨true,4,1,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15627 : Ticket.Board ⟨true,4,1,27⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4710 : Ticket.Board ⟨false,3,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2946 : Ticket.Board ⟨false,1,0,95⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3042 : Ticket.Board ⟨false,1,0,115⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3940 : Ticket.Board ⟨false,2,0,71⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3902 : Column false 2 0 60 61 :=
  table_pass (by decide +kernel)

theorem s6173 : Column false 5 2 8 9 :=
  table_pass (by decide +kernel)

theorem s7747 : Column false 10 2 16 17 :=
  table_pass (by decide +kernel)

theorem s9578 : Column false 32 12 32 53 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9787 : Column false 42 9 42 39 :=
  table_pass (by decide +kernel)

theorem s9855 : Column false 45 10 45 37 :=
  table_pass (by decide +kernel)

theorem s13962 : Column true 2 1 2 3 :=
  table_pass (by decide +kernel)

theorem s16361 : Column true 6 0 6 7 :=
  table_pass (by decide +kernel)

theorem s17860 : Column true 10 5 10 11 :=
  table_pass (by decide +kernel)

theorem s19622 : Column true 32 16 32 56 :=
  table_pass (by decide +kernel)

theorem s19829 : Column true 42 11 42 40 :=
  table_pass (by decide +kernel)

theorem s19897 : Column true 45 12 45 38 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
