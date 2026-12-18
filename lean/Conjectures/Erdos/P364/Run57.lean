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
theorem s13964 : Chip ⟨true,2,1,3⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13968 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s13969 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s13967 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s13968 s13969

theorem s13971 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s13972 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s13970 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s13971 s13972

theorem s13966 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [false] :=
  chip_split (by decide +kernel) s13967 s13970

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13975 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s13976 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s13974 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s13975 s13976

theorem s13977 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s13973 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [true] :=
  chip_split (by decide +kernel) s13974 s13977

theorem s13965 : Chip ⟨true,2,1,3⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s13966 s13973

theorem s13981 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s13982 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13980 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s13981 s13982

theorem s13984 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s13985 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s13983 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s13984 s13985

theorem s13979 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [false] :=
  chip_split (by decide +kernel) s13980 s13983

theorem s13988 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s13989 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s13987 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s13988 s13989

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13990 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s13986 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [true] :=
  chip_split (by decide +kernel) s13987 s13990

theorem s13978 : Chip ⟨true,2,1,3⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s13979 s13986

theorem s13991 : Chip ⟨true,2,1,3⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13963 : Ticket.Board ⟨true,2,1,3⟩ 0 0 :=
  board_join (by decide +kernel) s13964 s13965 s13978 s13991

theorem s11308 : Chip ⟨true,1,0,3⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11311 : Chip ⟨true,1,0,3⟩ 1 0 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11312 : Chip ⟨true,1,0,3⟩ 1 0 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11310 : Chip ⟨true,1,0,3⟩ 1 0 1 1 [false] :=
  chip_split (by decide +kernel) s11311 s11312

theorem s11314 : Chip ⟨true,1,0,3⟩ 1 0 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11315 : Chip ⟨true,1,0,3⟩ 1 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11313 : Chip ⟨true,1,0,3⟩ 1 0 1 1 [true] :=
  chip_split (by decide +kernel) s11314 s11315

theorem s11309 : Chip ⟨true,1,0,3⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s11310 s11313

theorem s11318 : Chip ⟨true,1,0,3⟩ 1 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11319 : Chip ⟨true,1,0,3⟩ 1 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11317 : Chip ⟨true,1,0,3⟩ 1 0 2 1 [false] :=
  chip_split (by decide +kernel) s11318 s11319

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11321 : Chip ⟨true,1,0,3⟩ 1 0 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s11322 : Chip ⟨true,1,0,3⟩ 1 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11320 : Chip ⟨true,1,0,3⟩ 1 0 2 1 [true] :=
  chip_split (by decide +kernel) s11321 s11322

theorem s11316 : Chip ⟨true,1,0,3⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s11317 s11320

theorem s11323 : Chip ⟨true,1,0,3⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11307 : Ticket.Board ⟨true,1,0,3⟩ 1 0 :=
  board_join (by decide +kernel) s11308 s11309 s11316 s11323

theorem s11841 : Chip ⟨true,1,0,10⟩ 0 0 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11842 : Chip ⟨true,1,0,10⟩ 0 0 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11840 : Chip ⟨true,1,0,10⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s11841 s11842

theorem s11843 : Chip ⟨true,1,0,10⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s11839 : Chip ⟨true,1,0,10⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s11840 s11843

theorem s11844 : Chip ⟨true,1,0,10⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11847 : Chip ⟨true,1,0,10⟩ 0 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s11848 : Chip ⟨true,1,0,10⟩ 0 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s11846 : Chip ⟨true,1,0,10⟩ 0 0 2 1 [false] :=
  chip_split (by decide +kernel) s11847 s11848

theorem s11849 : Chip ⟨true,1,0,10⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11845 : Chip ⟨true,1,0,10⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s11846 s11849

theorem s11850 : Chip ⟨true,1,0,10⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11838 : Ticket.Board ⟨true,1,0,10⟩ 0 0 :=
  board_join (by decide +kernel) s11839 s11844 s11845 s11850

theorem s14849 : Chip ⟨true,3,1,5⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s14850 : Chip ⟨true,3,1,5⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s14848 : Chip ⟨true,3,1,5⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s14849 s14850

theorem s14851 : Chip ⟨true,3,1,5⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14853 : Chip ⟨true,3,1,5⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14854 : Chip ⟨true,3,1,5⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14852 : Chip ⟨true,3,1,5⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s14853 s14854

theorem s14855 : Chip ⟨true,3,1,5⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14847 : Ticket.Board ⟨true,3,1,5⟩ 2 0 :=
  board_join (by decide +kernel) s14848 s14851 s14852 s14855

theorem s2225 : Chip ⟨false,1,0,14⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2227 : Chip ⟨false,1,0,14⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2228 : Chip ⟨false,1,0,14⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2226 : Chip ⟨false,1,0,14⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s2227 s2228

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2230 : Chip ⟨false,1,0,14⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2231 : Chip ⟨false,1,0,14⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2229 : Chip ⟨false,1,0,14⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s2230 s2231

theorem s2232 : Chip ⟨false,1,0,14⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2224 : Ticket.Board ⟨false,1,0,14⟩ 2 0 :=
  board_join (by decide +kernel) s2225 s2226 s2229 s2232

theorem s2079 : Chip ⟨false,1,0,11⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2080 : Chip ⟨false,1,0,11⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2078 : Chip ⟨false,1,0,11⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s2079 s2080

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2082 : Chip ⟨false,1,0,11⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2083 : Chip ⟨false,1,0,11⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2081 : Chip ⟨false,1,0,11⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s2082 s2083

theorem s2084 : Chip ⟨false,1,0,11⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2085 : Chip ⟨false,1,0,11⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2077 : Ticket.Board ⟨false,1,0,11⟩ 0 0 :=
  board_join (by decide +kernel) s2078 s2081 s2084 s2085

theorem s13259 : Column true 1 0 1245 1259 :=
  table_pass (by decide +kernel)

theorem s13277 : Column true 1 0 1507 1522 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4648 : Column false 2 1 475 495 :=
  table_pass (by decide +kernel)

theorem s16141 : Chip ⟨true,5,2,6⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s16142 : Chip ⟨true,5,2,6⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16143 : Chip ⟨true,5,2,6⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16144 : Chip ⟨true,5,2,6⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s16140 : Ticket.Board ⟨true,5,2,6⟩ 2 1 :=
  board_join (by decide +kernel) s16141 s16142 s16143 s16144

theorem s3369 : Column false 1 0 949 962 :=
  table_pass (by decide +kernel)

theorem s13193 : Column true 1 0 595 601 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4046 : Column false 2 0 753 768 :=
  table_pass (by decide +kernel)

theorem s4635 : Column false 2 1 297 309 :=
  table_pass (by decide +kernel)

theorem s16478 : Column true 6 1 31 33 :=
  table_pass (by decide +kernel)

theorem s18099 : Column true 11 4 18 19 :=
  table_pass (by decide +kernel)

theorem s17025 : Column true 7 2 181 193 :=
  table_pass (by decide +kernel)

theorem s17024 : Column true 7 2 170 181 :=
  table_pass (by decide +kernel)

theorem s12441 : Chip ⟨true,1,0,31⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12442 : Chip ⟨true,1,0,31⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12443 : Chip ⟨true,1,0,31⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12444 : Chip ⟨true,1,0,31⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12440 : Ticket.Board ⟨true,1,0,31⟩ 2 2 :=
  board_join (by decide +kernel) s12441 s12442 s12443 s12444

theorem s19411 : Column true 26 12 43 61 :=
  table_pass (by decide +kernel)

theorem s19366 : Column true 25 11 56 67 :=
  table_pass (by decide +kernel)

theorem s18596 : Column true 15 1 88 97 :=
  table_pass (by decide +kernel)

theorem s16098 : Column true 5 1 214 223 :=
  table_pass (by decide +kernel)

theorem s18404 : Column true 13 5 68 78 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19464 : Column true 27 13 41 49 :=
  table_pass (by decide +kernel)

theorem s3162 : Column false 1 0 154 155 :=
  table_pass (by decide +kernel)

theorem s16091 : Column true 5 1 160 167 :=
  table_pass (by decide +kernel)

theorem s16685 : Column true 6 3 95 121 :=
  table_pass (by decide +kernel)

theorem s19045 : Column true 20 1 31 39 :=
  table_pass (by decide +kernel)

theorem s18735 : Column true 16 5 53 65 :=
  table_pass (by decide +kernel)

theorem s19171 : Column true 22 2 29 41 :=
  table_pass (by decide +kernel)

theorem s17488 : Column true 9 2 70 74 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15842 : Column true 5 0 87 93 :=
  table_pass (by decide +kernel)

theorem s19175 : Column true 22 3 29 37 :=
  table_pass (by decide +kernel)

theorem s19036 : Column true 19 9 29 33 :=
  table_pass (by decide +kernel)

theorem s19433 : Column true 27 5 32 37 :=
  table_pass (by decide +kernel)

theorem s16890 : Column true 7 1 65 69 :=
  table_pass (by decide +kernel)

theorem s18713 : Column true 16 1 39 47 :=
  table_pass (by decide +kernel)

theorem s2717 : Column false 1 0 48 53 :=
  table_pass (by decide +kernel)

theorem s16348 : Column true 5 2 178 186 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16656 : Column true 6 2 173 183 :=
  table_pass (by decide +kernel)

theorem s18999 : Column true 19 5 74 83 :=
  table_pass (by decide +kernel)

theorem s18862 : Column true 17 8 23 30 :=
  table_pass (by decide +kernel)

theorem s17371 : Column true 9 1 115 120 :=
  table_pass (by decide +kernel)

theorem s9561 : Column false 31 14 42 54 :=
  table_pass (by decide +kernel)

theorem s13179 : Column true 1 0 521 526 :=
  table_pass (by decide +kernel)

theorem s5867 : Column false 5 0 217 229 :=
  table_pass (by decide +kernel)

theorem s17136 : Column true 7 3 46 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5864 : Column false 5 0 178 191 :=
  table_pass (by decide +kernel)

theorem s19257 : Column true 23 7 28 33 :=
  table_pass (by decide +kernel)

theorem s8048 : Column false 11 3 100 110 :=
  table_pass (by decide +kernel)

theorem s9555 : Column false 31 12 38 53 :=
  table_pass (by decide +kernel)

theorem s9181 : Column false 22 11 57 76 :=
  table_pass (by decide +kernel)

theorem s14566 : Column true 2 1 133 135 :=
  table_pass (by decide +kernel)

theorem s9597 : Column false 33 7 40 49 :=
  table_pass (by decide +kernel)

theorem s18019 : Column true 11 2 57 61 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6380 : Column false 6 0 55 77 :=
  table_pass (by decide +kernel)

theorem s13893 : Column true 2 0 149 151 :=
  table_pass (by decide +kernel)

theorem s18664 : Column true 15 5 37 41 :=
  table_pass (by decide +kernel)

theorem s5710 : Column false 4 1 183 195 :=
  table_pass (by decide +kernel)

theorem s18794 : Column true 17 3 31 34 :=
  table_pass (by decide +kernel)

theorem s8304 : Column false 13 3 83 94 :=
  table_pass (by decide +kernel)

theorem s17611 : Column true 9 4 58 61 :=
  table_pass (by decide +kernel)

theorem s6908 : Column false 7 1 136 142 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17341 : Column true 9 1 28 30 :=
  table_pass (by decide +kernel)

theorem s5835 : Column false 5 0 38 39 :=
  table_pass (by decide +kernel)

theorem s6060 : Column false 5 1 40 42 :=
  table_pass (by decide +kernel)

theorem s6169 : Ticket.Board ⟨false,5,2,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17975 : Column true 11 1 37 40 :=
  table_pass (by decide +kernel)

theorem s9400 : Column false 27 7 38 46 :=
  table_pass (by decide +kernel)

theorem s9166 : Column false 22 8 59 73 :=
  table_pass (by decide +kernel)

theorem s6346 : Column false 5 2 153 158 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9211 : Column false 23 5 42 49 :=
  table_pass (by decide +kernel)

theorem s16767 : Column true 7 0 46 47 :=
  table_pass (by decide +kernel)

theorem s8989 : Column false 19 8 47 54 :=
  table_pass (by decide +kernel)

theorem s6681 : Column false 6 2 245 257 :=
  table_pass (by decide +kernel)

theorem s9393 : Column false 27 5 32 37 :=
  table_pass (by decide +kernel)

theorem s5834 : Column false 5 0 37 38 :=
  table_pass (by decide +kernel)

theorem s9107 : Column false 21 8 46 51 :=
  table_pass (by decide +kernel)

theorem s18686 : Column true 15 7 24 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18066 : Column true 11 3 26 28 :=
  table_pass (by decide +kernel)

theorem s15069 : Ticket.Board ⟨true,3,1,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8581 : Column false 15 2 63 69 :=
  table_pass (by decide +kernel)

theorem s15052 : Ticket.Board ⟨true,3,1,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3212 : Column false 1 0 233 235 :=
  table_pass (by decide +kernel)

theorem s9487 : Column false 29 12 29 35 :=
  table_pass (by decide +kernel)

theorem s9080 : Column false 21 5 35 39 :=
  table_pass (by decide +kernel)

theorem s9210 : Column false 23 5 36 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17602 : Column true 9 4 41 42 :=
  table_pass (by decide +kernel)

theorem s5570 : Ticket.Board ⟨false,4,1,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7898 : Column false 11 0 19 21 :=
  table_pass (by decide +kernel)

theorem s6662 : Column false 6 2 87 91 :=
  table_pass (by decide +kernel)

theorem s6905 : Column false 7 1 114 120 :=
  table_pass (by decide +kernel)

theorem s9041 : Column false 21 1 21 24 :=
  table_pass (by decide +kernel)

theorem s5686 : Column false 4 1 59 63 :=
  table_pass (by decide +kernel)

theorem s7612 : Column false 9 4 31 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8236 : Column false 13 1 20 22 :=
  table_pass (by decide +kernel)

theorem s12617 : Ticket.Board ⟨true,1,0,59⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15109 : Ticket.Board ⟨true,3,1,20⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s19661 : Column true 34 5 34 46 :=
  table_pass (by decide +kernel)

theorem s7013 : Column false 7 2 42 45 :=
  table_pass (by decide +kernel)

theorem s9429 : Column false 28 1 45 55 :=
  table_pass (by decide +kernel)

theorem s3989 : Column false 2 0 161 163 :=
  table_pass (by decide +kernel)

theorem s3257 : Column false 1 0 334 335 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6390 : Ticket.Board ⟨false,6,1,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8521 : Column false 14 6 103 113 :=
  table_pass (by decide +kernel)

theorem s18537 : Column true 14 6 35 37 :=
  table_pass (by decide +kernel)

theorem s12249 : Ticket.Board ⟨true,1,0,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5411 : Column false 3 1 98 100 :=
  table_pass (by decide +kernel)

theorem s19123 : Column true 21 6 62 75 :=
  table_pass (by decide +kernel)

theorem s8923 : Column false 19 2 19 23 :=
  table_pass (by decide +kernel)

theorem s8564 : Column false 15 2 19 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6777 : Column false 7 0 57 59 :=
  table_pass (by decide +kernel)

theorem s12698 : Ticket.Board ⟨true,1,0,73⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18831 : Column true 17 5 88 92 :=
  table_pass (by decide +kernel)

theorem s16108 : Ticket.Board ⟨true,5,2,5⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14443 : Ticket.Board ⟨true,2,1,39⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8995 : Column false 19 9 25 26 :=
  table_pass (by decide +kernel)

theorem s18429 : Column true 13 6 15 17 :=
  table_pass (by decide +kernel)

theorem s12806 : Ticket.Board ⟨true,1,0,94⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12800 : Ticket.Board ⟨true,1,0,94⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3137 : Column false 1 0 141 142 :=
  table_pass (by decide +kernel)

theorem s8654 : Column false 15 7 33 34 :=
  table_pass (by decide +kernel)

theorem s19747 : Column true 38 11 38 44 :=
  table_pass (by decide +kernel)

theorem s9063 : Column false 21 3 62 74 :=
  table_pass (by decide +kernel)

theorem s9426 : Column false 27 13 60 64 :=
  table_pass (by decide +kernel)

theorem s7856 : Column false 10 4 51 53 :=
  table_pass (by decide +kernel)

theorem s5764 : Ticket.Board ⟨false,5,0,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4371 : Ticket.Board ⟨false,2,1,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12815 : Ticket.Board ⟨true,1,0,95⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3961 : Column false 2 0 87 89 :=
  table_pass (by decide +kernel)

theorem s16414 : Ticket.Board ⟨true,6,1,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14495 : Ticket.Board ⟨true,2,1,51⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3844 : Ticket.Board ⟨false,2,0,41⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16837 : Ticket.Board ⟨true,7,1,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16444 : Ticket.Board ⟨true,6,1,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12863 : Ticket.Board ⟨true,1,0,107⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17427 : Ticket.Board ⟨true,9,2,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17182 : Ticket.Board ⟨true,8,1,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14511 : Ticket.Board ⟨true,2,1,57⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17398 : Ticket.Board ⟨true,9,2,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17649 : Ticket.Board ⟨true,10,0,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6824 : Ticket.Board ⟨false,7,1,12⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15255 : Ticket.Board ⟨true,3,1,40⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15237 : Ticket.Board ⟨true,3,1,38⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15797 : Ticket.Board ⟨true,5,0,26⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7085 : Ticket.Board ⟨false,7,3,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16311 : Column true 5 2 50 51 :=
  table_pass (by decide +kernel)

theorem s2922 : Ticket.Board ⟨false,1,0,91⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4693 : Ticket.Board ⟨false,3,0,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14526 : Ticket.Board ⟨true,2,1,67⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4685 : Ticket.Board ⟨false,3,0,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13856 : Ticket.Board ⟨true,2,0,77⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3883 : Ticket.Board ⟨false,2,0,55⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17557 : Ticket.Board ⟨true,9,4,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17575 : Ticket.Board ⟨true,9,4,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17271 : Ticket.Board ⟨true,8,3,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9462 : Column false 29 3 50 54 :=
  table_pass (by decide +kernel)

theorem s6576 : Ticket.Board ⟨false,6,2,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17749 : Ticket.Board ⟨true,10,2,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6309 : Column false 5 2 47 49 :=
  table_pass (by decide +kernel)

theorem s7200 : Ticket.Board ⟨false,8,1,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7452 : Ticket.Board ⟨false,9,2,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6463 : Ticket.Board ⟨false,6,1,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18679 : Column true 15 6 98 105 :=
  table_pass (by decide +kernel)

theorem s6022 : Ticket.Board ⟨false,5,1,27⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17117 : Ticket.Board ⟨true,7,3,25⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s9202 : Column false 23 3 65 68 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16578 : Ticket.Board ⟨true,6,2,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9490 : Column false 29 12 55 58 :=
  table_pass (by decide +kernel)

theorem s15169 : Ticket.Board ⟨true,3,1,28⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6366 : Ticket.Board ⟨false,6,0,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5658 : Ticket.Board ⟨false,4,1,33⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8053 : Ticket.Board ⟨false,11,4,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5673 : Ticket.Board ⟨false,4,1,35⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8764 : Column false 17 4 17 18 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18186 : Ticket.Board ⟨true,12,1,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5347 : Ticket.Board ⟨false,3,1,50⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6590 : Ticket.Board ⟨false,6,2,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7214 : Ticket.Board ⟨false,8,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5342 : Ticket.Board ⟨false,3,1,50⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7332 : Ticket.Board ⟨false,9,1,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17108 : Ticket.Board ⟨true,7,3,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7576 : Ticket.Board ⟨false,9,4,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6470 : Ticket.Board ⟨false,6,1,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9819 : Column false 43 19 43 45 :=
  table_pass (by decide +kernel)

theorem s2670 : Ticket.Board ⟨false,1,0,41⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6821 : Ticket.Board ⟨false,7,1,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12622 : Ticket.Board ⟨true,1,0,59⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6933 : Ticket.Board ⟨false,7,2,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2743 : Ticket.Board ⟨false,1,0,58⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17684 : Ticket.Board ⟨true,10,1,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2807 : Ticket.Board ⟨false,1,0,70⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5761 : Ticket.Board ⟨false,5,0,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12813 : Ticket.Board ⟨true,1,0,95⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12825 : Ticket.Board ⟨true,1,0,97⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2924 : Ticket.Board ⟨false,1,0,91⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3886 : Ticket.Board ⟨false,2,0,55⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3053 : Ticket.Board ⟨false,1,0,118⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8389 : Ticket.Board ⟨false,13,6,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4705 : Column false 3 0 12 13 :=
  table_pass (by decide +kernel)

theorem s6628 : Column false 6 2 28 29 :=
  table_pass (by decide +kernel)

theorem s8856 : Column false 18 3 18 86 :=
  table_pass (by decide +kernel)

theorem s9738 : Column false 40 2 40 39 :=
  table_pass (by decide +kernel)

theorem s9814 : Column false 43 14 43 41 :=
  table_pass (by decide +kernel)

theorem s12501 : Column true 1 0 36 37 :=
  table_pass (by decide +kernel)

theorem s15048 : Column true 3 1 11 12 :=
  table_pass (by decide +kernel)

theorem s16745 : Column true 7 0 20 22 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18942 : Column true 18 9 18 90 :=
  table_pass (by decide +kernel)

theorem s19780 : Column true 40 4 40 39 :=
  table_pass (by decide +kernel)

theorem s19856 : Column true 43 16 43 42 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
