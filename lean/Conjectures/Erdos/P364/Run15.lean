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
theorem s7 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s8 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s6 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s7 s8

theorem s10 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s10 s11

theorem s5 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s6 s9

theorem s14 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s13 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s14 s15

theorem s17 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s18 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s16 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s17 s18

theorem s12 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s13 s16

theorem s4 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s5 s12

theorem s22 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s23 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s21 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s22 s23

theorem s25 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s26 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s24 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s25 s26

theorem s20 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s21 s24

theorem s29 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s30 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s28 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s29 s30

theorem s31 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s27 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s28 s31

theorem s19 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s20 s27

theorem s3 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s4 s19

theorem s36 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s37 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s35 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s36 s37

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s39 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s40 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s38 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s39 s40

theorem s34 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s35 s38

theorem s43 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s44 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s42 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s43 s44

theorem s45 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s41 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s42 s45

theorem s33 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s34 s41

theorem s46 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s32 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [true] :=
  chip_split (by decide +kernel) s33 s46

theorem s2 : Chip ⟨false,1,0,1⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s3 s32

theorem s52 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s53 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s51 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s52 s53

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s55 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s56 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s54 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s55 s56

theorem s50 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s51 s54

theorem s59 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s60 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s58 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s59 s60

theorem s62 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s63 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s61 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s62 s63

theorem s57 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s58 s61

theorem s49 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s50 s57

theorem s67 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s68 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s66 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s67 s68

theorem s70 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s71 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s69 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s70 s71

theorem s65 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s66 s69

theorem s74 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s75 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s73 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s74 s75

theorem s76 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s72 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s73 s76

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s64 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s65 s72

theorem s48 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false] :=
  chip_split (by decide +kernel) s49 s64

theorem s81 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s82 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s80 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s81 s82

theorem s84 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s85 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s83 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s84 s85

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s79 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s80 s83

theorem s88 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s89 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s87 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s88 s89

theorem s90 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s86 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s87 s90

theorem s78 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s79 s86

theorem s91 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s77 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [true] :=
  chip_split (by decide +kernel) s78 s91

theorem s47 : Chip ⟨false,1,0,1⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s48 s77

theorem s92 : Chip ⟨false,1,0,1⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s93 : Chip ⟨false,1,0,1⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1 : Ticket.Board ⟨false,1,0,1⟩ 0 0 :=
  board_join (by decide +kernel) s2 s47 s92 s93

theorem s14191 : Chip ⟨true,2,1,7⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14193 : Chip ⟨true,2,1,7⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14194 : Chip ⟨true,2,1,7⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14192 : Chip ⟨true,2,1,7⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s14193 s14194

theorem s14196 : Chip ⟨true,2,1,7⟩ 0 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14197 : Chip ⟨true,2,1,7⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14195 : Chip ⟨true,2,1,7⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s14196 s14197

theorem s14198 : Chip ⟨true,2,1,7⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14190 : Ticket.Board ⟨true,2,1,7⟩ 0 0 :=
  board_join (by decide +kernel) s14191 s14192 s14195 s14198

theorem s14821 : Chip ⟨true,3,1,5⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14823 : Chip ⟨true,3,1,5⟩ 1 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14824 : Chip ⟨true,3,1,5⟩ 1 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14822 : Chip ⟨true,3,1,5⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s14823 s14824

theorem s14826 : Chip ⟨true,3,1,5⟩ 1 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14827 : Chip ⟨true,3,1,5⟩ 1 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14825 : Chip ⟨true,3,1,5⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s14826 s14827

theorem s14828 : Chip ⟨true,3,1,5⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14820 : Ticket.Board ⟨true,3,1,5⟩ 1 0 :=
  board_join (by decide +kernel) s14821 s14822 s14825 s14828

theorem s14623 : Column true 2 1 659 681 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12209 : Chip ⟨true,1,0,19⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12210 : Chip ⟨true,1,0,19⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12208 : Chip ⟨true,1,0,19⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s12209 s12210

theorem s12212 : Chip ⟨true,1,0,19⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12213 : Chip ⟨true,1,0,19⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12211 : Chip ⟨true,1,0,19⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s12212 s12213

theorem s12214 : Chip ⟨true,1,0,19⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12215 : Chip ⟨true,1,0,19⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12207 : Ticket.Board ⟨true,1,0,19⟩ 0 2 :=
  board_join (by decide +kernel) s12208 s12211 s12214 s12215

theorem s3390 : Column false 1 0 1217 1230 :=
  table_pass (by decide +kernel)

theorem s3411 : Column false 1 0 1522 1536 :=
  table_pass (by decide +kernel)

theorem s3375 : Column false 1 0 1013 1027 :=
  table_pass (by decide +kernel)

theorem s14228 : Chip ⟨true,2,1,7⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14229 : Chip ⟨true,2,1,7⟩ 1 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14230 : Chip ⟨true,2,1,7⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14231 : Chip ⟨true,2,1,7⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14227 : Ticket.Board ⟨true,2,1,7⟩ 1 2 :=
  board_join (by decide +kernel) s14228 s14229 s14230 s14231

theorem s14903 : Chip ⟨true,3,1,6⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14904 : Chip ⟨true,3,1,6⟩ 1 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14905 : Chip ⟨true,3,1,6⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14906 : Chip ⟨true,3,1,6⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14902 : Ticket.Board ⟨true,3,1,6⟩ 1 0 :=
  board_join (by decide +kernel) s14903 s14904 s14905 s14906

theorem s4644 : Column false 2 1 405 427 :=
  table_pass (by decide +kernel)

theorem s4026 : Column false 2 0 403 415 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13207 : Column true 1 0 689 695 :=
  table_pass (by decide +kernel)

theorem s13159 : Column true 1 0 437 442 :=
  table_pass (by decide +kernel)

theorem s13924 : Column true 2 0 271 281 :=
  table_pass (by decide +kernel)

theorem s19535 : Column true 29 14 42 54 :=
  table_pass (by decide +kernel)

theorem s19655 : Column true 33 16 46 55 :=
  table_pass (by decide +kernel)

theorem s18651 : Column true 15 4 78 87 :=
  table_pass (by decide +kernel)

theorem s19288 : Column true 23 11 60 72 :=
  table_pass (by decide +kernel)

theorem s18027 : Column true 11 2 123 135 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2502 : Chip ⟨false,1,0,26⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2503 : Chip ⟨false,1,0,26⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2504 : Chip ⟨false,1,0,26⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2505 : Chip ⟨false,1,0,26⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2501 : Ticket.Board ⟨false,1,0,26⟩ 2 1 :=
  board_join (by decide +kernel) s2502 s2503 s2504 s2505

theorem s18621 : Column true 15 2 91 102 :=
  table_pass (by decide +kernel)

theorem s18407 : Column true 13 5 98 110 :=
  table_pass (by decide +kernel)

theorem s17772 : Column true 10 2 111 125 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18209 : Column true 12 1 67 77 :=
  table_pass (by decide +kernel)

theorem s17665 : Column true 10 0 23 29 :=
  table_pass (by decide +kernel)

theorem s18758 : Column true 17 0 47 59 :=
  table_pass (by decide +kernel)

theorem s13166 : Column true 1 0 466 469 :=
  table_pass (by decide +kernel)

theorem s19407 : Column true 26 11 35 51 :=
  table_pass (by decide +kernel)

theorem s4980 : Chip ⟨false,3,1,8⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4981 : Chip ⟨false,3,1,8⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4982 : Chip ⟨false,3,1,8⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4983 : Chip ⟨false,3,1,8⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4979 : Ticket.Board ⟨false,3,1,8⟩ 0 0 :=
  board_join (by decide +kernel) s4980 s4981 s4982 s4983

theorem s18069 : Column true 11 3 30 37 :=
  table_pass (by decide +kernel)

theorem s16055 : Column true 5 1 46 48 :=
  table_pass (by decide +kernel)

theorem s17216 : Column true 8 1 63 69 :=
  table_pass (by decide +kernel)

theorem s4008 : Column false 2 0 247 253 :=
  table_pass (by decide +kernel)

theorem s14712 : Column true 3 0 103 113 :=
  table_pass (by decide +kernel)

theorem s19044 : Column true 20 1 20 31 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18440 : Column true 13 6 41 46 :=
  table_pass (by decide +kernel)

theorem s3164 : Column false 1 0 157 158 :=
  table_pass (by decide +kernel)

theorem s19451 : Column true 27 10 38 43 :=
  table_pass (by decide +kernel)

theorem s8734 : Column false 17 1 70 87 :=
  table_pass (by decide +kernel)

theorem s9482 : Column false 29 10 43 55 :=
  table_pass (by decide +kernel)

theorem s6361 : Column false 5 2 289 301 :=
  table_pass (by decide +kernel)

theorem s18021 : Column true 11 2 69 75 :=
  table_pass (by decide +kernel)

theorem s13887 : Column true 2 0 133 137 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14704 : Column true 3 0 46 53 :=
  table_pass (by decide +kernel)

theorem s18162 : Column true 11 5 30 34 :=
  table_pass (by decide +kernel)

theorem s19251 : Column true 23 6 29 34 :=
  table_pass (by decide +kernel)

theorem s16882 : Column true 7 1 46 50 :=
  table_pass (by decide +kernel)

theorem s7182 : Column false 7 3 188 200 :=
  table_pass (by decide +kernel)

theorem s2542 : Chip ⟨false,1,0,29⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2543 : Chip ⟨false,1,0,29⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2544 : Chip ⟨false,1,0,29⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2545 : Chip ⟨false,1,0,29⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2541 : Ticket.Board ⟨false,1,0,29⟩ 2 2 :=
  board_join (by decide +kernel) s2542 s2543 s2544 s2545

theorem s12533 : Ticket.Board ⟨true,1,0,41⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17970 : Column true 11 1 26 29 :=
  table_pass (by decide +kernel)

theorem s17616 : Column true 9 4 79 85 :=
  table_pass (by decide +kernel)

theorem s18321 : Column true 13 2 47 51 :=
  table_pass (by decide +kernel)

theorem s8950 : Column false 19 4 69 81 :=
  table_pass (by decide +kernel)

theorem s19113 : Column true 21 5 27 31 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9694 : Column false 37 18 37 47 :=
  table_pass (by decide +kernel)

theorem s8911 : Column false 19 0 66 79 :=
  table_pass (by decide +kernel)

theorem s9170 : Column false 22 9 51 67 :=
  table_pass (by decide +kernel)

theorem s9610 : Column false 33 14 33 42 :=
  table_pass (by decide +kernel)

theorem s19583 : Column true 31 7 42 52 :=
  table_pass (by decide +kernel)

theorem s15050 : Ticket.Board ⟨true,3,1,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8875 : Column false 18 5 55 65 :=
  table_pass (by decide +kernel)

theorem s7671 : Column false 10 0 19 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9008 : Column false 20 1 37 47 :=
  table_pass (by decide +kernel)

theorem s8115 : Column false 11 5 21 22 :=
  table_pass (by decide +kernel)

theorem s7679 : Column false 10 0 59 71 :=
  table_pass (by decide +kernel)

theorem s2792 : Column false 1 0 66 67 :=
  table_pass (by decide +kernel)

theorem s3768 : Ticket.Board ⟨false,2,0,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7178 : Column false 7 3 149 158 :=
  table_pass (by decide +kernel)

theorem s18533 : Column true 14 6 23 25 :=
  table_pass (by decide +kernel)

theorem s9121 : Column false 21 10 35 39 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13766 : Column true 2 0 48 53 :=
  table_pass (by decide +kernel)

theorem s9463 : Column false 29 4 29 37 :=
  table_pass (by decide +kernel)

theorem s9324 : Column false 25 9 52 65 :=
  table_pass (by decide +kernel)

theorem s5682 : Column false 4 1 51 53 :=
  table_pass (by decide +kernel)

theorem s6205 : Column false 5 2 14 15 :=
  table_pass (by decide +kernel)

theorem s18730 : Column true 16 5 21 27 :=
  table_pass (by decide +kernel)

theorem s6784 : Column false 7 0 93 101 :=
  table_pass (by decide +kernel)

theorem s7899 : Column false 11 0 21 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18014 : Column true 11 2 37 42 :=
  table_pass (by decide +kernel)

theorem s8999 : Column false 19 9 37 41 :=
  table_pass (by decide +kernel)

theorem s8808 : Column false 17 7 19 20 :=
  table_pass (by decide +kernel)

theorem s14406 : Ticket.Board ⟨true,2,1,27⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7153 : Column false 7 3 46 49 :=
  table_pass (by decide +kernel)

theorem s4728 : Column false 3 0 22 23 :=
  table_pass (by decide +kernel)

theorem s5470 : Column false 3 1 236 240 :=
  table_pass (by decide +kernel)

theorem s9392 : Column false 27 5 27 32 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9315 : Column false 25 8 25 29 :=
  table_pass (by decide +kernel)

theorem s7849 : Column false 10 4 29 33 :=
  table_pass (by decide +kernel)

theorem s17925 : Column true 11 0 31 34 :=
  table_pass (by decide +kernel)

theorem s9138 : Column false 22 2 59 70 :=
  table_pass (by decide +kernel)

theorem s19087 : Column true 21 1 68 74 :=
  table_pass (by decide +kernel)

theorem s2674 : Ticket.Board ⟨false,1,0,41⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6104 : Column false 5 1 171 175 :=
  table_pass (by decide +kernel)

theorem s6069 : Column false 5 1 54 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7487 : Column false 9 2 34 35 :=
  table_pass (by decide +kernel)

theorem s9686 : Column false 37 10 37 45 :=
  table_pass (by decide +kernel)

theorem s6395 : Ticket.Board ⟨false,6,1,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9103 : Column false 21 8 29 31 :=
  table_pass (by decide +kernel)

theorem s6705 : Column false 6 3 185 211 :=
  table_pass (by decide +kernel)

theorem s7150 : Column false 7 3 40 41 :=
  table_pass (by decide +kernel)

theorem s6665 : Column false 6 2 101 105 :=
  table_pass (by decide +kernel)

theorem s5456 : Column false 3 1 182 185 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7159 : Column false 7 3 58 61 :=
  table_pass (by decide +kernel)

theorem s14328 : Ticket.Board ⟨true,2,1,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12667 : Ticket.Board ⟨true,1,0,67⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3253 : Column false 1 0 323 326 :=
  table_pass (by decide +kernel)

theorem s6893 : Column false 7 1 62 65 :=
  table_pass (by decide +kernel)

theorem s4763 : Column false 3 0 443 461 :=
  table_pass (by decide +kernel)

theorem s6499 : Column false 6 1 53 55 :=
  table_pass (by decide +kernel)

theorem s8933 : Column false 19 3 22 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6088 : Column false 5 1 96 99 :=
  table_pass (by decide +kernel)

theorem s16110 : Ticket.Board ⟨true,5,2,5⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14450 : Ticket.Board ⟨true,2,1,39⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16694 : Ticket.Board ⟨true,7,0,10⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6773 : Column false 7 0 43 46 :=
  table_pass (by decide +kernel)

theorem s12807 : Ticket.Board ⟨true,1,0,94⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12801 : Ticket.Board ⟨true,1,0,94⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4580 : Column false 2 1 71 73 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15164 : Ticket.Board ⟨true,3,1,28⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4461 : Ticket.Board ⟨false,2,1,31⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5433 : Column false 3 1 130 132 :=
  table_pass (by decide +kernel)

theorem s14561 : Column true 2 1 119 121 :=
  table_pass (by decide +kernel)

theorem s16936 : Ticket.Board ⟨true,7,2,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4477 : Ticket.Board ⟨false,2,1,33⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2381 : Ticket.Board ⟨false,1,0,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8712 : Column false 16 7 93 100 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9729 : Column false 39 13 39 44 :=
  table_pass (by decide +kernel)

theorem s5171 : Ticket.Board ⟨false,3,1,25⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6214 : Ticket.Board ⟨false,5,2,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16926 : Ticket.Board ⟨true,7,2,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6207 : Ticket.Board ⟨false,5,2,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15764 : Ticket.Board ⟨true,5,0,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12944 : Ticket.Board ⟨true,1,0,122⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6569 : Ticket.Board ⟨false,6,2,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2853 : Ticket.Board ⟨false,1,0,77⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17689 : Ticket.Board ⟨true,10,1,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12968 : Ticket.Board ⟨true,1,0,130⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16456 : Ticket.Board ⟨true,6,1,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17329 : Ticket.Board ⟨true,9,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17826 : Ticket.Board ⟨true,10,4,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15996 : Ticket.Board ⟨true,5,1,24⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17402 : Ticket.Board ⟨true,9,2,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13006 : Ticket.Board ⟨true,1,0,142⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13851 : Ticket.Board ⟨true,2,0,73⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17632 : Ticket.Board ⟨true,10,0,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15277 : Ticket.Board ⟨true,3,1,44⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3870 : Ticket.Board ⟨false,2,0,53⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15311 : Ticket.Board ⟨true,3,1,49⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16045 : Ticket.Board ⟨true,5,1,31⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5801 : Ticket.Board ⟨false,5,0,22⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2960 : Ticket.Board ⟨false,1,0,97⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s4538 : Ticket.Board ⟨false,2,1,51⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17254 : Ticket.Board ⟨true,8,3,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6847 : Ticket.Board ⟨false,7,1,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18359 : Ticket.Board ⟨true,13,4,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3071 : Ticket.Board ⟨false,1,0,122⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16746 : Ticket.Board ⟨true,7,0,22⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7462 : Ticket.Board ⟨false,9,2,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9530 : Column false 31 0 46 50 :=
  table_pass (by decide +kernel)

theorem s3922 : Ticket.Board ⟨false,2,0,65⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5810 : Ticket.Board ⟨false,5,0,23⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3931 : Ticket.Board ⟨false,2,0,67⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7729 : Ticket.Board ⟨false,10,2,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7545 : Ticket.Board ⟨false,9,4,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6222 : Ticket.Board ⟨false,5,2,18⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3088 : Ticket.Board ⟨false,1,0,127⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17530 : Ticket.Board ⟨true,9,4,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17900 : Ticket.Board ⟨true,11,0,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3116 : Ticket.Board ⟨false,1,0,133⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6271 : Ticket.Board ⟨false,5,2,30⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6007 : Ticket.Board ⟨false,5,1,24⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6474 : Ticket.Board ⟨false,6,1,23⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15242 : Ticket.Board ⟨true,3,1,38⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6292 : Ticket.Board ⟨false,5,2,34⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6588 : Ticket.Board ⟨false,6,2,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7212 : Ticket.Board ⟨false,8,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17629 : Column true 9 4 171 173 :=
  table_pass (by decide +kernel)

theorem s8354 : Ticket.Board ⟨false,13,5,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18151 : Ticket.Board ⟨true,11,5,16⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6009 : Ticket.Board ⟨false,5,1,24⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7839 : Ticket.Board ⟨false,10,4,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17946 : Ticket.Board ⟨true,11,1,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9820 : Column false 43 20 43 46 :=
  table_pass (by decide +kernel)

theorem s6634 : Ticket.Board ⟨false,6,2,29⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17424 : Ticket.Board ⟨true,9,2,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12675 : Ticket.Board ⟨true,1,0,70⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12653 : Ticket.Board ⟨true,1,0,65⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6975 : Ticket.Board ⟨false,7,2,18⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3820 : Ticket.Board ⟨false,2,0,35⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12760 : Ticket.Board ⟨true,1,0,85⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6688 : Ticket.Board ⟨false,6,3,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12846 : Ticket.Board ⟨true,1,0,103⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2935 : Ticket.Board ⟨false,1,0,94⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6368 : Ticket.Board ⟨false,6,0,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3098 : Ticket.Board ⟨false,1,0,130⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3928 : Ticket.Board ⟨false,2,0,67⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5069 : Column false 3 1 11 12 :=
  table_pass (by decide +kernel)

theorem s6729 : Column false 7 0 12 13 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9005 : Column false 20 0 20 77 :=
  table_pass (by decide +kernel)

theorem s9741 : Column false 40 5 40 40 :=
  table_pass (by decide +kernel)

theorem s9817 : Column false 43 17 43 43 :=
  table_pass (by decide +kernel)

theorem s12595 : Column true 1 0 54 55 :=
  table_pass (by decide +kernel)

theorem s15101 : Column true 3 1 19 20 :=
  table_pass (by decide +kernel)

theorem s16845 : Column true 7 1 18 20 :=
  table_pass (by decide +kernel)

theorem s19055 : Column true 20 4 20 78 :=
  table_pass (by decide +kernel)

theorem s19783 : Column true 40 7 40 40 :=
  table_pass (by decide +kernel)

theorem s19862 : Column true 44 0 44 35 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
