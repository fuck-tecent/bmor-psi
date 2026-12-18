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
theorem s1084 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1085 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1083 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s1084 s1085

theorem s1087 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1088 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1086 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s1087 s1088

theorem s1082 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s1083 s1086

theorem s1091 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1092 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1090 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s1091 s1092

theorem s1093 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1089 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s1090 s1093

theorem s1081 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [false] :=
  chip_split (by decide +kernel) s1082 s1089

theorem s1097 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1098 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1096 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s1097 s1098

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1099 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1095 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s1096 s1099

theorem s1100 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1094 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [true] :=
  chip_split (by decide +kernel) s1095 s1100

theorem s1080 : Chip ⟨false,1,0,2⟩ 1 1 1 2 [] :=
  chip_split (by decide +kernel) s1081 s1094

theorem s1105 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1106 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1104 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s1105 s1106

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1108 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1109 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1107 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s1108 s1109

theorem s1103 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s1104 s1107

theorem s1112 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1113 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1111 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s1112 s1113

theorem s1114 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1110 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s1111 s1114

theorem s1102 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [false] :=
  chip_split (by decide +kernel) s1103 s1110

theorem s1118 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1119 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1117 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s1118 s1119

theorem s1120 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1116 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s1117 s1120

theorem s1121 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1115 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [true] :=
  chip_split (by decide +kernel) s1116 s1121

theorem s1101 : Chip ⟨false,1,0,2⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s1102 s1115

theorem s1122 : Chip ⟨false,1,0,2⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1123 : Chip ⟨false,1,0,2⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1079 : Ticket.Board ⟨false,1,0,2⟩ 1 1 :=
  board_join (by decide +kernel) s1080 s1101 s1122 s1123

theorem s14070 : Chip ⟨true,2,1,3⟩ 1 1 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s14071 : Chip ⟨true,2,1,3⟩ 1 1 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s14069 : Chip ⟨true,2,1,3⟩ 1 1 1 2 [false] :=
  chip_split (by decide +kernel) s14070 s14071

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14073 : Chip ⟨true,2,1,3⟩ 1 1 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s14074 : Chip ⟨true,2,1,3⟩ 1 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14072 : Chip ⟨true,2,1,3⟩ 1 1 1 2 [true] :=
  chip_split (by decide +kernel) s14073 s14074

theorem s14068 : Chip ⟨true,2,1,3⟩ 1 1 1 2 [] :=
  chip_split (by decide +kernel) s14069 s14072

theorem s14075 : Chip ⟨true,2,1,3⟩ 1 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14078 : Chip ⟨true,2,1,3⟩ 1 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s14079 : Chip ⟨true,2,1,3⟩ 1 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s14077 : Chip ⟨true,2,1,3⟩ 1 1 2 1 [false] :=
  chip_split (by decide +kernel) s14078 s14079

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14081 : Chip ⟨true,2,1,3⟩ 1 1 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s14082 : Chip ⟨true,2,1,3⟩ 1 1 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14080 : Chip ⟨true,2,1,3⟩ 1 1 2 1 [true] :=
  chip_split (by decide +kernel) s14081 s14082

theorem s14076 : Chip ⟨true,2,1,3⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s14077 s14080

theorem s14083 : Chip ⟨true,2,1,3⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14067 : Ticket.Board ⟨true,2,1,3⟩ 1 1 :=
  board_join (by decide +kernel) s14068 s14075 s14076 s14083

theorem s13353 : Chip ⟨true,2,0,5⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13356 : Chip ⟨true,2,0,5⟩ 0 1 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13357 : Chip ⟨true,2,0,5⟩ 0 1 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13355 : Chip ⟨true,2,0,5⟩ 0 1 1 1 [false] :=
  chip_split (by decide +kernel) s13356 s13357

theorem s13358 : Chip ⟨true,2,0,5⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13354 : Chip ⟨true,2,0,5⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s13355 s13358

theorem s13361 : Chip ⟨true,2,0,5⟩ 0 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s13362 : Chip ⟨true,2,0,5⟩ 0 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13360 : Chip ⟨true,2,0,5⟩ 0 1 2 1 [false] :=
  chip_split (by decide +kernel) s13361 s13362

theorem s13363 : Chip ⟨true,2,0,5⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13359 : Chip ⟨true,2,0,5⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s13360 s13363

theorem s13364 : Chip ⟨true,2,0,5⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13352 : Ticket.Board ⟨true,2,0,5⟩ 0 1 :=
  board_join (by decide +kernel) s13353 s13354 s13359 s13364

theorem s1987 : Chip ⟨false,1,0,10⟩ 0 1 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1988 : Chip ⟨false,1,0,10⟩ 0 1 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1986 : Chip ⟨false,1,0,10⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s1987 s1988

theorem s1989 : Chip ⟨false,1,0,10⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s1985 : Chip ⟨false,1,0,10⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s1986 s1989

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1990 : Chip ⟨false,1,0,10⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1993 : Chip ⟨false,1,0,10⟩ 0 1 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1994 : Chip ⟨false,1,0,10⟩ 0 1 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1992 : Chip ⟨false,1,0,10⟩ 0 1 2 1 [false] :=
  chip_split (by decide +kernel) s1993 s1994

theorem s1995 : Chip ⟨false,1,0,10⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1991 : Chip ⟨false,1,0,10⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s1992 s1995

theorem s1996 : Chip ⟨false,1,0,10⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1984 : Ticket.Board ⟨false,1,0,10⟩ 0 1 :=
  board_join (by decide +kernel) s1985 s1990 s1991 s1996

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3607 : Chip ⟨false,2,0,7⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3609 : Chip ⟨false,2,0,7⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3610 : Chip ⟨false,2,0,7⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3608 : Chip ⟨false,2,0,7⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s3609 s3610

theorem s3612 : Chip ⟨false,2,0,7⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3613 : Chip ⟨false,2,0,7⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3611 : Chip ⟨false,2,0,7⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s3612 s3613

theorem s3614 : Chip ⟨false,2,0,7⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3606 : Ticket.Board ⟨false,2,0,7⟩ 2 1 :=
  board_join (by decide +kernel) s3607 s3608 s3611 s3614

theorem s2177 : Chip ⟨false,1,0,13⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2178 : Chip ⟨false,1,0,13⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2176 : Chip ⟨false,1,0,13⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s2177 s2178

theorem s2179 : Chip ⟨false,1,0,13⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2181 : Chip ⟨false,1,0,13⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2182 : Chip ⟨false,1,0,13⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2180 : Chip ⟨false,1,0,13⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s2181 s2182

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2183 : Chip ⟨false,1,0,13⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2175 : Ticket.Board ⟨false,1,0,13⟩ 2 1 :=
  board_join (by decide +kernel) s2176 s2179 s2180 s2183

theorem s13268 : Column true 1 0 1374 1390 :=
  table_pass (by decide +kernel)

theorem s3387 : Column false 1 0 1171 1187 :=
  table_pass (by decide +kernel)

theorem s13949 : Column true 2 0 521 541 :=
  table_pass (by decide +kernel)

theorem s16146 : Chip ⟨true,5,2,6⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s16147 : Chip ⟨true,5,2,6⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16148 : Chip ⟨true,5,2,6⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16149 : Chip ⟨true,5,2,6⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s16145 : Ticket.Board ⟨true,5,2,6⟩ 2 2 :=
  board_join (by decide +kernel) s16146 s16147 s16148 s16149

theorem s4952 : Chip ⟨false,3,1,6⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4953 : Chip ⟨false,3,1,6⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4951 : Chip ⟨false,3,1,6⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s4952 s4953

theorem s4955 : Chip ⟨false,3,1,6⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4956 : Chip ⟨false,3,1,6⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4954 : Chip ⟨false,3,1,6⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s4955 s4956

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4957 : Chip ⟨false,3,1,6⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4958 : Chip ⟨false,3,1,6⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4950 : Ticket.Board ⟨false,3,1,6⟩ 2 0 :=
  board_join (by decide +kernel) s4951 s4954 s4957 s4958

theorem s13192 : Column true 1 0 589 595 :=
  table_pass (by decide +kernel)

theorem s3651 : Chip ⟨false,2,0,11⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3653 : Chip ⟨false,2,0,11⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3654 : Chip ⟨false,2,0,11⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3652 : Chip ⟨false,2,0,11⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s3653 s3654

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3656 : Chip ⟨false,2,0,11⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3657 : Chip ⟨false,2,0,11⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3655 : Chip ⟨false,2,0,11⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s3656 s3657

theorem s3658 : Chip ⟨false,2,0,11⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3650 : Ticket.Board ⟨false,2,0,11⟩ 2 0 :=
  board_join (by decide +kernel) s3651 s3652 s3655 s3658

theorem s4024 : Column false 2 0 381 393 :=
  table_pass (by decide +kernel)

theorem s3334 : Column false 1 0 649 658 :=
  table_pass (by decide +kernel)

theorem s15033 : Chip ⟨true,3,1,10⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15034 : Chip ⟨true,3,1,10⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15035 : Chip ⟨true,3,1,10⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15036 : Chip ⟨true,3,1,10⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15032 : Ticket.Board ⟨true,3,1,10⟩ 2 0 :=
  board_join (by decide +kernel) s15033 s15034 s15035 s15036

theorem s16789 : Column true 7 0 191 206 :=
  table_pass (by decide +kernel)

theorem s17462 : Column true 9 2 22 23 :=
  table_pass (by decide +kernel)

theorem s18264 : Column true 12 5 109 127 :=
  table_pass (by decide +kernel)

theorem s18516 : Column true 14 5 14 17 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18760 : Column true 17 0 70 82 :=
  table_pass (by decide +kernel)

theorem s19394 : Column true 26 7 37 55 :=
  table_pass (by decide +kernel)

theorem s18569 : Column true 15 0 15 29 :=
  table_pass (by decide +kernel)

theorem s19176 : Column true 22 3 37 53 :=
  table_pass (by decide +kernel)

theorem s19650 : Column true 33 14 41 50 :=
  table_pass (by decide +kernel)

theorem s13711 : Column true 2 0 32 35 :=
  table_pass (by decide +kernel)

theorem s17500 : Column true 9 2 141 150 :=
  table_pass (by decide +kernel)

theorem s18388 : Column true 13 5 18 19 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19397 : Column true 26 8 37 55 :=
  table_pass (by decide +kernel)

theorem s16812 : Column true 7 1 10 12 :=
  table_pass (by decide +kernel)

theorem s19215 : Column true 22 11 45 57 :=
  table_pass (by decide +kernel)

theorem s18282 : Column true 13 0 67 74 :=
  table_pass (by decide +kernel)

theorem s18515 : Column true 14 4 97 111 :=
  table_pass (by decide +kernel)

theorem s13062 : Column true 1 0 209 210 :=
  table_pass (by decide +kernel)

theorem s18966 : Column true 19 2 42 50 :=
  table_pass (by decide +kernel)

theorem s19551 : Column true 30 8 30 39 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18381 : Column true 13 4 81 90 :=
  table_pass (by decide +kernel)

theorem s18375 : Column true 13 4 41 45 :=
  table_pass (by decide +kernel)

theorem s14379 : Ticket.Board ⟨true,2,1,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18463 : Column true 14 1 14 17 :=
  table_pass (by decide +kernel)

theorem s18674 : Column true 15 6 15 26 :=
  table_pass (by decide +kernel)

theorem s18809 : Column true 17 4 30 33 :=
  table_pass (by decide +kernel)

theorem s8830 : Column false 17 8 63 78 :=
  table_pass (by decide +kernel)

theorem s4013 : Column false 2 0 281 287 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18697 : Column true 15 7 45 50 :=
  table_pass (by decide +kernel)

theorem s7724 : Column false 10 1 133 154 :=
  table_pass (by decide +kernel)

theorem s15380 : Column true 3 1 84 85 :=
  table_pass (by decide +kernel)

theorem s9461 : Column false 29 3 38 50 :=
  table_pass (by decide +kernel)

theorem s13685 : Ticket.Board ⟨true,2,0,23⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3274 : Column false 1 0 377 381 :=
  table_pass (by decide +kernel)

theorem s9265 : Column false 24 5 51 65 :=
  table_pass (by decide +kernel)

theorem s9029 : Column false 20 7 61 80 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15077 : Ticket.Board ⟨true,3,1,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8667 : Column false 15 7 94 105 :=
  table_pass (by decide +kernel)

theorem s8422 : Column false 13 6 87 101 :=
  table_pass (by decide +kernel)

theorem s8025 : Column false 11 3 15 17 :=
  table_pass (by decide +kernel)

theorem s9015 : Column false 20 3 39 55 :=
  table_pass (by decide +kernel)

theorem s8888 : Column false 18 7 65 77 :=
  table_pass (by decide +kernel)

theorem s7479 : Column false 9 2 22 23 :=
  table_pass (by decide +kernel)

theorem s12553 : Ticket.Board ⟨true,1,0,43⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19676 : Column true 35 1 35 44 :=
  table_pass (by decide +kernel)

theorem s18104 : Column true 11 4 25 27 :=
  table_pass (by decide +kernel)

theorem s16083 : Column true 5 1 118 123 :=
  table_pass (by decide +kernel)

theorem s16645 : Column true 6 2 101 105 :=
  table_pass (by decide +kernel)

theorem s18480 : Column true 14 2 27 31 :=
  table_pass (by decide +kernel)

theorem s8675 : Column false 16 1 39 47 :=
  table_pass (by decide +kernel)

theorem s7910 : Column false 11 0 70 79 :=
  table_pass (by decide +kernel)

theorem s3207 : Column false 1 0 226 227 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7864 : Column false 10 4 105 117 :=
  table_pass (by decide +kernel)

theorem s7039 : Column false 7 2 159 167 :=
  table_pass (by decide +kernel)

theorem s6106 : Column false 5 1 183 188 :=
  table_pass (by decide +kernel)

theorem s9513 : Column false 30 8 39 49 :=
  table_pass (by decide +kernel)

theorem s9604 : Column false 33 11 33 40 :=
  table_pass (by decide +kernel)

theorem s7032 : Column false 7 2 107 113 :=
  table_pass (by decide +kernel)

theorem s7609 : Column false 9 4 26 27 :=
  table_pass (by decide +kernel)

theorem s5464 : Column false 3 1 209 213 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5087 : Ticket.Board ⟨false,3,1,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9187 : Column false 23 1 28 34 :=
  table_pass (by decide +kernel)

theorem s7708 : Column false 10 1 23 25 :=
  table_pass (by decide +kernel)

theorem s8673 : Column false 16 1 27 33 :=
  table_pass (by decide +kernel)

theorem s19061 : Column true 20 7 20 25 :=
  table_pass (by decide +kernel)

theorem s7391 : Column false 9 1 51 54 :=
  table_pass (by decide +kernel)

theorem s18293 : Column true 13 1 24 26 :=
  table_pass (by decide +kernel)

theorem s8882 : Column false 18 7 25 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13123 : Column true 1 0 331 334 :=
  table_pass (by decide +kernel)

theorem s15097 : Ticket.Board ⟨true,3,1,18⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8300 : Column false 13 3 55 59 :=
  table_pass (by decide +kernel)

theorem s18837 : Column true 17 6 29 31 :=
  table_pass (by decide +kernel)

theorem s19702 : Column true 36 5 36 44 :=
  table_pass (by decide +kernel)

theorem s5071 : Ticket.Board ⟨false,3,1,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16537 : Ticket.Board ⟨true,6,2,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17138 : Column true 7 3 50 52 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3219 : Column false 1 0 251 253 :=
  table_pass (by decide +kernel)

theorem s16489 : Column true 6 1 55 57 :=
  table_pass (by decide +kernel)

theorem s5855 : Column false 5 0 101 106 :=
  table_pass (by decide +kernel)

theorem s2672 : Ticket.Board ⟨false,1,0,41⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9094 : Column false 21 7 38 43 :=
  table_pass (by decide +kernel)

theorem s7246 : Column false 8 1 79 85 :=
  table_pass (by decide +kernel)

theorem s7629 : Column false 9 4 59 62 :=
  table_pass (by decide +kernel)

theorem s17604 : Column true 9 4 43 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2693 : Ticket.Board ⟨false,1,0,43⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s13718 : Ticket.Board ⟨true,2,0,35⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3249 : Column false 1 0 314 317 :=
  table_pass (by decide +kernel)

theorem s8606 : Column false 15 4 41 43 :=
  table_pass (by decide +kernel)

theorem s18689 : Column true 15 7 28 29 :=
  table_pass (by decide +kernel)

theorem s5460 : Column false 3 1 196 198 :=
  table_pass (by decide +kernel)

theorem s12650 : Ticket.Board ⟨true,1,0,65⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12250 : Ticket.Board ⟨true,1,0,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8371 : Column false 13 5 32 35 :=
  table_pass (by decide +kernel)

theorem s3268 : Column false 1 0 362 365 :=
  table_pass (by decide +kernel)

theorem s4731 : Column false 3 0 29 31 :=
  table_pass (by decide +kernel)

theorem s9515 : Column false 30 9 30 54 :=
  table_pass (by decide +kernel)

theorem s8671 : Column false 16 1 21 23 :=
  table_pass (by decide +kernel)

theorem s15527 : Ticket.Board ⟨true,4,1,5⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4454 : Ticket.Board ⟨false,2,1,27⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8412 : Column false 13 6 34 35 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12713 : Ticket.Board ⟨true,1,0,77⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4568 : Column false 2 1 58 67 :=
  table_pass (by decide +kernel)

theorem s6806 : Ticket.Board ⟨false,7,1,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13637 : Ticket.Board ⟨true,2,0,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15171 : Ticket.Board ⟨true,3,1,28⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9585 : Column false 33 0 33 47 :=
  table_pass (by decide +kernel)

theorem s8240 : Column false 13 1 26 30 :=
  table_pass (by decide +kernel)

theorem s6709 : Ticket.Board ⟨false,7,0,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16208 : Ticket.Board ⟨true,5,2,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16720 : Ticket.Board ⟨true,7,0,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16438 : Ticket.Board ⟨true,6,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2835 : Ticket.Board ⟨false,1,0,74⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17727 : Ticket.Board ⟨true,10,2,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17061 : Ticket.Board ⟨true,7,3,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18268 : Column true 13 0 15 17 :=
  table_pass (by decide +kernel)

theorem s17083 : Ticket.Board ⟨true,7,3,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6418 : Ticket.Board ⟨false,6,1,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6928 : Ticket.Board ⟨false,7,2,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8063 : Column false 11 4 14 15 :=
  table_pass (by decide +kernel)

theorem s18135 : Ticket.Board ⟨true,11,5,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19651 : Column true 33 14 50 53 :=
  table_pass (by decide +kernel)

theorem s16973 : Ticket.Board ⟨true,7,2,18⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6225 : Ticket.Board ⟨false,5,2,18⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5182 : Ticket.Board ⟨false,3,1,26⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3648 : Ticket.Board ⟨false,2,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15641 : Ticket.Board ⟨true,4,1,29⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16706 : Ticket.Board ⟨true,7,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12928 : Ticket.Board ⟨true,1,0,119⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15928 : Ticket.Board ⟨true,5,1,8⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16592 : Ticket.Board ⟨true,6,2,23⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4514 : Ticket.Board ⟨false,2,1,45⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17192 : Ticket.Board ⟨true,8,1,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17436 : Ticket.Board ⟨true,9,2,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3722 : Ticket.Board ⟨false,2,0,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6256 : Ticket.Board ⟨false,5,2,22⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19020 : Column true 19 7 81 84 :=
  table_pass (by decide +kernel)

theorem s13855 : Ticket.Board ⟨true,2,0,77⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3882 : Ticket.Board ⟨false,2,0,55⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17556 : Ticket.Board ⟨true,9,4,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17574 : Ticket.Board ⟨true,9,4,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17269 : Ticket.Board ⟨true,8,3,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16982 : Ticket.Board ⟨true,7,2,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7099 : Ticket.Board ⟨false,7,3,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17751 : Ticket.Board ⟨true,10,2,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8321 : Column false 13 4 19 21 :=
  table_pass (by decide +kernel)

theorem s17698 : Ticket.Board ⟨true,10,1,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17413 : Ticket.Board ⟨true,9,2,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15126 : Ticket.Board ⟨true,3,1,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8101 : Ticket.Board ⟨false,11,5,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5647 : Ticket.Board ⟨false,4,1,29⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18147 : Ticket.Board ⟨true,11,5,16⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s4708 : Ticket.Board ⟨false,3,0,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13695 : Ticket.Board ⟨true,2,0,29⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3954 : Ticket.Board ⟨false,2,0,73⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7102 : Ticket.Board ⟨false,7,3,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2677 : Ticket.Board ⟨false,1,0,42⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19738 : Column true 38 2 38 41 :=
  table_pass (by decide +kernel)

theorem s5605 : Ticket.Board ⟨false,4,1,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6033 : Ticket.Board ⟨false,5,1,28⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7279 : Ticket.Board ⟨false,8,3,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15780 : Ticket.Board ⟨true,5,0,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7749 : Ticket.Board ⟨false,10,2,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8015 : Ticket.Board ⟨false,11,3,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18801 : Column true 17 3 88 91 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8349 : Ticket.Board ⟨false,13,5,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2650 : Ticket.Board ⟨false,1,0,38⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6047 : Ticket.Board ⟨false,5,1,31⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12253 : Ticket.Board ⟨true,1,0,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6052 : Ticket.Board ⟨false,5,1,31⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13737 : Ticket.Board ⟨true,2,0,41⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5346 : Ticket.Board ⟨false,3,1,50⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9821 : Column false 43 21 43 46 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6273 : Ticket.Board ⟨false,5,2,30⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7753 : Ticket.Board ⟨false,10,2,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16468 : Ticket.Board ⟨true,6,1,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14502 : Ticket.Board ⟨true,2,1,55⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13827 : Ticket.Board ⟨true,2,0,67⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s13838 : Ticket.Board ⟨true,2,0,71⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2583 : Ticket.Board ⟨false,1,0,33⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12888 : Ticket.Board ⟨true,1,0,110⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2914 : Ticket.Board ⟨false,1,0,89⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2956 : Ticket.Board ⟨false,1,0,97⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3055 : Ticket.Board ⟨false,1,0,118⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s1970 : Column false 1 0 8 10 :=
  table_pass (by decide +kernel)

theorem s3412 : Column false 2 0 2 3 :=
  table_pass (by decide +kernel)

theorem s5622 : Column false 4 1 22 23 :=
  table_pass (by decide +kernel)

theorem s7267 : Column false 8 3 12 13 :=
  table_pass (by decide +kernel)

theorem s9408 : Column false 27 9 27 60 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9764 : Column false 41 7 41 39 :=
  table_pass (by decide +kernel)

theorem s9839 : Column false 44 17 44 42 :=
  table_pass (by decide +kernel)

theorem s13610 : Column true 2 0 14 15 :=
  table_pass (by decide +kernel)

theorem s15698 : Column true 4 2 4 385 :=
  table_pass (by decide +kernel)

theorem s17322 : Column true 9 1 13 15 :=
  table_pass (by decide +kernel)

theorem s19467 : Column true 28 0 28 55 :=
  table_pass (by decide +kernel)

theorem s19806 : Column true 41 9 41 40 :=
  table_pass (by decide +kernel)

theorem s19881 : Column true 44 19 44 44 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
