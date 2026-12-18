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
theorem s1129 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1130 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1128 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s1129 s1130

theorem s1132 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1133 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1131 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s1132 s1133

theorem s1127 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s1128 s1131

theorem s1136 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1137 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1135 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s1136 s1137

theorem s1138 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1134 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s1135 s1138

theorem s1126 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [false] :=
  chip_split (by decide +kernel) s1127 s1134

theorem s1142 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1143 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1141 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s1142 s1143

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1144 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1140 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s1141 s1144

theorem s1145 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1139 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [true] :=
  chip_split (by decide +kernel) s1140 s1145

theorem s1125 : Chip ⟨false,1,0,2⟩ 1 2 1 2 [] :=
  chip_split (by decide +kernel) s1126 s1139

theorem s1150 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1151 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1149 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s1150 s1151

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1153 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1154 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1152 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s1153 s1154

theorem s1148 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s1149 s1152

theorem s1157 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1158 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1156 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s1157 s1158

theorem s1159 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1155 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s1156 s1159

theorem s1147 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [false] :=
  chip_split (by decide +kernel) s1148 s1155

theorem s1163 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1164 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1162 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s1163 s1164

theorem s1165 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1161 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s1162 s1165

theorem s1166 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1160 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [true] :=
  chip_split (by decide +kernel) s1161 s1166

theorem s1146 : Chip ⟨false,1,0,2⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s1147 s1160

theorem s1167 : Chip ⟨false,1,0,2⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1168 : Chip ⟨false,1,0,2⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1124 : Ticket.Board ⟨false,1,0,2⟩ 1 2 :=
  board_join (by decide +kernel) s1125 s1146 s1167 s1168

theorem s14087 : Chip ⟨true,2,1,3⟩ 1 2 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s14088 : Chip ⟨true,2,1,3⟩ 1 2 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s14086 : Chip ⟨true,2,1,3⟩ 1 2 1 2 [false] :=
  chip_split (by decide +kernel) s14087 s14088

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14090 : Chip ⟨true,2,1,3⟩ 1 2 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s14091 : Chip ⟨true,2,1,3⟩ 1 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14089 : Chip ⟨true,2,1,3⟩ 1 2 1 2 [true] :=
  chip_split (by decide +kernel) s14090 s14091

theorem s14085 : Chip ⟨true,2,1,3⟩ 1 2 1 2 [] :=
  chip_split (by decide +kernel) s14086 s14089

theorem s14092 : Chip ⟨true,2,1,3⟩ 1 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14095 : Chip ⟨true,2,1,3⟩ 1 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s14096 : Chip ⟨true,2,1,3⟩ 1 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s14094 : Chip ⟨true,2,1,3⟩ 1 2 2 1 [false] :=
  chip_split (by decide +kernel) s14095 s14096

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14098 : Chip ⟨true,2,1,3⟩ 1 2 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s14099 : Chip ⟨true,2,1,3⟩ 1 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14097 : Chip ⟨true,2,1,3⟩ 1 2 2 1 [true] :=
  chip_split (by decide +kernel) s14098 s14099

theorem s14093 : Chip ⟨true,2,1,3⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s14094 s14097

theorem s14100 : Chip ⟨true,2,1,3⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14084 : Ticket.Board ⟨true,2,1,3⟩ 1 2 :=
  board_join (by decide +kernel) s14085 s14092 s14093 s14100

theorem s13366 : Chip ⟨true,2,0,5⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13369 : Chip ⟨true,2,0,5⟩ 0 2 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13370 : Chip ⟨true,2,0,5⟩ 0 2 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13368 : Chip ⟨true,2,0,5⟩ 0 2 1 1 [false] :=
  chip_split (by decide +kernel) s13369 s13370

theorem s13371 : Chip ⟨true,2,0,5⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13367 : Chip ⟨true,2,0,5⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s13368 s13371

theorem s13374 : Chip ⟨true,2,0,5⟩ 0 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s13375 : Chip ⟨true,2,0,5⟩ 0 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13373 : Chip ⟨true,2,0,5⟩ 0 2 2 1 [false] :=
  chip_split (by decide +kernel) s13374 s13375

theorem s13376 : Chip ⟨true,2,0,5⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13372 : Chip ⟨true,2,0,5⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s13373 s13376

theorem s13377 : Chip ⟨true,2,0,5⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13365 : Ticket.Board ⟨true,2,0,5⟩ 0 2 :=
  board_join (by decide +kernel) s13366 s13367 s13372 s13377

theorem s2000 : Chip ⟨false,1,0,10⟩ 0 2 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s2001 : Chip ⟨false,1,0,10⟩ 0 2 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1999 : Chip ⟨false,1,0,10⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s2000 s2001

theorem s2002 : Chip ⟨false,1,0,10⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s1998 : Chip ⟨false,1,0,10⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s1999 s2002

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2003 : Chip ⟨false,1,0,10⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2006 : Chip ⟨false,1,0,10⟩ 0 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s2007 : Chip ⟨false,1,0,10⟩ 0 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s2005 : Chip ⟨false,1,0,10⟩ 0 2 2 1 [false] :=
  chip_split (by decide +kernel) s2006 s2007

theorem s2008 : Chip ⟨false,1,0,10⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2004 : Chip ⟨false,1,0,10⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s2005 s2008

theorem s2009 : Chip ⟨false,1,0,10⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1997 : Ticket.Board ⟨false,1,0,10⟩ 0 2 :=
  board_join (by decide +kernel) s1998 s2003 s2004 s2009

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3616 : Chip ⟨false,2,0,7⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3618 : Chip ⟨false,2,0,7⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3619 : Chip ⟨false,2,0,7⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3617 : Chip ⟨false,2,0,7⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s3618 s3619

theorem s3621 : Chip ⟨false,2,0,7⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3622 : Chip ⟨false,2,0,7⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3620 : Chip ⟨false,2,0,7⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s3621 s3622

theorem s3623 : Chip ⟨false,2,0,7⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3615 : Ticket.Board ⟨false,2,0,7⟩ 2 2 :=
  board_join (by decide +kernel) s3616 s3617 s3620 s3623

theorem s2186 : Chip ⟨false,1,0,13⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2187 : Chip ⟨false,1,0,13⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2185 : Chip ⟨false,1,0,13⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s2186 s2187

theorem s2188 : Chip ⟨false,1,0,13⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2190 : Chip ⟨false,1,0,13⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2191 : Chip ⟨false,1,0,13⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2189 : Chip ⟨false,1,0,13⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s2190 s2191

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2192 : Chip ⟨false,1,0,13⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2184 : Ticket.Board ⟨false,1,0,13⟩ 2 2 :=
  board_join (by decide +kernel) s2185 s2188 s2189 s2192

theorem s13955 : Column true 2 0 635 655 :=
  table_pass (by decide +kernel)

theorem s13243 : Column true 1 0 1027 1039 :=
  table_pass (by decide +kernel)

theorem s13231 : Column true 1 0 898 906 :=
  table_pass (by decide +kernel)

theorem s12369 : Chip ⟨true,1,0,26⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12370 : Chip ⟨true,1,0,26⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12371 : Chip ⟨true,1,0,26⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12372 : Chip ⟨true,1,0,26⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12368 : Ticket.Board ⟨true,1,0,26⟩ 2 1 :=
  board_join (by decide +kernel) s12369 s12370 s12371 s12372

theorem s3372 : Column false 1 0 983 994 :=
  table_pass (by decide +kernel)

theorem s4033 : Column false 2 0 497 511 :=
  table_pass (by decide +kernel)

theorem s4029 : Column false 2 0 443 455 :=
  table_pass (by decide +kernel)

theorem s1795 : Chip ⟨false,1,0,6⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1796 : Chip ⟨false,1,0,6⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1797 : Chip ⟨false,1,0,6⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1798 : Chip ⟨false,1,0,6⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1794 : Ticket.Board ⟨false,1,0,6⟩ 0 0 :=
  board_join (by decide +kernel) s1795 s1796 s1797 s1798

theorem s13942 : Column true 2 0 433 443 :=
  table_pass (by decide +kernel)

theorem s16301 : Column true 5 2 35 38 :=
  table_pass (by decide +kernel)

theorem s19360 : Column true 25 9 50 65 :=
  table_pass (by decide +kernel)

theorem s4633 : Column false 2 1 279 287 :=
  table_pass (by decide +kernel)

theorem s19226 : Column true 23 1 45 54 :=
  table_pass (by decide +kernel)

theorem s16873 : Column true 7 1 33 34 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19308 : Column true 24 7 43 59 :=
  table_pass (by decide +kernel)

theorem s17336 : Column true 9 1 20 22 :=
  table_pass (by decide +kernel)

theorem s13183 : Column true 1 0 541 545 :=
  table_pass (by decide +kernel)

theorem s18327 : Column true 13 2 94 105 :=
  table_pass (by decide +kernel)

theorem s17292 : Column true 8 3 109 121 :=
  table_pass (by decide +kernel)

theorem s19626 : Column true 33 2 33 42 :=
  table_pass (by decide +kernel)

theorem s13100 : Column true 1 0 281 283 :=
  table_pass (by decide +kernel)

theorem s18882 : Column true 18 1 59 71 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13163 : Column true 1 0 454 457 :=
  table_pass (by decide +kernel)

theorem s15684 : Column true 4 1 155 165 :=
  table_pass (by decide +kernel)

theorem s14706 : Column true 3 0 58 62 :=
  table_pass (by decide +kernel)

theorem s19002 : Column true 19 6 26 31 :=
  table_pass (by decide +kernel)

theorem s15469 : Column true 3 1 305 310 :=
  table_pass (by decide +kernel)

theorem s18613 : Column true 15 2 42 47 :=
  table_pass (by decide +kernel)

theorem s19342 : Column true 25 6 29 35 :=
  table_pass (by decide +kernel)

theorem s18973 : Column true 19 3 28 32 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19120 : Column true 21 5 66 75 :=
  table_pass (by decide +kernel)

theorem s17766 : Column true 10 2 57 63 :=
  table_pass (by decide +kernel)

theorem s13067 : Column true 1 0 215 217 :=
  table_pass (by decide +kernel)

theorem s18892 : Column true 18 2 51 63 :=
  table_pass (by decide +kernel)

theorem s17355 : Column true 9 1 48 51 :=
  table_pass (by decide +kernel)

theorem s17845 : Column true 10 4 35 39 :=
  table_pass (by decide +kernel)

theorem s17675 : Column true 10 0 79 91 :=
  table_pass (by decide +kernel)

theorem s4584 : Column false 2 1 81 83 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13075 : Column true 1 0 227 229 :=
  table_pass (by decide +kernel)

theorem s19519 : Column true 29 10 29 34 :=
  table_pass (by decide +kernel)

theorem s16650 : Column true 6 2 131 137 :=
  table_pass (by decide +kernel)

theorem s8930 : Column false 19 2 63 78 :=
  table_pass (by decide +kernel)

theorem s9308 : Column false 25 6 46 57 :=
  table_pass (by decide +kernel)

theorem s5498 : Column false 3 1 418 429 :=
  table_pass (by decide +kernel)

theorem s9355 : Column false 26 7 37 55 :=
  table_pass (by decide +kernel)

theorem s2537 : Chip ⟨false,1,0,29⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2538 : Chip ⟨false,1,0,29⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2539 : Chip ⟨false,1,0,29⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2540 : Chip ⟨false,1,0,29⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2536 : Ticket.Board ⟨false,1,0,29⟩ 2 1 :=
  board_join (by decide +kernel) s2537 s2538 s2539 s2540

theorem s9608 : Column false 33 13 40 51 :=
  table_pass (by decide +kernel)

theorem s9338 : Column false 26 0 41 60 :=
  table_pass (by decide +kernel)

theorem s8531 : Column false 14 7 87 113 :=
  table_pass (by decide +kernel)

theorem s18586 : Column true 15 1 37 40 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8633 : Column false 15 5 74 84 :=
  table_pass (by decide +kernel)

theorem s19208 : Column true 22 10 33 39 :=
  table_pass (by decide +kernel)

theorem s19730 : Column true 37 14 37 47 :=
  table_pass (by decide +kernel)

theorem s12555 : Ticket.Board ⟨true,1,0,43⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s19453 : Column true 27 10 54 61 :=
  table_pass (by decide +kernel)

theorem s9219 : Column false 23 6 58 69 :=
  table_pass (by decide +kernel)

theorem s19165 : Column true 22 0 59 70 :=
  table_pass (by decide +kernel)

theorem s8227 : Column false 13 0 61 71 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17767 : Column true 10 2 63 71 :=
  table_pass (by decide +kernel)

theorem s9154 : Column false 22 6 43 55 :=
  table_pass (by decide +kernel)

theorem s9359 : Column false 26 8 45 62 :=
  table_pass (by decide +kernel)

theorem s9182 : Column false 23 0 23 34 :=
  table_pass (by decide +kernel)

theorem s9279 : Column false 24 11 37 45 :=
  table_pass (by decide +kernel)

theorem s14635 : Ticket.Board ⟨true,3,0,5⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5951 : Column false 5 1 13 15 :=
  table_pass (by decide +kernel)

theorem s8378 : Column false 13 5 62 71 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8222 : Column false 13 0 31 35 :=
  table_pass (by decide +kernel)

theorem s9535 : Column false 31 3 31 41 :=
  table_pass (by decide +kernel)

theorem s8787 : Column false 17 5 39 43 :=
  table_pass (by decide +kernel)

theorem s8303 : Column false 13 3 76 83 :=
  table_pass (by decide +kernel)

theorem s8585 : Column false 15 2 94 103 :=
  table_pass (by decide +kernel)

theorem s4617 : Column false 2 1 177 183 :=
  table_pass (by decide +kernel)

theorem s9174 : Column false 22 10 31 39 :=
  table_pass (by decide +kernel)

theorem s8963 : Column false 19 6 23 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8746 : Column false 17 2 45 51 :=
  table_pass (by decide +kernel)

theorem s8806 : Column false 17 6 82 93 :=
  table_pass (by decide +kernel)

theorem s18579 : Column true 15 1 22 24 :=
  table_pass (by decide +kernel)

theorem s15713 : Ticket.Board ⟨true,5,0,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9358 : Column false 26 8 33 45 :=
  table_pass (by decide +kernel)

theorem s8851 : Column false 18 2 41 47 :=
  table_pass (by decide +kernel)

theorem s3836 : Column false 2 0 38 41 :=
  table_pass (by decide +kernel)

theorem s9135 : Column false 22 2 27 35 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9690 : Column false 37 14 37 47 :=
  table_pass (by decide +kernel)

theorem s5569 : Ticket.Board ⟨false,4,1,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9668 : Column false 36 11 36 47 :=
  table_pass (by decide +kernel)

theorem s18741 : Column true 16 7 23 27 :=
  table_pass (by decide +kernel)

theorem s6670 : Column false 6 2 133 139 :=
  table_pass (by decide +kernel)

theorem s8724 : Column false 17 1 19 22 :=
  table_pass (by decide +kernel)

theorem s8331 : Column false 13 4 45 50 :=
  table_pass (by decide +kernel)

theorem s2673 : Ticket.Board ⟨false,1,0,41⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8561 : Column false 15 2 15 17 :=
  table_pass (by decide +kernel)

theorem s18806 : Column true 17 4 22 25 :=
  table_pass (by decide +kernel)

theorem s6881 : Column false 7 1 38 41 :=
  table_pass (by decide +kernel)

theorem s19509 : Column true 29 6 49 55 :=
  table_pass (by decide +kernel)

theorem s9684 : Column false 37 8 37 44 :=
  table_pass (by decide +kernel)

theorem s8408 : Column false 13 6 23 26 :=
  table_pass (by decide +kernel)

theorem s7044 : Column false 7 2 213 220 :=
  table_pass (by decide +kernel)

theorem s9031 : Column false 20 9 20 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9583 : Column false 32 15 47 56 :=
  table_pass (by decide +kernel)

theorem s8649 : Column false 15 7 25 26 :=
  table_pass (by decide +kernel)

theorem s5580 : Ticket.Board ⟨false,4,1,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14327 : Ticket.Board ⟨true,2,1,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6095 : Column false 5 1 124 127 :=
  table_pass (by decide +kernel)

theorem s4613 : Column false 2 1 165 169 :=
  table_pass (by decide +kernel)

theorem s15150 : Ticket.Board ⟨true,3,1,25⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8325 : Column false 13 4 27 30 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6895 : Column false 7 1 69 72 :=
  table_pass (by decide +kernel)

theorem s8491 : Column false 14 4 103 111 :=
  table_pass (by decide +kernel)

theorem s16805 : Ticket.Board ⟨true,7,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2720 : Ticket.Board ⟨false,1,0,53⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17051 : Ticket.Board ⟨true,7,3,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3811 : Ticket.Board ⟨false,2,0,31⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8599 : Column false 15 4 25 26 :=
  table_pass (by decide +kernel)

theorem s13046 : Column true 1 0 183 185 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6084 : Column false 5 1 87 88 :=
  table_pass (by decide +kernel)

theorem s7879 : Column false 10 5 12 17 :=
  table_pass (by decide +kernel)

theorem s7768 : Column false 10 2 45 47 :=
  table_pass (by decide +kernel)

theorem s3815 : Ticket.Board ⟨false,2,0,35⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5590 : Ticket.Board ⟨false,4,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8513 : Column false 14 6 35 37 :=
  table_pass (by decide +kernel)

theorem s9196 : Column false 23 2 59 67 :=
  table_pass (by decide +kernel)

theorem s16553 : Ticket.Board ⟨true,6,2,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2383 : Ticket.Board ⟨false,1,0,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2801 : Ticket.Board ⟨false,1,0,67⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5123 : Ticket.Board ⟨false,3,1,20⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19553 : Column true 30 8 51 54 :=
  table_pass (by decide +kernel)

theorem s16951 : Ticket.Board ⟨true,7,2,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17782 : Ticket.Board ⟨true,10,3,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16842 : Ticket.Board ⟨true,7,1,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7187 : Ticket.Board ⟨false,8,1,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5116 : Ticket.Board ⟨false,3,1,18⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17425 : Ticket.Board ⟨true,9,2,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17180 : Ticket.Board ⟨true,8,1,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14515 : Ticket.Board ⟨true,2,1,57⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17399 : Ticket.Board ⟨true,9,2,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3205 : Column false 1 0 222 223 :=
  table_pass (by decide +kernel)

theorem s5911 : Ticket.Board ⟨false,5,1,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18032 : Ticket.Board ⟨true,11,3,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12528 : Ticket.Board ⟨true,1,0,39⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9373 : Column false 26 12 59 65 :=
  table_pass (by decide +kernel)

theorem s5192 : Ticket.Board ⟨false,3,1,28⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16369 : Ticket.Board ⟨true,6,0,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16265 : Ticket.Board ⟨true,5,2,27⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18231 : Ticket.Board ⟨true,12,5,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3876 : Ticket.Board ⟨false,2,0,53⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17944 : Ticket.Board ⟨true,11,1,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6423 : Ticket.Board ⟨false,6,1,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7657 : Ticket.Board ⟨false,10,0,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6873 : Column false 7 1 28 29 :=
  table_pass (by decide +kernel)

theorem s16018 : Ticket.Board ⟨true,5,1,28⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15291 : Ticket.Board ⟨true,3,1,46⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2975 : Ticket.Board ⟨false,1,0,103⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17569 : Ticket.Board ⟨true,9,4,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3905 : Ticket.Board ⟨false,2,0,61⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17263 : Ticket.Board ⟨true,8,3,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7694 : Ticket.Board ⟨false,10,1,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7781 : Ticket.Board ⟨false,10,3,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5266 : Ticket.Board ⟨false,3,1,38⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7726 : Ticket.Board ⟨false,10,2,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17430 : Ticket.Board ⟨true,9,2,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7730 : Ticket.Board ⟨false,10,2,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7546 : Ticket.Board ⟨false,9,4,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7427 : Ticket.Board ⟨false,9,2,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3089 : Ticket.Board ⟨false,1,0,127⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7600 : Ticket.Board ⟨false,9,4,18⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3773 : Ticket.Board ⟨false,2,0,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4571 : Ticket.Board ⟨false,2,1,67⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7738 : Ticket.Board ⟨false,10,2,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5370 : Ticket.Board ⟨false,3,1,53⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18234 : Ticket.Board ⟨true,12,5,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14414 : Ticket.Board ⟨true,2,1,31⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7369 : Ticket.Board ⟨false,9,1,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6620 : Ticket.Board ⟨false,6,2,27⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5360 : Ticket.Board ⟨false,3,1,52⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5354 : Ticket.Board ⟨false,3,1,52⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6842 : Ticket.Board ⟨false,7,1,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s19768 : Column true 39 12 39 44 :=
  table_pass (by decide +kernel)

theorem s6986 : Ticket.Board ⟨false,7,2,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17746 : Ticket.Board ⟨true,10,2,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14447 : Ticket.Board ⟨true,2,1,39⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9721 : Column false 39 5 39 41 :=
  table_pass (by decide +kernel)

theorem s16043 : Ticket.Board ⟨true,5,1,31⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4678 : Ticket.Board ⟨false,3,0,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5648 : Ticket.Board ⟨false,4,1,29⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12419 : Ticket.Board ⟨true,1,0,30⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6943 : Ticket.Board ⟨false,7,2,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12728 : Ticket.Board ⟨true,1,0,79⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8398 : Ticket.Board ⟨false,13,6,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13858 : Ticket.Board ⟨true,2,0,77⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12922 : Ticket.Board ⟨true,1,0,118⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15989 : Ticket.Board ⟨true,5,1,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12994 : Ticket.Board ⟨true,1,0,134⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3908 : Ticket.Board ⟨false,2,0,61⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4573 : Ticket.Board ⟨false,2,1,67⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4502 : Column false 2 1 40 43 :=
  table_pass (by decide +kernel)

theorem s6551 : Column false 6 2 12 13 :=
  table_pass (by decide +kernel)

theorem s8341 : Column false 13 5 13 14 :=
  table_pass (by decide +kernel)

theorem s9675 : Column false 36 18 36 52 :=
  table_pass (by decide +kernel)

theorem s9807 : Column false 43 7 43 37 :=
  table_pass (by decide +kernel)

theorem s12002 : Column true 1 0 12 13 :=
  table_pass (by decide +kernel)

theorem s14530 : Column true 2 1 68 69 :=
  table_pass (by decide +kernel)

theorem s16585 : Column true 6 2 22 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18717 : Column true 16 2 16 97 :=
  table_pass (by decide +kernel)

theorem s19757 : Column true 39 1 39 40 :=
  table_pass (by decide +kernel)

theorem s19849 : Column true 43 9 43 38 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
