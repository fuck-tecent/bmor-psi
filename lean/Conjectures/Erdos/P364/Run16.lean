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
theorem s100 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s101 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s99 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s100 s101

theorem s103 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s104 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s102 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s103 s104

theorem s98 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s99 s102

theorem s107 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s108 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s106 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s107 s108

theorem s110 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s111 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s109 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s110 s111

theorem s105 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s106 s109

theorem s97 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s98 s105

theorem s115 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s116 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s114 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s115 s116

theorem s118 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s119 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s117 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s118 s119

theorem s113 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s114 s117

theorem s122 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s123 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s121 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s122 s123

theorem s124 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s120 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s121 s124

theorem s112 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s113 s120

theorem s96 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s97 s112

theorem s129 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s130 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s128 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s129 s130

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s132 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s133 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s131 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s132 s133

theorem s127 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s128 s131

theorem s136 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s137 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s135 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s136 s137

theorem s138 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s134 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s135 s138

theorem s126 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s127 s134

theorem s139 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s125 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [true] :=
  chip_split (by decide +kernel) s126 s139

theorem s95 : Chip ⟨false,1,0,1⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s96 s125

theorem s145 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s146 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s144 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s145 s146

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s148 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s149 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s147 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s148 s149

theorem s143 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s144 s147

theorem s152 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s153 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s151 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s152 s153

theorem s155 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s156 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s154 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s155 s156

theorem s150 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s151 s154

theorem s142 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s143 s150

theorem s160 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s161 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s159 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s160 s161

theorem s163 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s164 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s162 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s163 s164

theorem s158 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s159 s162

theorem s167 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s168 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s166 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s167 s168

theorem s169 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s165 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s166 s169

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s157 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s158 s165

theorem s141 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false] :=
  chip_split (by decide +kernel) s142 s157

theorem s174 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s175 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s173 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s174 s175

theorem s177 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s178 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s176 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s177 s178

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s172 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s173 s176

theorem s181 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s182 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s180 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s181 s182

theorem s183 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s179 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s180 s183

theorem s171 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s172 s179

theorem s184 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s170 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [true] :=
  chip_split (by decide +kernel) s171 s184

theorem s140 : Chip ⟨false,1,0,1⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s141 s170

theorem s185 : Chip ⟨false,1,0,1⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s186 : Chip ⟨false,1,0,1⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s94 : Ticket.Board ⟨false,1,0,1⟩ 0 1 :=
  board_join (by decide +kernel) s95 s140 s185 s186

theorem s14200 : Chip ⟨true,2,1,7⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14202 : Chip ⟨true,2,1,7⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14203 : Chip ⟨true,2,1,7⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14201 : Chip ⟨true,2,1,7⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s14202 s14203

theorem s14205 : Chip ⟨true,2,1,7⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14206 : Chip ⟨true,2,1,7⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14204 : Chip ⟨true,2,1,7⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s14205 s14206

theorem s14207 : Chip ⟨true,2,1,7⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14199 : Ticket.Board ⟨true,2,1,7⟩ 0 1 :=
  board_join (by decide +kernel) s14200 s14201 s14204 s14207

theorem s14830 : Chip ⟨true,3,1,5⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14832 : Chip ⟨true,3,1,5⟩ 1 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14833 : Chip ⟨true,3,1,5⟩ 1 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14831 : Chip ⟨true,3,1,5⟩ 1 1 1 1 [] :=
  chip_split (by decide +kernel) s14832 s14833

theorem s14835 : Chip ⟨true,3,1,5⟩ 1 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14836 : Chip ⟨true,3,1,5⟩ 1 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14834 : Chip ⟨true,3,1,5⟩ 1 1 2 1 [] :=
  chip_split (by decide +kernel) s14835 s14836

theorem s14837 : Chip ⟨true,3,1,5⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14829 : Ticket.Board ⟨true,3,1,5⟩ 1 1 :=
  board_join (by decide +kernel) s14830 s14831 s14834 s14837

theorem s13260 : Column true 1 0 1259 1273 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12191 : Chip ⟨true,1,0,19⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12192 : Chip ⟨true,1,0,19⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12190 : Chip ⟨true,1,0,19⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s12191 s12192

theorem s12194 : Chip ⟨true,1,0,19⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12195 : Chip ⟨true,1,0,19⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12193 : Chip ⟨true,1,0,19⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s12194 s12195

theorem s12196 : Chip ⟨true,1,0,19⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12197 : Chip ⟨true,1,0,19⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12189 : Ticket.Board ⟨true,1,0,19⟩ 0 0 :=
  board_join (by decide +kernel) s12190 s12193 s12196 s12197

theorem s3385 : Column false 1 0 1142 1157 :=
  table_pass (by decide +kernel)

theorem s4039 : Column false 2 0 601 623 :=
  table_pass (by decide +kernel)

theorem s13213 : Column true 1 0 737 745 :=
  table_pass (by decide +kernel)

theorem s13203 : Column true 1 0 662 670 :=
  table_pass (by decide +kernel)

theorem s14600 : Column true 2 1 321 331 :=
  table_pass (by decide +kernel)

theorem s13218 : Column true 1 0 778 785 :=
  table_pass (by decide +kernel)

theorem s1805 : Chip ⟨false,1,0,6⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1806 : Chip ⟨false,1,0,6⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1807 : Chip ⟨false,1,0,6⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1808 : Chip ⟨false,1,0,6⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1804 : Ticket.Board ⟨false,1,0,6⟩ 0 2 :=
  board_join (by decide +kernel) s1805 s1806 s1807 s1808

theorem s13296 : Chip ⟨true,2,0,3⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13297 : Chip ⟨true,2,0,3⟩ 1 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13298 : Chip ⟨true,2,0,3⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13299 : Chip ⟨true,2,0,3⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13295 : Ticket.Board ⟨true,2,0,3⟩ 1 0 :=
  board_join (by decide +kernel) s13296 s13297 s13298 s13299

theorem s12391 : Chip ⟨true,1,0,29⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12392 : Chip ⟨true,1,0,29⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12393 : Chip ⟨true,1,0,29⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12394 : Chip ⟨true,1,0,29⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12390 : Ticket.Board ⟨true,1,0,29⟩ 0 2 :=
  board_join (by decide +kernel) s12391 s12392 s12393 s12394

theorem s16622 : Column true 6 2 37 39 :=
  table_pass (by decide +kernel)

theorem s16103 : Column true 5 1 268 282 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19260 : Column true 23 7 45 57 :=
  table_pass (by decide +kernel)

theorem s19374 : Column true 26 0 37 55 :=
  table_pass (by decide +kernel)

theorem s17023 : Column true 7 2 159 170 :=
  table_pass (by decide +kernel)

theorem s16049 : Column true 5 1 36 39 :=
  table_pass (by decide +kernel)

theorem s17621 : Column true 9 4 105 111 :=
  table_pass (by decide +kernel)

theorem s14551 : Column true 2 1 97 99 :=
  table_pass (by decide +kernel)

theorem s6148 : Chip ⟨false,5,2,6⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s6149 : Chip ⟨false,5,2,6⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6150 : Chip ⟨false,5,2,6⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s6151 : Chip ⟨false,5,2,6⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s6147 : Ticket.Board ⟨false,5,2,6⟩ 2 0 :=
  board_join (by decide +kernel) s6148 s6149 s6150 s6151

theorem s16662 : Column true 6 2 237 249 :=
  table_pass (by decide +kernel)

theorem s19096 : Column true 21 2 55 63 :=
  table_pass (by decide +kernel)

theorem s11972 : Ticket.Board ⟨true,1,0,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18715 : Column true 16 1 63 77 :=
  table_pass (by decide +kernel)

theorem s19379 : Column true 26 2 26 37 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18696 : Column true 15 7 41 45 :=
  table_pass (by decide +kernel)

theorem s19207 : Column true 22 10 27 33 :=
  table_pass (by decide +kernel)

theorem s15451 : Column true 3 1 222 226 :=
  table_pass (by decide +kernel)

theorem s17799 : Column true 10 3 61 69 :=
  table_pass (by decide +kernel)

theorem s18591 : Column true 15 1 54 60 :=
  table_pass (by decide +kernel)

theorem s18575 : Column true 15 1 17 18 :=
  table_pass (by decide +kernel)

theorem s15432 : Column true 3 1 164 166 :=
  table_pass (by decide +kernel)

theorem s18944 : Column true 19 0 23 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19526 : Column true 29 12 29 35 :=
  table_pass (by decide +kernel)

theorem s16518 : Column true 6 1 245 257 :=
  table_pass (by decide +kernel)

theorem s3175 : Column false 1 0 178 179 :=
  table_pass (by decide +kernel)

theorem s18693 : Column true 15 7 33 36 :=
  table_pass (by decide +kernel)

theorem s18925 : Column true 18 7 47 57 :=
  table_pass (by decide +kernel)

theorem s19408 : Column true 26 11 51 64 :=
  table_pass (by decide +kernel)

theorem s9230 : Column false 23 8 54 66 :=
  table_pass (by decide +kernel)

theorem s8088 : Column false 11 4 117 129 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13888 : Column true 2 0 137 139 :=
  table_pass (by decide +kernel)

theorem s16313 : Column true 5 2 54 55 :=
  table_pass (by decide +kernel)

theorem s7251 : Column false 8 1 129 149 :=
  table_pass (by decide +kernel)

theorem s9579 : Column false 32 13 32 49 :=
  table_pass (by decide +kernel)

theorem s19092 : Column true 21 2 33 37 :=
  table_pass (by decide +kernel)

theorem s19090 : Column true 21 2 25 27 :=
  table_pass (by decide +kernel)

theorem s9330 : Column false 25 11 56 67 :=
  table_pass (by decide +kernel)

theorem s16628 : Column true 6 2 51 53 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16996 : Column true 7 2 39 41 :=
  table_pass (by decide +kernel)

theorem s19708 : Column true 36 11 36 47 :=
  table_pass (by decide +kernel)

theorem s8461 : Column false 14 2 73 85 :=
  table_pass (by decide +kernel)

theorem s9335 : Column false 25 12 47 58 :=
  table_pass (by decide +kernel)

theorem s9000 : Column false 19 9 41 50 :=
  table_pass (by decide +kernel)

theorem s16893 : Column true 7 1 77 80 :=
  table_pass (by decide +kernel)

theorem s13092 : Column true 1 0 263 265 :=
  table_pass (by decide +kernel)

theorem s18401 : Column true 13 5 48 54 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7760 : Column false 10 2 23 25 :=
  table_pass (by decide +kernel)

theorem s17619 : Column true 9 4 94 98 :=
  table_pass (by decide +kernel)

theorem s8909 : Column false 19 0 41 53 :=
  table_pass (by decide +kernel)

theorem s8417 : Column false 13 6 53 59 :=
  table_pass (by decide +kernel)

theorem s8210 : Column false 12 5 89 99 :=
  table_pass (by decide +kernel)

theorem s9291 : Column false 25 2 30 38 :=
  table_pass (by decide +kernel)

theorem s9522 : Column false 30 13 30 39 :=
  table_pass (by decide +kernel)

theorem s7172 : Column false 7 3 102 110 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7243 : Column false 8 1 59 65 :=
  table_pass (by decide +kernel)

theorem s6306 : Column false 5 2 43 45 :=
  table_pass (by decide +kernel)

theorem s6522 : Column false 6 1 167 179 :=
  table_pass (by decide +kernel)

theorem s8431 : Column false 14 0 43 55 :=
  table_pass (by decide +kernel)

theorem s9421 : Column false 27 13 27 32 :=
  table_pass (by decide +kernel)

theorem s18762 : Column true 17 1 17 19 :=
  table_pass (by decide +kernel)

theorem s7848 : Column false 10 4 27 29 :=
  table_pass (by decide +kernel)

theorem s8943 : Column false 19 4 23 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8617 : Column false 15 5 15 17 :=
  table_pass (by decide +kernel)

theorem s16770 : Column true 7 0 55 58 :=
  table_pass (by decide +kernel)

theorem s17972 : Column true 11 1 33 34 :=
  table_pass (by decide +kernel)

theorem s8589 : Column false 15 3 56 74 :=
  table_pass (by decide +kernel)

theorem s7996 : Column false 11 2 69 75 :=
  table_pass (by decide +kernel)

theorem s7307 : Column false 8 3 39 43 :=
  table_pass (by decide +kernel)

theorem s5853 : Column false 5 0 89 94 :=
  table_pass (by decide +kernel)

theorem s8084 : Column false 11 4 78 85 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15832 : Column true 5 0 61 62 :=
  table_pass (by decide +kernel)

theorem s15081 : Ticket.Board ⟨true,3,1,16⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s8755 : Column false 17 3 26 30 :=
  table_pass (by decide +kernel)

theorem s6316 : Column false 5 2 58 59 :=
  table_pass (by decide +kernel)

theorem s18657 : Column true 15 5 22 24 :=
  table_pass (by decide +kernel)

theorem s5690 : Column false 4 1 73 77 :=
  table_pass (by decide +kernel)

theorem s8126 : Column false 11 5 49 54 :=
  table_pass (by decide +kernel)

theorem s7401 : Column false 9 1 86 90 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8993 : Column false 19 9 19 22 :=
  table_pass (by decide +kernel)

theorem s17002 : Column true 7 2 53 54 :=
  table_pass (by decide +kernel)

theorem s18370 : Column true 13 4 27 30 :=
  table_pass (by decide +kernel)

theorem s7500 : Column false 9 2 58 61 :=
  table_pass (by decide +kernel)

theorem s15940 : Ticket.Board ⟨true,5,1,12⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4756 : Column false 3 0 305 323 :=
  table_pass (by decide +kernel)

theorem s8275 : Column false 13 2 35 42 :=
  table_pass (by decide +kernel)

theorem s5586 : Ticket.Board ⟨false,4,1,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4524 : Column false 2 1 46 49 :=
  table_pass (by decide +kernel)

theorem s17353 : Column true 9 1 46 47 :=
  table_pass (by decide +kernel)

theorem s7631 : Column false 9 4 65 70 :=
  table_pass (by decide +kernel)

theorem s8527 : Column false 14 7 37 43 :=
  table_pass (by decide +kernel)

theorem s16550 : Ticket.Board ⟨true,6,2,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2974 : Column false 1 0 102 103 :=
  table_pass (by decide +kernel)

theorem s17805 : Column true 10 3 145 155 :=
  table_pass (by decide +kernel)

theorem s8768 : Column false 17 4 22 25 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8072 : Column false 11 4 30 33 :=
  table_pass (by decide +kernel)

theorem s17513 : Ticket.Board ⟨true,9,4,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3267 : Column false 1 0 359 362 :=
  table_pass (by decide +kernel)

theorem s16796 : Ticket.Board ⟨true,7,1,8⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6321 : Column false 5 2 69 70 :=
  table_pass (by decide +kernel)

theorem s8428 : Column false 14 0 23 29 :=
  table_pass (by decide +kernel)

theorem s8738 : Column false 17 2 19 21 :=
  table_pass (by decide +kernel)

theorem s3810 : Ticket.Board ⟨false,2,0,31⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12281 : Ticket.Board ⟨true,1,0,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6655 : Column false 6 2 69 71 :=
  table_pass (by decide +kernel)

theorem s7495 : Column false 9 2 46 47 :=
  table_pass (by decide +kernel)

theorem s12758 : Ticket.Board ⟨true,1,0,85⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2767 : Ticket.Board ⟨false,1,0,61⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3823 : Ticket.Board ⟨false,2,0,35⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14472 : Ticket.Board ⟨true,2,1,45⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6890 : Column false 7 1 56 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7801 : Column false 10 3 43 47 :=
  table_pass (by decide +kernel)

theorem s13768 : Ticket.Board ⟨true,2,0,53⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5135 : Ticket.Board ⟨false,3,1,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17869 : Ticket.Board ⟨true,10,5,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7494 : Column false 9 2 45 46 :=
  table_pass (by decide +kernel)

theorem s8844 : Column false 18 1 81 86 :=
  table_pass (by decide +kernel)

theorem s2822 : Ticket.Board ⟨false,1,0,71⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6934 : Ticket.Board ⟨false,7,2,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4482 : Ticket.Board ⟨false,2,1,37⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16759 : Column true 7 0 30 31 :=
  table_pass (by decide +kernel)

theorem s15777 : Ticket.Board ⟨true,5,0,22⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16583 : Ticket.Board ⟨true,6,2,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6223 : Ticket.Board ⟨false,5,2,18⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5180 : Ticket.Board ⟨false,3,1,26⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2414 : Ticket.Board ⟨false,1,0,22⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15635 : Ticket.Board ⟨true,4,1,29⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2878 : Ticket.Board ⟨false,1,0,83⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12933 : Ticket.Board ⟨true,1,0,119⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15136 : Ticket.Board ⟨true,3,1,24⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13840 : Ticket.Board ⟨true,2,0,71⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s13682 : Ticket.Board ⟨true,2,0,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2927 : Ticket.Board ⟨false,1,0,91⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5983 : Ticket.Board ⟨false,5,1,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5731 : Ticket.Board ⟨false,5,0,6⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14528 : Ticket.Board ⟨true,2,1,67⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5725 : Ticket.Board ⟨false,5,0,6⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2460 : Ticket.Board ⟨false,1,0,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3025 : Ticket.Board ⟨false,1,0,110⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4533 : Ticket.Board ⟨false,2,1,49⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17573 : Ticket.Board ⟨true,9,4,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15343 : Ticket.Board ⟨true,3,1,53⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3058 : Ticket.Board ⟨false,1,0,118⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18046 : Ticket.Board ⟨true,11,3,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16034 : Ticket.Board ⟨true,5,1,30⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5641 : Ticket.Board ⟨false,4,1,27⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6001 : Ticket.Board ⟨false,5,1,22⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6446 : Ticket.Board ⟨false,6,1,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5820 : Ticket.Board ⟨false,5,0,26⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8425 : Column false 14 0 14 17 :=
  table_pass (by decide +kernel)

theorem s7830 : Ticket.Board ⟨false,10,4,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18146 : Ticket.Board ⟨true,11,5,16⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4707 : Ticket.Board ⟨false,3,0,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s13694 : Ticket.Board ⟨true,2,0,29⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3157 : Ticket.Board ⟨false,1,0,146⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5252 : Ticket.Board ⟨false,3,1,37⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3152 : Ticket.Board ⟨false,1,0,146⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5296 : Ticket.Board ⟨false,3,1,44⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7739 : Ticket.Board ⟨false,10,2,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19740 : Column true 38 4 38 41 :=
  table_pass (by decide +kernel)

theorem s18183 : Ticket.Board ⟨true,12,1,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6467 : Ticket.Board ⟨false,6,1,23⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17120 : Ticket.Board ⟨true,7,3,25⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6028 : Ticket.Board ⟨false,5,1,28⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5272 : Ticket.Board ⟨false,3,1,40⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8348 : Ticket.Board ⟨false,13,5,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6264 : Ticket.Board ⟨false,5,2,27⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7837 : Ticket.Board ⟨false,10,4,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8903 : Column false 18 8 87 89 :=
  table_pass (by decide +kernel)

theorem s4429 : Ticket.Board ⟨false,2,1,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9294 : Column false 25 2 59 62 :=
  table_pass (by decide +kernel)

theorem s6997 : Ticket.Board ⟨false,7,2,26⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s9381 : Column false 27 1 56 57 :=
  table_pass (by decide +kernel)

theorem s14470 : Ticket.Board ⟨true,2,1,45⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2711 : Ticket.Board ⟨false,1,0,47⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3798 : Ticket.Board ⟨false,2,0,29⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12695 : Ticket.Board ⟨true,1,0,73⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4463 : Ticket.Board ⟨false,2,1,31⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3829 : Ticket.Board ⟨false,2,0,37⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4698 : Ticket.Board ⟨false,3,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2861 : Ticket.Board ⟨false,1,0,79⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2915 : Ticket.Board ⟨false,1,0,89⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2957 : Ticket.Board ⟨false,1,0,97⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3895 : Ticket.Board ⟨false,2,0,59⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2135 : Column false 1 0 12 13 :=
  table_pass (by decide +kernel)

theorem s3459 : Column false 2 0 4 5 :=
  table_pass (by decide +kernel)

theorem s5633 : Column false 4 1 24 27 :=
  table_pass (by decide +kernel)

theorem s7289 : Column false 8 3 18 19 :=
  table_pass (by decide +kernel)

theorem s9420 : Column false 27 12 27 63 :=
  table_pass (by decide +kernel)

theorem s9765 : Column false 41 8 41 40 :=
  table_pass (by decide +kernel)

theorem s9840 : Column false 44 18 44 43 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13621 : Column true 2 0 16 17 :=
  table_pass (by decide +kernel)

theorem s15699 : Column true 5 0 5 6 :=
  table_pass (by decide +kernel)

theorem s17408 : Column true 9 2 12 13 :=
  table_pass (by decide +kernel)

theorem s19470 : Column true 28 2 28 55 :=
  table_pass (by decide +kernel)

theorem s19807 : Column true 41 10 41 40 :=
  table_pass (by decide +kernel)

theorem s19882 : Column true 44 20 44 44 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
