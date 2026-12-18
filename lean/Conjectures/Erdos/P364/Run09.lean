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
theorem s10148 : Chip ⟨true,1,0,1⟩ 1 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s10154 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10155 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10153 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s10154 s10155

theorem s10157 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10158 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10156 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s10157 s10158

theorem s10152 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s10153 s10156

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10161 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10162 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10160 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s10161 s10162

theorem s10164 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10165 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10163 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s10164 s10165

theorem s10159 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s10160 s10163

theorem s10151 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s10152 s10159

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10169 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10170 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10168 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s10169 s10170

theorem s10172 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10173 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10171 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s10172 s10173

theorem s10167 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s10168 s10171

theorem s10176 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10177 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10175 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s10176 s10177

theorem s10178 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10174 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s10175 s10178

theorem s10166 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s10167 s10174

theorem s10150 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false] :=
  chip_split (by decide +kernel) s10151 s10166

theorem s10183 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10184 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10182 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s10183 s10184

theorem s10186 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10187 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10185 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s10186 s10187

theorem s10181 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s10182 s10185

theorem s10190 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10191 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10189 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s10190 s10191

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10192 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10188 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s10189 s10192

theorem s10180 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s10181 s10188

theorem s10193 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10179 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [true] :=
  chip_split (by decide +kernel) s10180 s10193

theorem s10149 : Chip ⟨true,1,0,1⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s10150 s10179

theorem s10199 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10200 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10198 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s10199 s10200

theorem s10202 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10203 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10201 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s10202 s10203

theorem s10197 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false,false] :=
  chip_split (by decide +kernel) s10198 s10201

theorem s10206 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10207 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10205 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s10206 s10207

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10209 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10210 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10208 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s10209 s10210

theorem s10204 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false,false] :=
  chip_split (by decide +kernel) s10205 s10208

theorem s10196 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false] :=
  chip_split (by decide +kernel) s10197 s10204

theorem s10214 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10215 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10213 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s10214 s10215

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10217 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10218 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10216 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s10217 s10218

theorem s10212 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,true,false] :=
  chip_split (by decide +kernel) s10213 s10216

theorem s10221 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10222 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10220 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s10221 s10222

theorem s10223 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10219 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,true,false] :=
  chip_split (by decide +kernel) s10220 s10223

theorem s10211 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false] :=
  chip_split (by decide +kernel) s10212 s10219

theorem s10195 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false] :=
  chip_split (by decide +kernel) s10196 s10211

theorem s10228 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10229 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10227 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s10228 s10229

theorem s10231 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10232 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10230 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s10231 s10232

theorem s10226 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false,true] :=
  chip_split (by decide +kernel) s10227 s10230

theorem s10235 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10236 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10234 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s10235 s10236

theorem s10237 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10233 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,false,true] :=
  chip_split (by decide +kernel) s10234 s10237

theorem s10225 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [false,true] :=
  chip_split (by decide +kernel) s10226 s10233

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10238 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10224 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [true] :=
  chip_split (by decide +kernel) s10225 s10238

theorem s10194 : Chip ⟨true,1,0,1⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s10195 s10224

theorem s10239 : Chip ⟨true,1,0,1⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s10147 : Ticket.Board ⟨true,1,0,1⟩ 1 0 :=
  board_join (by decide +kernel) s10148 s10149 s10194 s10239

theorem s12273 : Chip ⟨true,1,0,22⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12274 : Chip ⟨true,1,0,22⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12276 : Chip ⟨true,1,0,22⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12277 : Chip ⟨true,1,0,22⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12275 : Chip ⟨true,1,0,22⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s12276 s12277

theorem s12278 : Chip ⟨true,1,0,22⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12272 : Ticket.Board ⟨true,1,0,22⟩ 0 2 :=
  board_join (by decide +kernel) s12273 s12274 s12275 s12278

theorem s2147 : Chip ⟨false,1,0,13⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2148 : Chip ⟨false,1,0,13⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2146 : Chip ⟨false,1,0,13⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s2147 s2148

theorem s2150 : Chip ⟨false,1,0,13⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2151 : Chip ⟨false,1,0,13⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2149 : Chip ⟨false,1,0,13⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s2150 s2151

theorem s2152 : Chip ⟨false,1,0,13⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2153 : Chip ⟨false,1,0,13⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2145 : Ticket.Board ⟨false,1,0,13⟩ 0 1 :=
  board_join (by decide +kernel) s2146 s2149 s2152 s2153

theorem s3405 : Column false 1 0 1434 1447 :=
  table_pass (by decide +kernel)

theorem s3376 : Column false 1 0 1027 1039 :=
  table_pass (by decide +kernel)

theorem s13491 : Chip ⟨true,2,0,7⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13492 : Chip ⟨true,2,0,7⟩ 1 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13493 : Chip ⟨true,2,0,7⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13494 : Chip ⟨true,2,0,7⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13490 : Ticket.Board ⟨true,2,0,7⟩ 1 1 :=
  board_join (by decide +kernel) s13491 s13492 s13493 s13494

theorem s1822 : Chip ⟨false,1,0,6⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1824 : Chip ⟨false,1,0,6⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1825 : Chip ⟨false,1,0,6⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1823 : Chip ⟨false,1,0,6⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s1824 s1825

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1827 : Chip ⟨false,1,0,6⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1828 : Chip ⟨false,1,0,6⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1826 : Chip ⟨false,1,0,6⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s1827 s1828

theorem s1829 : Chip ⟨false,1,0,6⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1821 : Ticket.Board ⟨false,1,0,6⟩ 2 1 :=
  board_join (by decide +kernel) s1822 s1823 s1826 s1829

theorem s2342 : Chip ⟨false,1,0,19⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2343 : Chip ⟨false,1,0,19⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2341 : Chip ⟨false,1,0,19⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s2342 s2343

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2345 : Chip ⟨false,1,0,19⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2346 : Chip ⟨false,1,0,19⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2344 : Chip ⟨false,1,0,19⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s2345 s2346

theorem s2347 : Chip ⟨false,1,0,19⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2348 : Chip ⟨false,1,0,19⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2340 : Ticket.Board ⟨false,1,0,19⟩ 0 2 :=
  board_join (by decide +kernel) s2341 s2344 s2347 s2348

theorem s4640 : Column false 2 1 355 369 :=
  table_pass (by decide +kernel)

theorem s15884 : Chip ⟨true,5,1,6⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15885 : Chip ⟨true,5,1,6⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15886 : Chip ⟨true,5,1,6⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15887 : Chip ⟨true,5,1,6⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15883 : Ticket.Board ⟨true,5,1,6⟩ 2 0 :=
  board_join (by decide +kernel) s15884 s15885 s15886 s15887

theorem s15859 : Column true 5 0 229 249 :=
  table_pass (by decide +kernel)

theorem s19280 : Column true 23 10 57 69 :=
  table_pass (by decide +kernel)

theorem s19008 : Column true 19 6 70 82 :=
  table_pass (by decide +kernel)

theorem s18083 : Column true 11 3 112 124 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16152 : Ticket.Board ⟨true,5,2,7⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17986 : Column true 11 1 101 112 :=
  table_pass (by decide +kernel)

theorem s17162 : Column true 7 3 169 178 :=
  table_pass (by decide +kernel)

theorem s17702 : Column true 10 1 16 23 :=
  table_pass (by decide +kernel)

theorem s19382 : Column true 26 3 26 39 :=
  table_pass (by decide +kernel)

theorem s19670 : Column true 34 14 34 51 :=
  table_pass (by decide +kernel)

theorem s14711 : Column true 3 0 91 103 :=
  table_pass (by decide +kernel)

theorem s16347 : Column true 5 2 171 178 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18530 : Column true 14 6 17 19 :=
  table_pass (by decide +kernel)

theorem s16101 : Column true 5 1 244 256 :=
  table_pass (by decide +kernel)

theorem s6140 : Chip ⟨false,5,2,6⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s6141 : Chip ⟨false,5,2,6⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s6142 : Chip ⟨false,5,2,6⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s6143 : Chip ⟨false,5,2,6⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s6139 : Ticket.Board ⟨false,5,2,6⟩ 0 2 :=
  board_join (by decide +kernel) s6140 s6141 s6142 s6143

theorem s19056 : Column true 20 5 20 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15565 : Ticket.Board ⟨true,4,1,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3294 : Column false 1 0 445 449 :=
  table_pass (by decide +kernel)

theorem s7476 : Column false 9 2 18 19 :=
  table_pass (by decide +kernel)

theorem s18432 : Column true 13 6 21 26 :=
  table_pass (by decide +kernel)

theorem s19383 : Column true 26 3 39 60 :=
  table_pass (by decide +kernel)

theorem s17933 : Column true 11 0 58 62 :=
  table_pass (by decide +kernel)

theorem s14710 : Column true 3 0 83 91 :=
  table_pass (by decide +kernel)

theorem s18292 : Column true 13 1 22 24 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18763 : Column true 17 1 19 22 :=
  table_pass (by decide +kernel)

theorem s16641 : Column true 6 2 83 87 :=
  table_pass (by decide +kernel)

theorem s18169 : Column true 11 5 48 52 :=
  table_pass (by decide +kernel)

theorem s4012 : Column false 2 0 271 281 :=
  table_pass (by decide +kernel)

theorem s8448 : Column false 14 1 87 105 :=
  table_pass (by decide +kernel)

theorem s9441 : Column false 28 9 39 57 :=
  table_pass (by decide +kernel)

theorem s8450 : Column false 14 2 14 19 :=
  table_pass (by decide +kernel)

theorem s16086 : Column true 5 1 131 136 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5870 : Column false 5 0 266 282 :=
  table_pass (by decide +kernel)

theorem s18891 : Column true 18 2 45 51 :=
  table_pass (by decide +kernel)

theorem s9049 : Column false 21 1 59 68 :=
  table_pass (by decide +kernel)

theorem s6525 : Column false 6 1 203 217 :=
  table_pass (by decide +kernel)

theorem s18718 : Column true 16 3 16 19 :=
  table_pass (by decide +kernel)

theorem s5831 : Column false 5 0 31 33 :=
  table_pass (by decide +kernel)

theorem s5881 : Chip ⟨false,5,1,6⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5882 : Chip ⟨false,5,1,6⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5883 : Chip ⟨false,5,1,6⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5884 : Chip ⟨false,5,1,6⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5880 : Ticket.Board ⟨false,5,1,6⟩ 2 0 :=
  board_join (by decide +kernel) s5881 s5882 s5883 s5884

theorem s9206 : Column false 23 4 46 57 :=
  table_pass (by decide +kernel)

theorem s8583 : Column false 15 2 75 83 :=
  table_pass (by decide +kernel)

theorem s17483 : Column true 9 2 57 59 :=
  table_pass (by decide +kernel)

theorem s15575 : Ticket.Board ⟨true,4,1,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s9552 : Column false 31 11 31 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6872 : Column false 7 1 26 28 :=
  table_pass (by decide +kernel)

theorem s9545 : Column false 31 8 31 42 :=
  table_pass (by decide +kernel)

theorem s14475 : Column true 2 1 46 49 :=
  table_pass (by decide +kernel)

theorem s13107 : Column true 1 0 298 299 :=
  table_pass (by decide +kernel)

theorem s8760 : Column false 17 3 58 67 :=
  table_pass (by decide +kernel)

theorem s4744 : Column false 3 0 89 101 :=
  table_pass (by decide +kernel)

theorem s16501 : Column true 6 1 91 95 :=
  table_pass (by decide +kernel)

theorem s6348 : Column false 5 2 165 174 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9108 : Column false 21 8 51 58 :=
  table_pass (by decide +kernel)

theorem s12125 : Ticket.Board ⟨true,1,0,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16629 : Column true 6 2 53 55 :=
  table_pass (by decide +kernel)

theorem s9205 : Column false 23 4 37 46 :=
  table_pass (by decide +kernel)

theorem s8528 : Column false 14 7 43 55 :=
  table_pass (by decide +kernel)

theorem s18633 : Column true 15 4 21 22 :=
  table_pass (by decide +kernel)

theorem s16084 : Column true 5 1 123 126 :=
  table_pass (by decide +kernel)

theorem s9104 : Column false 21 8 31 37 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6350 : Column false 5 2 181 189 :=
  table_pass (by decide +kernel)

theorem s6673 : Column false 6 2 153 163 :=
  table_pass (by decide +kernel)

theorem s7496 : Column false 9 2 47 50 :=
  table_pass (by decide +kernel)

theorem s7166 : Column false 7 3 77 82 :=
  table_pass (by decide +kernel)

theorem s5466 : Column false 3 1 218 222 :=
  table_pass (by decide +kernel)

theorem s8269 : Column false 13 2 21 23 :=
  table_pass (by decide +kernel)

theorem s8659 : Column false 15 7 46 52 :=
  table_pass (by decide +kernel)

theorem s12609 : Ticket.Board ⟨true,1,0,58⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2643 : Ticket.Board ⟨false,1,0,37⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s8552 : Column false 15 1 48 52 :=
  table_pass (by decide +kernel)

theorem s9405 : Column false 27 8 37 42 :=
  table_pass (by decide +kernel)

theorem s19431 : Column true 27 4 53 58 :=
  table_pass (by decide +kernel)

theorem s19000 : Column true 19 6 19 23 :=
  table_pass (by decide +kernel)

theorem s15403 : Column true 3 1 118 120 :=
  table_pass (by decide +kernel)

theorem s13707 : Ticket.Board ⟨true,2,0,31⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8044 : Column false 11 3 68 74 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8873 : Column false 18 5 41 47 :=
  table_pass (by decide +kernel)

theorem s17211 : Column true 8 1 45 49 :=
  table_pass (by decide +kernel)

theorem s6509 : Column false 6 1 79 83 :=
  table_pass (by decide +kernel)

theorem s8463 : Column false 14 2 99 110 :=
  table_pass (by decide +kernel)

theorem s18790 : Column true 17 3 20 22 :=
  table_pass (by decide +kernel)

theorem s4755 : Column false 3 0 286 305 :=
  table_pass (by decide +kernel)

theorem s8849 : Column false 18 2 33 37 :=
  table_pass (by decide +kernel)

theorem s7767 : Column false 10 2 41 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8825 : Column false 17 8 33 37 :=
  table_pass (by decide +kernel)

theorem s19721 : Column true 37 5 37 43 :=
  table_pass (by decide +kernel)

theorem s16195 : Ticket.Board ⟨true,5,2,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17350 : Column true 9 1 42 43 :=
  table_pass (by decide +kernel)

theorem s16913 : Ticket.Board ⟨true,7,2,9⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6496 : Column false 6 1 47 49 :=
  table_pass (by decide +kernel)

theorem s7901 : Column false 11 0 29 31 :=
  table_pass (by decide +kernel)

theorem s14427 : Ticket.Board ⟨true,2,1,33⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5419 : Column false 3 1 109 110 :=
  table_pass (by decide +kernel)

theorem s2709 : Ticket.Board ⟨false,1,0,47⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4663 : Ticket.Board ⟨false,3,0,5⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15428 : Column true 3 1 156 157 :=
  table_pass (by decide +kernel)

theorem s6320 : Column false 5 2 67 69 :=
  table_pass (by decide +kernel)

theorem s7989 : Column false 11 2 37 42 :=
  table_pass (by decide +kernel)

theorem s16795 : Ticket.Board ⟨true,7,1,8⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16411 : Ticket.Board ⟨true,6,1,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4448 : Ticket.Board ⟨false,2,1,27⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s8704 : Column false 16 7 23 27 :=
  table_pass (by decide +kernel)

theorem s2779 : Ticket.Board ⟨false,1,0,62⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s12279 : Ticket.Board ⟨true,1,0,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6394 : Ticket.Board ⟨false,6,1,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17531 : Ticket.Board ⟨true,9,4,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s4734 : Column false 3 0 35 37 :=
  table_pass (by decide +kernel)

theorem s19222 : Column true 23 0 62 67 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8836 : Column false 18 1 23 25 :=
  table_pass (by decide +kernel)

theorem s5113 : Ticket.Board ⟨false,3,1,18⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9727 : Column false 39 11 39 43 :=
  table_pass (by decide +kernel)

theorem s7540 : Ticket.Board ⟨false,9,4,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16254 : Ticket.Board ⟨true,5,2,22⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17729 : Ticket.Board ⟨true,10,2,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17063 : Ticket.Board ⟨true,7,3,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16831 : Ticket.Board ⟨true,7,1,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13779 : Ticket.Board ⟨true,2,0,55⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s5149 : Ticket.Board ⟨false,3,1,22⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17056 : Ticket.Board ⟨true,7,3,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12844 : Ticket.Board ⟨true,1,0,103⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18136 : Ticket.Board ⟨true,11,5,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12938 : Ticket.Board ⟨true,1,0,122⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3190 : Column false 1 0 201 202 :=
  table_pass (by decide +kernel)

theorem s6555 : Ticket.Board ⟨false,6,2,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19442 : Column true 27 7 57 59 :=
  table_pass (by decide +kernel)

theorem s2413 : Ticket.Board ⟨false,1,0,22⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12914 : Ticket.Board ⟨true,1,0,115⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6945 : Ticket.Board ⟨false,7,2,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6817 : Ticket.Board ⟨false,7,1,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15998 : Ticket.Board ⟨true,5,1,24⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18503 : Column true 14 4 17 21 :=
  table_pass (by decide +kernel)

theorem s5193 : Ticket.Board ⟨false,3,1,28⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13850 : Ticket.Board ⟨true,2,0,73⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17631 : Ticket.Board ⟨true,10,0,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15276 : Ticket.Board ⟨true,3,1,44⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2988 : Ticket.Board ⟨false,1,0,106⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15310 : Ticket.Board ⟨true,3,1,49⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16044 : Ticket.Board ⟨true,5,1,31⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5800 : Ticket.Board ⟨false,5,0,22⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2959 : Ticket.Board ⟨false,1,0,97⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4537 : Ticket.Board ⟨false,2,1,51⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17253 : Ticket.Board ⟨true,8,3,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6846 : Ticket.Board ⟨false,7,1,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17644 : Ticket.Board ⟨true,10,0,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3911 : Ticket.Board ⟨false,2,0,61⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6450 : Ticket.Board ⟨false,6,1,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17872 : Ticket.Board ⟨true,10,5,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7445 : Ticket.Board ⟨false,9,2,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6461 : Ticket.Board ⟨false,6,1,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s12123 : Ticket.Board ⟨true,1,0,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3130 : Ticket.Board ⟨false,1,0,134⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5937 : Ticket.Board ⟨false,5,1,8⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2656 : Ticket.Board ⟨false,1,0,39⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7216 : Ticket.Board ⟨false,8,1,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3140 : Ticket.Board ⟨false,1,0,142⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7596 : Ticket.Board ⟨false,9,4,18⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3103 : Ticket.Board ⟨false,1,0,131⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3110 : Ticket.Board ⟨false,1,0,131⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2529 : Ticket.Board ⟨false,1,0,29⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7973 : Ticket.Board ⟨false,11,2,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16448 : Ticket.Board ⟨true,6,1,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6044 : Ticket.Board ⟨false,5,1,30⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3741 : Ticket.Board ⟨false,2,0,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6460 : Ticket.Board ⟨false,6,1,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17328 : Ticket.Board ⟨true,9,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5352 : Ticket.Board ⟨false,3,1,52⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7535 : Ticket.Board ⟨false,9,4,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2627 : Ticket.Board ⟨false,1,0,35⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17317 : Ticket.Board ⟨true,9,1,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7840 : Ticket.Board ⟨false,10,4,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17947 : Ticket.Board ⟨true,11,1,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s8951 : Column false 19 4 81 82 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9648 : Column false 35 12 47 48 :=
  table_pass (by decide +kernel)

theorem s6283 : Ticket.Board ⟨false,5,2,31⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13671 : Ticket.Board ⟨true,2,0,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16601 : Ticket.Board ⟨true,6,2,25⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13803 : Ticket.Board ⟨true,2,0,61⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s19812 : Column true 41 15 41 43 :=
  table_pass (by decide +kernel)

theorem s13847 : Ticket.Board ⟨true,2,0,73⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2873 : Ticket.Board ⟨false,1,0,82⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17725 : Ticket.Board ⟨true,10,2,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12910 : Ticket.Board ⟨true,1,0,115⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4529 : Ticket.Board ⟨false,2,1,49⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3000 : Ticket.Board ⟨false,1,0,107⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3952 : Ticket.Board ⟨false,2,0,73⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3946 : Column false 2 0 72 73 :=
  table_pass (by decide +kernel)

theorem s6363 : Column false 6 0 6 7 :=
  table_pass (by decide +kernel)

theorem s7834 : Column false 10 4 16 17 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9657 : Column false 36 0 36 43 :=
  table_pass (by decide +kernel)

theorem s9790 : Column false 42 12 42 40 :=
  table_pass (by decide +kernel)

theorem s9858 : Column false 45 13 45 38 :=
  table_pass (by decide +kernel)

theorem s14319 : Column true 2 1 10 11 :=
  table_pass (by decide +kernel)

theorem s16409 : Column true 6 1 10 11 :=
  table_pass (by decide +kernel)

theorem s17990 : Column true 11 2 11 13 :=
  table_pass (by decide +kernel)

theorem s19700 : Column true 36 3 36 43 :=
  table_pass (by decide +kernel)

theorem s19832 : Column true 42 14 42 42 :=
  table_pass (by decide +kernel)

theorem s19900 : Column true 45 15 45 40 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
