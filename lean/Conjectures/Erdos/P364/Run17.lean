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
theorem s193 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s194 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s192 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s193 s194

theorem s196 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s197 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s195 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s196 s197

theorem s191 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s192 s195

theorem s200 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s201 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s199 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s200 s201

theorem s203 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s204 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s202 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s203 s204

theorem s198 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s199 s202

theorem s190 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s191 s198

theorem s208 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s209 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s207 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s208 s209

theorem s211 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s212 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s210 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s211 s212

theorem s206 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s207 s210

theorem s215 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s216 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s214 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s215 s216

theorem s217 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s213 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s214 s217

theorem s205 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s206 s213

theorem s189 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s190 s205

theorem s222 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s223 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s221 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s222 s223

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s225 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s226 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s224 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s225 s226

theorem s220 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s221 s224

theorem s229 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s230 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s228 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s229 s230

theorem s231 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s227 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s228 s231

theorem s219 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s220 s227

theorem s232 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s218 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [true] :=
  chip_split (by decide +kernel) s219 s232

theorem s188 : Chip ⟨false,1,0,1⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s189 s218

theorem s238 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s239 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s237 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s238 s239

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s241 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s242 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s240 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s241 s242

theorem s236 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s237 s240

theorem s245 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s246 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s244 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s245 s246

theorem s248 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s249 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s247 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s248 s249

theorem s243 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s244 s247

theorem s235 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s236 s243

theorem s253 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s254 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s252 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s253 s254

theorem s256 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s257 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s255 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s256 s257

theorem s251 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s252 s255

theorem s260 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s261 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s259 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s260 s261

theorem s262 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s258 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s259 s262

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s250 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s251 s258

theorem s234 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false] :=
  chip_split (by decide +kernel) s235 s250

theorem s267 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s268 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s266 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s267 s268

theorem s270 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s271 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s269 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s270 s271

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s265 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s266 s269

theorem s274 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s275 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s273 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s274 s275

theorem s276 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s272 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s273 s276

theorem s264 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s265 s272

theorem s277 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s263 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [true] :=
  chip_split (by decide +kernel) s264 s277

theorem s233 : Chip ⟨false,1,0,1⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s234 s263

theorem s278 : Chip ⟨false,1,0,1⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s279 : Chip ⟨false,1,0,1⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s187 : Ticket.Board ⟨false,1,0,1⟩ 0 2 :=
  board_join (by decide +kernel) s188 s233 s278 s279

theorem s14209 : Chip ⟨true,2,1,7⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14211 : Chip ⟨true,2,1,7⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14212 : Chip ⟨true,2,1,7⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14210 : Chip ⟨true,2,1,7⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s14211 s14212

theorem s14214 : Chip ⟨true,2,1,7⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14215 : Chip ⟨true,2,1,7⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14213 : Chip ⟨true,2,1,7⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s14214 s14215

theorem s14216 : Chip ⟨true,2,1,7⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14208 : Ticket.Board ⟨true,2,1,7⟩ 0 2 :=
  board_join (by decide +kernel) s14209 s14210 s14213 s14216

theorem s14839 : Chip ⟨true,3,1,5⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14841 : Chip ⟨true,3,1,5⟩ 1 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14842 : Chip ⟨true,3,1,5⟩ 1 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14840 : Chip ⟨true,3,1,5⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s14841 s14842

theorem s14844 : Chip ⟨true,3,1,5⟩ 1 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14845 : Chip ⟨true,3,1,5⟩ 1 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14843 : Chip ⟨true,3,1,5⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s14844 s14845

theorem s14846 : Chip ⟨true,3,1,5⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14838 : Ticket.Board ⟨true,3,1,5⟩ 1 2 :=
  board_join (by decide +kernel) s14839 s14840 s14843 s14846

theorem s14624 : Column true 2 1 681 703 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14617 : Column true 2 1 547 565 :=
  table_pass (by decide +kernel)

theorem s13237 : Column true 1 0 962 973 :=
  table_pass (by decide +kernel)

theorem s13232 : Column true 1 0 906 915 :=
  table_pass (by decide +kernel)

theorem s12346 : Chip ⟨true,1,0,26⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12347 : Chip ⟨true,1,0,26⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12348 : Chip ⟨true,1,0,26⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12349 : Chip ⟨true,1,0,26⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12345 : Ticket.Board ⟨true,1,0,26⟩ 0 0 :=
  board_join (by decide +kernel) s12346 s12347 s12348 s12349

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14223 : Chip ⟨true,2,1,7⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14224 : Chip ⟨true,2,1,7⟩ 1 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14225 : Chip ⟨true,2,1,7⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14226 : Chip ⟨true,2,1,7⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14222 : Ticket.Board ⟨true,2,1,7⟩ 1 1 :=
  board_join (by decide +kernel) s14223 s14224 s14225 s14226

theorem s3358 : Column false 1 0 835 851 :=
  table_pass (by decide +kernel)

theorem s2372 : Chip ⟨false,1,0,19⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2373 : Chip ⟨false,1,0,19⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2371 : Chip ⟨false,1,0,19⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s2372 s2373

theorem s2374 : Chip ⟨false,1,0,19⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2376 : Chip ⟨false,1,0,19⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2377 : Chip ⟨false,1,0,19⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2375 : Chip ⟨false,1,0,19⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s2376 s2377

theorem s2378 : Chip ⟨false,1,0,19⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2370 : Ticket.Board ⟨false,1,0,19⟩ 2 2 :=
  board_join (by decide +kernel) s2371 s2374 s2375 s2378

theorem s16675 : Column true 6 3 8 13 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13206 : Column true 1 0 682 689 :=
  table_pass (by decide +kernel)

theorem s4643 : Column false 2 1 393 405 :=
  table_pass (by decide +kernel)

theorem s18870 : Column true 17 8 70 82 :=
  table_pass (by decide +kernel)

theorem s13178 : Column true 1 0 517 521 :=
  table_pass (by decide +kernel)

theorem s17126 : Column true 7 3 28 29 :=
  table_pass (by decide +kernel)

theorem s18813 : Column true 17 4 46 55 :=
  table_pass (by decide +kernel)

theorem s3331 : Column false 1 0 629 635 :=
  table_pass (by decide +kernel)

theorem s3306 : Column false 1 0 497 502 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16305 : Column true 5 2 42 43 :=
  table_pass (by decide +kernel)

theorem s17984 : Column true 11 1 84 93 :=
  table_pass (by decide +kernel)

theorem s17717 : Column true 10 1 107 123 :=
  table_pass (by decide +kernel)

theorem s3957 : Column false 2 0 74 79 :=
  table_pass (by decide +kernel)

theorem s16512 : Column true 6 1 169 181 :=
  table_pass (by decide +kernel)

theorem s19329 : Column true 25 2 45 54 :=
  table_pass (by decide +kernel)

theorem s16516 : Column true 6 1 213 227 :=
  table_pass (by decide +kernel)

theorem s17618 : Column true 9 4 89 94 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16902 : Column true 7 1 126 134 :=
  table_pass (by decide +kernel)

theorem s13658 : Ticket.Board ⟨true,2,0,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14572 : Column true 2 1 153 157 :=
  table_pass (by decide +kernel)

theorem s18793 : Column true 17 3 26 31 :=
  table_pass (by decide +kernel)

theorem s18662 : Column true 15 5 32 34 :=
  table_pass (by decide +kernel)

theorem s12670 : Column true 1 0 68 70 :=
  table_pass (by decide +kernel)

theorem s18876 : Column true 18 1 23 27 :=
  table_pass (by decide +kernel)

theorem s15454 : Column true 3 1 236 240 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17708 : Column true 10 1 39 43 :=
  table_pass (by decide +kernel)

theorem s4583 : Column false 2 1 79 81 :=
  table_pass (by decide +kernel)

theorem s16773 : Column true 7 0 62 66 :=
  table_pass (by decide +kernel)

theorem s19294 : Column true 24 1 53 65 :=
  table_pass (by decide +kernel)

theorem s16497 : Column true 6 1 75 79 :=
  table_pass (by decide +kernel)

theorem s18766 : Column true 17 1 27 31 :=
  table_pass (by decide +kernel)

theorem s15686 : Column true 4 1 175 185 :=
  table_pass (by decide +kernel)

theorem s18899 : Column true 18 4 25 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19351 : Column true 25 8 25 29 :=
  table_pass (by decide +kernel)

theorem s18255 : Column true 12 5 43 49 :=
  table_pass (by decide +kernel)

theorem s9602 : Column false 33 10 39 49 :=
  table_pass (by decide +kernel)

theorem s3276 : Column false 1 0 383 386 :=
  table_pass (by decide +kernel)

theorem s9478 : Column false 29 9 40 52 :=
  table_pass (by decide +kernel)

theorem s19235 : Column true 23 3 32 38 :=
  table_pass (by decide +kernel)

theorem s16396 : Ticket.Board ⟨true,6,1,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5059 : Chip ⟨false,3,1,10⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5060 : Chip ⟨false,3,1,10⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5061 : Chip ⟨false,3,1,10⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5062 : Chip ⟨false,3,1,10⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5058 : Ticket.Board ⟨false,3,1,10⟩ 2 1 :=
  board_join (by decide +kernel) s5059 s5060 s5061 s5062

theorem s4586 : Column false 2 1 87 89 :=
  table_pass (by decide +kernel)

theorem s7516 : Column false 9 2 134 143 :=
  table_pass (by decide +kernel)

theorem s18846 : Column true 17 7 17 19 :=
  table_pass (by decide +kernel)

theorem s8748 : Column false 17 2 61 70 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3736 : Chip ⟨false,2,0,17⟩ 0 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3737 : Chip ⟨false,2,0,17⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3738 : Chip ⟨false,2,0,17⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3739 : Chip ⟨false,2,0,17⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3735 : Ticket.Board ⟨false,2,0,17⟩ 0 2 :=
  board_join (by decide +kernel) s3736 s3737 s3738 s3739

theorem s9477 : Column false 29 9 29 40 :=
  table_pass (by decide +kernel)

theorem s19228 : Column true 23 2 23 31 :=
  table_pass (by decide +kernel)

theorem s9144 : Column false 22 4 35 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9491 : Column false 29 13 29 39 :=
  table_pass (by decide +kernel)

theorem s6524 : Column false 6 1 191 203 :=
  table_pass (by decide +kernel)

theorem s15830 : Column true 5 0 58 59 :=
  table_pass (by decide +kernel)

theorem s5390 : Column false 3 1 66 68 :=
  table_pass (by decide +kernel)

theorem s5477 : Column false 3 1 269 274 :=
  table_pass (by decide +kernel)

theorem s6693 : Column false 6 3 8 13 :=
  table_pass (by decide +kernel)

theorem s13897 : Column true 2 0 161 163 :=
  table_pass (by decide +kernel)

theorem s9360 : Column false 26 9 26 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18665 : Column true 15 5 41 46 :=
  table_pass (by decide +kernel)

theorem s5463 : Column false 3 1 205 209 :=
  table_pass (by decide +kernel)

theorem s8580 : Column false 15 2 58 63 :=
  table_pass (by decide +kernel)

theorem s12119 : Ticket.Board ⟨true,1,0,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19571 : Column true 31 1 42 50 :=
  table_pass (by decide +kernel)

theorem s18910 : Column true 18 5 29 33 :=
  table_pass (by decide +kernel)

theorem s9627 : Column false 34 11 34 49 :=
  table_pass (by decide +kernel)

theorem s3197 : Column false 1 0 211 213 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19073 : Column true 20 9 71 81 :=
  table_pass (by decide +kernel)

theorem s9068 : Column false 21 4 31 35 :=
  table_pass (by decide +kernel)

theorem s9336 : Column false 25 12 58 68 :=
  table_pass (by decide +kernel)

theorem s9173 : Column false 22 10 27 31 :=
  table_pass (by decide +kernel)

theorem s8937 : Column false 19 3 40 46 :=
  table_pass (by decide +kernel)

theorem s15053 : Ticket.Board ⟨true,3,1,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4599 : Column false 2 1 117 119 :=
  table_pass (by decide +kernel)

theorem s18776 : Column true 17 2 19 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8143 : Column false 12 1 19 21 :=
  table_pass (by decide +kernel)

theorem s8329 : Column false 13 4 38 41 :=
  table_pass (by decide +kernel)

theorem s12894 : Column true 1 0 111 113 :=
  table_pass (by decide +kernel)

theorem s16887 : Column true 7 1 57 60 :=
  table_pass (by decide +kernel)

theorem s13125 : Column true 1 0 335 337 :=
  table_pass (by decide +kernel)

theorem s9415 : Column false 27 11 30 34 :=
  table_pass (by decide +kernel)

theorem s16078 : Column true 5 1 96 99 :=
  table_pass (by decide +kernel)

theorem s19625 : Column true 33 1 42 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16133 : Ticket.Board ⟨true,5,2,6⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7636 : Column false 9 4 90 94 :=
  table_pass (by decide +kernel)

theorem s17476 : Column true 9 2 43 45 :=
  table_pass (by decide +kernel)

theorem s9077 : Column false 21 5 24 27 :=
  table_pass (by decide +kernel)

theorem s5404 : Column false 3 1 88 89 :=
  table_pass (by decide +kernel)

theorem s7850 : Column false 10 4 33 35 :=
  table_pass (by decide +kernel)

theorem s6664 : Column false 6 2 95 101 :=
  table_pass (by decide +kernel)

theorem s6092 : Column false 5 1 112 115 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16636 : Column true 6 2 71 73 :=
  table_pass (by decide +kernel)

theorem s8118 : Column false 11 5 28 30 :=
  table_pass (by decide +kernel)

theorem s9240 : Column false 23 10 30 33 :=
  table_pass (by decide +kernel)

theorem s7237 : Column false 8 1 37 39 :=
  table_pass (by decide +kernel)

theorem s12657 : Ticket.Board ⟨true,1,0,65⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9067 : Column false 21 4 29 31 :=
  table_pass (by decide +kernel)

theorem s15599 : Ticket.Board ⟨true,4,1,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19680 : Column true 35 5 35 45 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6498 : Column false 6 1 51 53 :=
  table_pass (by decide +kernel)

theorem s12683 : Ticket.Board ⟨true,1,0,71⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6324 : Column false 5 2 78 79 :=
  table_pass (by decide +kernel)

theorem s13735 : Ticket.Board ⟨true,2,0,41⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17508 : Ticket.Board ⟨true,9,4,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8797 : Column false 17 6 26 29 :=
  table_pass (by decide +kernel)

theorem s12714 : Ticket.Board ⟨true,1,0,77⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s17882 : Column true 10 5 18 21 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15154 : Ticket.Board ⟨true,3,1,26⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6393 : Ticket.Board ⟨false,6,1,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16819 : Ticket.Board ⟨true,7,1,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6326 : Column false 5 2 81 82 :=
  table_pass (by decide +kernel)

theorem s5942 : Ticket.Board ⟨false,5,1,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6716 : Ticket.Board ⟨false,7,0,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s14465 : Ticket.Board ⟨true,2,1,45⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19281 : Column true 23 10 69 72 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16696 : Ticket.Board ⟨true,7,0,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s13769 : Ticket.Board ⟨true,2,0,53⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6541 : Ticket.Board ⟨false,6,2,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15974 : Ticket.Board ⟨true,5,1,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15863 : Column true 5 0 302 308 :=
  table_pass (by decide +kernel)

theorem s13611 : Ticket.Board ⟨true,2,0,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14996 : Ticket.Board ⟨true,3,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17054 : Ticket.Board ⟨true,7,3,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7131 : Column false 7 3 23 25 :=
  table_pass (by decide +kernel)

theorem s4766 : Column false 3 0 502 512 :=
  table_pass (by decide +kernel)

theorem s17187 : Ticket.Board ⟨true,8,1,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15824 : Column true 5 0 42 43 :=
  table_pass (by decide +kernel)

theorem s4500 : Ticket.Board ⟨false,2,1,39⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18916 : Column true 18 5 83 87 :=
  table_pass (by decide +kernel)

theorem s14663 : Ticket.Board ⟨true,3,0,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s12913 : Ticket.Board ⟨true,1,0,115⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5912 : Ticket.Board ⟨false,5,1,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5989 : Ticket.Board ⟨false,5,1,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5779 : Ticket.Board ⟨false,5,0,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16957 : Ticket.Board ⟨true,7,2,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16938 : Ticket.Board ⟨true,7,2,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14689 : Ticket.Board ⟨true,3,0,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16564 : Ticket.Board ⟨true,6,2,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6565 : Ticket.Board ⟨false,6,2,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17585 : Ticket.Board ⟨true,9,4,18⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17914 : Ticket.Board ⟨true,11,0,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5176 : Ticket.Board ⟨false,3,1,26⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7655 : Ticket.Board ⟨false,10,0,11⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15179 : Ticket.Board ⟨true,3,1,29⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16848 : Ticket.Board ⟨true,7,1,20⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14323 : Ticket.Board ⟨true,2,1,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3894 : Ticket.Board ⟨false,2,0,59⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16858 : Ticket.Board ⟨true,7,1,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17745 : Ticket.Board ⟨true,10,2,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16299 : Ticket.Board ⟨true,5,2,34⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18242 : Ticket.Board ⟨true,12,5,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18058 : Ticket.Board ⟨true,11,3,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5828 : Ticket.Board ⟨false,5,0,26⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7939 : Column false 11 1 20 21 :=
  table_pass (by decide +kernel)

theorem s7832 : Ticket.Board ⟨false,10,4,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5936 : Ticket.Board ⟨false,5,1,8⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17433 : Ticket.Board ⟨true,9,2,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7341 : Ticket.Board ⟨false,9,1,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7817 : Ticket.Board ⟨false,10,4,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17561 : Ticket.Board ⟨true,9,4,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6449 : Ticket.Board ⟨false,6,1,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8392 : Ticket.Board ⟨false,13,6,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5604 : Ticket.Board ⟨false,4,1,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6032 : Ticket.Board ⟨false,5,1,28⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14666 : Ticket.Board ⟨true,3,0,11⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7968 : Ticket.Board ⟨false,11,2,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s2607 : Ticket.Board ⟨false,1,0,34⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6618 : Ticket.Board ⟨false,6,2,27⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5358 : Ticket.Board ⟨false,3,1,52⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s14426 : Ticket.Board ⟨true,2,1,33⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s2649 : Ticket.Board ⟨false,1,0,38⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6601 : Ticket.Board ⟨false,6,2,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6985 : Ticket.Board ⟨false,7,2,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12579 : Ticket.Board ⟨true,1,0,47⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s9771 : Column false 41 14 41 43 :=
  table_pass (by decide +kernel)

theorem s7295 : Ticket.Board ⟨false,8,3,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6820 : Ticket.Board ⟨false,7,1,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12621 : Ticket.Board ⟨true,1,0,59⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6932 : Ticket.Board ⟨false,7,2,11⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4453 : Ticket.Board ⟨false,2,1,27⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16613 : Ticket.Board ⟨true,6,2,27⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6832 : Ticket.Board ⟨false,7,1,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6864 : Ticket.Board ⟨false,7,1,21⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2585 : Ticket.Board ⟨false,1,0,33⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17550 : Ticket.Board ⟨true,9,4,14⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12909 : Ticket.Board ⟨true,1,0,115⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3874 : Ticket.Board ⟨false,2,0,53⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13022 : Ticket.Board ⟨true,1,0,146⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3155 : Ticket.Board ⟨false,1,0,146⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3858 : Column false 2 0 44 47 :=
  table_pass (by decide +kernel)

theorem s5993 : Column false 5 1 20 22 :=
  table_pass (by decide +kernel)

theorem s7725 : Column false 10 2 10 11 :=
  table_pass (by decide +kernel)

theorem s9574 : Column false 32 8 32 50 :=
  table_pass (by decide +kernel)

theorem s9785 : Column false 42 7 42 38 :=
  table_pass (by decide +kernel)

theorem s9853 : Column false 45 8 45 36 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13843 : Column true 2 0 72 73 :=
  table_pass (by decide +kernel)

theorem s16216 : Column true 5 2 16 18 :=
  table_pass (by decide +kernel)

theorem s17806 : Column true 10 4 10 11 :=
  table_pass (by decide +kernel)

theorem s19616 : Column true 32 12 32 53 :=
  table_pass (by decide +kernel)

theorem s19827 : Column true 42 9 42 39 :=
  table_pass (by decide +kernel)

theorem s19895 : Column true 45 10 45 37 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
