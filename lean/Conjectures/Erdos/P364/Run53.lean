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
theorem s11521 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11522 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11520 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s11521 s11522

theorem s11524 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11525 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11523 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s11524 s11525

theorem s11519 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s11520 s11523

theorem s11528 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11529 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11527 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s11528 s11529

theorem s11530 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s11526 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [true] :=
  chip_split (by decide +kernel) s11527 s11530

theorem s11518 : Chip ⟨true,1,0,5⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s11519 s11526

theorem s11534 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11535 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s11533 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s11534 s11535

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11537 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11538 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s11536 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s11537 s11538

theorem s11532 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [false] :=
  chip_split (by decide +kernel) s11533 s11536

theorem s11541 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11542 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s11540 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s11541 s11542

theorem s11543 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11539 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [true] :=
  chip_split (by decide +kernel) s11540 s11543

theorem s11531 : Chip ⟨true,1,0,5⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s11532 s11539

theorem s11544 : Chip ⟨true,1,0,5⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11545 : Chip ⟨true,1,0,5⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11517 : Ticket.Board ⟨true,1,0,5⟩ 0 2 :=
  board_join (by decide +kernel) s11518 s11531 s11544 s11545

theorem s4224 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4225 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4223 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s4224 s4225

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4227 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4228 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4226 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s4227 s4228

theorem s4222 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [false] :=
  chip_split (by decide +kernel) s4223 s4226

theorem s4231 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4232 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4230 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s4231 s4232

theorem s4233 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4229 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [true] :=
  chip_split (by decide +kernel) s4230 s4233

theorem s4221 : Chip ⟨false,2,1,3⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s4222 s4229

theorem s4234 : Chip ⟨false,2,1,3⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4238 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4239 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s4237 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s4238 s4239

theorem s4241 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s4242 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4240 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s4241 s4242

theorem s4236 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s4237 s4240

theorem s4245 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4246 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s4244 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s4245 s4246

theorem s4247 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s4243 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s4244 s4247

theorem s4235 : Chip ⟨false,2,1,3⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s4236 s4243

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4248 : Chip ⟨false,2,1,3⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4220 : Ticket.Board ⟨false,2,1,3⟩ 2 2 :=
  board_join (by decide +kernel) s4221 s4234 s4235 s4248

theorem s1955 : Chip ⟨false,1,0,7⟩ 2 2 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1956 : Chip ⟨false,1,0,7⟩ 2 2 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1954 : Chip ⟨false,1,0,7⟩ 2 2 1 2 [false] :=
  chip_split (by decide +kernel) s1955 s1956

theorem s1958 : Chip ⟨false,1,0,7⟩ 2 2 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1959 : Chip ⟨false,1,0,7⟩ 2 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1957 : Chip ⟨false,1,0,7⟩ 2 2 1 2 [true] :=
  chip_split (by decide +kernel) s1958 s1959

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1953 : Chip ⟨false,1,0,7⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s1954 s1957

theorem s1960 : Chip ⟨false,1,0,7⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1963 : Chip ⟨false,1,0,7⟩ 2 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1964 : Chip ⟨false,1,0,7⟩ 2 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1962 : Chip ⟨false,1,0,7⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s1963 s1964

theorem s1966 : Chip ⟨false,1,0,7⟩ 2 2 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1967 : Chip ⟨false,1,0,7⟩ 2 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1965 : Chip ⟨false,1,0,7⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s1966 s1967

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1961 : Chip ⟨false,1,0,7⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s1962 s1965

theorem s1968 : Chip ⟨false,1,0,7⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1952 : Ticket.Board ⟨false,1,0,7⟩ 2 2 :=
  board_join (by decide +kernel) s1953 s1960 s1961 s1968

theorem s12053 : Chip ⟨true,1,0,13⟩ 2 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s12054 : Chip ⟨true,1,0,13⟩ 2 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s12052 : Chip ⟨true,1,0,13⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s12053 s12054

theorem s12055 : Chip ⟨true,1,0,13⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12057 : Chip ⟨true,1,0,13⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12058 : Chip ⟨true,1,0,13⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12056 : Chip ⟨true,1,0,13⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s12057 s12058

theorem s12059 : Chip ⟨true,1,0,13⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12051 : Ticket.Board ⟨true,1,0,13⟩ 2 2 :=
  board_join (by decide +kernel) s12052 s12055 s12056 s12059

theorem s13953 : Column true 2 0 591 613 :=
  table_pass (by decide +kernel)

theorem s11680 : Chip ⟨true,1,0,6⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s11682 : Chip ⟨true,1,0,6⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11683 : Chip ⟨true,1,0,6⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11681 : Chip ⟨true,1,0,6⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s11682 s11683

theorem s11685 : Chip ⟨true,1,0,6⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11686 : Chip ⟨true,1,0,6⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s11684 : Chip ⟨true,1,0,6⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s11685 s11686

theorem s11687 : Chip ⟨true,1,0,6⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11679 : Ticket.Board ⟨true,1,0,6⟩ 2 0 :=
  board_join (by decide +kernel) s11680 s11681 s11684 s11687

theorem s13958 : Column true 2 0 691 709 :=
  table_pass (by decide +kernel)

theorem s3399 : Column false 1 0 1346 1361 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13224 : Column true 1 0 826 835 :=
  table_pass (by decide +kernel)

theorem s14999 : Chip ⟨true,3,1,9⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15000 : Chip ⟨true,3,1,9⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15001 : Chip ⟨true,3,1,9⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15002 : Chip ⟨true,3,1,9⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14998 : Ticket.Board ⟨true,3,1,9⟩ 2 0 :=
  board_join (by decide +kernel) s14999 s15000 s15001 s15002

theorem s4930 : Chip ⟨false,3,1,6⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s4932 : Chip ⟨false,3,1,6⟩ 0 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4933 : Chip ⟨false,3,1,6⟩ 0 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4931 : Chip ⟨false,3,1,6⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s4932 s4933

theorem s4935 : Chip ⟨false,3,1,6⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4936 : Chip ⟨false,3,1,6⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4934 : Chip ⟨false,3,1,6⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s4935 s4936

theorem s4937 : Chip ⟨false,3,1,6⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4929 : Ticket.Board ⟨false,3,1,6⟩ 0 1 :=
  board_join (by decide +kernel) s4930 s4931 s4934 s4937

theorem s14599 : Column true 2 1 307 321 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13869 : Column true 2 0 89 91 :=
  table_pass (by decide +kernel)

theorem s3346 : Column false 1 0 737 745 :=
  table_pass (by decide +kernel)

theorem s3336 : Column false 1 0 662 670 :=
  table_pass (by decide +kernel)

theorem s15043 : Chip ⟨true,3,1,10⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15044 : Chip ⟨true,3,1,10⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15045 : Chip ⟨true,3,1,10⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15046 : Chip ⟨true,3,1,10⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15042 : Ticket.Board ⟨true,3,1,10⟩ 2 2 :=
  board_join (by decide +kernel) s15043 s15044 s15045 s15046

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18474 : Column true 14 1 79 97 :=
  table_pass (by decide +kernel)

theorem s15693 : Column true 4 1 285 305 :=
  table_pass (by decide +kernel)

theorem s19318 : Column true 24 11 55 69 :=
  table_pass (by decide +kernel)

theorem s19508 : Column true 29 6 38 49 :=
  table_pass (by decide +kernel)

theorem s19552 : Column true 30 8 39 51 :=
  table_pass (by decide +kernel)

theorem s19109 : Column true 21 4 55 63 :=
  table_pass (by decide +kernel)

theorem s19584 : Column true 31 8 31 42 :=
  table_pass (by decide +kernel)

theorem s16105 : Column true 5 1 294 307 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19484 : Column true 28 11 28 41 :=
  table_pass (by decide +kernel)

theorem s18771 : Column true 17 1 52 60 :=
  table_pass (by decide +kernel)

theorem s18301 : Column true 13 1 54 60 :=
  table_pass (by decide +kernel)

theorem s16354 : Column true 5 2 234 243 :=
  table_pass (by decide +kernel)

theorem s18310 : Column true 13 2 15 17 :=
  table_pass (by decide +kernel)

theorem s16758 : Column true 7 0 29 30 :=
  table_pass (by decide +kernel)

theorem s18923 : Column true 18 7 33 39 :=
  table_pass (by decide +kernel)

theorem s19167 : Column true 22 1 35 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18495 : Column true 14 3 35 41 :=
  table_pass (by decide +kernel)

theorem s5530 : Chip ⟨false,4,1,5⟩ 1 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5531 : Chip ⟨false,4,1,5⟩ 1 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5532 : Chip ⟨false,4,1,5⟩ 1 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5533 : Chip ⟨false,4,1,5⟩ 1 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5529 : Ticket.Board ⟨false,4,1,5⟩ 1 1 :=
  board_join (by decide +kernel) s5530 s5531 s5532 s5533

theorem s16496 : Column true 6 1 69 75 :=
  table_pass (by decide +kernel)

theorem s19685 : Column true 35 10 35 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18650 : Column true 15 4 71 78 :=
  table_pass (by decide +kernel)

theorem s4625 : Column false 2 1 225 231 :=
  table_pass (by decide +kernel)

theorem s16482 : Column true 6 1 39 43 :=
  table_pass (by decide +kernel)

theorem s19240 : Column true 23 4 31 37 :=
  table_pass (by decide +kernel)

theorem s16772 : Column true 7 0 59 62 :=
  table_pass (by decide +kernel)

theorem s16892 : Column true 7 1 72 77 :=
  table_pass (by decide +kernel)

theorem s15668 : Column true 4 1 65 71 :=
  table_pass (by decide +kernel)

theorem s18996 : Column true 19 5 42 48 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18492 : Column true 14 3 21 25 :=
  table_pass (by decide +kernel)

theorem s9189 : Column false 23 1 44 54 :=
  table_pass (by decide +kernel)

theorem s19665 : Column true 34 9 34 48 :=
  table_pass (by decide +kernel)

theorem s5833 : Column false 5 0 34 37 :=
  table_pass (by decide +kernel)

theorem s19269 : Column true 23 9 28 32 :=
  table_pass (by decide +kernel)

theorem s19255 : Column true 23 6 59 69 :=
  table_pass (by decide +kernel)

theorem s7913 : Column false 11 0 103 118 :=
  table_pass (by decide +kernel)

theorem s4399 : Chip ⟨false,2,1,15⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4400 : Chip ⟨false,2,1,15⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4401 : Chip ⟨false,2,1,15⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4402 : Chip ⟨false,2,1,15⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4398 : Ticket.Board ⟨false,2,1,15⟩ 2 0 :=
  board_join (by decide +kernel) s4399 s4400 s4401 s4402

theorem s12535 : Ticket.Board ⟨true,1,0,41⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7962 : Column false 11 1 114 126 :=
  table_pass (by decide +kernel)

theorem s9593 : Column false 33 5 33 42 :=
  table_pass (by decide +kernel)

theorem s3228 : Column false 1 0 267 271 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9598 : Column false 33 8 33 43 :=
  table_pass (by decide +kernel)

theorem s17013 : Column true 7 2 89 93 :=
  table_pass (by decide +kernel)

theorem s18792 : Column true 17 3 23 26 :=
  table_pass (by decide +kernel)

theorem s19550 : Column true 30 7 41 53 :=
  table_pass (by decide +kernel)

theorem s3297 : Column false 1 0 457 461 :=
  table_pass (by decide +kernel)

theorem s17344 : Column true 9 1 32 34 :=
  table_pass (by decide +kernel)

theorem s6789 : Column false 7 0 143 157 :=
  table_pass (by decide +kernel)

theorem s15712 : Ticket.Board ⟨true,5,0,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18576 : Column true 15 1 18 20 :=
  table_pass (by decide +kernel)

theorem s5497 : Column false 3 1 409 418 :=
  table_pass (by decide +kernel)

theorem s9457 : Column false 29 2 29 37 :=
  table_pass (by decide +kernel)

theorem s7403 : Column false 9 1 95 100 :=
  table_pass (by decide +kernel)

theorem s7041 : Column false 7 2 177 186 :=
  table_pass (by decide +kernel)

theorem s8301 : Column false 13 3 59 67 :=
  table_pass (by decide +kernel)

theorem s9285 : Column false 25 1 25 32 :=
  table_pass (by decide +kernel)

theorem s19560 : Column true 30 12 30 56 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7632 : Column false 9 4 70 75 :=
  table_pass (by decide +kernel)

theorem s8900 : Column false 18 8 55 63 :=
  table_pass (by decide +kernel)

theorem s13103 : Column true 1 0 287 290 :=
  table_pass (by decide +kernel)

theorem s9307 : Column false 25 6 37 46 :=
  table_pass (by decide +kernel)

theorem s7320 : Column false 8 3 121 133 :=
  table_pass (by decide +kernel)

theorem s7882 : Column false 10 5 21 23 :=
  table_pass (by decide +kernel)

theorem s8958 : Column false 19 5 42 48 :=
  table_pass (by decide +kernel)

theorem s9095 : Column false 21 7 43 50 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12841 : Column true 1 0 102 103 :=
  table_pass (by decide +kernel)

theorem s7507 : Column false 9 2 79 85 :=
  table_pass (by decide +kernel)

theorem s6644 : Column false 6 2 43 45 :=
  table_pass (by decide +kernel)

theorem s19817 : Column true 41 20 41 48 :=
  table_pass (by decide +kernel)

theorem s5689 : Column false 4 1 67 73 :=
  table_pass (by decide +kernel)

theorem s14401 : Ticket.Board ⟨true,2,1,27⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14578 : Column true 2 1 175 177 :=
  table_pass (by decide +kernel)

theorem s7303 : Column false 8 3 31 33 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4996 : Ticket.Board ⟨false,3,1,8⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15072 : Ticket.Board ⟨true,3,1,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9055 : Column false 21 2 34 38 :=
  table_pass (by decide +kernel)

theorem s8333 : Column false 13 4 53 62 :=
  table_pass (by decide +kernel)

theorem s8945 : Column false 19 4 30 35 :=
  table_pass (by decide +kernel)

theorem s6778 : Column false 7 0 59 62 :=
  table_pass (by decide +kernel)

theorem s8416 : Column false 13 6 49 53 :=
  table_pass (by decide +kernel)

theorem s3782 : Ticket.Board ⟨false,2,0,23⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9277 : Column false 24 11 24 31 :=
  table_pass (by decide +kernel)

theorem s14730 : Column true 3 0 437 455 :=
  table_pass (by decide +kernel)

theorem s16919 : Ticket.Board ⟨true,7,2,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18638 : Column true 15 4 27 29 :=
  table_pass (by decide +kernel)

theorem s7381 : Column false 9 1 35 36 :=
  table_pass (by decide +kernel)

theorem s17888 : Column true 10 5 41 47 :=
  table_pass (by decide +kernel)

theorem s6091 : Column false 5 1 104 112 :=
  table_pass (by decide +kernel)

theorem s3991 : Column false 2 0 167 173 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6391 : Ticket.Board ⟨false,6,1,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8595 : Column false 15 4 19 21 :=
  table_pass (by decide +kernel)

theorem s13730 : Ticket.Board ⟨true,2,0,37⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3993 : Column false 2 0 179 181 :=
  table_pass (by decide +kernel)

theorem s7900 : Column false 11 0 26 29 :=
  table_pass (by decide +kernel)

theorem s7048 : Ticket.Board ⟨false,7,3,8⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s9050 : Column false 21 1 68 74 :=
  table_pass (by decide +kernel)

theorem s5107 : Ticket.Board ⟨false,3,1,16⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8544 : Column false 15 1 25 26 :=
  table_pass (by decide +kernel)

theorem s17114 : Column true 7 3 23 25 :=
  table_pass (by decide +kernel)

theorem s8880 : Column false 18 7 21 23 :=
  table_pass (by decide +kernel)

theorem s17058 : Ticket.Board ⟨true,7,3,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17394 : Ticket.Board ⟨true,9,2,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6803 : Ticket.Board ⟨false,7,1,8⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9681 : Column false 37 5 37 43 :=
  table_pass (by decide +kernel)

theorem s9133 : Column false 22 1 63 70 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8199 : Column false 12 5 33 35 :=
  table_pass (by decide +kernel)

theorem s8120 : Column false 11 5 34 36 :=
  table_pass (by decide +kernel)

theorem s16393 : Ticket.Board ⟨true,6,1,7⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8739 : Column false 17 2 21 22 :=
  table_pass (by decide +kernel)

theorem s8893 : Column false 18 8 27 29 :=
  table_pass (by decide +kernel)

theorem s9685 : Column false 37 9 37 44 :=
  table_pass (by decide +kernel)

theorem s6506 : Column false 6 1 67 69 :=
  table_pass (by decide +kernel)

theorem s16555 : Ticket.Board ⟨true,6,2,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12855 : Ticket.Board ⟨true,1,0,106⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18529 : Column true 14 6 14 17 :=
  table_pass (by decide +kernel)

theorem s17406 : Ticket.Board ⟨true,9,2,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16413 : Ticket.Board ⟨true,6,1,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14494 : Ticket.Board ⟨true,2,1,51⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3843 : Ticket.Board ⟨false,2,0,41⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16836 : Ticket.Board ⟨true,7,1,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16443 : Ticket.Board ⟨true,6,1,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6405 : Ticket.Board ⟨false,6,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3969 : Column false 2 0 105 107 :=
  table_pass (by decide +kernel)

theorem s6727 : Ticket.Board ⟨false,7,0,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17778 : Ticket.Board ⟨true,10,3,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s14662 : Ticket.Board ⟨true,3,0,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12906 : Ticket.Board ⟨true,1,0,115⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s13822 : Ticket.Board ⟨true,2,0,67⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15208 : Ticket.Board ⟨true,3,1,34⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7877 : Ticket.Board ⟨false,10,5,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15260 : Ticket.Board ⟨true,3,1,41⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7334 : Ticket.Board ⟨false,9,1,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16603 : Ticket.Board ⟨true,6,2,25⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6731 : Ticket.Board ⟨false,7,0,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12982 : Ticket.Board ⟨true,1,0,133⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6227 : Ticket.Board ⟨false,5,2,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5789 : Ticket.Board ⟨false,5,0,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13669 : Ticket.Board ⟨true,2,0,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16024 : Ticket.Board ⟨true,5,1,28⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16009 : Ticket.Board ⟨true,5,1,27⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17993 : Ticket.Board ⟨true,11,2,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7049 : Ticket.Board ⟨false,7,3,8⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17123 : Ticket.Board ⟨true,7,3,25⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7563 : Ticket.Board ⟨false,9,4,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16010 : Ticket.Board ⟨true,5,1,27⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18414 : Ticket.Board ⟨true,13,6,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6591 : Ticket.Board ⟨false,6,2,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16590 : Ticket.Board ⟨true,6,2,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3915 : Ticket.Board ⟨false,2,0,65⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7728 : Ticket.Board ⟨false,10,2,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17692 : Ticket.Board ⟨true,10,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2663 : Ticket.Board ⟨false,1,0,39⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17520 : Ticket.Board ⟨true,9,4,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6587 : Ticket.Board ⟨false,6,2,21⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6189 : Ticket.Board ⟨false,5,2,10⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16818 : Ticket.Board ⟨true,7,1,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3779 : Ticket.Board ⟨false,2,0,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5238 : Ticket.Board ⟨false,3,1,36⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7287 : Ticket.Board ⟨false,8,3,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6858 : Ticket.Board ⟨false,7,1,20⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5667 : Ticket.Board ⟨false,4,1,35⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7705 : Ticket.Board ⟨false,10,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7748 : Ticket.Board ⟨false,10,2,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7122 : Ticket.Board ⟨false,7,3,22⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16274 : Ticket.Board ⟨true,5,2,30⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17656 : Ticket.Board ⟨true,10,0,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8106 : Ticket.Board ⟨false,11,5,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17267 : Ticket.Board ⟨true,8,3,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5334 : Ticket.Board ⟨false,3,1,49⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4430 : Ticket.Board ⟨false,2,1,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6622 : Ticket.Board ⟨false,6,2,27⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5326 : Ticket.Board ⟨false,3,1,48⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3785 : Ticket.Board ⟨false,2,0,23⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7742 : Ticket.Board ⟨false,10,2,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7922 : Ticket.Board ⟨false,11,1,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17085 : Ticket.Board ⟨true,7,3,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s18140 : Ticket.Board ⟨true,11,5,13⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15607 : Ticket.Board ⟨true,4,1,21⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5760 : Ticket.Board ⟨false,5,0,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2817 : Ticket.Board ⟨false,1,0,71⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12889 : Ticket.Board ⟨true,1,0,110⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4518 : Ticket.Board ⟨false,2,1,45⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s4528 : Ticket.Board ⟨false,2,1,49⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2999 : Ticket.Board ⟨false,1,0,107⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3951 : Ticket.Board ⟨false,2,0,73⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3924 : Column false 2 0 66 67 :=
  table_pass (by decide +kernel)

theorem s6237 : Column false 5 2 20 21 :=
  table_pass (by decide +kernel)

theorem s7812 : Column false 10 4 10 11 :=
  table_pass (by decide +kernel)

theorem s9584 : Column false 32 16 32 56 :=
  table_pass (by decide +kernel)

theorem s9789 : Column false 42 11 42 40 :=
  table_pass (by decide +kernel)

theorem s9857 : Column false 45 12 45 38 :=
  table_pass (by decide +kernel)

theorem s14260 : Column true 2 1 8 9 :=
  table_pass (by decide +kernel)

theorem s16398 : Column true 6 1 8 9 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17942 : Column true 11 1 11 12 :=
  table_pass (by decide +kernel)

theorem s19699 : Column true 36 2 36 43 :=
  table_pass (by decide +kernel)

theorem s19831 : Column true 42 13 42 41 :=
  table_pass (by decide +kernel)

theorem s19899 : Column true 45 14 45 39 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
