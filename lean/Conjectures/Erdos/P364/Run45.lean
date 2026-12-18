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
theorem s1039 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1040 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1038 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s1039 s1040

theorem s1042 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1043 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1041 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s1042 s1043

theorem s1037 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [false,false] :=
  chip_split (by decide +kernel) s1038 s1041

theorem s1046 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1047 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1045 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s1046 s1047

theorem s1048 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1044 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [true,false] :=
  chip_split (by decide +kernel) s1045 s1048

theorem s1036 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [false] :=
  chip_split (by decide +kernel) s1037 s1044

theorem s1052 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1053 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1051 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s1052 s1053

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1054 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1050 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [false,true] :=
  chip_split (by decide +kernel) s1051 s1054

theorem s1055 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1049 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [true] :=
  chip_split (by decide +kernel) s1050 s1055

theorem s1035 : Chip ⟨false,1,0,2⟩ 1 0 1 2 [] :=
  chip_split (by decide +kernel) s1036 s1049

theorem s1060 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1061 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1059 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s1060 s1061

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1063 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1064 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1062 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s1063 s1064

theorem s1058 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [false,false] :=
  chip_split (by decide +kernel) s1059 s1062

theorem s1067 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1068 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1066 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s1067 s1068

theorem s1069 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1065 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [true,false] :=
  chip_split (by decide +kernel) s1066 s1069

theorem s1057 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [false] :=
  chip_split (by decide +kernel) s1058 s1065

theorem s1073 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1074 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1072 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s1073 s1074

theorem s1075 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1071 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [false,true] :=
  chip_split (by decide +kernel) s1072 s1075

theorem s1076 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1070 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [true] :=
  chip_split (by decide +kernel) s1071 s1076

theorem s1056 : Chip ⟨false,1,0,2⟩ 1 0 1 1 [] :=
  chip_split (by decide +kernel) s1057 s1070

theorem s1077 : Chip ⟨false,1,0,2⟩ 1 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1078 : Chip ⟨false,1,0,2⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1034 : Ticket.Board ⟨false,1,0,2⟩ 1 0 :=
  board_join (by decide +kernel) s1035 s1056 s1077 s1078

theorem s14053 : Chip ⟨true,2,1,3⟩ 1 0 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s14054 : Chip ⟨true,2,1,3⟩ 1 0 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s14052 : Chip ⟨true,2,1,3⟩ 1 0 1 2 [false] :=
  chip_split (by decide +kernel) s14053 s14054

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14056 : Chip ⟨true,2,1,3⟩ 1 0 1 2 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s14057 : Chip ⟨true,2,1,3⟩ 1 0 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14055 : Chip ⟨true,2,1,3⟩ 1 0 1 2 [true] :=
  chip_split (by decide +kernel) s14056 s14057

theorem s14051 : Chip ⟨true,2,1,3⟩ 1 0 1 2 [] :=
  chip_split (by decide +kernel) s14052 s14055

theorem s14058 : Chip ⟨true,2,1,3⟩ 1 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14061 : Chip ⟨true,2,1,3⟩ 1 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s14062 : Chip ⟨true,2,1,3⟩ 1 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s14060 : Chip ⟨true,2,1,3⟩ 1 0 2 1 [false] :=
  chip_split (by decide +kernel) s14061 s14062

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14064 : Chip ⟨true,2,1,3⟩ 1 0 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s14065 : Chip ⟨true,2,1,3⟩ 1 0 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14063 : Chip ⟨true,2,1,3⟩ 1 0 2 1 [true] :=
  chip_split (by decide +kernel) s14064 s14065

theorem s14059 : Chip ⟨true,2,1,3⟩ 1 0 2 1 [] :=
  chip_split (by decide +kernel) s14060 s14063

theorem s14066 : Chip ⟨true,2,1,3⟩ 1 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14050 : Ticket.Board ⟨true,2,1,3⟩ 1 0 :=
  board_join (by decide +kernel) s14051 s14058 s14059 s14066

theorem s13340 : Chip ⟨true,2,0,5⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13343 : Chip ⟨true,2,0,5⟩ 0 0 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13344 : Chip ⟨true,2,0,5⟩ 0 0 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13342 : Chip ⟨true,2,0,5⟩ 0 0 1 1 [false] :=
  chip_split (by decide +kernel) s13343 s13344

theorem s13345 : Chip ⟨true,2,0,5⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s13341 : Chip ⟨true,2,0,5⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s13342 s13345

theorem s13348 : Chip ⟨true,2,0,5⟩ 0 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s13349 : Chip ⟨true,2,0,5⟩ 0 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s13347 : Chip ⟨true,2,0,5⟩ 0 0 2 1 [false] :=
  chip_split (by decide +kernel) s13348 s13349

theorem s13350 : Chip ⟨true,2,0,5⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13346 : Chip ⟨true,2,0,5⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s13347 s13350

theorem s13351 : Chip ⟨true,2,0,5⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13339 : Ticket.Board ⟨true,2,0,5⟩ 0 0 :=
  board_join (by decide +kernel) s13340 s13341 s13346 s13351

theorem s1974 : Chip ⟨false,1,0,10⟩ 0 0 1 2 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1975 : Chip ⟨false,1,0,10⟩ 0 0 1 2 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1973 : Chip ⟨false,1,0,10⟩ 0 0 1 2 [false] :=
  chip_split (by decide +kernel) s1974 s1975

theorem s1976 : Chip ⟨false,1,0,10⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s1972 : Chip ⟨false,1,0,10⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s1973 s1976

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1977 : Chip ⟨false,1,0,10⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1980 : Chip ⟨false,1,0,10⟩ 0 0 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1981 : Chip ⟨false,1,0,10⟩ 0 0 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1979 : Chip ⟨false,1,0,10⟩ 0 0 2 1 [false] :=
  chip_split (by decide +kernel) s1980 s1981

theorem s1982 : Chip ⟨false,1,0,10⟩ 0 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1978 : Chip ⟨false,1,0,10⟩ 0 0 2 1 [] :=
  chip_split (by decide +kernel) s1979 s1982

theorem s1983 : Chip ⟨false,1,0,10⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1971 : Ticket.Board ⟨false,1,0,10⟩ 0 0 :=
  board_join (by decide +kernel) s1972 s1977 s1978 s1983

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3598 : Chip ⟨false,2,0,7⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3600 : Chip ⟨false,2,0,7⟩ 2 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3601 : Chip ⟨false,2,0,7⟩ 2 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3599 : Chip ⟨false,2,0,7⟩ 2 0 1 1 [] :=
  chip_split (by decide +kernel) s3600 s3601

theorem s3603 : Chip ⟨false,2,0,7⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s3604 : Chip ⟨false,2,0,7⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s3602 : Chip ⟨false,2,0,7⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s3603 s3604

theorem s3605 : Chip ⟨false,2,0,7⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3597 : Ticket.Board ⟨false,2,0,7⟩ 2 0 :=
  board_join (by decide +kernel) s3598 s3599 s3602 s3605

theorem s2168 : Chip ⟨false,1,0,13⟩ 2 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s2169 : Chip ⟨false,1,0,13⟩ 2 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s2167 : Chip ⟨false,1,0,13⟩ 2 0 1 2 [] :=
  chip_split (by decide +kernel) s2168 s2169

theorem s2170 : Chip ⟨false,1,0,13⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2172 : Chip ⟨false,1,0,13⟩ 2 0 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2173 : Chip ⟨false,1,0,13⟩ 2 0 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2171 : Chip ⟨false,1,0,13⟩ 2 0 2 1 [] :=
  chip_split (by decide +kernel) s2172 s2173

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2174 : Chip ⟨false,1,0,13⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2166 : Ticket.Board ⟨false,1,0,13⟩ 2 0 :=
  board_join (by decide +kernel) s2167 s2170 s2171 s2174

theorem s13267 : Column true 1 0 1361 1374 :=
  table_pass (by decide +kernel)

theorem s13247 : Column true 1 0 1081 1093 :=
  table_pass (by decide +kernel)

theorem s3377 : Column false 1 0 1039 1051 :=
  table_pass (by decide +kernel)

theorem s14613 : Column true 2 1 479 495 :=
  table_pass (by decide +kernel)

theorem s4961 : Chip ⟨false,3,1,6⟩ 2 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4962 : Chip ⟨false,3,1,6⟩ 2 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4960 : Chip ⟨false,3,1,6⟩ 2 1 1 2 [] :=
  chip_split (by decide +kernel) s4961 s4962

theorem s4964 : Chip ⟨false,3,1,6⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4965 : Chip ⟨false,3,1,6⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4963 : Chip ⟨false,3,1,6⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s4964 s4965

theorem s4966 : Chip ⟨false,3,1,6⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4967 : Chip ⟨false,3,1,6⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4959 : Ticket.Board ⟨false,3,1,6⟩ 2 1 :=
  board_join (by decide +kernel) s4960 s4963 s4966 s4967

theorem s13932 : Column true 2 0 331 341 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2425 : Chip ⟨false,1,0,22⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2427 : Chip ⟨false,1,0,22⟩ 2 1 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2428 : Chip ⟨false,1,0,22⟩ 2 1 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2426 : Chip ⟨false,1,0,22⟩ 2 1 1 1 [] :=
  chip_split (by decide +kernel) s2427 s2428

theorem s2430 : Chip ⟨false,1,0,22⟩ 2 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s2431 : Chip ⟨false,1,0,22⟩ 2 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s2429 : Chip ⟨false,1,0,22⟩ 2 1 2 1 [] :=
  chip_split (by decide +kernel) s2430 s2431

theorem s2432 : Chip ⟨false,1,0,22⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2424 : Ticket.Board ⟨false,1,0,22⟩ 2 1 :=
  board_join (by decide +kernel) s2425 s2426 s2429 s2432

theorem s3344 : Column false 1 0 718 730 :=
  table_pass (by decide +kernel)

theorem s14598 : Column true 2 1 297 307 :=
  table_pass (by decide +kernel)

theorem s14337 : Chip ⟨true,2,1,15⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14338 : Chip ⟨true,2,1,15⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14339 : Chip ⟨true,2,1,15⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14340 : Chip ⟨true,2,1,15⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14336 : Ticket.Board ⟨true,2,1,15⟩ 0 1 :=
  board_join (by decide +kernel) s14337 s14338 s14339 s14340

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15691 : Column true 4 1 245 263 :=
  table_pass (by decide +kernel)

theorem s19588 : Column true 31 10 31 45 :=
  table_pass (by decide +kernel)

theorem s14584 : Column true 2 1 201 207 :=
  table_pass (by decide +kernel)

theorem s19695 : Column true 35 17 35 46 :=
  table_pass (by decide +kernel)

theorem s3332 : Column false 1 0 635 643 :=
  table_pass (by decide +kernel)

theorem s13878 : Column true 2 0 109 111 :=
  table_pass (by decide +kernel)

theorem s17496 : Column true 9 2 110 117 :=
  table_pass (by decide +kernel)

theorem s18332 : Column true 13 3 16 19 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18649 : Column true 15 4 65 71 :=
  table_pass (by decide +kernel)

theorem s18174 : Column true 11 5 72 81 :=
  table_pass (by decide +kernel)

theorem s15479 : Column true 3 1 365 372 :=
  table_pass (by decide +kernel)

theorem s18283 : Column true 13 0 74 85 :=
  table_pass (by decide +kernel)

theorem s18655 : Column true 15 5 17 21 :=
  table_pass (by decide +kernel)

theorem s18541 : Column true 14 6 55 65 :=
  table_pass (by decide +kernel)

theorem s18080 : Column true 11 3 80 88 :=
  table_pass (by decide +kernel)

theorem s15468 : Column true 3 1 300 305 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15482 : Column true 3 1 386 394 :=
  table_pass (by decide +kernel)

theorem s14694 : Column true 3 0 22 23 :=
  table_pass (by decide +kernel)

theorem s18670 : Column true 15 5 73 81 :=
  table_pass (by decide +kernel)

theorem s18509 : Column true 14 4 37 43 :=
  table_pass (by decide +kernel)

theorem s17006 : Column true 7 2 62 65 :=
  table_pass (by decide +kernel)

theorem s16345 : Column true 5 2 157 163 :=
  table_pass (by decide +kernel)

theorem s18648 : Column true 15 4 59 65 :=
  table_pass (by decide +kernel)

theorem s3163 : Column false 1 0 155 157 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7604 : Column false 9 4 19 21 :=
  table_pass (by decide +kernel)

theorem s9003 : Column false 19 9 69 85 :=
  table_pass (by decide +kernel)

theorem s18453 : Column true 14 0 19 23 :=
  table_pass (by decide +kernel)

theorem s3337 : Column false 1 0 670 674 :=
  table_pass (by decide +kernel)

theorem s19579 : Column true 31 5 41 51 :=
  table_pass (by decide +kernel)

theorem s16999 : Column true 7 2 45 49 :=
  table_pass (by decide +kernel)

theorem s16059 : Column true 5 1 52 54 :=
  table_pass (by decide +kernel)

theorem s15848 : Column true 5 0 122 131 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9611 : Column false 33 14 42 53 :=
  table_pass (by decide +kernel)

theorem s18590 : Column true 15 1 50 54 :=
  table_pass (by decide +kernel)

theorem s8722 : Column false 17 0 74 91 :=
  table_pass (by decide +kernel)

theorem s14708 : Column true 3 0 70 74 :=
  table_pass (by decide +kernel)

theorem s16067 : Column true 5 1 70 72 :=
  table_pass (by decide +kernel)

theorem s8475 : Column false 14 3 79 95 :=
  table_pass (by decide +kernel)

theorem s19102 : Column true 21 4 25 27 :=
  table_pass (by decide +kernel)

theorem s16644 : Column true 6 2 95 101 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7890 : Column false 10 5 81 101 :=
  table_pass (by decide +kernel)

theorem s19409 : Column true 26 12 26 35 :=
  table_pass (by decide +kernel)

theorem s4607 : Column false 2 1 141 147 :=
  table_pass (by decide +kernel)

theorem s8462 : Column false 14 2 85 99 :=
  table_pass (by decide +kernel)

theorem s19232 : Column true 23 2 57 67 :=
  table_pass (by decide +kernel)

theorem s8587 : Column false 15 3 25 37 :=
  table_pass (by decide +kernel)

theorem s17010 : Column true 7 2 75 78 :=
  table_pass (by decide +kernel)

theorem s16877 : Column true 7 1 38 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18710 : Column true 16 1 23 27 :=
  table_pass (by decide +kernel)

theorem s6490 : Column false 6 1 33 35 :=
  table_pass (by decide +kernel)

theorem s7510 : Column false 9 2 94 99 :=
  table_pass (by decide +kernel)

theorem s9033 : Column false 20 9 35 43 :=
  table_pass (by decide +kernel)

theorem s9192 : Column false 23 2 23 33 :=
  table_pass (by decide +kernel)

theorem s14637 : Ticket.Board ⟨true,3,0,5⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17613 : Column true 9 4 63 67 :=
  table_pass (by decide +kernel)

theorem s3192 : Column false 1 0 203 205 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9385 : Column false 27 2 50 58 :=
  table_pass (by decide +kernel)

theorem s12121 : Ticket.Board ⟨true,1,0,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8249 : Column false 13 1 63 71 :=
  table_pass (by decide +kernel)

theorem s18273 : Column true 13 0 23 29 :=
  table_pass (by decide +kernel)

theorem s8248 : Column false 13 1 58 63 :=
  table_pass (by decide +kernel)

theorem s5742 : Ticket.Board ⟨false,5,0,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5736 : Ticket.Board ⟨false,5,0,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5396 : Column false 3 1 74 76 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8670 : Column false 16 1 16 21 :=
  table_pass (by decide +kernel)

theorem s9112 : Column false 21 9 43 59 :=
  table_pass (by decide +kernel)

theorem s9079 : Column false 21 5 31 35 :=
  table_pass (by decide +kernel)

theorem s15054 : Ticket.Board ⟨true,3,1,12⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4754 : Column false 3 0 265 286 :=
  table_pass (by decide +kernel)

theorem s8660 : Column false 15 7 52 56 :=
  table_pass (by decide +kernel)

theorem s7991 : Column false 11 2 45 49 :=
  table_pass (by decide +kernel)

theorem s7627 : Column false 9 4 54 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4994 : Ticket.Board ⟨false,3,1,8⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8603 : Column false 15 4 31 34 :=
  table_pass (by decide +kernel)

theorem s8547 : Column false 15 1 32 34 :=
  table_pass (by decide +kernel)

theorem s16800 : Ticket.Board ⟨true,7,1,8⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6342 : Column false 5 2 130 135 :=
  table_pass (by decide +kernel)

theorem s19135 : Column true 21 8 21 22 :=
  table_pass (by decide +kernel)

theorem s15420 : Column true 3 1 141 144 :=
  table_pass (by decide +kernel)

theorem s3783 : Ticket.Board ⟨false,2,0,23⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8494 : Column false 14 5 19 21 :=
  table_pass (by decide +kernel)

theorem s5454 : Column false 3 1 176 178 :=
  table_pass (by decide +kernel)

theorem s18875 : Column true 18 1 21 23 :=
  table_pass (by decide +kernel)

theorem s7941 : Column false 11 1 22 24 :=
  table_pass (by decide +kernel)

theorem s12635 : Ticket.Board ⟨true,1,0,61⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5841 : Column false 5 0 47 51 :=
  table_pass (by decide +kernel)

theorem s12678 : Ticket.Board ⟨true,1,0,70⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6340 : Column false 5 2 123 127 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3236 : Column false 1 0 287 290 :=
  table_pass (by decide +kernel)

theorem s8495 : Column false 14 5 21 27 :=
  table_pass (by decide +kernel)

theorem s12710 : Ticket.Board ⟨true,1,0,74⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18437 : Column true 13 6 35 37 :=
  table_pass (by decide +kernel)

theorem s12662 : Ticket.Board ⟨true,1,0,67⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8128 : Column false 11 5 58 61 :=
  table_pass (by decide +kernel)

theorem s3996 : Column false 2 0 187 191 :=
  table_pass (by decide +kernel)

theorem s8076 : Column false 11 4 39 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12737 : Ticket.Board ⟨true,1,0,82⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8962 : Column false 19 6 19 23 :=
  table_pass (by decide +kernel)

theorem s8723 : Column false 17 1 17 19 :=
  table_pass (by decide +kernel)

theorem s5103 : Ticket.Board ⟨false,3,1,16⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15148 : Ticket.Board ⟨true,3,1,25⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8147 : Column false 12 1 29 31 :=
  table_pass (by decide +kernel)

theorem s5845 : Column false 5 0 61 62 :=
  table_pass (by decide +kernel)

theorem s5425 : Column false 3 1 120 121 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7493 : Column false 9 2 43 45 :=
  table_pass (by decide +kernel)

theorem s6740 : Column false 7 0 14 17 :=
  table_pass (by decide +kernel)

theorem s6330 : Column false 5 2 90 91 :=
  table_pass (by decide +kernel)

theorem s2806 : Ticket.Board ⟨false,1,0,70⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15955 : Ticket.Board ⟨true,5,1,16⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s9114 : Column false 21 10 21 22 :=
  table_pass (by decide +kernel)

theorem s8623 : Column false 15 5 28 29 :=
  table_pass (by decide +kernel)

theorem s5763 : Ticket.Board ⟨false,5,0,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4370 : Ticket.Board ⟨false,2,1,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12811 : Ticket.Board ⟨true,1,0,95⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17553 : Ticket.Board ⟨true,9,4,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17542 : Ticket.Board ⟨true,9,4,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5161 : Ticket.Board ⟨false,3,1,24⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3964 : Column false 2 0 93 95 :=
  table_pass (by decide +kernel)

theorem s14380 : Ticket.Board ⟨true,2,1,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2350 : Ticket.Board ⟨false,1,0,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15224 : Ticket.Board ⟨true,3,1,36⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s3855 : Ticket.Board ⟨false,2,0,43⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12876 : Ticket.Board ⟨true,1,0,109⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17682 : Ticket.Board ⟨true,10,1,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s12896 : Ticket.Board ⟨true,1,0,113⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16916 : Ticket.Board ⟨true,7,2,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18038 : Ticket.Board ⟨true,11,3,13⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2933 : Ticket.Board ⟨false,1,0,94⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6871 : Column false 7 1 25 26 :=
  table_pass (by decide +kernel)

theorem s17277 : Column true 8 3 33 35 :=
  table_pass (by decide +kernel)

theorem s2918 : Ticket.Board ⟨false,1,0,89⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6233 : Ticket.Board ⟨false,5,2,19⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s18426 : Ticket.Board ⟨true,13,6,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8255 : Column false 13 2 13 14 :=
  table_pass (by decide +kernel)

theorem s17259 : Ticket.Board ⟨true,8,3,17⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2944 : Ticket.Board ⟨false,1,0,95⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16569 : Ticket.Board ⟨true,6,2,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s16854 : Ticket.Board ⟨true,7,1,20⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16271 : Ticket.Board ⟨true,5,2,30⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15307 : Ticket.Board ⟨true,3,1,48⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7107 : Ticket.Board ⟨false,7,3,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4417 : Ticket.Board ⟨false,2,1,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6950 : Ticket.Board ⟨false,7,2,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18152 : Ticket.Board ⟨true,11,5,16⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8364 : Column false 13 5 19 20 :=
  table_pass (by decide +kernel)

theorem s6978 : Ticket.Board ⟨false,7,2,18⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17441 : Ticket.Board ⟨true,9,2,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7667 : Ticket.Board ⟨false,10,0,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7686 : Ticket.Board ⟨false,10,1,11⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s3925 : Ticket.Board ⟨false,2,0,67⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6438 : Ticket.Board ⟨false,6,1,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6016 : Ticket.Board ⟨false,5,1,27⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18053 : Ticket.Board ⟨true,11,3,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16296 : Ticket.Board ⟨true,5,2,34⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7103 : Ticket.Board ⟨false,7,3,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2678 : Ticket.Board ⟨false,1,0,42⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s3109 : Ticket.Board ⟨false,1,0,131⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2528 : Ticket.Board ⟨false,1,0,29⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6034 : Ticket.Board ⟨false,5,1,28⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s7280 : Ticket.Board ⟨false,8,3,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19542 : Column true 30 2 51 52 :=
  table_pass (by decide +kernel)

theorem s19766 : Column true 39 10 39 42 :=
  table_pass (by decide +kernel)

theorem s19522 : Column true 29 10 55 57 :=
  table_pass (by decide +kernel)

theorem s6037 : Ticket.Board ⟨false,5,1,30⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6477 : Ticket.Board ⟨false,6,1,25⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5375 : Ticket.Board ⟨false,3,1,57⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6993 : Ticket.Board ⟨false,7,2,26⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15222 : Ticket.Board ⟨true,3,1,36⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14435 : Ticket.Board ⟨true,2,1,37⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6231 : Ticket.Board ⟨false,5,2,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16947 : Ticket.Board ⟨true,7,2,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12599 : Ticket.Board ⟨true,1,0,55⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5933 : Ticket.Board ⟨false,5,1,8⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6296 : Ticket.Board ⟨false,5,2,34⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12705 : Ticket.Board ⟨true,1,0,74⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2774 : Ticket.Board ⟨false,1,0,62⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13816 : Ticket.Board ⟨true,2,0,65⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12804 : Ticket.Board ⟨true,1,0,94⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12812 : Ticket.Board ⟨true,1,0,95⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12824 : Ticket.Board ⟨true,1,0,97⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7589 : Ticket.Board ⟨false,9,4,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3884 : Ticket.Board ⟨false,2,0,55⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2979 : Ticket.Board ⟨false,1,0,103⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2477 : Column false 1 0 24 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3713 : Column false 2 0 14 15 :=
  table_pass (by decide +kernel)

theorem s5723 : Column false 5 0 5 6 :=
  table_pass (by decide +kernel)

theorem s7337 : Column false 9 1 11 12 :=
  table_pass (by decide +kernel)

theorem s9436 : Column false 28 6 28 57 :=
  table_pass (by decide +kernel)

theorem s9769 : Column false 41 12 41 41 :=
  table_pass (by decide +kernel)

theorem s9844 : Column false 44 22 44 46 :=
  table_pass (by decide +kernel)

theorem s13689 : Column true 2 0 24 29 :=
  table_pass (by decide +kernel)

theorem s15763 : Column true 5 0 18 19 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17566 : Column true 9 4 16 17 :=
  table_pass (by decide +kernel)

theorem s19483 : Column true 28 10 28 59 :=
  table_pass (by decide +kernel)

theorem s19818 : Column true 42 0 42 37 :=
  table_pass (by decide +kernel)

theorem s19886 : Column true 45 1 45 35 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
