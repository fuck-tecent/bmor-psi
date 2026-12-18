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
theorem s9967 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9968 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9966 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s9967 s9968

theorem s9970 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9971 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9969 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s9970 s9971

theorem s9965 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s9966 s9969

theorem s9974 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9975 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9973 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s9974 s9975

theorem s9977 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9978 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s9976 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s9977 s9978

theorem s9972 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s9973 s9976

theorem s9964 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false] :=
  chip_split (by decide +kernel) s9965 s9972

theorem s9982 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9983 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9981 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s9982 s9983

theorem s9985 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9986 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9984 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s9985 s9986

theorem s9980 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s9981 s9984

theorem s9989 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9990 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9988 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s9989 s9990

theorem s9991 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s9987 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s9988 s9991

theorem s9979 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false] :=
  chip_split (by decide +kernel) s9980 s9987

theorem s9963 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false] :=
  chip_split (by decide +kernel) s9964 s9979

theorem s9996 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9997 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9995 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s9996 s9997

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9999 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10000 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s9998 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s9999 s10000

theorem s9994 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s9995 s9998

theorem s10003 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10004 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10002 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s10003 s10004

theorem s10005 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10001 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s10002 s10005

theorem s9993 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [false,true] :=
  chip_split (by decide +kernel) s9994 s10001

theorem s10006 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s9992 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [true] :=
  chip_split (by decide +kernel) s9993 s10006

theorem s9962 : Chip ⟨true,1,0,1⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s9963 s9992

theorem s10012 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10013 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10011 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s10012 s10013

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10015 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10016 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10014 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s10015 s10016

theorem s10010 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s10011 s10014

theorem s10019 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10020 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10018 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s10019 s10020

theorem s10022 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10023 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10021 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s10022 s10023

theorem s10017 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s10018 s10021

theorem s10009 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false] :=
  chip_split (by decide +kernel) s10010 s10017

theorem s10027 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10028 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10026 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s10027 s10028

theorem s10030 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10031 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10029 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s10030 s10031

theorem s10025 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s10026 s10029

theorem s10034 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10035 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10033 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s10034 s10035

theorem s10036 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10032 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s10033 s10036

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10024 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false] :=
  chip_split (by decide +kernel) s10025 s10032

theorem s10008 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false] :=
  chip_split (by decide +kernel) s10009 s10024

theorem s10041 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10042 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10040 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s10041 s10042

theorem s10044 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10045 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10043 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s10044 s10045

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10039 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s10040 s10043

theorem s10048 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10049 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10047 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s10048 s10049

theorem s10050 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10046 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s10047 s10050

theorem s10038 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [false,true] :=
  chip_split (by decide +kernel) s10039 s10046

theorem s10051 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10037 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [true] :=
  chip_split (by decide +kernel) s10038 s10051

theorem s10007 : Chip ⟨true,1,0,1⟩ 0 1 1 1 [] :=
  chip_split (by decide +kernel) s10008 s10037

theorem s10052 : Chip ⟨true,1,0,1⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s10053 : Chip ⟨true,1,0,1⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s9961 : Ticket.Board ⟨true,1,0,1⟩ 0 1 :=
  board_join (by decide +kernel) s9962 s10007 s10052 s10053

theorem s4779 : Chip ⟨false,3,1,4⟩ 0 1 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4780 : Chip ⟨false,3,1,4⟩ 0 1 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4778 : Chip ⟨false,3,1,4⟩ 0 1 1 2 [] :=
  chip_split (by decide +kernel) s4779 s4780

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4781 : Chip ⟨false,3,1,4⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4783 : Chip ⟨false,3,1,4⟩ 0 1 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4784 : Chip ⟨false,3,1,4⟩ 0 1 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4782 : Chip ⟨false,3,1,4⟩ 0 1 2 1 [] :=
  chip_split (by decide +kernel) s4783 s4784

theorem s4785 : Chip ⟨false,3,1,4⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4777 : Ticket.Board ⟨false,3,1,4⟩ 0 1 :=
  board_join (by decide +kernel) s4778 s4781 s4782 s4785

theorem s13239 : Column true 1 0 983 994 :=
  table_pass (by decide +kernel)

theorem s13220 : Column true 1 0 793 802 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12311 : Chip ⟨true,1,0,23⟩ 0 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12312 : Chip ⟨true,1,0,23⟩ 0 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12313 : Chip ⟨true,1,0,23⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12314 : Chip ⟨true,1,0,23⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12310 : Ticket.Board ⟨true,1,0,23⟩ 0 0 :=
  board_join (by decide +kernel) s12311 s12312 s12313 s12314

theorem s14542 : Column true 2 1 73 75 :=
  table_pass (by decide +kernel)

theorem s15819 : Column true 5 0 34 37 :=
  table_pass (by decide +kernel)

theorem s16757 : Column true 7 0 26 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3347 : Column false 1 0 745 754 :=
  table_pass (by decide +kernel)

theorem s12409 : Chip ⟨true,1,0,29⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12410 : Chip ⟨true,1,0,29⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12411 : Chip ⟨true,1,0,29⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12412 : Chip ⟨true,1,0,29⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12408 : Ticket.Board ⟨true,1,0,29⟩ 2 2 :=
  board_join (by decide +kernel) s12409 s12410 s12411 s12412

theorem s13050 : Column true 1 0 190 191 :=
  table_pass (by decide +kernel)

theorem s18773 : Column true 17 1 70 87 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17589 : Column true 9 4 22 23 :=
  table_pass (by decide +kernel)

theorem s17804 : Column true 10 3 125 145 :=
  table_pass (by decide +kernel)

theorem s16151 : Ticket.Board ⟨true,5,2,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19689 : Column true 35 13 35 46 :=
  table_pass (by decide +kernel)

theorem s17158 : Column true 7 3 129 138 :=
  table_pass (by decide +kernel)

theorem s2467 : Chip ⟨false,1,0,23⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s2468 : Chip ⟨false,1,0,23⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2469 : Chip ⟨false,1,0,23⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2470 : Chip ⟨false,1,0,23⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2466 : Ticket.Board ⟨false,1,0,23⟩ 2 1 :=
  board_join (by decide +kernel) s2467 s2468 s2469 s2470

theorem s15690 : Column true 4 1 227 245 :=
  table_pass (by decide +kernel)

theorem s13664 : Ticket.Board ⟨true,2,0,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s19071 : Column true 20 9 43 55 :=
  table_pass (by decide +kernel)

theorem s16779 : Column true 7 0 89 97 :=
  table_pass (by decide +kernel)

theorem s18017 : Column true 11 2 49 54 :=
  table_pass (by decide +kernel)

theorem s17465 : Column true 9 2 26 27 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14589 : Column true 2 1 235 241 :=
  table_pass (by decide +kernel)

theorem s16094 : Column true 5 1 183 190 :=
  table_pass (by decide +kernel)

theorem s15566 : Ticket.Board ⟨true,4,1,9⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15681 : Column true 4 1 129 139 :=
  table_pass (by decide +kernel)

theorem s19331 : Column true 25 3 25 32 :=
  table_pass (by decide +kernel)

theorem s18588 : Column true 15 1 42 46 :=
  table_pass (by decide +kernel)

theorem s18849 : Column true 17 7 27 30 :=
  table_pass (by decide +kernel)

theorem s18972 : Column true 19 3 25 28 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14695 : Column true 3 0 23 26 :=
  table_pass (by decide +kernel)

theorem s17672 : Column true 10 0 53 61 :=
  table_pass (by decide +kernel)

theorem s15456 : Column true 3 1 246 250 :=
  table_pass (by decide +kernel)

theorem s16331 : Column true 5 2 93 95 :=
  table_pass (by decide +kernel)

theorem s19367 : Column true 25 12 25 29 :=
  table_pass (by decide +kernel)

theorem s19283 : Column true 23 11 25 29 :=
  table_pass (by decide +kernel)

theorem s6488 : Column false 6 1 29 31 :=
  table_pass (by decide +kernel)

theorem s16336 : Column true 5 2 111 115 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17617 : Column true 9 4 85 89 :=
  table_pass (by decide +kernel)

theorem s16511 : Column true 6 1 161 169 :=
  table_pass (by decide +kernel)

theorem s19015 : Column true 19 7 38 44 :=
  table_pass (by decide +kernel)

theorem s18840 : Column true 17 6 39 46 :=
  table_pass (by decide +kernel)

theorem s9160 : Column false 22 7 51 69 :=
  table_pass (by decide +kernel)

theorem s17706 : Column true 10 1 31 35 :=
  table_pass (by decide +kernel)

theorem s18458 : Column true 14 0 43 53 :=
  table_pass (by decide +kernel)

theorem s8688 : Column false 16 3 65 83 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5886 : Chip ⟨false,5,1,6⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5887 : Chip ⟨false,5,1,6⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5888 : Chip ⟨false,5,1,6⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5889 : Chip ⟨false,5,1,6⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5885 : Ticket.Board ⟨false,5,1,6⟩ 2 1 :=
  board_join (by decide +kernel) s5886 s5887 s5888 s5889

theorem s5392 : Column false 3 1 69 70 :=
  table_pass (by decide +kernel)

theorem s5920 : Chip ⟨false,5,1,7⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5921 : Chip ⟨false,5,1,7⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5922 : Chip ⟨false,5,1,7⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5923 : Chip ⟨false,5,1,7⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5919 : Ticket.Board ⟨false,5,1,7⟩ 2 1 :=
  board_join (by decide +kernel) s5920 s5921 s5922 s5923

theorem s9347 : Column false 26 4 39 55 :=
  table_pass (by decide +kernel)

theorem s15577 : Ticket.Board ⟨true,4,1,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18297 : Column true 13 1 36 39 :=
  table_pass (by decide +kernel)

theorem s8829 : Column false 17 8 55 63 :=
  table_pass (by decide +kernel)

theorem s18571 : Column true 15 0 53 77 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18964 : Column true 19 2 30 35 :=
  table_pass (by decide +kernel)

theorem s19148 : Column true 21 9 43 59 :=
  table_pass (by decide +kernel)

theorem s16314 : Column true 5 2 55 57 :=
  table_pass (by decide +kernel)

theorem s14722 : Column true 3 0 278 299 :=
  table_pass (by decide +kernel)

theorem s9382 : Column false 27 2 27 35 :=
  table_pass (by decide +kernel)

theorem s8472 : Column false 14 3 47 55 :=
  table_pass (by decide +kernel)

theorem s9372 : Column false 26 12 43 59 :=
  table_pass (by decide +kernel)

theorem s4751 : Column false 3 0 205 223 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13116 : Column true 1 0 314 317 :=
  table_pass (by decide +kernel)

theorem s16879 : Column true 7 1 42 44 :=
  table_pass (by decide +kernel)

theorem s5479 : Column false 3 1 281 288 :=
  table_pass (by decide +kernel)

theorem s18067 : Column true 11 3 28 29 :=
  table_pass (by decide +kernel)

theorem s18612 : Column true 15 2 39 42 :=
  table_pass (by decide +kernel)

theorem s16383 : Column true 6 0 161 193 :=
  table_pass (by decide +kernel)

theorem s9342 : Column false 26 2 37 49 :=
  table_pass (by decide +kernel)

theorem s8380 : Column false 13 5 80 87 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4736 : Column false 3 0 38 43 :=
  table_pass (by decide +kernel)

theorem s9518 : Column false 30 11 30 39 :=
  table_pass (by decide +kernel)

theorem s8802 : Column false 17 6 47 53 :=
  table_pass (by decide +kernel)

theorem s6875 : Column false 7 1 30 32 :=
  table_pass (by decide +kernel)

theorem s9371 : Column false 26 12 35 43 :=
  table_pass (by decide +kernel)

theorem s12608 : Ticket.Board ⟨true,1,0,58⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9227 : Column false 23 8 30 34 :=
  table_pass (by decide +kernel)

theorem s8551 : Column false 15 1 44 48 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13692 : Ticket.Board ⟨true,2,0,29⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8045 : Column false 11 3 74 80 :=
  table_pass (by decide +kernel)

theorem s6493 : Column false 6 1 39 43 :=
  table_pass (by decide +kernel)

theorem s8274 : Column false 13 2 30 35 :=
  table_pass (by decide +kernel)

theorem s6516 : Column false 6 1 113 119 :=
  table_pass (by decide +kernel)

theorem s8164 : Column false 12 3 12 25 :=
  table_pass (by decide +kernel)

theorem s18012 : Column true 11 2 33 34 :=
  table_pass (by decide +kernel)

theorem s18219 : Column true 12 3 95 125 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6192 : Ticket.Board ⟨false,5,2,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s18791 : Column true 17 3 22 23 :=
  table_pass (by decide +kernel)

theorem s16320 : Column true 5 2 67 69 :=
  table_pass (by decide +kernel)

theorem s9042 : Column false 21 1 24 27 :=
  table_pass (by decide +kernel)

theorem s8195 : Column false 12 5 23 27 :=
  table_pass (by decide +kernel)

theorem s6534 : Ticket.Board ⟨false,6,2,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14417 : Ticket.Board ⟨true,2,1,31⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8452 : Column false 14 2 21 23 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16197 : Ticket.Board ⟨true,5,2,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s19401 : Column true 26 9 55 63 :=
  table_pass (by decide +kernel)

theorem s15932 : Ticket.Board ⟨true,5,1,12⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6389 : Ticket.Board ⟨false,6,1,7⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7993 : Column false 11 2 54 57 :=
  table_pass (by decide +kernel)

theorem s12651 : Ticket.Board ⟨true,1,0,65⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4761 : Column false 3 0 406 422 :=
  table_pass (by decide +kernel)

theorem s7052 : Ticket.Board ⟨false,7,3,8⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15421 : Column true 3 1 144 145 :=
  table_pass (by decide +kernel)

theorem s18808 : Column true 17 4 27 30 :=
  table_pass (by decide +kernel)

theorem s12689 : Ticket.Board ⟨true,1,0,71⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s14434 : Ticket.Board ⟨true,2,1,37⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7615 : Column false 9 4 35 37 :=
  table_pass (by decide +kernel)

theorem s8440 : Column false 14 1 25 27 :=
  table_pass (by decide +kernel)

theorem s12772 : Ticket.Board ⟨true,1,0,86⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16218 : Ticket.Board ⟨true,5,2,18⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7239 : Column false 8 1 45 49 :=
  table_pass (by decide +kernel)

theorem s5571 : Ticket.Board ⟨false,4,1,9⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13757 : Ticket.Board ⟨true,2,0,47⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7623 : Column false 9 4 46 47 :=
  table_pass (by decide +kernel)

theorem s8077 : Column false 11 4 42 43 :=
  table_pass (by decide +kernel)

theorem s2769 : Ticket.Board ⟨false,1,0,61⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5773 : Ticket.Board ⟨false,5,0,14⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17307 : Ticket.Board ⟨true,9,1,10⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7311 : Column false 8 3 53 55 :=
  table_pass (by decide +kernel)

theorem s16695 : Ticket.Board ⟨true,7,0,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13767 : Ticket.Board ⟨true,2,0,53⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5134 : Ticket.Board ⟨false,3,1,21⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s2800 : Ticket.Board ⟨false,1,0,67⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17547 : Ticket.Board ⟨true,9,4,14⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s19674 : Column true 34 17 47 54 :=
  table_pass (by decide +kernel)

theorem s16950 : Ticket.Board ⟨true,7,2,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16946 : Ticket.Board ⟨true,7,2,15⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16841 : Ticket.Board ⟨true,7,1,17⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5164 : Ticket.Board ⟨false,3,1,25⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12864 : Ticket.Board ⟨true,1,0,107⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15661 : Column true 4 1 49 51 :=
  table_pass (by decide +kernel)

theorem s7421 : Ticket.Board ⟨false,9,2,9⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s8931 : Column false 19 2 78 82 :=
  table_pass (by decide +kernel)

theorem s16673 : Ticket.Board ⟨true,6,3,7⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15793 : Ticket.Board ⟨true,5,0,23⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16705 : Ticket.Board ⟨true,7,0,11⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12927 : Ticket.Board ⟨true,1,0,119⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15927 : Ticket.Board ⟨true,5,1,8⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13835 : Ticket.Board ⟨true,2,0,71⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s4516 : Ticket.Board ⟨false,2,1,45⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15316 : Ticket.Board ⟨true,3,1,49⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17099 : Ticket.Board ⟨true,7,3,20⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2554 : Ticket.Board ⟨false,1,0,30⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17260 : Ticket.Board ⟨true,8,3,17⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2950 : Ticket.Board ⟨false,1,0,95⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9356 : Column false 26 7 55 61 :=
  table_pass (by decide +kernel)

theorem s17998 : Ticket.Board ⟨true,11,2,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17818 : Ticket.Board ⟨true,10,4,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s15921 : Ticket.Board ⟨true,5,1,8⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2588 : Ticket.Board ⟨false,1,0,33⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3050 : Ticket.Board ⟨false,1,0,118⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7553 : Ticket.Board ⟨false,9,4,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18154 : Ticket.Board ⟨true,11,5,16⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16736 : Ticket.Board ⟨true,7,0,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18190 : Ticket.Board ⟨true,12,1,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17183 : Ticket.Board ⟨true,8,1,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17989 : Column true 11 1 137 140 :=
  table_pass (by decide +kernel)

theorem s5995 : Ticket.Board ⟨false,5,1,22⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3125 : Ticket.Board ⟨false,1,0,134⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6436 : Ticket.Board ⟨false,6,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16524 : Ticket.Board ⟨true,6,2,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18052 : Ticket.Board ⟨true,11,3,17⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6187 : Ticket.Board ⟨false,5,2,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s16816 : Ticket.Board ⟨true,7,1,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3777 : Ticket.Board ⟨false,2,0,21⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7111 : Ticket.Board ⟨false,7,3,20⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15769 : Ticket.Board ⟨true,5,0,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s19744 : Column true 38 8 38 43 :=
  table_pass (by decide +kernel)

theorem s5318 : Ticket.Board ⟨false,3,1,46⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s19811 : Column true 41 14 41 43 :=
  table_pass (by decide +kernel)

theorem s6483 : Ticket.Board ⟨false,6,1,25⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s8017 : Ticket.Board ⟨false,11,3,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s18673 : Column true 15 5 104 105 :=
  table_pass (by decide +kernel)

theorem s6989 : Ticket.Board ⟨false,7,2,23⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8353 : Ticket.Board ⟨false,13,5,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18150 : Ticket.Board ⟨true,11,5,16⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6008 : Ticket.Board ⟨false,5,1,24⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7838 : Ticket.Board ⟨false,10,4,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13739 : Ticket.Board ⟨true,2,0,41⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6481 : Ticket.Board ⟨false,6,1,25⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2690 : Ticket.Board ⟨false,1,0,43⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17305 : Ticket.Board ⟨true,9,1,10⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6294 : Ticket.Board ⟨false,5,2,34⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8095 : Ticket.Board ⟨false,11,5,12⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6942 : Ticket.Board ⟨false,7,2,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12727 : Ticket.Board ⟨true,1,0,79⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s8397 : Ticket.Board ⟨false,13,6,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12548 : Ticket.Board ⟨true,1,0,42⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12921 : Ticket.Board ⟨true,1,0,118⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s15988 : Ticket.Board ⟨true,5,1,22⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5793 : Ticket.Board ⟨false,5,0,19⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3097 : Ticket.Board ⟨false,1,0,130⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3129 : Ticket.Board ⟨false,1,0,134⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4978 : Column false 3 1 7 8 :=
  table_pass (by decide +kernel)

theorem s6708 : Column false 7 0 7 10 :=
  table_pass (by decide +kernel)

theorem s8904 : Column false 18 9 18 90 :=
  table_pass (by decide +kernel)

theorem s9740 : Column false 40 4 40 39 :=
  table_pass (by decide +kernel)

theorem s9816 : Column false 43 16 43 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12563 : Column true 1 0 44 46 :=
  table_pass (by decide +kernel)

theorem s15090 : Column true 3 1 17 18 :=
  table_pass (by decide +kernel)

theorem s16823 : Column true 7 1 13 14 :=
  table_pass (by decide +kernel)

theorem s19049 : Column true 20 2 20 77 :=
  table_pass (by decide +kernel)

theorem s19782 : Column true 40 6 40 40 :=
  table_pass (by decide +kernel)

theorem s19858 : Column true 43 18 43 44 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
