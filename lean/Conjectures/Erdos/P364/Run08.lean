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
theorem s10060 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10061 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10059 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false,false,false] :=
  chip_split (by decide +kernel) s10060 s10061

theorem s10063 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10064 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10062 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false,false,false] :=
  chip_split (by decide +kernel) s10063 s10064

theorem s10058 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false,false] :=
  chip_split (by decide +kernel) s10059 s10062

theorem s10067 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10068 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10066 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,true,false,false] :=
  chip_split (by decide +kernel) s10067 s10068

theorem s10070 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10071 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10069 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,true,false,false] :=
  chip_split (by decide +kernel) s10070 s10071

theorem s10065 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false,false] :=
  chip_split (by decide +kernel) s10066 s10069

theorem s10057 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s10058 s10065

theorem s10075 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10076 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10074 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false,true,false] :=
  chip_split (by decide +kernel) s10075 s10076

theorem s10078 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10079 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10077 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false,true,false] :=
  chip_split (by decide +kernel) s10078 s10079

theorem s10073 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,true,false] :=
  chip_split (by decide +kernel) s10074 s10077

theorem s10082 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10083 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10081 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,true,true,false] :=
  chip_split (by decide +kernel) s10082 s10083

theorem s10084 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10080 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,true,false] :=
  chip_split (by decide +kernel) s10081 s10084

theorem s10072 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s10073 s10080

theorem s10056 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false] :=
  chip_split (by decide +kernel) s10057 s10072

theorem s10089 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10090 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10088 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false,false,true] :=
  chip_split (by decide +kernel) s10089 s10090

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10092 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10093 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10091 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false,false,true] :=
  chip_split (by decide +kernel) s10092 s10093

theorem s10087 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false,true] :=
  chip_split (by decide +kernel) s10088 s10091

theorem s10096 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10097 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10095 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,true,false,true] :=
  chip_split (by decide +kernel) s10096 s10097

theorem s10098 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10094 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,false,true] :=
  chip_split (by decide +kernel) s10095 s10098

theorem s10086 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s10087 s10094

theorem s10099 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s10085 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [true] :=
  chip_split (by decide +kernel) s10086 s10099

theorem s10055 : Chip ⟨true,1,0,1⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s10056 s10085

theorem s10105 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10106 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10104 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false,false,false] :=
  chip_split (by decide +kernel) s10105 s10106

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10108 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10109 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,true,false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10107 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false,false,false] :=
  chip_split (by decide +kernel) s10108 s10109

theorem s10103 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false,false] :=
  chip_split (by decide +kernel) s10104 s10107

theorem s10112 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10113 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10111 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,true,false,false] :=
  chip_split (by decide +kernel) s10112 s10113

theorem s10115 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,true,true,false,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10116 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,true,true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s10114 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,true,false,false] :=
  chip_split (by decide +kernel) s10115 s10116

theorem s10110 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false,false] :=
  chip_split (by decide +kernel) s10111 s10114

theorem s10102 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s10103 s10110

theorem s10120 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10121 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10119 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false,true,false] :=
  chip_split (by decide +kernel) s10120 s10121

theorem s10123 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,true,false,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10124 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,true,false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10122 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false,true,false] :=
  chip_split (by decide +kernel) s10123 s10124

theorem s10118 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,true,false] :=
  chip_split (by decide +kernel) s10119 s10122

theorem s10127 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10128 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10126 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,true,true,false] :=
  chip_split (by decide +kernel) s10127 s10128

theorem s10129 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s10125 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,true,false] :=
  chip_split (by decide +kernel) s10126 s10129

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10117 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s10118 s10125

theorem s10101 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false] :=
  chip_split (by decide +kernel) s10102 s10117

theorem s10134 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10135 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10133 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false,false,true] :=
  chip_split (by decide +kernel) s10134 s10135

theorem s10137 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10138 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,true,false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10136 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false,false,true] :=
  chip_split (by decide +kernel) s10137 s10138

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10132 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false,true] :=
  chip_split (by decide +kernel) s10133 s10136

theorem s10141 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10142 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10140 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,true,false,true] :=
  chip_split (by decide +kernel) s10141 s10142

theorem s10143 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s10139 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,false,true] :=
  chip_split (by decide +kernel) s10140 s10143

theorem s10131 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s10132 s10139

theorem s10144 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s10130 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [true] :=
  chip_split (by decide +kernel) s10131 s10144

theorem s10100 : Chip ⟨true,1,0,1⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s10101 s10130

theorem s10145 : Chip ⟨true,1,0,1⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s10146 : Chip ⟨true,1,0,1⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s10054 : Ticket.Board ⟨true,1,0,1⟩ 0 2 :=
  board_join (by decide +kernel) s10055 s10100 s10145 s10146

theorem s4788 : Chip ⟨false,3,1,4⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4789 : Chip ⟨false,3,1,4⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s4787 : Chip ⟨false,3,1,4⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s4788 s4789

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4790 : Chip ⟨false,3,1,4⟩ 0 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4792 : Chip ⟨false,3,1,4⟩ 0 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4793 : Chip ⟨false,3,1,4⟩ 0 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4791 : Chip ⟨false,3,1,4⟩ 0 2 2 1 [] :=
  chip_split (by decide +kernel) s4792 s4793

theorem s4794 : Chip ⟨false,3,1,4⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4786 : Ticket.Board ⟨false,3,1,4⟩ 0 2 :=
  board_join (by decide +kernel) s4787 s4790 s4791 s4794

theorem s3407 : Column false 1 0 1463 1479 :=
  table_pass (by decide +kernel)

theorem s3410 : Column false 1 0 1507 1522 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13216 : Column true 1 0 761 769 :=
  table_pass (by decide +kernel)

theorem s13496 : Chip ⟨true,2,0,7⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s13497 : Chip ⟨true,2,0,7⟩ 1 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13498 : Chip ⟨true,2,0,7⟩ 1 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s13499 : Chip ⟨true,2,0,7⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s13495 : Ticket.Board ⟨true,2,0,7⟩ 1 2 :=
  board_join (by decide +kernel) s13496 s13497 s13498 s13499

theorem s1831 : Chip ⟨false,1,0,6⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1833 : Chip ⟨false,1,0,6⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1834 : Chip ⟨false,1,0,6⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1832 : Chip ⟨false,1,0,6⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s1833 s1834

theorem s1836 : Chip ⟨false,1,0,6⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s1837 : Chip ⟨false,1,0,6⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s1835 : Chip ⟨false,1,0,6⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s1836 s1837

theorem s1838 : Chip ⟨false,1,0,6⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1830 : Ticket.Board ⟨false,1,0,6⟩ 2 2 :=
  board_join (by decide +kernel) s1831 s1832 s1835 s1838

theorem s16756 : Column true 7 0 23 26 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16986 : Column true 7 2 22 26 :=
  table_pass (by decide +kernel)

theorem s12399 : Chip ⟨true,1,0,29⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12400 : Chip ⟨true,1,0,29⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12401 : Chip ⟨true,1,0,29⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12402 : Chip ⟨true,1,0,29⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12398 : Ticket.Board ⟨true,1,0,29⟩ 2 0 :=
  board_join (by decide +kernel) s12399 s12400 s12401 s12402

theorem s17026 : Column true 7 2 193 209 :=
  table_pass (by decide +kernel)

theorem s19686 : Column true 35 11 35 48 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17987 : Column true 11 1 112 125 :=
  table_pass (by decide +kernel)

theorem s19054 : Column true 20 3 59 78 :=
  table_pass (by decide +kernel)

theorem s16153 : Ticket.Board ⟨true,5,2,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16906 : Column true 7 1 161 174 :=
  table_pass (by decide +kernel)

theorem s16785 : Column true 7 0 139 149 :=
  table_pass (by decide +kernel)

theorem s18173 : Column true 11 5 65 72 :=
  table_pass (by decide +kernel)

theorem s17337 : Column true 9 1 22 23 :=
  table_pass (by decide +kernel)

theorem s17622 : Column true 9 4 111 118 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17376 : Column true 9 1 155 167 :=
  table_pass (by decide +kernel)

theorem s13101 : Column true 1 0 283 286 :=
  table_pass (by decide +kernel)

theorem s19209 : Column true 22 10 39 49 :=
  table_pass (by decide +kernel)

theorem s19098 : Column true 21 3 21 43 :=
  table_pass (by decide +kernel)

theorem s17159 : Column true 7 3 138 148 :=
  table_pass (by decide +kernel)

theorem s18755 : Column true 17 0 30 37 :=
  table_pass (by decide +kernel)

theorem s12498 : Ticket.Board ⟨true,1,0,35⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18947 : Column true 19 0 39 47 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18625 : Column true 15 3 38 58 :=
  table_pass (by decide +kernel)

theorem s3324 : Column false 1 0 583 589 :=
  table_pass (by decide +kernel)

theorem s18721 : Column true 16 3 25 31 :=
  table_pass (by decide +kernel)

theorem s18258 : Column true 12 5 57 63 :=
  table_pass (by decide +kernel)

theorem s19325 : Column true 25 1 50 62 :=
  table_pass (by decide +kernel)

theorem s18850 : Column true 17 7 30 35 :=
  table_pass (by decide +kernel)

theorem s19683 : Column true 35 8 35 46 :=
  table_pass (by decide +kernel)

theorem s16898 : Column true 7 1 101 105 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18983 : Column true 19 4 29 33 :=
  table_pass (by decide +kernel)

theorem s19245 : Column true 23 5 30 36 :=
  table_pass (by decide +kernel)

theorem s5384 : Column false 3 1 58 60 :=
  table_pass (by decide +kernel)

theorem s13076 : Column true 1 0 229 230 :=
  table_pass (by decide +kernel)

theorem s19306 : Column true 24 7 29 35 :=
  table_pass (by decide +kernel)

theorem s19037 : Column true 19 9 33 38 :=
  table_pass (by decide +kernel)

theorem s15433 : Column true 3 1 166 169 :=
  table_pass (by decide +kernel)

theorem s9633 : Column false 34 16 34 53 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7759 : Column false 10 2 21 23 :=
  table_pass (by decide +kernel)

theorem s3223 : Column false 1 0 258 262 :=
  table_pass (by decide +kernel)

theorem s16376 : Column true 6 0 23 31 :=
  table_pass (by decide +kernel)

theorem s3282 : Column false 1 0 399 403 :=
  table_pass (by decide +kernel)

theorem s5891 : Chip ⟨false,5,1,6⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5892 : Chip ⟨false,5,1,6⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5893 : Chip ⟨false,5,1,6⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5894 : Chip ⟨false,5,1,6⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5890 : Ticket.Board ⟨false,5,1,6⟩ 2 2 :=
  board_join (by decide +kernel) s5891 s5892 s5893 s5894

theorem s6641 : Column false 6 2 35 37 :=
  table_pass (by decide +kernel)

theorem s19607 : Column true 32 3 32 49 :=
  table_pass (by decide +kernel)

theorem s9644 : Column false 35 9 35 47 :=
  table_pass (by decide +kernel)

theorem s17148 : Column true 7 3 74 77 :=
  table_pass (by decide +kernel)

theorem s9243 : Column false 23 10 46 57 :=
  table_pass (by decide +kernel)

theorem s19575 : Column true 31 3 41 50 :=
  table_pass (by decide +kernel)

theorem s6379 : Column false 6 0 37 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7998 : Column false 11 2 81 91 :=
  table_pass (by decide +kernel)

theorem s3988 : Column false 2 0 157 161 :=
  table_pass (by decide +kernel)

theorem s19139 : Column true 21 8 29 31 :=
  table_pass (by decide +kernel)

theorem s8928 : Column false 19 2 45 53 :=
  table_pass (by decide +kernel)

theorem s9558 : Column false 31 13 38 48 :=
  table_pass (by decide +kernel)

theorem s17283 : Column true 8 3 49 53 :=
  table_pass (by decide +kernel)

theorem s18454 : Column true 14 0 23 29 :=
  table_pass (by decide +kernel)

theorem s9670 : Column false 36 13 36 48 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6783 : Column false 7 0 85 93 :=
  table_pass (by decide +kernel)

theorem s15390 : Column true 3 1 98 100 :=
  table_pass (by decide +kernel)

theorem s15673 : Column true 4 1 83 87 :=
  table_pass (by decide +kernel)

theorem s8718 : Column false 17 0 35 41 :=
  table_pass (by decide +kernel)

theorem s19755 : Column true 38 19 38 50 :=
  table_pass (by decide +kernel)

theorem s8874 : Column false 18 5 47 55 :=
  table_pass (by decide +kernel)

theorem s9217 : Column false 23 6 38 46 :=
  table_pass (by decide +kernel)

theorem s9516 : Column false 30 10 30 41 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14698 : Column true 3 0 31 34 :=
  table_pass (by decide +kernel)

theorem s5047 : Ticket.Board ⟨false,3,1,10⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s6492 : Column false 6 1 37 39 :=
  table_pass (by decide +kernel)

theorem s8436 : Column false 14 1 14 17 :=
  table_pass (by decide +kernel)

theorem s17285 : Column true 8 3 55 59 :=
  table_pass (by decide +kernel)

theorem s7677 : Column false 10 0 41 47 :=
  table_pass (by decide +kernel)

theorem s4434 : Ticket.Board ⟨false,2,1,19⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2637 : Ticket.Board ⟨false,1,0,37⟩ 0 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13690 : Ticket.Board ⟨true,2,0,29⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9062 : Column false 21 3 43 62 :=
  table_pass (by decide +kernel)

theorem s5050 : Ticket.Board ⟨false,3,1,10⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9569 : Column false 32 3 32 49 :=
  table_pass (by decide +kernel)

theorem s19754 : Column true 38 18 38 49 :=
  table_pass (by decide +kernel)

theorem s6099 : Column false 5 1 140 147 :=
  table_pass (by decide +kernel)

theorem s17251 : Column true 8 3 14 17 :=
  table_pass (by decide +kernel)

theorem s8125 : Column false 11 5 46 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4741 : Column false 3 0 67 73 :=
  table_pass (by decide +kernel)

theorem s9065 : Column false 21 4 23 26 :=
  table_pass (by decide +kernel)

theorem s18727 : Column true 16 3 87 97 :=
  table_pass (by decide +kernel)

theorem s9026 : Column false 20 7 31 37 :=
  table_pass (by decide +kernel)

theorem s9143 : Column false 22 4 22 35 :=
  table_pass (by decide +kernel)

theorem s18252 : Column true 12 5 35 37 :=
  table_pass (by decide +kernel)

theorem s14416 : Ticket.Board ⟨true,2,1,31⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7614 : Column false 9 4 34 35 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16196 : Ticket.Board ⟨true,5,2,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s9043 : Column false 21 1 27 30 :=
  table_pass (by decide +kernel)

theorem s15933 : Ticket.Board ⟨true,5,1,12⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s18933 : Column true 18 8 29 31 :=
  table_pass (by decide +kernel)

theorem s19169 : Column true 22 1 63 70 :=
  table_pass (by decide +kernel)

theorem s12649 : Ticket.Board ⟨true,1,0,65⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s12248 : Ticket.Board ⟨true,1,0,21⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18932 : Column true 18 8 27 29 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4664 : Ticket.Board ⟨false,3,0,5⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15744 : Ticket.Board ⟨true,5,0,14⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s8783 : Column false 17 5 24 27 :=
  table_pass (by decide +kernel)

theorem s17171 : Ticket.Board ⟨true,8,1,9⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s13734 : Ticket.Board ⟨true,2,0,41⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s16806 : Ticket.Board ⟨true,7,1,9⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16427 : Ticket.Board ⟨true,6,1,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15180 : Ticket.Board ⟨true,3,1,29⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19753 : Column true 38 17 38 49 :=
  table_pass (by decide +kernel)

theorem s19405 : Column true 26 10 57 63 :=
  table_pass (by decide +kernel)

theorem s19375 : Column true 26 0 55 60 :=
  table_pass (by decide +kernel)

theorem s12751 : Ticket.Board ⟨true,1,0,83⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7160 : Column false 7 3 61 64 :=
  table_pass (by decide +kernel)

theorem s9678 : Column false 37 2 37 42 :=
  table_pass (by decide +kernel)

theorem s8111 : Column false 11 5 14 16 :=
  table_pass (by decide +kernel)

theorem s6400 : Ticket.Board ⟨false,6,1,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9185 : Column false 23 0 61 67 :=
  table_pass (by decide +kernel)

theorem s5436 : Column false 3 1 134 136 :=
  table_pass (by decide +kernel)

theorem s8571 : Column false 15 2 29 30 :=
  table_pass (by decide +kernel)

theorem s4676 : Ticket.Board ⟨false,3,0,7⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s15755 : Ticket.Board ⟨true,5,0,17⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17554 : Ticket.Board ⟨true,9,4,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17543 : Ticket.Board ⟨true,9,4,13⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5162 : Ticket.Board ⟨false,3,1,24⟩ 2 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12453 : Ticket.Board ⟨true,1,0,33⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s17078 : Ticket.Board ⟨true,7,3,16⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s7070 : Ticket.Board ⟨false,7,3,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17297 : Column true 8 3 187 194 :=
  table_pass (by decide +kernel)

theorem s12881 : Ticket.Board ⟨true,1,0,109⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7432 : Ticket.Board ⟨false,9,2,10⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2857 : Ticket.Board ⟨false,1,0,79⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s19690 : Column true 35 13 46 49 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3211 : Column false 1 0 231 233 :=
  table_pass (by decide +kernel)

theorem s7549 : Ticket.Board ⟨false,9,4,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s15256 : Ticket.Board ⟨true,3,1,40⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s15238 : Ticket.Board ⟨true,3,1,38⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15798 : Ticket.Board ⟨true,5,0,26⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7086 : Ticket.Board ⟨false,7,3,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17191 : Ticket.Board ⟨true,8,1,15⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17435 : Ticket.Board ⟨true,9,2,15⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3721 : Ticket.Board ⟨false,2,0,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6255 : Ticket.Board ⟨false,5,2,22⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5726 : Ticket.Board ⟨false,5,0,6⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s19742 : Column true 38 6 38 42 :=
  table_pass (by decide +kernel)

theorem s3887 : Ticket.Board ⟨false,2,0,55⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16724 : Ticket.Board ⟨true,7,0,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s2971 : Ticket.Board ⟨false,1,0,101⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s2587 : Ticket.Board ⟨false,1,0,33⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7097 : Ticket.Board ⟨false,7,3,16⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5249 : Ticket.Board ⟨false,3,1,37⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s16154 : Ticket.Board ⟨true,5,2,7⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6972 : Ticket.Board ⟨false,7,2,18⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7199 : Ticket.Board ⟨false,8,1,13⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7451 : Ticket.Board ⟨false,9,2,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6462 : Ticket.Board ⟨false,6,1,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s12124 : Ticket.Board ⟨true,1,0,15⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3131 : Ticket.Board ⟨false,1,0,134⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s5938 : Ticket.Board ⟨false,5,1,8⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2657 : Ticket.Board ⟨false,1,0,39⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7217 : Ticket.Board ⟨false,8,1,15⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s3936 : Ticket.Board ⟨false,2,0,71⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s9703 : Column false 38 7 38 42 :=
  table_pass (by decide +kernel)

theorem s3150 : Ticket.Board ⟨false,1,0,146⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s18551 : Ticket.Board ⟨true,14,7,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5606 : Ticket.Board ⟨false,4,1,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s7972 : Ticket.Board ⟨false,11,2,13⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16447 : Ticket.Board ⟨true,6,1,17⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6043 : Ticket.Board ⟨false,5,1,30⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3740 : Ticket.Board ⟨false,2,0,17⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6458 : Ticket.Board ⟨false,6,1,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17326 : Ticket.Board ⟨true,9,1,15⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s14424 : Ticket.Board ⟨true,2,1,33⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19698 : Column true 36 1 36 43 :=
  table_pass (by decide +kernel)

theorem s6049 : Ticket.Board ⟨false,5,1,31⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6610 : Ticket.Board ⟨false,6,2,25⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s9698 : Column false 38 2 38 41 :=
  table_pass (by decide +kernel)

theorem s18422 : Ticket.Board ⟨true,13,6,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2671 : Ticket.Board ⟨false,1,0,41⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5355 : Ticket.Board ⟨false,3,1,52⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s7741 : Ticket.Board ⟨false,10,2,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s7920 : Ticket.Board ⟨false,11,1,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13782 : Ticket.Board ⟨true,2,0,55⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18138 : Ticket.Board ⟨true,11,5,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s15605 : Ticket.Board ⟨true,4,1,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s4475 : Ticket.Board ⟨false,2,1,33⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s15617 : Ticket.Board ⟨true,4,1,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12868 : Ticket.Board ⟨true,1,0,107⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s4709 : Ticket.Board ⟨false,3,0,13⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2945 : Ticket.Board ⟨false,1,0,95⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3033 : Ticket.Board ⟨false,1,0,113⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s3939 : Ticket.Board ⟨false,2,0,71⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3880 : Column false 2 0 54 55 :=
  table_pass (by decide +kernel)

theorem s6036 : Column false 5 1 29 30 :=
  table_pass (by decide +kernel)

theorem s7736 : Column false 10 2 12 15 :=
  table_pass (by decide +kernel)

theorem s9576 : Column false 32 10 32 52 :=
  table_pass (by decide +kernel)

theorem s9786 : Column false 42 8 42 39 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s9854 : Column false 45 9 45 36 :=
  table_pass (by decide +kernel)

theorem s13854 : Column true 2 0 74 77 :=
  table_pass (by decide +kernel)

theorem s16237 : Column true 5 2 20 21 :=
  table_pass (by decide +kernel)

theorem s17828 : Column true 10 4 16 17 :=
  table_pass (by decide +kernel)

theorem s19619 : Column true 32 14 32 55 :=
  table_pass (by decide +kernel)

theorem s19828 : Column true 42 10 42 39 :=
  table_pass (by decide +kernel)

theorem s19896 : Column true 45 11 45 37 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
