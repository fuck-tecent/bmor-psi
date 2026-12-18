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
theorem s14163 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14164 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14162 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s14163 s14164

theorem s14166 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14167 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14165 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s14166 s14167

theorem s14161 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [false] :=
  chip_split (by decide +kernel) s14162 s14165

theorem s14170 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14171 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14169 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s14170 s14171

theorem s14172 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s14168 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [true] :=
  chip_split (by decide +kernel) s14169 s14172

theorem s14160 : Chip ⟨true,2,1,3⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s14161 s14168

theorem s14176 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14177 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s14175 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [false,false] :=
  chip_split (by decide +kernel) s14176 s14177

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14179 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14180 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s14178 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [true,false] :=
  chip_split (by decide +kernel) s14179 s14180

theorem s14174 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [false] :=
  chip_split (by decide +kernel) s14175 s14178

theorem s14183 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14184 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s14182 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [false,true] :=
  chip_split (by decide +kernel) s14183 s14184

theorem s14185 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14181 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [true] :=
  chip_split (by decide +kernel) s14182 s14185

theorem s14173 : Chip ⟨true,2,1,3⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s14174 s14181

theorem s14186 : Chip ⟨true,2,1,3⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s14187 : Chip ⟨true,2,1,3⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14159 : Ticket.Board ⟨true,2,1,3⟩ 2 2 :=
  board_join (by decide +kernel) s14160 s14173 s14186 s14187

theorem s1768 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1769 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1767 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [false,false] :=
  chip_split (by decide +kernel) s1768 s1769

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1771 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1772 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [true,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1770 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [true,false] :=
  chip_split (by decide +kernel) s1771 s1772

theorem s1766 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [false] :=
  chip_split (by decide +kernel) s1767 s1770

theorem s1775 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1776 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1774 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [false,true] :=
  chip_split (by decide +kernel) s1775 s1776

theorem s1777 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1773 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [true] :=
  chip_split (by decide +kernel) s1774 s1777

theorem s1765 : Chip ⟨false,1,0,5⟩ 2 2 1 2 [] :=
  chip_split (by decide +kernel) s1766 s1773

theorem s1778 : Chip ⟨false,1,0,5⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s1782 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [false,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1783 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [true,false,false] :=
  chip_cruise (by decide +kernel)

theorem s1781 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [false,false] :=
  chip_split (by decide +kernel) s1782 s1783

theorem s1785 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [false,true,false] :=
  chip_cruise (by decide +kernel)

theorem s1786 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [true,true,false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1784 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [true,false] :=
  chip_split (by decide +kernel) s1785 s1786

theorem s1780 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [false] :=
  chip_split (by decide +kernel) s1781 s1784

theorem s1789 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [false,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1790 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [true,false,true] :=
  chip_cruise (by decide +kernel)

theorem s1788 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [false,true] :=
  chip_split (by decide +kernel) s1789 s1790

theorem s1791 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1787 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [true] :=
  chip_split (by decide +kernel) s1788 s1791

theorem s1779 : Chip ⟨false,1,0,5⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s1780 s1787

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1792 : Chip ⟨false,1,0,5⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1764 : Ticket.Board ⟨false,1,0,5⟩ 2 2 :=
  board_join (by decide +kernel) s1765 s1778 s1779 s1792

theorem s1475 : Chip ⟨false,1,0,3⟩ 1 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s1478 : Chip ⟨false,1,0,3⟩ 1 2 1 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1479 : Chip ⟨false,1,0,3⟩ 1 2 1 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1477 : Chip ⟨false,1,0,3⟩ 1 2 1 1 [false] :=
  chip_split (by decide +kernel) s1478 s1479

theorem s1481 : Chip ⟨false,1,0,3⟩ 1 2 1 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1482 : Chip ⟨false,1,0,3⟩ 1 2 1 1 [true,true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1480 : Chip ⟨false,1,0,3⟩ 1 2 1 1 [true] :=
  chip_split (by decide +kernel) s1481 s1482

theorem s1476 : Chip ⟨false,1,0,3⟩ 1 2 1 1 [] :=
  chip_split (by decide +kernel) s1477 s1480

theorem s1485 : Chip ⟨false,1,0,3⟩ 1 2 2 1 [false,false] :=
  chip_cruise (by decide +kernel)

theorem s1486 : Chip ⟨false,1,0,3⟩ 1 2 2 1 [true,false] :=
  chip_cruise (by decide +kernel)

theorem s1484 : Chip ⟨false,1,0,3⟩ 1 2 2 1 [false] :=
  chip_split (by decide +kernel) s1485 s1486

theorem s1488 : Chip ⟨false,1,0,3⟩ 1 2 2 1 [false,true] :=
  chip_cruise (by decide +kernel)

theorem s1489 : Chip ⟨false,1,0,3⟩ 1 2 2 1 [true,true] :=
  chip_cruise (by decide +kernel)

theorem s1487 : Chip ⟨false,1,0,3⟩ 1 2 2 1 [true] :=
  chip_split (by decide +kernel) s1488 s1489

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s1483 : Chip ⟨false,1,0,3⟩ 1 2 2 1 [] :=
  chip_split (by decide +kernel) s1484 s1487

theorem s1490 : Chip ⟨false,1,0,3⟩ 1 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s1474 : Ticket.Board ⟨false,1,0,3⟩ 1 2 :=
  board_join (by decide +kernel) s1475 s1476 s1483 s1490

theorem s11964 : Chip ⟨true,1,0,11⟩ 0 2 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s11965 : Chip ⟨true,1,0,11⟩ 0 2 1 2 [true] :=
  chip_cruise (by decide +kernel)

theorem s11963 : Chip ⟨true,1,0,11⟩ 0 2 1 2 [] :=
  chip_split (by decide +kernel) s11964 s11965

theorem s11967 : Chip ⟨true,1,0,11⟩ 0 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s11968 : Chip ⟨true,1,0,11⟩ 0 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s11966 : Chip ⟨true,1,0,11⟩ 0 2 1 1 [] :=
  chip_split (by decide +kernel) s11967 s11968

theorem s11969 : Chip ⟨true,1,0,11⟩ 0 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s11970 : Chip ⟨true,1,0,11⟩ 0 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s11962 : Ticket.Board ⟨true,1,0,11⟩ 0 2 :=
  board_join (by decide +kernel) s11963 s11966 s11969 s11970

theorem s14936 : Chip ⟨true,3,1,6⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s14938 : Chip ⟨true,3,1,6⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14939 : Chip ⟨true,3,1,6⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14937 : Chip ⟨true,3,1,6⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s14938 s14939

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s14941 : Chip ⟨true,3,1,6⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s14942 : Chip ⟨true,3,1,6⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s14940 : Chip ⟨true,3,1,6⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s14941 s14942

theorem s14943 : Chip ⟨true,3,1,6⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s14935 : Ticket.Board ⟨true,3,1,6⟩ 2 2 :=
  board_join (by decide +kernel) s14936 s14937 s14940 s14943

theorem s13270 : Column true 1 0 1403 1417 :=
  table_pass (by decide +kernel)

theorem s12301 : Chip ⟨true,1,0,22⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12303 : Chip ⟨true,1,0,22⟩ 2 2 1 1 [false] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s12304 : Chip ⟨true,1,0,22⟩ 2 2 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12302 : Chip ⟨true,1,0,22⟩ 2 2 1 1 [] :=
  chip_split (by decide +kernel) s12303 s12304

theorem s12306 : Chip ⟨true,1,0,22⟩ 2 2 2 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s12307 : Chip ⟨true,1,0,22⟩ 2 2 2 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s12305 : Chip ⟨true,1,0,22⟩ 2 2 2 1 [] :=
  chip_split (by decide +kernel) s12306 s12307

theorem s12308 : Chip ⟨true,1,0,22⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12300 : Ticket.Board ⟨true,1,0,22⟩ 2 2 :=
  board_join (by decide +kernel) s12301 s12302 s12305 s12308

theorem s4041 : Column false 2 0 647 667 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13219 : Column true 1 0 785 793 :=
  table_pass (by decide +kernel)

theorem s12334 : Chip ⟨true,1,0,23⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s12335 : Chip ⟨true,1,0,23⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12336 : Chip ⟨true,1,0,23⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s12337 : Chip ⟨true,1,0,23⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s12333 : Ticket.Board ⟨true,1,0,23⟩ 2 1 :=
  board_join (by decide +kernel) s12334 s12335 s12336 s12337

theorem s4312 : Chip ⟨false,2,1,9⟩ 0 0 1 2 [false] :=
  chip_cruise (by decide +kernel)

theorem s4313 : Chip ⟨false,2,1,9⟩ 0 0 1 2 [true] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4311 : Chip ⟨false,2,1,9⟩ 0 0 1 2 [] :=
  chip_split (by decide +kernel) s4312 s4313

theorem s4315 : Chip ⟨false,2,1,9⟩ 0 0 1 1 [false] :=
  chip_cruise (by decide +kernel)

theorem s4316 : Chip ⟨false,2,1,9⟩ 0 0 1 1 [true] :=
  chip_cruise (by decide +kernel)

theorem s4314 : Chip ⟨false,2,1,9⟩ 0 0 1 1 [] :=
  chip_split (by decide +kernel) s4315 s4316

theorem s4317 : Chip ⟨false,2,1,9⟩ 0 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s4318 : Chip ⟨false,2,1,9⟩ 0 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s4310 : Ticket.Board ⟨false,2,1,9⟩ 0 0 :=
  board_join (by decide +kernel) s4311 s4314 s4317 s4318

theorem s13165 : Column true 1 0 461 466 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16050 : Column true 5 1 39 40 :=
  table_pass (by decide +kernel)

theorem s3329 : Column false 1 0 614 622 :=
  table_pass (by decide +kernel)

theorem s3338 : Column false 1 0 674 682 :=
  table_pass (by decide +kernel)

theorem s15038 : Chip ⟨true,3,1,10⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s15039 : Chip ⟨true,3,1,10⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15040 : Chip ⟨true,3,1,10⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s15041 : Chip ⟨true,3,1,10⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s15037 : Ticket.Board ⟨true,3,1,10⟩ 2 1 :=
  board_join (by decide +kernel) s15038 s15039 s15040 s15041

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13923 : Column true 2 0 265 271 :=
  table_pass (by decide +kernel)

theorem s17988 : Column true 11 1 125 137 :=
  table_pass (by decide +kernel)

theorem s16163 : Chip ⟨true,5,2,7⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s16164 : Chip ⟨true,5,2,7⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16165 : Chip ⟨true,5,2,7⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s16166 : Chip ⟨true,5,2,7⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s16162 : Ticket.Board ⟨true,5,2,7⟩ 2 1 :=
  board_join (by decide +kernel) s16163 s16164 s16165 s16166

theorem s19354 : Column true 25 8 46 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18652 : Column true 15 4 87 97 :=
  table_pass (by decide +kernel)

theorem s19110 : Column true 21 4 63 74 :=
  table_pass (by decide +kernel)

theorem s3703 : Chip ⟨false,2,0,13⟩ 2 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3704 : Chip ⟨false,2,0,13⟩ 2 1 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3705 : Chip ⟨false,2,0,13⟩ 2 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3706 : Chip ⟨false,2,0,13⟩ 2 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3702 : Ticket.Board ⟨false,2,0,13⟩ 2 1 :=
  board_join (by decide +kernel) s3703 s3704 s3705 s3706

theorem s17801 : Column true 10 3 79 93 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6158 : Chip ⟨false,5,2,6⟩ 2 2 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s6159 : Chip ⟨false,5,2,6⟩ 2 2 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s6160 : Chip ⟨false,5,2,6⟩ 2 2 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s6161 : Chip ⟨false,5,2,6⟩ 2 2 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s6157 : Ticket.Board ⟨false,5,2,6⟩ 2 2 :=
  board_join (by decide +kernel) s6158 s6159 s6160 s6161

theorem s16526 : Ticket.Board ⟨true,6,2,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s13052 : Column true 1 0 193 194 :=
  table_pass (by decide +kernel)

theorem s3339 : Column false 1 0 682 689 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4004 : Column false 2 0 219 227 :=
  table_pass (by decide +kernel)

theorem s19396 : Column true 26 8 26 37 :=
  table_pass (by decide +kernel)

theorem s18616 : Column true 15 2 57 62 :=
  table_pass (by decide +kernel)

theorem s18565 : Column true 14 7 51 61 :=
  table_pass (by decide +kernel)

theorem s19264 : Column true 23 8 34 45 :=
  table_pass (by decide +kernel)

theorem s16513 : Column true 6 1 181 191 :=
  table_pass (by decide +kernel)

theorem s14718 : Column true 3 0 199 217 :=
  table_pass (by decide +kernel)

theorem s19456 : Column true 27 11 37 42 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15426 : Column true 3 1 150 153 :=
  table_pass (by decide +kernel)

theorem s18400 : Column true 13 5 43 48 :=
  table_pass (by decide +kernel)

theorem s19158 : Column true 21 10 46 53 :=
  table_pass (by decide +kernel)

theorem s7183 : Column false 7 3 200 213 :=
  table_pass (by decide +kernel)

theorem s18982 : Column true 19 4 26 29 :=
  table_pass (by decide +kernel)

theorem s17468 : Column true 9 2 30 33 :=
  table_pass (by decide +kernel)

theorem s8113 : Column false 11 5 18 20 :=
  table_pass (by decide +kernel)

theorem s18724 : Column true 16 3 43 55 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3309 : Column false 1 0 509 514 :=
  table_pass (by decide +kernel)

theorem s8141 : Column false 12 1 15 17 :=
  table_pass (by decide +kernel)

theorem s3218 : Column false 1 0 247 251 :=
  table_pass (by decide +kernel)

theorem s9251 : Column false 23 11 58 70 :=
  table_pass (by decide +kernel)

theorem s18646 : Column true 15 4 50 54 :=
  table_pass (by decide +kernel)

theorem s15382 : Column true 3 1 86 88 :=
  table_pass (by decide +kernel)

theorem s19025 : Column true 19 8 33 38 :=
  table_pass (by decide +kernel)

theorem s2532 : Chip ⟨false,1,0,29⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2533 : Chip ⟨false,1,0,29⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2534 : Chip ⟨false,1,0,29⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s2535 : Chip ⟨false,1,0,29⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s2531 : Ticket.Board ⟨false,1,0,29⟩ 2 0 :=
  board_join (by decide +kernel) s2532 s2533 s2534 s2535

theorem s9652 : Column false 35 15 35 51 :=
  table_pass (by decide +kernel)

theorem s5054 : Chip ⟨false,3,1,10⟩ 2 0 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s5055 : Chip ⟨false,3,1,10⟩ 2 0 1 1 [] :=
  chip_cruise (by decide +kernel)

theorem s5056 : Chip ⟨false,3,1,10⟩ 2 0 2 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5057 : Chip ⟨false,3,1,10⟩ 2 0 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s5053 : Ticket.Board ⟨false,3,1,10⟩ 2 0 :=
  board_join (by decide +kernel) s5054 s5055 s5056 s5057

theorem s3173 : Column false 1 0 173 174 :=
  table_pass (by decide +kernel)

theorem s8135 : Column false 11 5 106 117 :=
  table_pass (by decide +kernel)

theorem s17885 : Column true 10 5 29 31 :=
  table_pass (by decide +kernel)

theorem s16180 : Ticket.Board ⟨true,5,2,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s3731 : Chip ⟨false,2,0,17⟩ 0 1 1 2 [] :=
  chip_cruise (by decide +kernel)

theorem s3732 : Chip ⟨false,2,0,17⟩ 0 1 1 1 [] :=
  chip_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3733 : Chip ⟨false,2,0,17⟩ 0 1 2 1 [] :=
  chip_cruise (by decide +kernel)

theorem s3734 : Chip ⟨false,2,0,17⟩ 0 1 1 0 [] :=
  chip_cruise (by decide +kernel)

theorem s3730 : Ticket.Board ⟨false,2,0,17⟩ 0 1 :=
  board_join (by decide +kernel) s3731 s3732 s3733 s3734

theorem s7042 : Column false 7 2 186 198 :=
  table_pass (by decide +kernel)

theorem s18820 : Column true 17 5 22 24 :=
  table_pass (by decide +kernel)

theorem s9519 : Column false 30 11 39 51 :=
  table_pass (by decide +kernel)

theorem s18866 : Column true 17 8 39 45 :=
  table_pass (by decide +kernel)

theorem s8159 : Column false 12 1 85 95 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18369 : Column true 13 4 26 27 :=
  table_pass (by decide +kernel)

theorem s5713 : Column false 4 1 221 237 :=
  table_pass (by decide +kernel)

theorem s8804 : Column false 17 6 62 71 :=
  table_pass (by decide +kernel)

theorem s19381 : Column true 26 2 49 60 :=
  table_pass (by decide +kernel)

theorem s9128 : Column false 22 0 35 47 :=
  table_pass (by decide +kernel)

theorem s13899 : Column true 2 0 167 173 :=
  table_pass (by decide +kernel)

theorem s17980 : Column true 11 1 57 61 :=
  table_pass (by decide +kernel)

theorem s8978 : Column false 19 7 50 57 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s3195 : Column false 1 0 209 210 :=
  table_pass (by decide +kernel)

theorem s7250 : Column false 8 1 117 129 :=
  table_pass (by decide +kernel)

theorem s6105 : Column false 5 1 175 183 :=
  table_pass (by decide +kernel)

theorem s17759 : Column true 10 2 33 35 :=
  table_pass (by decide +kernel)

theorem s6537 : Ticket.Board ⟨false,6,2,7⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s18821 : Column true 17 5 24 27 :=
  table_pass (by decide +kernel)

theorem s8774 : Column false 17 4 45 51 :=
  table_pass (by decide +kernel)

theorem s6894 : Column false 7 1 65 69 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8708 : Column false 16 7 41 51 :=
  table_pass (by decide +kernel)

theorem s17601 : Column true 9 4 39 41 :=
  table_pass (by decide +kernel)

theorem s8863 : Column false 18 4 43 49 :=
  table_pass (by decide +kernel)

theorem s9638 : Column false 35 3 35 45 :=
  table_pass (by decide +kernel)

theorem s6515 : Column false 6 1 107 113 :=
  table_pass (by decide +kernel)

theorem s15091 : Ticket.Board ⟨true,3,1,18⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7392 : Column false 9 1 54 56 :=
  table_pass (by decide +kernel)

theorem s17348 : Column true 9 1 38 40 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s16884 : Column true 7 1 53 54 :=
  table_pass (by decide +kernel)

theorem s9370 : Column false 26 12 26 35 :=
  table_pass (by decide +kernel)

theorem s15729 : Ticket.Board ⟨true,5,0,11⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16799 : Ticket.Board ⟨true,7,1,8⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s6694 : Column false 6 3 13 17 :=
  table_pass (by decide +kernel)

theorem s15670 : Column true 4 1 75 77 :=
  table_pass (by decide +kernel)

theorem s7994 : Column false 11 2 57 61 :=
  table_pass (by decide +kernel)

theorem s6174 : Ticket.Board ⟨false,5,2,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s5453 : Column false 3 1 173 176 :=
  table_pass (by decide +kernel)

theorem s9357 : Column false 26 8 26 33 :=
  table_pass (by decide +kernel)

theorem s8029 : Column false 11 3 22 24 :=
  table_pass (by decide +kernel)

theorem s19554 : Column true 30 9 30 54 :=
  table_pass (by decide +kernel)

theorem s5096 : Ticket.Board ⟨false,3,1,14⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s16771 : Column true 7 0 58 59 :=
  table_pass (by decide +kernel)

theorem s6319 : Column false 5 2 66 67 :=
  table_pass (by decide +kernel)

theorem s8782 : Column false 17 5 22 24 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19600 : Column true 31 14 51 56 :=
  table_pass (by decide +kernel)

theorem s8983 : Column false 19 8 23 26 :=
  table_pass (by decide +kernel)

theorem s12656 : Ticket.Board ⟨true,1,0,65⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7379 : Column false 9 1 32 34 :=
  table_pass (by decide +kernel)

theorem s18029 : Column true 11 3 11 13 :=
  table_pass (by decide +kernel)

theorem s8409 : Column false 13 6 26 29 :=
  table_pass (by decide +kernel)

theorem s5415 : Column false 3 1 104 105 :=
  table_pass (by decide +kernel)

theorem s12682 : Ticket.Board ⟨true,1,0,71⟩ 0 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8997 : Column false 19 9 29 32 :=
  table_pass (by decide +kernel)

theorem s8511 : Column false 14 6 29 31 :=
  table_pass (by decide +kernel)

theorem s17505 : Ticket.Board ⟨true,9,4,9⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s4449 : Ticket.Board ⟨false,2,1,27⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6812 : Ticket.Board ⟨false,7,1,9⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s2777 : Ticket.Board ⟨false,1,0,62⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5073 : Ticket.Board ⟨false,3,1,12⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s13763 : Ticket.Board ⟨true,2,0,47⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s8859 : Column false 18 4 23 25 :=
  table_pass (by decide +kernel)

theorem s9064 : Column false 21 4 21 23 :=
  table_pass (by decide +kernel)

theorem s4465 : Ticket.Board ⟨false,2,1,31⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5774 : Ticket.Board ⟨false,5,0,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s17308 : Ticket.Board ⟨true,9,1,10⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s9116 : Column false 21 10 23 26 :=
  table_pass (by decide +kernel)

theorem s13883 : Column true 2 0 123 127 :=
  table_pass (by decide +kernel)

theorem s13070 : Column true 1 0 219 221 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17722 : Ticket.Board ⟨true,10,2,11⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s15976 : Ticket.Board ⟨true,5,1,19⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s17405 : Ticket.Board ⟨true,9,2,11⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s13612 : Ticket.Board ⟨true,2,0,15⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14997 : Ticket.Board ⟨true,3,1,9⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s17055 : Ticket.Board ⟨true,7,3,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s7300 : Column false 8 3 20 25 :=
  table_pass (by decide +kernel)

theorem s5136 : Ticket.Board ⟨false,3,1,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13807 : Ticket.Board ⟨true,2,0,61⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s16246 : Ticket.Board ⟨true,5,2,21⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s9776 : Column false 41 19 41 47 :=
  table_pass (by decide +kernel)

theorem s14644 : Ticket.Board ⟨true,3,0,7⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s16671 : Ticket.Board ⟨true,6,3,7⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s15791 : Ticket.Board ⟨true,5,0,23⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6939 : Ticket.Board ⟨false,7,2,14⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s14391 : Ticket.Board ⟨true,2,1,21⟩ 1 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4504 : Ticket.Board ⟨false,2,1,43⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6302 : Column false 5 2 38 39 :=
  table_pass (by decide +kernel)

theorem s16939 : Ticket.Board ⟨true,7,2,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s14690 : Ticket.Board ⟨true,3,0,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s16565 : Ticket.Board ⟨true,6,2,19⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s14672 : Ticket.Board ⟨true,3,0,13⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s17583 : Ticket.Board ⟨true,9,4,18⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s5795 : Ticket.Board ⟨false,5,0,19⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s13862 : Ticket.Board ⟨true,2,0,77⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7544 : Ticket.Board ⟨false,9,4,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s16615 : Ticket.Board ⟨true,6,2,27⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s17739 : Ticket.Board ⟨true,10,2,15⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7571 : Ticket.Board ⟨false,9,4,14⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s4697 : Ticket.Board ⟨false,3,0,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s7555 : Ticket.Board ⟨false,9,4,13⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5245 : Ticket.Board ⟨false,3,1,36⟩ 2 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s18413 : Ticket.Board ⟨true,13,6,13⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s5286 : Ticket.Board ⟨false,3,1,41⟩ 2 1 :=
  board_cruise (by decide +kernel)

theorem s7783 : Ticket.Board ⟨false,10,3,11⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s5821 : Ticket.Board ⟨false,5,0,26⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s7344 : Ticket.Board ⟨false,9,1,12⟩ 2 0 :=
  board_cruise (by decide +kernel)

theorem s6960 : Ticket.Board ⟨false,7,2,17⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s5208 : Ticket.Board ⟨false,3,1,30⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12516 : Ticket.Board ⟨true,1,0,38⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s15321 : Ticket.Board ⟨true,3,1,50⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s3158 : Ticket.Board ⟨false,1,0,146⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s6577 : Ticket.Board ⟨false,6,2,19⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3948 : Ticket.Board ⟨false,2,0,73⟩ 0 1 :=
  board_cruise (by decide +kernel)

theorem s6752 : Ticket.Board ⟨false,7,0,19⟩ 0 0 :=
  board_cruise (by decide +kernel)

theorem s7919 : Ticket.Board ⟨false,11,1,12⟩ 0 2 :=
  board_cruise (by decide +kernel)

theorem s6626 : Ticket.Board ⟨false,6,2,27⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s5327 : Ticket.Board ⟨false,3,1,48⟩ 2 0 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s6045 : Ticket.Board ⟨false,5,1,30⟩ 2 2 :=
  board_cruise (by decide +kernel)

theorem s2561 : Ticket.Board ⟨false,1,0,31⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s6459 : Ticket.Board ⟨false,6,1,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s17327 : Ticket.Board ⟨true,9,1,15⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s14425 : Ticket.Board ⟨true,2,1,33⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s2648 : Ticket.Board ⟨false,1,0,38⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s6600 : Ticket.Board ⟨false,6,2,23⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s18220 : Column true 12 3 125 129 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s17748 : Ticket.Board ⟨true,10,2,17⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5628 : Ticket.Board ⟨false,4,1,23⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s8261 : Ticket.Board ⟨false,13,2,14⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s6632 : Ticket.Board ⟨false,6,2,29⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s17422 : Ticket.Board ⟨true,9,2,14⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5650 : Ticket.Board ⟨false,4,1,29⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s12663 : Ticket.Board ⟨true,1,0,67⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s5661 : Ticket.Board ⟨false,4,1,33⟩ 1 2 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s2550 : Ticket.Board ⟨false,1,0,30⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2786 : Ticket.Board ⟨false,1,0,65⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s12791 : Ticket.Board ⟨true,1,0,91⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s2881 : Ticket.Board ⟨false,1,0,83⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s12879 : Ticket.Board ⟨true,1,0,109⟩ 1 2 :=
  board_cruise (by decide +kernel)

theorem s5792 : Ticket.Board ⟨false,5,0,19⟩ 1 1 :=
  board_cruise (by decide +kernel)

theorem s3096 : Ticket.Board ⟨false,1,0,130⟩ 1 0 :=
  board_cruise (by decide +kernel)

theorem s3128 : Ticket.Board ⟨false,1,0,134⟩ 1 1 :=
  board_cruise (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s4767 : Column false 3 1 3 4 :=
  table_pass (by decide +kernel)

theorem s6682 : Column false 6 3 6 7 :=
  table_pass (by decide +kernel)

theorem s8878 : Column false 18 6 18 88 :=
  table_pass (by decide +kernel)

theorem s9739 : Column false 40 3 40 39 :=
  table_pass (by decide +kernel)

theorem s9815 : Column false 43 15 43 41 :=
  table_pass (by decide +kernel)

theorem s12532 : Column true 1 0 40 41 :=
  table_pass (by decide +kernel)

theorem s15079 : Column true 3 1 15 16 :=
  table_pass (by decide +kernel)

theorem s16791 : Column true 7 1 7 8 :=
  table_pass (by decide +kernel)

end

set_option maxRecDepth 550000 in
set_option maxHeartbeats 950000000 in
mutual
theorem s19043 : Column true 20 0 20 77 :=
  table_pass (by decide +kernel)

theorem s19781 : Column true 40 5 40 40 :=
  table_pass (by decide +kernel)

theorem s19857 : Column true 43 17 43 43 :=
  table_pass (by decide +kernel)

end

end BealWork.Packed
