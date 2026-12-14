import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.InitialCatalog
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep4Part0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep5Part0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part2
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part3
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part4
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part5
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part6
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part7
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part8
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part9
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part10
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part11
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part12
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part13
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part14
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part15
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part16
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part17
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part18
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part19
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part20
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Sweep6Part21

section

namespace Vizing12

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends4_0 : Sends 4 mid4 [0, 1] := by
  have hm : (4 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (first_region hm first4_0_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first4_1_0) (by decide +kernel) <|
    Sends.nil

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem sends4 : Sends 4 mid4 (aTable 4) :=
  sends4_0

end Vizing12

end

section

namespace Vizing12

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends5_0 : Sends 5 mid5 [0, 1, 3, 7, 19, 33, 51] := by
  have hm : (5 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (Region.join (first_region hm first5_0_0)
      (first_region hm first5_0_1)) (by decide +kernel) <|
    Sends.cons hm (first_region hm first5_1_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first5_2_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first5_3_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first5_4_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first5_5_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first5_6_0) (by decide +kernel) <|
    Sends.nil

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem sends5 : Sends 5 mid5 (aTable 5) :=
  sends5_0

end Vizing12

end

section

namespace Vizing12

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends6_0 : Sends 6 mid6 [0, 1, 3, 7, 11, 15, 19, 31, 33, 51, 63, 139, 143, 275, 287, 395] := by
  have hm : (6 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (Region.join (Region.join (Region.join (first_region hm first6_0_0)
      (first_region hm first6_0_1))
      (Region.join (first_region hm first6_0_2)
      (Region.join (first_region hm first6_0_3)
      (first_region hm first6_0_4))))
      (Region.join (Region.join (first_region hm first6_0_5)
      (first_region hm first6_0_6))
      (Region.join (first_region hm first6_0_7)
      (Region.join (first_region hm first6_0_8)
      (first_region hm first6_0_9))))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (Region.join (first_region hm first6_1_0)
      (first_region hm first6_1_1))
      (Region.join (first_region hm first6_1_2)
      (Region.join (first_region hm first6_1_3)
      (first_region hm first6_1_4))))
      (Region.join (Region.join (first_region hm first6_1_5)
      (first_region hm first6_1_6))
      (Region.join (first_region hm first6_1_7)
      (Region.join (first_region hm first6_1_8)
      (first_region hm first6_1_9))))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_2_0)
      (Region.join (first_region hm first6_2_1)
      (first_region hm first6_2_2)))
      (Region.join (Region.join (first_region hm first6_2_3)
      (first_region hm first6_2_4))
      (Region.join (first_region hm first6_2_5)
      (first_region hm first6_2_6)))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_3_0)
      (Region.join (first_region hm first6_3_1)
      (first_region hm first6_3_2)))
      (Region.join (Region.join (first_region hm first6_3_3)
      (first_region hm first6_3_4))
      (Region.join (first_region hm first6_3_5)
      (first_region hm first6_3_6)))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_4_0)
      (first_region hm first6_4_1))
      (Region.join (first_region hm first6_4_2)
      (first_region hm first6_4_3))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_5_0)
      (first_region hm first6_5_1))
      (Region.join (first_region hm first6_5_2)
      (first_region hm first6_5_3))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_6_0)
      (Region.join (first_region hm first6_6_1)
      (first_region hm first6_6_2)))
      (Region.join (first_region hm first6_6_3)
      (Region.join (first_region hm first6_6_4)
      (first_region hm first6_6_5)))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_7_0)
      (first_region hm first6_7_1))
      (Region.join (first_region hm first6_7_2)
      (first_region hm first6_7_3))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (Region.join (first_region hm first6_8_0)
      (first_region hm first6_8_1))
      (Region.join (first_region hm first6_8_2)
      (first_region hm first6_8_3)))
      (Region.join (Region.join (first_region hm first6_8_4)
      (first_region hm first6_8_5))
      (Region.join (first_region hm first6_8_6)
      (Region.join (first_region hm first6_8_7)
      (first_region hm first6_8_8))))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_9_0)
      (first_region hm first6_9_1))
      (Region.join (first_region hm first6_9_2)
      (first_region hm first6_9_3))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_10_0)
      (first_region hm first6_10_1))
      (Region.join (first_region hm first6_10_2)
      (first_region hm first6_10_3))) (by decide +kernel) <|
    Sends.cons hm (Region.join (first_region hm first6_11_0)
      (Region.join (first_region hm first6_11_1)
      (first_region hm first6_11_2))) (by decide +kernel) <|
    Sends.cons hm (Region.join (first_region hm first6_12_0)
      (first_region hm first6_12_1)) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_13_0)
      (first_region hm first6_13_1))
      (Region.join (first_region hm first6_13_2)
      (first_region hm first6_13_3))) (by decide +kernel) <|
    Sends.cons hm (Region.join (first_region hm first6_14_0)
      (first_region hm first6_14_1)) (by decide +kernel) <|
    Sends.cons hm (Region.join (first_region hm first6_15_0)
      (first_region hm first6_15_1)) (by decide +kernel) <|
    Sends.nil

set_option maxHeartbeats 150000000 in
set_option maxRecDepth 200000 in
theorem sends6_1 : Sends 6 mid6 [515, 519, 527, 655, 787, 799, 907, 4235, 4239, 16403, 16417, 16435] := by
  have hm : (6 : ℕ) ≤ 8 := by decide
  exact
    Sends.cons hm (Region.join (Region.join (first_region hm first6_16_0)
      (Region.join (first_region hm first6_16_1)
      (first_region hm first6_16_2)))
      (Region.join (Region.join (first_region hm first6_16_3)
      (first_region hm first6_16_4))
      (Region.join (first_region hm first6_16_5)
      (first_region hm first6_16_6)))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_17_0)
      (Region.join (first_region hm first6_17_1)
      (first_region hm first6_17_2)))
      (Region.join (Region.join (first_region hm first6_17_3)
      (first_region hm first6_17_4))
      (Region.join (first_region hm first6_17_5)
      (first_region hm first6_17_6)))) (by decide +kernel) <|
    Sends.cons hm (Region.join (first_region hm first6_18_0)
      (Region.join (first_region hm first6_18_1)
      (first_region hm first6_18_2))) (by decide +kernel) <|
    Sends.cons hm (Region.join (first_region hm first6_19_0)
      (first_region hm first6_19_1)) (by decide +kernel) <|
    Sends.cons hm (Region.join (first_region hm first6_20_0)
      (Region.join (first_region hm first6_20_1)
      (first_region hm first6_20_2))) (by decide +kernel) <|
    Sends.cons hm (first_region hm first6_21_0) (by decide +kernel) <|
    Sends.cons hm (first_region hm first6_22_0) (by decide +kernel) <|
    Sends.cons hm (Region.join (first_region hm first6_23_0)
      (first_region hm first6_23_1)) (by decide +kernel) <|
    Sends.cons hm (first_region hm first6_24_0) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_25_0)
      (first_region hm first6_25_1))
      (Region.join (first_region hm first6_25_2)
      (Region.join (first_region hm first6_25_3)
      (first_region hm first6_25_4)))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (Region.join (first_region hm first6_26_0)
      (first_region hm first6_26_1))
      (Region.join (first_region hm first6_26_2)
      (first_region hm first6_26_3)))
      (Region.join (Region.join (first_region hm first6_26_4)
      (first_region hm first6_26_5))
      (Region.join (first_region hm first6_26_6)
      (first_region hm first6_26_7)))) (by decide +kernel) <|
    Sends.cons hm (Region.join (Region.join (first_region hm first6_27_0)
      (first_region hm first6_27_1))
      (Region.join (first_region hm first6_27_2)
      (first_region hm first6_27_3))) (by decide +kernel) <|
    Sends.nil

set_option maxRecDepth 200000 in
set_option maxHeartbeats 150000000 in
theorem sends6 : Sends 6 mid6 (aTable 6) :=
  (Sends.append sends6_0
      sends6_1)

end Vizing12

end
