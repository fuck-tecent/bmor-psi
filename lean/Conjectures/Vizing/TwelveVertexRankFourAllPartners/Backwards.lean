import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Search
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Midpoints
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear4Part0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear4Part1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear4Part2
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear4Part3
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear4Part4
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear4Part5
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear4Part6
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear5Part0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear5Part1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear5Part2
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear5Part3
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear5Part4
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear5Part5
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear5Part6
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear5Part7
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear5Part8
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear5Part9
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear6Part0
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear6Part1
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear6Part2
import Conjectures.Vizing.TwelveVertexRankFourAllPartners.Rear7Part0

namespace Vizing12

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
theorem done4 : Region 4 mid4 Transfer 0 1029 := by
  have hm : (4 : ℕ) ≤ 8 := by decide
  exact (Region.join (Region.join (Region.join (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_0)
      (Region.join (rear_region hm (bank_valid 4) rear4_1)
      (rear_region hm (bank_valid 4) rear4_2)))
      (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_3)
      (rear_region hm (bank_valid 4) rear4_4))
      (Region.join (rear_region hm (bank_valid 4) rear4_5)
      (rear_region hm (bank_valid 4) rear4_6))))
      (Region.join (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_7)
      (rear_region hm (bank_valid 4) rear4_8))
      (Region.join (rear_region hm (bank_valid 4) rear4_9)
      (rear_region hm (bank_valid 4) rear4_10)))
      (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_11)
      (rear_region hm (bank_valid 4) rear4_12))
      (Region.join (rear_region hm (bank_valid 4) rear4_13)
      (rear_region hm (bank_valid 4) rear4_14)))))
      (Region.join (Region.join (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_15)
      (rear_region hm (bank_valid 4) rear4_16))
      (Region.join (rear_region hm (bank_valid 4) rear4_17)
      (rear_region hm (bank_valid 4) rear4_18)))
      (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_19)
      (rear_region hm (bank_valid 4) rear4_20))
      (Region.join (rear_region hm (bank_valid 4) rear4_21)
      (rear_region hm (bank_valid 4) rear4_22))))
      (Region.join (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_23)
      (rear_region hm (bank_valid 4) rear4_24))
      (Region.join (rear_region hm (bank_valid 4) rear4_25)
      (rear_region hm (bank_valid 4) rear4_26)))
      (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_27)
      (rear_region hm (bank_valid 4) rear4_28))
      (Region.join (rear_region hm (bank_valid 4) rear4_29)
      (rear_region hm (bank_valid 4) rear4_30))))))
      (Region.join (Region.join (Region.join (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_31)
      (rear_region hm (bank_valid 4) rear4_32))
      (Region.join (rear_region hm (bank_valid 4) rear4_33)
      (rear_region hm (bank_valid 4) rear4_34)))
      (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_35)
      (rear_region hm (bank_valid 4) rear4_36))
      (Region.join (rear_region hm (bank_valid 4) rear4_37)
      (rear_region hm (bank_valid 4) rear4_38))))
      (Region.join (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_39)
      (rear_region hm (bank_valid 4) rear4_40))
      (Region.join (rear_region hm (bank_valid 4) rear4_41)
      (rear_region hm (bank_valid 4) rear4_42)))
      (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_43)
      (rear_region hm (bank_valid 4) rear4_44))
      (Region.join (rear_region hm (bank_valid 4) rear4_45)
      (rear_region hm (bank_valid 4) rear4_46)))))
      (Region.join (Region.join (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_47)
      (rear_region hm (bank_valid 4) rear4_48))
      (Region.join (rear_region hm (bank_valid 4) rear4_49)
      (rear_region hm (bank_valid 4) rear4_50)))
      (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_51)
      (rear_region hm (bank_valid 4) rear4_52))
      (Region.join (rear_region hm (bank_valid 4) rear4_53)
      (rear_region hm (bank_valid 4) rear4_54))))
      (Region.join (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_55)
      (rear_region hm (bank_valid 4) rear4_56))
      (Region.join (rear_region hm (bank_valid 4) rear4_57)
      (rear_region hm (bank_valid 4) rear4_58)))
      (Region.join (Region.join (rear_region hm (bank_valid 4) rear4_59)
      (rear_region hm (bank_valid 4) rear4_60))
      (Region.join (rear_region hm (bank_valid 4) rear4_61)
      (rear_region hm (bank_valid 4) rear4_62)))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
theorem done5 : Region 5 mid5 Transfer 0 25153 := by
  have hm : (5 : ℕ) ≤ 8 := by decide
  exact (Region.join (Region.join (Region.join (Region.join (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_0)
      (Region.join (rear_region hm (bank_valid 5) rear5_1)
      (rear_region hm (bank_valid 5) rear5_2)))
      (Region.join (rear_region hm (bank_valid 5) rear5_3)
      (Region.join (rear_region hm (bank_valid 5) rear5_4)
      (rear_region hm (bank_valid 5) rear5_5))))
      (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_6)
      (Region.join (rear_region hm (bank_valid 5) rear5_7)
      (rear_region hm (bank_valid 5) rear5_8)))
      (Region.join (rear_region hm (bank_valid 5) rear5_9)
      (Region.join (rear_region hm (bank_valid 5) rear5_10)
      (rear_region hm (bank_valid 5) rear5_11)))))
      (Region.join (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_12)
      (Region.join (rear_region hm (bank_valid 5) rear5_13)
      (rear_region hm (bank_valid 5) rear5_14)))
      (Region.join (rear_region hm (bank_valid 5) rear5_15)
      (Region.join (rear_region hm (bank_valid 5) rear5_16)
      (rear_region hm (bank_valid 5) rear5_17))))
      (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_18)
      (Region.join (rear_region hm (bank_valid 5) rear5_19)
      (rear_region hm (bank_valid 5) rear5_20)))
      (Region.join (rear_region hm (bank_valid 5) rear5_21)
      (Region.join (rear_region hm (bank_valid 5) rear5_22)
      (rear_region hm (bank_valid 5) rear5_23))))))
      (Region.join (Region.join (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_24)
      (Region.join (rear_region hm (bank_valid 5) rear5_25)
      (rear_region hm (bank_valid 5) rear5_26)))
      (Region.join (rear_region hm (bank_valid 5) rear5_27)
      (Region.join (rear_region hm (bank_valid 5) rear5_28)
      (rear_region hm (bank_valid 5) rear5_29))))
      (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_30)
      (Region.join (rear_region hm (bank_valid 5) rear5_31)
      (rear_region hm (bank_valid 5) rear5_32)))
      (Region.join (rear_region hm (bank_valid 5) rear5_33)
      (Region.join (rear_region hm (bank_valid 5) rear5_34)
      (rear_region hm (bank_valid 5) rear5_35)))))
      (Region.join (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_36)
      (Region.join (rear_region hm (bank_valid 5) rear5_37)
      (rear_region hm (bank_valid 5) rear5_38)))
      (Region.join (rear_region hm (bank_valid 5) rear5_39)
      (Region.join (rear_region hm (bank_valid 5) rear5_40)
      (rear_region hm (bank_valid 5) rear5_41))))
      (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_42)
      (Region.join (rear_region hm (bank_valid 5) rear5_43)
      (rear_region hm (bank_valid 5) rear5_44)))
      (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_45)
      (rear_region hm (bank_valid 5) rear5_46))
      (Region.join (rear_region hm (bank_valid 5) rear5_47)
      (rear_region hm (bank_valid 5) rear5_48)))))))
      (Region.join (Region.join (Region.join (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_49)
      (Region.join (rear_region hm (bank_valid 5) rear5_50)
      (rear_region hm (bank_valid 5) rear5_51)))
      (Region.join (rear_region hm (bank_valid 5) rear5_52)
      (Region.join (rear_region hm (bank_valid 5) rear5_53)
      (rear_region hm (bank_valid 5) rear5_54))))
      (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_55)
      (Region.join (rear_region hm (bank_valid 5) rear5_56)
      (rear_region hm (bank_valid 5) rear5_57)))
      (Region.join (rear_region hm (bank_valid 5) rear5_58)
      (Region.join (rear_region hm (bank_valid 5) rear5_59)
      (rear_region hm (bank_valid 5) rear5_60)))))
      (Region.join (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_61)
      (Region.join (rear_region hm (bank_valid 5) rear5_62)
      (rear_region hm (bank_valid 5) rear5_63)))
      (Region.join (rear_region hm (bank_valid 5) rear5_64)
      (Region.join (rear_region hm (bank_valid 5) rear5_65)
      (rear_region hm (bank_valid 5) rear5_66))))
      (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_67)
      (Region.join (rear_region hm (bank_valid 5) rear5_68)
      (rear_region hm (bank_valid 5) rear5_69)))
      (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_70)
      (rear_region hm (bank_valid 5) rear5_71))
      (Region.join (rear_region hm (bank_valid 5) rear5_72)
      (rear_region hm (bank_valid 5) rear5_73))))))
      (Region.join (Region.join (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_74)
      (Region.join (rear_region hm (bank_valid 5) rear5_75)
      (rear_region hm (bank_valid 5) rear5_76)))
      (Region.join (rear_region hm (bank_valid 5) rear5_77)
      (Region.join (rear_region hm (bank_valid 5) rear5_78)
      (rear_region hm (bank_valid 5) rear5_79))))
      (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_80)
      (Region.join (rear_region hm (bank_valid 5) rear5_81)
      (rear_region hm (bank_valid 5) rear5_82)))
      (Region.join (rear_region hm (bank_valid 5) rear5_83)
      (Region.join (rear_region hm (bank_valid 5) rear5_84)
      (rear_region hm (bank_valid 5) rear5_85)))))
      (Region.join (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_86)
      (Region.join (rear_region hm (bank_valid 5) rear5_87)
      (rear_region hm (bank_valid 5) rear5_88)))
      (Region.join (rear_region hm (bank_valid 5) rear5_89)
      (Region.join (rear_region hm (bank_valid 5) rear5_90)
      (rear_region hm (bank_valid 5) rear5_91))))
      (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_92)
      (Region.join (rear_region hm (bank_valid 5) rear5_93)
      (rear_region hm (bank_valid 5) rear5_94)))
      (Region.join (Region.join (rear_region hm (bank_valid 5) rear5_95)
      (rear_region hm (bank_valid 5) rear5_96))
      (Region.join (rear_region hm (bank_valid 5) rear5_97)
      (rear_region hm (bank_valid 5) rear5_98))))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
theorem done6 : Region 6 mid6 Transfer 0 58238 := by
  have hm : (6 : ℕ) ≤ 8 := by decide
  exact (Region.join (Region.join (Region.join (Region.join (rear_region hm (bank_valid 6) rear6_0)
      (Region.join (rear_region hm (bank_valid 6) rear6_1)
      (rear_region hm (bank_valid 6) rear6_2)))
      (Region.join (Region.join (rear_region hm (bank_valid 6) rear6_3)
      (rear_region hm (bank_valid 6) rear6_4))
      (Region.join (rear_region hm (bank_valid 6) rear6_5)
      (rear_region hm (bank_valid 6) rear6_6))))
      (Region.join (Region.join (rear_region hm (bank_valid 6) rear6_7)
      (Region.join (rear_region hm (bank_valid 6) rear6_8)
      (rear_region hm (bank_valid 6) rear6_9)))
      (Region.join (Region.join (rear_region hm (bank_valid 6) rear6_10)
      (rear_region hm (bank_valid 6) rear6_11))
      (Region.join (rear_region hm (bank_valid 6) rear6_12)
      (rear_region hm (bank_valid 6) rear6_13)))))
      (Region.join (Region.join (Region.join (rear_region hm (bank_valid 6) rear6_14)
      (Region.join (rear_region hm (bank_valid 6) rear6_15)
      (rear_region hm (bank_valid 6) rear6_16)))
      (Region.join (Region.join (rear_region hm (bank_valid 6) rear6_17)
      (rear_region hm (bank_valid 6) rear6_18))
      (Region.join (rear_region hm (bank_valid 6) rear6_19)
      (rear_region hm (bank_valid 6) rear6_20))))
      (Region.join (Region.join (Region.join (rear_region hm (bank_valid 6) rear6_21)
      (rear_region hm (bank_valid 6) rear6_22))
      (Region.join (rear_region hm (bank_valid 6) rear6_23)
      (rear_region hm (bank_valid 6) rear6_24)))
      (Region.join (Region.join (rear_region hm (bank_valid 6) rear6_25)
      (rear_region hm (bank_valid 6) rear6_26))
      (Region.join (rear_region hm (bank_valid 6) rear6_27)
      (rear_region hm (bank_valid 6) rear6_28))))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
theorem done7 : Region 7 mid7 Transfer 0 5252 := by
  have hm : (7 : ℕ) ≤ 8 := by decide
  exact (Region.join (rear_region hm (bank_valid 7) rear7_0)
      (rear_region hm (bank_valid 7) rear7_1))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 3000000 in
theorem done8 : Region 8 mid8 Transfer 0 0 := by
  exact Region.empty

end Vizing12
