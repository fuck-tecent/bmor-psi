import Conjectures.MolsTen.UuTargetKleinFour.Check000
import Conjectures.MolsTen.UuTargetKleinFour.Check001
import Conjectures.MolsTen.UuTargetKleinFour.Check002
import Conjectures.MolsTen.UuTargetKleinFour.Check003
import Conjectures.MolsTen.UuTargetKleinFour.Check004
import Conjectures.MolsTen.UuTargetKleinFour.Check005
import Conjectures.MolsTen.UuTargetKleinFour.Check006
import Conjectures.MolsTen.UuTargetKleinFour.Check007
import Conjectures.MolsTen.UuTargetKleinFour.Check008
import Conjectures.MolsTen.UuTargetKleinFour.Check009
import Conjectures.MolsTen.UuTargetKleinFour.Check010
import Conjectures.MolsTen.UuTargetKleinFour.Check011
import Conjectures.MolsTen.UuTargetKleinFour.Check012
import Conjectures.MolsTen.UuTargetKleinFour.Check013
import Conjectures.MolsTen.UuTargetKleinFour.Check014
import Conjectures.MolsTen.UuTargetKleinFour.Check015
import Conjectures.MolsTen.UuTargetKleinFour.Check016
import Conjectures.MolsTen.UuTargetKleinFour.Check017
import Conjectures.MolsTen.UuTargetKleinFour.Check018
import Conjectures.MolsTen.UuTargetKleinFour.Check019
import Conjectures.MolsTen.UuTargetKleinFour.Check020
import Conjectures.MolsTen.UuTargetKleinFour.Check021
import Conjectures.MolsTen.UuTargetKleinFour.Check022
import Conjectures.MolsTen.UuTargetKleinFour.Check023
import Conjectures.MolsTen.UuTargetKleinFour.Check024
import Conjectures.MolsTen.UuTargetKleinFour.Check025
import Conjectures.MolsTen.UuTargetKleinFour.Check026
import Conjectures.MolsTen.UuTargetKleinFour.Check027
import Conjectures.MolsTen.UuTargetKleinFour.Check028
import Conjectures.MolsTen.UuTargetKleinFour.Check029
import Conjectures.MolsTen.UuTargetKleinFour.Check030
import Conjectures.MolsTen.UuTargetKleinFour.Check031
import Conjectures.MolsTen.UuTargetKleinFour.Check032
import Conjectures.MolsTen.UuTargetKleinFour.Check033
import Conjectures.MolsTen.UuTargetKleinFour.Check034
import Conjectures.MolsTen.UuTargetKleinFour.Check035
import Conjectures.MolsTen.UuTargetKleinFour.Check036
import Conjectures.MolsTen.UuTargetKleinFour.Check037
import Conjectures.MolsTen.UuTargetKleinFour.Check038
import Conjectures.MolsTen.UuTargetKleinFour.Check039
import Conjectures.MolsTen.UuTargetKleinFour.Check040
import Conjectures.MolsTen.UuTargetKleinFour.Check041
import Conjectures.MolsTen.UuTargetKleinFour.Check042
import Conjectures.MolsTen.UuTargetKleinFour.Check043
import Conjectures.MolsTen.UuTargetKleinFour.Check044
import Conjectures.MolsTen.UuTargetKleinFour.Check045
import Conjectures.MolsTen.UuTargetKleinFour.Check046
import Conjectures.MolsTen.UuTargetKleinFour.Check047
import Conjectures.MolsTen.UuTargetKleinFour.Check048
import Conjectures.MolsTen.UuTargetKleinFour.Check049
import Conjectures.MolsTen.UuTargetKleinFour.Check050
import Conjectures.MolsTen.UuTargetKleinFour.Check051
import Conjectures.MolsTen.UuTargetKleinFour.Check052
import Conjectures.MolsTen.UuTargetKleinFour.Check053
import Conjectures.MolsTen.UuTargetKleinFour.Check054
import Conjectures.MolsTen.UuTargetKleinFour.Check055
import Conjectures.MolsTen.UuTargetKleinFour.Check056
import Conjectures.MolsTen.UuTargetKleinFour.Check057
import Conjectures.MolsTen.UuTargetKleinFour.Check058
import Conjectures.MolsTen.UuTargetKleinFour.Check059
import Conjectures.MolsTen.UuTargetKleinFour.Check060
import Conjectures.MolsTen.UuTargetKleinFour.Check061
import Conjectures.MolsTen.UuTargetKleinFour.Check062
import Conjectures.MolsTen.UuTargetKleinFour.Check063
import Conjectures.MolsTen.UuTargetKleinFour.Check064
import Conjectures.MolsTen.UuTargetKleinFour.Check065
import Conjectures.MolsTen.UuTargetKleinFour.Check066
import Conjectures.MolsTen.UuTargetKleinFour.Check067
import Conjectures.MolsTen.UuTargetKleinFour.Check068
import Conjectures.MolsTen.UuTargetKleinFour.Check069
import Conjectures.MolsTen.UuTargetKleinFour.Check070
import Conjectures.MolsTen.UuTargetKleinFour.Check071

namespace KTen.SupportBatch

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_32 : Group 32 := group (n:=6) (by decide +kernel) row_32_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_33 : Group 33 := group (n:=7) (by decide +kernel) row_33_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_34 : Group 34 := blank (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_35 : Group 35 := group (n:=17) (by decide +kernel) (join (join row_35_0 (join row_35_2 row_35_3)) (join row_35_5 (join row_35_7 row_35_11)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_36 : Group 36 := group (n:=72) (by decide +kernel) (join (join (join (join (join row_36_0 row_36_2) (join row_36_3 row_36_4)) (join (join row_36_5 row_36_6) (join row_36_7 (join row_36_9 row_36_10)))) (join (join (join row_36_11 row_36_12) (join row_36_13 row_36_14)) (join (join row_36_15 row_36_17) (join row_36_18 (join row_36_19 row_36_20))))) (join (join (join (join row_36_21 row_36_23) (join row_36_25 row_36_27)) (join (join row_36_29 row_36_30) (join row_36_31 (join row_36_32 row_36_33)))) (join (join (join row_36_35 row_36_38) (join row_36_39 (join row_36_40 row_36_42))) (join (join row_36_43 row_36_44) (join row_36_45 (join row_36_47 row_36_48))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_37 : Group 37 := group (n:=84) (by decide +kernel) (join (join (join (join row_37_0 (join row_37_3 row_37_4)) (join (join row_37_5 row_37_8) (join row_37_11 row_37_15))) (join (join (join row_37_16 row_37_17) (join row_37_18 row_37_19)) (join (join row_37_20 row_37_21) (join row_37_22 row_37_26)))) (join (join (join (join row_37_29 row_37_30) (join row_37_31 row_37_32)) (join (join row_37_33 row_37_34) (join row_37_35 row_37_38))) (join (join (join row_37_42 row_37_45) (join row_37_47 row_37_50)) (join (join row_37_51 row_37_52) (join row_37_54 row_37_58)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_38 : Group 38 := group (n:=26) (by decide +kernel) (join (join (join row_38_0 (join row_38_1 row_38_2)) (join row_38_4 (join row_38_5 row_38_6))) (join (join row_38_7 (join row_38_8 row_38_10)) (join (join row_38_11 row_38_12) (join row_38_13 row_38_18))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_39 : Group 39 := group (n:=5) (by decide +kernel) row_39_0

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_40 : Group 40 := group (n:=30) (by decide +kernel) (join (join (join row_40_0 (join row_40_3 row_40_5)) (join row_40_7 (join row_40_10 row_40_11))) (join (join row_40_12 (join row_40_13 row_40_14)) (join row_40_15 (join row_40_18 row_40_21))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_41 : Group 41 := group (n:=35) (by decide +kernel) (join (join row_41_0 (join row_41_6 row_41_9)) (join row_41_15 (join row_41_21 row_41_23)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_42 : Group 42 := group (n:=12) (by decide +kernel) (join row_42_0 row_42_5)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_43 : Group 43 := group (n:=18) (by decide +kernel) (join (join row_43_0 (join row_43_1 row_43_8)) (join row_43_10 (join row_43_12 row_43_13)))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_44 : Group 44 := group (n:=40) (by decide +kernel) (join (join (join (join row_44_0 row_44_4) (join row_44_6 row_44_7)) (join (join row_44_8 row_44_10) (join row_44_13 (join row_44_17 row_44_19)))) (join (join (join row_44_21 row_44_22) (join row_44_25 row_44_27)) (join (join row_44_29 row_44_30) (join row_44_31 (join row_44_32 row_44_33)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_45 : Group 45 := group (n:=124) (by decide +kernel) (join (join (join (join (join (join row_45_0 row_45_2) (join row_45_3 row_45_8)) (join (join row_45_9 row_45_10) (join row_45_12 (join row_45_13 row_45_15)))) (join (join (join row_45_17 row_45_19) (join row_45_20 (join row_45_21 row_45_22))) (join (join row_45_23 row_45_24) (join row_45_25 (join row_45_26 row_45_27))))) (join (join (join (join row_45_28 row_45_29) (join row_45_30 row_45_31)) (join (join row_45_32 row_45_33) (join row_45_34 (join row_45_35 row_45_36)))) (join (join (join row_45_37 row_45_38) (join row_45_39 (join row_45_40 row_45_41))) (join (join row_45_42 row_45_43) (join row_45_44 (join row_45_45 row_45_46)))))) (join (join (join (join (join row_45_47 row_45_48) (join row_45_49 row_45_50)) (join (join row_45_51 row_45_52) (join row_45_53 (join row_45_54 row_45_55)))) (join (join (join row_45_56 row_45_57) (join row_45_58 (join row_45_59 row_45_60))) (join (join row_45_61 row_45_62) (join row_45_63 (join row_45_65 row_45_66))))) (join (join (join (join row_45_70 row_45_75) (join row_45_76 (join row_45_77 row_45_78))) (join (join row_45_79 row_45_80) (join row_45_81 (join row_45_82 row_45_83)))) (join (join (join row_45_84 row_45_88) (join row_45_89 (join row_45_90 row_45_95))) (join (join row_45_98 row_45_100) (join row_45_101 (join row_45_103 row_45_104)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_46 : Group 46 := group (n:=129) (by decide +kernel) (join (join (join (join (join (join row_46_0 row_46_2) (join row_46_3 (join row_46_4 row_46_7))) (join (join row_46_8 row_46_9) (join row_46_11 (join row_46_12 row_46_13)))) (join (join (join row_46_14 row_46_17) (join row_46_18 (join row_46_20 row_46_21))) (join (join row_46_22 (join row_46_23 row_46_24)) (join row_46_25 (join row_46_26 row_46_27))))) (join (join (join (join row_46_28 row_46_29) (join row_46_30 (join row_46_31 row_46_32))) (join (join row_46_33 row_46_34) (join row_46_35 (join row_46_36 row_46_37)))) (join (join (join row_46_38 row_46_39) (join row_46_40 (join row_46_41 row_46_42))) (join (join row_46_43 (join row_46_44 row_46_45)) (join row_46_46 (join row_46_47 row_46_48)))))) (join (join (join (join (join row_46_50 row_46_51) (join row_46_52 (join row_46_53 row_46_54))) (join (join row_46_55 row_46_56) (join row_46_57 (join row_46_58 row_46_59)))) (join (join (join row_46_60 row_46_61) (join row_46_62 (join row_46_63 row_46_64))) (join (join row_46_65 (join row_46_66 row_46_67)) (join row_46_68 (join row_46_71 row_46_75))))) (join (join (join (join row_46_76 row_46_77) (join row_46_78 (join row_46_79 row_46_80))) (join (join row_46_81 row_46_82) (join row_46_83 (join row_46_84 row_46_87)))) (join (join (join row_46_88 row_46_92) (join row_46_97 (join row_46_98 row_46_99))) (join (join row_46_101 (join row_46_102 row_46_103)) (join row_46_104 (join row_46_105 row_46_106)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_47 : Group 47 := group (n:=126) (by decide +kernel) (join (join (join (join (join (join row_47_0 row_47_1) (join row_47_3 (join row_47_4 row_47_8))) (join (join row_47_9 row_47_11) (join row_47_12 (join row_47_14 row_47_15)))) (join (join (join row_47_16 row_47_18) (join row_47_20 (join row_47_21 row_47_22))) (join (join row_47_23 row_47_24) (join row_47_25 (join row_47_26 row_47_27))))) (join (join (join (join row_47_28 row_47_29) (join row_47_30 (join row_47_31 row_47_32))) (join (join row_47_33 row_47_34) (join row_47_35 (join row_47_36 row_47_37)))) (join (join (join row_47_38 row_47_39) (join row_47_40 (join row_47_41 row_47_42))) (join (join row_47_43 row_47_44) (join row_47_45 (join row_47_46 row_47_47)))))) (join (join (join (join (join row_47_48 row_47_49) (join row_47_50 (join row_47_51 row_47_52))) (join (join row_47_53 row_47_54) (join row_47_55 (join row_47_56 row_47_57)))) (join (join (join row_47_58 row_47_59) (join row_47_60 (join row_47_61 row_47_62))) (join (join row_47_63 row_47_65) (join row_47_67 (join row_47_68 row_47_70))))) (join (join (join (join row_47_74 row_47_75) (join row_47_76 (join row_47_77 row_47_78))) (join (join row_47_79 row_47_80) (join row_47_81 (join row_47_82 row_47_83)))) (join (join (join row_47_84 row_47_88) (join row_47_93 (join row_47_95 row_47_97))) (join (join row_47_98 (join row_47_101 row_47_102)) (join row_47_104 (join row_47_105 row_47_106)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem family_48 : Group 48 := group (n:=140) (by decide +kernel) (join (join (join (join (join (join row_48_0 (join row_48_1 row_48_2)) (join row_48_4 (join row_48_7 row_48_8))) (join (join row_48_9 (join row_48_10 row_48_11)) (join row_48_13 (join row_48_15 row_48_16)))) (join (join (join row_48_17 (join row_48_18 row_48_19)) (join row_48_20 (join row_48_21 row_48_22))) (join (join row_48_23 (join row_48_24 row_48_25)) (join (join row_48_26 row_48_27) (join row_48_28 row_48_29))))) (join (join (join (join row_48_30 (join row_48_31 row_48_32)) (join row_48_33 (join row_48_34 row_48_35))) (join (join row_48_36 (join row_48_37 row_48_38)) (join (join row_48_39 row_48_40) (join row_48_41 row_48_42)))) (join (join (join row_48_43 (join row_48_44 row_48_45)) (join row_48_46 (join row_48_47 row_48_48))) (join (join row_48_50 (join row_48_51 row_48_52)) (join (join row_48_53 row_48_54) (join row_48_55 row_48_56)))))) (join (join (join (join (join row_48_57 (join row_48_58 row_48_59)) (join row_48_60 (join row_48_61 row_48_62))) (join (join row_48_63 (join row_48_64 row_48_65)) (join row_48_66 (join row_48_68 row_48_69)))) (join (join (join row_48_70 (join row_48_71 row_48_72)) (join row_48_74 (join row_48_75 row_48_76))) (join (join row_48_77 (join row_48_78 row_48_79)) (join (join row_48_80 row_48_81) (join row_48_82 row_48_83))))) (join (join (join (join row_48_84 (join row_48_85 row_48_86)) (join row_48_87 (join row_48_88 row_48_89))) (join (join row_48_90 (join row_48_94 row_48_97)) (join (join row_48_100 row_48_104) (join row_48_105 row_48_107)))) (join (join (join row_48_108 (join row_48_109 row_48_110)) (join row_48_111 (join row_48_113 row_48_114))) (join (join row_48_115 (join row_48_116 row_48_117)) (join (join row_48_118 row_48_119) (join row_48_120 row_48_121)))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 200000000 in
theorem band_2 : Region 32 49 := (union (union (union (union (reg family_32) (reg family_33)) (union (reg family_34) (reg family_35))) (union (union (reg family_36) (reg family_37)) (union (reg family_38) (reg family_39)))) (union (union (union (reg family_40) (reg family_41)) (union (reg family_42) (reg family_43))) (union (union (reg family_44) (reg family_45)) (union (reg family_46) (union (reg family_47) (reg family_48))))))

end KTen.SupportBatch
