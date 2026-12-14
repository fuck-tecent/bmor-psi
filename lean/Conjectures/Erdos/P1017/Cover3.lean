import Conjectures.Erdos.P1017.CoverBase

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
open Erdos1017.MiddleE2LargeUniversal.FixedPoint
theorem t8331 : cover 68 (IBox.mk 3 3 0 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t8376 : cover 65 (IBox.mk 6 4 2 4 8 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s54 (b (b s40 s22) s53)) l) (b (b (b s184 s4) (b (b s2 s17) s4)) l)) (b (b (b (b (b s134 s10) s2) (b s30 s1)) l) s115)) (b (b (b (b (b s187 s53) (b s187 s53)) l) (b (b s128 s128) l)) (b (b (b (b s20 s1) s136) l) s115))) l)) (by decide +kernel)
theorem t8401 : cover 65 (IBox.mk 6 4 2 4 9 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s229 (b s204 s219)) s30) (b s16 s60)) (b s234 s140)) (b (b (b (b (b s124 s219) (b s105 s219)) s30) s64) (b s234 s40))) l)) (by decide +kernel)
theorem t8402 : cover 66 (IBox.mk 6 4 2 4 4 3 6 3) = true :=
  cover_of_split t8376 t8401
theorem t8423 : cover 66 (IBox.mk 6 4 3 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s120 s78) (b s120 s189)) l) (b (b (b (b s42 s40) s123) (b s230 s123)) l))) (by decide +kernel)
theorem t8424 : cover 67 (IBox.mk 6 4 1 3 4 3 6 3) = true :=
  cover_of_split t8402 t8423
theorem t8465 : cover 65 (IBox.mk 7 4 2 4 8 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b s187 s187) (b s187 (b s76 s49))) l) (b (b (b s79 s4) (b s79 s4)) l)) (b (b s210 l) s115)) (b (b (b (b (b s187 (b s76 s49)) (b (b s40 (b s23 l)) (b s76 s49))) l) (b (b (b (b s10 s13) s4) (b s96 s4)) l)) (b (b s210 l) (b s143 l)))) l)) (by decide +kernel)
theorem t8490 : cover 65 (IBox.mk 7 4 2 4 9 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b s105 s46) (b s105 s4)) s44) s64) (b s234 s40)) (b (b (b (b (b s105 s4) (b s105 s4)) s1) s193) (b s234 s40))) l)) (by decide +kernel)
theorem t8491 : cover 66 (IBox.mk 7 4 2 4 4 3 6 3) = true :=
  cover_of_split t8465 t8490
theorem t8508 : cover 66 (IBox.mk 7 4 3 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s76 s144) s13) (b s141 s2)) l) (b (b (b s230 s123) (b s230 s141)) l))) (by decide +kernel)
theorem t8509 : cover 67 (IBox.mk 7 4 1 3 4 3 6 3) = true :=
  cover_of_split t8491 t8508
theorem t8510 : cover 68 (IBox.mk 3 3 1 3 4 3 6 3) = true :=
  cover_of_split t8424 t8509
theorem t8511 : cover 68 (IBox.mk 3 3 1 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t8512 : cover 69 (IBox.mk 3 3 1 3 4 3 3 2) = true :=
  cover_of_split t8510 t8511
theorem t8553 : cover 66 (IBox.mk 6 4 2 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s16 (b s194 s194)) s88) (b s121 s119)) (b (b (b s16 (b s194 (b s44 s1))) s88) (b s121 (b s30 s55)))) s30) (b (b (b (b (b s1 s41) s17) (b (b l (b s30 s44)) s17)) (b (b (b s1 s41) s17) (b (b l s225) s17))) s16))) (by decide +kernel)
theorem t8572 : cover 66 (IBox.mk 6 4 3 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s40 s176) s187) (b (b s40 s83) (b s40 s73))) l) (b (b (b s18 s127) (b s18 s127)) l))) (by decide +kernel)
theorem t8573 : cover 67 (IBox.mk 6 4 1 3 5 3 6 3) = true :=
  cover_of_split t8553 t8572
theorem t8608 : cover 66 (IBox.mk 7 4 2 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s16 (b (b s44 s1) s83)) s88) (b s121 s56)) (b (b s119 (b s30 s64)) (b s121 s56))) s1) (b (b (b (b (b l (b s30 s44)) s17) s18) s19) s30))) (by decide +kernel)
theorem t8627 : cover 66 (IBox.mk 7 4 3 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s187 s53) (b (b s40 s73) s53)) l) (b (b (b s184 (b s1 s207)) (b s184 s23)) l))) (by decide +kernel)
theorem t8628 : cover 67 (IBox.mk 7 4 1 3 5 3 6 3) = true :=
  cover_of_split t8608 t8627
theorem t8629 : cover 68 (IBox.mk 3 3 1 3 5 3 6 3) = true :=
  cover_of_split t8573 t8628
theorem t8630 : cover 68 (IBox.mk 3 3 1 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t8631 : cover 69 (IBox.mk 3 3 1 3 5 3 3 2) = true :=
  cover_of_split t8629 t8630
theorem t8632 : cover 70 (IBox.mk 3 3 1 3 2 2 3 2) = true :=
  cover_of_split t8512 t8631
theorem t8652 : cover 72 (IBox.mk 1 2 0 2 3 2 2 2) = true :=
  coverC_sound (c := (b (b (b (b l (b (b (b s156 l) s37) (b s37 s70))) s201) (b (b l (b (b s70 s22) s36)) s207)) (b (b (b l (b (b s70 s22) s36)) s13) (b (b l (b s36 s35)) s2)))) (by decide +kernel)
theorem t8685 : cover 66 (IBox.mk 4 4 0 4 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s48 s18) (b s48 (b s17 s228))) (b (b s162 (b (b (b s50 s23) l) (b s66 l))) (b s162 (b (b s222 l) s115)))) (b (b (b s22 s70) s36) (b (b s164 (b s115 (b (b s222 s103) l))) (b s164 (b s115 s42)))))) (by decide +kernel)
theorem t8708 : cover 65 (IBox.mk 4 4 1 4 12 4 6 3) = true :=
  coverC_sound (c := (b s218 (b (b (b (b (b s157 s157) l) (b (b s45 s45) l)) (b (b (b s136 s4) l) (b (b s130 s225) l))) (b (b s144 s115) (b s40 (b (b s84 s83) l)))))) (by decide +kernel)
theorem t8721 : cover 65 (IBox.mk 4 4 1 4 13 4 6 3) = true :=
  coverC_sound (c := (b (b (b s70 s22) s36) (b (b (b s115 s182) s230) (b (b (b s193 l) (b s225 l)) (b (b s225 l) s40))))) (by decide +kernel)
theorem t8722 : cover 66 (IBox.mk 4 4 1 4 6 3 6 3) = true :=
  cover_of_split t8708 t8721
theorem t8723 : cover 67 (IBox.mk 4 4 0 3 6 3 6 3) = true :=
  cover_of_split t8685 t8722
theorem t8756 : cover 66 (IBox.mk 5 4 0 4 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s48 (b s17 s26)) (b s48 s98)) (b (b s167 (b s40 s115)) (b s167 (b s40 (b s160 l))))) (b s192 (b (b s164 (b s115 s42)) (b (b s85 (b s22 l)) (b s115 s40)))))) (by decide +kernel)
theorem t8787 : cover 66 (IBox.mk 5 4 1 4 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b s19 (b s18 (b s17 s156))) (b (b (b s40 (b s143 l)) (b s40 s72)) (b (b s40 (b s69 l)) (b s40 s144)))) (b (b s36 s35) (b (b (b s234 s40) s123) (b s230 s123))))) (by decide +kernel)
theorem t8788 : cover 67 (IBox.mk 5 4 0 3 6 3 6 3) = true :=
  cover_of_split t8756 t8787
theorem t8789 : cover 68 (IBox.mk 2 3 0 3 6 3 6 3) = true :=
  cover_of_split t8723 t8788
theorem t8790 : cover 68 (IBox.mk 2 3 0 3 6 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t8791 : cover 69 (IBox.mk 2 3 0 3 6 3 3 2) = true :=
  cover_of_split t8789 t8790
theorem t8826 : cover 69 (IBox.mk 2 3 0 3 7 3 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b s25 (b (b l (b s40 s108)) (b l (b s40 s4)))) l) (b (b s16 (b (b (b s40 s147) s53) (b (b s40 s134) s77))) (b l (b (b s73 s1) s4)))) (b (b (b s25 (b (b l (b s85 l)) (b l (b s85 l)))) l) (b (b s16 (b (b s53 s152) (b s77 s73))) s5))) l)) (by decide +kernel)
theorem t8827 : cover 70 (IBox.mk 2 3 0 3 3 2 3 2) = true :=
  cover_of_split t8791 t8826
theorem t8860 : cover 67 (IBox.mk 4 4 1 3 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b s218 (b (b s141 s1) (b s141 s1))) (b s192 (b (b s123 (b s76 s134)) (b s123 (b s76 s73))))) (b (b (b (b s18 (b s17 s31)) (b (b s17 s156) s98)) s30) (b (b s36 s4) s16)))) (by decide +kernel)
theorem t8891 : cover 67 (IBox.mk 5 4 1 3 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s17 s180) (b s17 s207)) (b s98 (b s17 s13))) (b (b (b s73 s76) s1) (b (b s10 s76) s1))) (b s225 (b (b (b s40 s76) s30) (b s187 s13)))) (b (b (b (b s98 (b s17 s13)) s179) s30) s64))) (by decide +kernel)
theorem t8892 : cover 68 (IBox.mk 2 3 1 3 6 3 6 3) = true :=
  cover_of_split t8860 t8891
theorem t8893 : cover 68 (IBox.mk 2 3 1 3 6 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t8894 : cover 69 (IBox.mk 2 3 1 3 6 3 3 2) = true :=
  cover_of_split t8892 t8893
theorem t8907 : cover 69 (IBox.mk 2 3 1 3 7 3 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b (b s152 s1) (b s73 s1))) s2) s115) (b (b s64 s2) s115)) l)) (by decide +kernel)
theorem t8908 : cover 70 (IBox.mk 2 3 1 3 3 2 3 2) = true :=
  cover_of_split t8894 t8907
theorem t8909 : cover 71 (IBox.mk 2 3 0 2 3 2 3 2) = true :=
  cover_of_split t8827 t8908
theorem t8940 : cover 66 (IBox.mk 6 4 0 4 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s48 s98) (b s48 s98)) (b (b s163 (b s40 (b s69 l))) (b s163 (b (b s83 l) s40)))) (b s16 (b (b (b s85 l) (b s115 s40)) (b (b s85 l) (b (b (b s116 s30) l) s40)))))) (by decide +kernel)
theorem t8965 : cover 66 (IBox.mk 6 4 1 4 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s98 s98) (b (b s17 s13) s124)) (b (b (b s40 s144) s123) (b (b s134 s40) s200))) (b s16 (b (b s230 (b s40 s147)) (b s123 (b s40 s134)))))) (by decide +kernel)
theorem t8966 : cover 67 (IBox.mk 6 4 0 3 6 3 6 3) = true :=
  cover_of_split t8940 t8965
theorem t8985 : cover 66 (IBox.mk 7 4 0 4 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s86 s124) (b s86 s124)) (b (b s163 s200) (b s167 s205))) (b s16 (b (b (b s85 l) (b (b (b s30 s4) l) s161)) (b s73 (b s40 s85)))))) (by decide +kernel)
theorem t9010 : cover 66 (IBox.mk 7 4 1 4 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b s179 s179) (b (b s200 s200) (b s205 (b s10 s147)))) (b s16 (b (b (b s40 s147) s53) (b (b s40 s134) s53))))) (by decide +kernel)
theorem t9011 : cover 67 (IBox.mk 7 4 0 3 6 3 6 3) = true :=
  cover_of_split t8985 t9010
theorem t9012 : cover 68 (IBox.mk 3 3 0 3 6 3 6 3) = true :=
  cover_of_split t8966 t9011
theorem t9013 : cover 68 (IBox.mk 3 3 0 3 6 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t9014 : cover 69 (IBox.mk 3 3 0 3 6 3 3 2) = true :=
  cover_of_split t9012 t9013
theorem t9031 : cover 69 (IBox.mk 3 3 0 3 7 3 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b s25 (b (b l (b s85 l)) (b l (b (b s22 l) l)))) l) (b (b s16 (b (b (b s49 l) s73) (b s73 s1))) s13)) (b (b (b s22 (b s74 l)) l) (b (b s116 (b (b s73 s1) s4)) s2))) l)) (by decide +kernel)
theorem t9032 : cover 70 (IBox.mk 3 3 0 3 3 2 3 2) = true :=
  cover_of_split t9014 t9031
theorem t9059 : cover 67 (IBox.mk 6 4 1 3 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s17 s13) s124) s179) s149) (b s16 (b (b s53 s1) (b s53 s1)))) (b (b (b (b s124 s204) (b s124 s204)) s44) s193))) (by decide +kernel)
theorem t9080 : cover 67 (IBox.mk 7 4 1 3 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s179 s231) (b (b s189 s1) s136)) (b s16 (b (b (b s76 l) s1) (b s152 s1)))) (b (b (b (b s131 (b s207 l)) (b (b s207 l) s37)) s1) s121))) (by decide +kernel)
theorem t9081 : cover 68 (IBox.mk 3 3 1 3 6 3 6 3) = true :=
  cover_of_split t9059 t9080
theorem t9082 : cover 68 (IBox.mk 3 3 1 3 6 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t9083 : cover 69 (IBox.mk 3 3 1 3 6 3 3 2) = true :=
  cover_of_split t9081 t9082
theorem t9092 : cover 69 (IBox.mk 3 3 1 3 7 3 3 2) = true :=
  coverC_sound (c := (b (b (b s115 s115) (b (b (b s83 s16) l) (b (b s83 s116) l))) l)) (by decide +kernel)
theorem t9093 : cover 70 (IBox.mk 3 3 1 3 3 2 3 2) = true :=
  cover_of_split t9083 t9092
theorem t9094 : cover 71 (IBox.mk 3 3 0 2 3 2 3 2) = true :=
  cover_of_split t9032 t9093
theorem t9095 : cover 72 (IBox.mk 1 2 0 2 3 2 3 2) = true :=
  cover_of_split t8909 t9094
theorem t9096 : cover 73 (IBox.mk 1 2 0 2 3 2 1 1) = true :=
  cover_of_split t8652 t9095
theorem t9098 : cover 68 (IBox.mk 2 3 2 3 4 3 4 3) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t9133 : cover 68 (IBox.mk 2 3 2 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s16 (b (b s18 (b s6 s14)) s19)) (b s2 s192)) (b (b s13 (b l (b (b s31 s14) l))) s199)) (b (b (b s16 s218) (b s4 s192)) (b (b s16 (b (b (b s74 s31) s4) (b (b s2 s17) s4))) (b s1 (b s35 s108)))))) (by decide +kernel)
theorem t9134 : cover 69 (IBox.mk 2 3 2 3 4 3 2 2) = true :=
  cover_of_split t9098 t9133
theorem t9143 : cover 69 (IBox.mk 2 3 2 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 (b (b s18 s15) s19))) (by decide +kernel)
theorem t9144 : cover 70 (IBox.mk 2 3 2 3 2 2 2 2) = true :=
  cover_of_split t9134 t9143
theorem t9149 : cover 70 (IBox.mk 2 3 3 3 2 2 2 2) = true :=
  coverC_sound (c := (b (b s13 (b l (b (b (b s13 s92) s14) l))) (b s1 (b l (b s15 l))))) (by decide +kernel)
theorem t9150 : cover 71 (IBox.mk 2 3 1 2 2 2 2 2) = true :=
  cover_of_split t9144 t9149
theorem t9151 : cover 68 (IBox.mk 3 3 2 3 4 3 4 3) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t9170 : cover 67 (IBox.mk 6 4 2 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 s218) (b s4 s192)) (b (b s16 (b (b (b s1 s17) s4) s128)) (b s1 s191)))) (by decide +kernel)
theorem t9189 : cover 67 (IBox.mk 7 4 2 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s18 (b s180 s17)) (b s18 s184))) (b s4 s192)) (b (b s16 (b s128 s128)) (b s1 s191)))) (by decide +kernel)
theorem t9190 : cover 68 (IBox.mk 3 3 2 3 4 3 5 3) = true :=
  cover_of_split t9170 t9189
theorem t9191 : cover 69 (IBox.mk 3 3 2 3 4 3 2 2) = true :=
  cover_of_split t9151 t9190
theorem t9200 : cover 69 (IBox.mk 3 3 2 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 (b s19 (b s18 (b s17 s31))))) (by decide +kernel)
theorem t9201 : cover 70 (IBox.mk 3 3 2 3 2 2 2 2) = true :=
  cover_of_split t9191 t9200
theorem t9230 : cover 70 (IBox.mk 3 3 3 3 2 2 2 2) = true :=
  coverC_sound (c := (b (b s16 (b (b (b s88 s80) (b (b s13 s52) s14)) (b (b s88 s80) (b s119 s80)))) (b s30 (b (b (b s17 s207) s113) (b s98 s124))))) (by decide +kernel)
theorem t9231 : cover 71 (IBox.mk 3 3 1 2 2 2 2 2) = true :=
  cover_of_split t9201 t9230
theorem t9232 : cover 72 (IBox.mk 1 2 1 2 2 2 2 2) = true :=
  cover_of_split t9150 t9231
theorem t9253 : cover 69 (IBox.mk 2 3 2 3 4 3 3 2) = true :=
  coverC_sound (c := (b (b (b (b s40 (b (b (b s141 s13) (b s141 s2)) l)) (b l s70)) (b (b s40 (b (b (b (b s134 s40) s1) (b s142 s1)) l)) s78)) l)) (by decide +kernel)
theorem t9284 : cover 69 (IBox.mk 2 3 2 3 5 3 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b (b s40 s76) (b s37 s10)) (b s187 (b s147 s49))) l) (b (b s225 s16) l)) (b (b (b l s70) l) (b s92 l))) (b (b (b (b (b s187 s77) (b (b s40 s73) s77)) l) s115) (b (b s210 l) (b (b s83 s83) l)))) l)) (by decide +kernel)
theorem t9285 : cover 70 (IBox.mk 2 3 2 3 2 2 3 2) = true :=
  cover_of_split t9253 t9284
theorem t9286 : cover 70 (IBox.mk 2 3 3 3 2 2 3 2) = true :=
  coverC_sound (c := (b s70 (b (b l (b (b s10 s70) l)) l))) (by decide +kernel)
theorem t9287 : cover 71 (IBox.mk 2 3 1 2 2 2 3 2) = true :=
  cover_of_split t9285 t9286
theorem t9342 : cover 71 (IBox.mk 3 3 1 2 2 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b s147 (b (b (b (b s1 s147) s1) s148) l)) s78) (b (b s76 s150) s78)) l) (b (b (b (b (b (b (b s53 s77) (b s53 s77)) l) s115) (b (b (b s136 s4) l) s182)) (b (b (b (b (b s53 s30) (b s53 s20)) l) s115) (b s40 s182))) l)) (b s147 (b (b (b (b s10 s147) s1) s148) l)))) (by decide +kernel)
theorem t9343 : cover 72 (IBox.mk 1 2 1 2 2 2 3 2) = true :=
  cover_of_split t9287 t9342
theorem t9344 : cover 73 (IBox.mk 1 2 1 2 2 2 1 1) = true :=
  cover_of_split t9232 t9343
theorem t9349 : cover 72 (IBox.mk 1 2 1 2 3 2 2 2) = true :=
  coverC_sound (c := (b (b (b (b l (b s35 s35)) l) (b s14 l)) (b (b (b l s225) l) s232))) (by decide +kernel)
theorem t9394 : cover 72 (IBox.mk 1 2 1 2 3 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b (b (b (b s204 s10) (b s204 s10)) l) s40) (b s70 s70)) (b (b (b (b (b s37 s10) s35) l) s40) s123)) l) (b (b (b (b s40 l) s73) (b (b s147 l) s73)) l)) (b (b (b l (b (b s70 s10) l)) l) l)) (b (b (b (b (b s230 (b s40 s147)) (b s230 (b s40 s134))) l) (b (b (b (b s134 l) l) s152) l)) (b (b (b (b s53 s73) (b s53 s73)) l) l)))) (by decide +kernel)
theorem t9395 : cover 73 (IBox.mk 1 2 1 2 3 2 1 1) = true :=
  cover_of_split t9349 t9394
theorem t9396 : cover 74 (IBox.mk 1 2 1 2 1 1 1 1) = true :=
  cover_of_split t9344 t9395
theorem t9435 : cover 78 (IBox.mk 0 1 1 1 0 0 0 0) = true :=
  coverC_sound (c := (b (b (b l (b (b l (b l (b l (b s15 l)))) l)) (b l (b (b s1 (b (b l (b (b (b (b l (b (b l s91) l)) s52) (b (b l (b (b s14 l) l)) (b l (b (b s70 s70) l)))) l)) s13)) l))) (b (b l (b (b s14 l) l)) (b l (b (b (b (b l (b (b (b s13 (b l (b (b s136 s14) l))) (b s1 (b l (b s113 l)))) l)) (b l (b (b l s70) l))) (b (b l (b (b s14 l) l)) (b l (b (b s70 l) l)))) l))))) (by decide +kernel)
theorem t9463 : cover 73 (IBox.mk 2 2 0 2 0 2 0 1) = true :=
  coverC_sound (c := (b l (b (b (b s207 (b l (b (b s3 s29) (b s3 s29)))) (b l (b l (b (b s29 l) (b (b l s180) l))))) (b (b s5 (b l (b (b s1 s29) (b s1 (b l s228))))) (b l (b l (b (b (b l s31) l) (b (b l s31) l)))))))) (by decide +kernel)
theorem t9504 : cover 73 (IBox.mk 2 2 0 2 1 2 0 1) = true :=
  coverC_sound (c := (b l (b (b (b (b l (b (b s1 s105) (b s1 s105))) s17) (b (b l (b s179 s179)) s17)) (b (b (b l (b (b s1 s105) (b s22 s165))) s17) (b (b l (b (b s98 s104) (b s18 (b s17 s21)))) s17))))) (by decide +kernel)
theorem t9505 : cover 74 (IBox.mk 2 2 0 2 0 1 0 1) = true :=
  cover_of_split t9463 t9504
theorem t9536 : cover 74 (IBox.mk 2 2 1 2 0 1 0 1) = true :=
  coverC_sound (c := (b l (b l (b (b (b (b l (b (b (b s12 l) (b s21 l)) (b s124 s232))) s17) s18) (b (b (b l (b (b s124 s204) (b s104 s204))) s17) (b (b l (b s8 s9)) s17)))))) (by decide +kernel)
theorem t9537 : cover 75 (IBox.mk 2 2 0 1 0 1 0 1) = true :=
  cover_of_split t9505 t9536
theorem t9554 : cover 73 (IBox.mk 3 2 0 2 0 2 0 1) = true :=
  coverC_sound (c := (b l (b (b (b s5 (b l (b (b s1 (b l s26)) (b l (b l s26))))) (b l (b l (b (b (b l (b l (b s38 s38))) l) (b (b l (b l (b (b s28 l) (b s14 l)))) l))))) (b (b s5 (b l (b (b l s14) s28))) (b l (b l (b (b s14 l) s1))))))) (by decide +kernel)
theorem t9555 : cover 72 (IBox.mk 3 2 0 2 1 2 0 2) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t9574 : cover 71 (IBox.mk 6 3 0 2 1 2 1 2) = true :=
  coverC_sound (c := (b (b (b l (b (b s22 s98) (b s1 (b s17 s26)))) s17) (b (b l s218) (b l (b s4 s35))))) (by decide +kernel)
theorem t9603 : cover 71 (IBox.mk 7 3 0 2 1 2 1 2) = true :=
  coverC_sound (c := (b (b (b l (b (b s1 (b s17 s26)) (b s1 s166))) (b l s34)) (b (b l (b (b (b (b l s192) s17) (b (b l (b s4 s35)) s17)) (b (b (b l (b (b s22 s37) (b s22 s232))) s17) (b (b l (b (b s38 s1) (b (b s21 l) s1))) s17)))) (b l s192)))) (by decide +kernel)
theorem t9604 : cover 72 (IBox.mk 3 2 0 2 1 2 1 2) = true :=
  cover_of_split t9574 t9603
theorem t9605 : cover 73 (IBox.mk 3 2 0 2 1 2 0 1) = true :=
  cover_of_split t9555 t9604
theorem t9606 : cover 74 (IBox.mk 3 2 0 2 0 1 0 1) = true :=
  cover_of_split t9554 t9605
theorem t9647 : cover 74 (IBox.mk 3 2 1 2 0 1 0 1) = true :=
  coverC_sound (c := (b l (b l (b (b (b (b l (b (b (b s17 s12) (b s31 s5)) (b s18 (b s31 s12)))) s17) (b (b l (b s9 (b s27 s28))) s17)) (b (b (b l (b (b s18 (b s74 s17)) (b s18 s29))) (b l (b s4 s35))) (b (b l (b (b s29 s27) (b s29 s29))) s17)))))) (by decide +kernel)
theorem t9648 : cover 75 (IBox.mk 3 2 0 1 0 1 0 1) = true :=
  cover_of_split t9606 t9647
theorem t9649 : cover 76 (IBox.mk 1 1 0 1 0 1 0 1) = true :=
  cover_of_split t9537 t9648
theorem t9704 : cover 70 (IBox.mk 4 3 0 3 0 2 2 2) = true :=
  coverC_sound (c := (b s130 (b (b (b (b l s69) (b l (b s222 (b (b s3 (b l s94)) (b s3 (b l s56)))))) (b (b l s55) (b l (b (b s7 s7) (b (b s3 (b l s57)) (b s3 (b l (b s25 s84)))))))) (b (b (b l s85) (b l (b (b (b s156 (b l (b s110 (b s91 s91)))) (b s156 (b l (b s222 (b (b s1 s52) s199))))) (b s91 s2)))) (b (b l s82) (b l (b (b (b s74 (b l (b s222 (b s91 s2)))) (b s2 (b l (b (b s7 s3) s25)))) s25))))))) (by decide +kernel)
theorem t9705 : cover 69 (IBox.mk 4 3 1 3 0 3 2 2) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t9728 : cover 68 (IBox.mk 4 3 1 3 1 3 4 3) = true :=
  coverC_sound (c := (b (b (b l (b (b s89 s9) (b (b s67 (b l s41)) (b s67 (b l (b s30 s73)))))) s1) (b (b l (b (b (b s28 s3) (b (b l s24) s2)) (b (b s67 s2) (b (b l (b s16 s110)) s1)))) l))) (by decide +kernel)
theorem t9761 : cover 67 (IBox.mk 8 4 1 3 1 3 5 3) = true :=
  coverC_sound (c := (b (b l (b (b (b (b l (b (b (b s6 s3) (b s6 s27)) (b (b (b l s160) s132) (b (b l s203) s223)))) s189) (b (b l (b (b (b (b l s26) s29) (b (b l s63) (b l s31))) (b (b (b l s140) s78) (b (b l s140) s78)))) s2)) (b (b s78 l) (b s74 l)))) l)) (by decide +kernel)
theorem t9794 : cover 67 (IBox.mk 9 4 1 3 1 3 5 3) = true :=
  coverC_sound (c := (b (b l (b (b (b (b l (b (b (b (b l s63) (b l s159)) (b (b l s63) (b l s159))) (b (b s132 s78) (b (b l s161) (b l (b s62 l)))))) s1) (b (b l (b (b (b (b l s63) (b l s99)) (b (b l s63) (b l s41))) (b (b (b l s85) s189) (b (b l s85) s2)))) l)) s108)) l)) (by decide +kernel)
theorem t9795 : cover 68 (IBox.mk 4 3 1 3 1 3 5 3) = true :=
  cover_of_split t9761 t9794
theorem t9796 : cover 69 (IBox.mk 4 3 1 3 1 3 2 2) = true :=
  cover_of_split t9728 t9795
theorem t9797 : cover 70 (IBox.mk 4 3 1 3 0 2 2 2) = true :=
  cover_of_split t9705 t9796
theorem t9798 : cover 71 (IBox.mk 4 3 0 2 0 2 2 2) = true :=
  cover_of_split t9704 t9797
theorem t9831 : cover 70 (IBox.mk 5 3 0 3 0 2 2 2) = true :=
  coverC_sound (c := (b s16 (b (b (b s5 (b l (b (b s7 s7) (b (b s1 (b l s69)) (b s1 (b l s69)))))) (b s1 (b l (b (b s7 s28) (b (b s1 (b l s60)) s6))))) (b (b s13 (b l (b (b (b s1 (b l s69)) (b s1 (b l s47))) s25))) (b s1 (b l (b (b (b s1 s156) s14) s4))))))) (by decide +kernel)
theorem t9898 : cover 70 (IBox.mk 5 3 1 3 0 2 2 2) = true :=
  coverC_sound (c := (b l (b (b (b (b l (b (b (b s158 s1) (b s158 l)) (b (b (b l (b s16 (b s25 (b s2 s3)))) l) (b (b l (b s16 s171)) l)))) l) (b (b l (b (b (b (b l s56) l) (b (b l s176) l)) (b (b (b l (b s116 s39)) l) (b (b l s41) l)))) l)) (b (b (b l (b (b (b (b l (b (b (b (b l s63) s135) (b (b l (b s2 s25)) s2)) (b (b (b l s82) s1) (b s74 l)))) l) (b (b l (b (b s131 (b s207 l)) (b s70 s10))) l)) s30)) l) (b (b l (b (b (b (b l (b (b s37 s10) s30)) l) (b (b l s41) l)) s30)) l))))) (by decide +kernel)
theorem t9899 : cover 71 (IBox.mk 5 3 0 2 0 2 2 2) = true :=
  cover_of_split t9831 t9898
theorem t9900 : cover 72 (IBox.mk 2 2 0 2 0 2 2 2) = true :=
  cover_of_split t9798 t9899
theorem t9905 : cover 72 (IBox.mk 2 2 0 2 0 2 3 2) = true :=
  coverC_sound (c := (b (b (b s134 s85) s78) (b s163 s1))) (by decide +kernel)
theorem t9906 : cover 73 (IBox.mk 2 2 0 2 0 2 1 1) = true :=
  cover_of_split t9900 t9905
theorem t9933 : cover 68 (IBox.mk 4 3 0 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s69 s90) (b (b s16 (b (b s4 (b s63 s3)) (b s46 s238))) (b s16 s34))) (b (b s69 s90) (b (b s16 (b (b s46 (b s63 s24)) (b s46 (b (b s1 s32) s26)))) (b s16 (b s33 s58)))))) (by decide +kernel)
theorem t9936 : cover 66 (IBox.mk 8 4 0 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b s48 s25) (b s48 (b s5 s3)))) (by decide +kernel)
theorem t9969 : cover 65 (IBox.mk 8 4 1 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s16 s50) (b (b s16 (b (b s4 (b s4 s24)) (b s4 (b s4 s26)))) (b s16 (b s63 s63)))) (b s64 (b (b s16 (b (b s4 s235) (b s2 s11))) (b s16 (b s63 (b s1 s86)))))) (b (b s74 (b s85 (b (b (b s1 (b s1 s82)) s170) l))) (b s13 (b s82 (b (b s91 s23) l)))))) (by decide +kernel)
theorem t10008 : cover 65 (IBox.mk 8 4 1 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b s169 (b (b s25 s65) s56)) (b s169 (b (b s32 s95) s56))) (b (b (b s49 s139) (b (b (b (b s4 (b s85 s4)) (b s4 s227)) s10) (b (b (b s4 s166) (b s4 (b s58 s26))) s25))) (b s163 (b (b (b (b s2 s227) (b s2 s227)) s1) (b (b (b s4 (b s20 s26)) (b s4 (b s4 s26))) s25)))))) (by decide +kernel)
theorem t10009 : cover 66 (IBox.mk 8 4 1 4 2 3 5 3) = true :=
  cover_of_split t9969 t10008
theorem t10010 : cover 67 (IBox.mk 8 4 0 3 2 3 5 3) = true :=
  cover_of_split t9936 t10009
theorem t10013 : cover 66 (IBox.mk 9 4 0 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b s48 s10) (b s48 s9))) (by decide +kernel)
theorem t10038 : cover 65 (IBox.mk 9 4 1 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b s64 (b (b s16 (b (b s2 s11) (b s2 s30))) (b s16 (b (b s1 s86) (b s10 s86))))) (b s118 (b (b s95 (b s159 s159)) (b s16 (b s59 s59))))) (b (b s1 s133) s198))) (by decide +kernel)
theorem t10073 : cover 65 (IBox.mk 9 4 1 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b s169 (b (b s16 s95) s57)) (b s169 (b (b s16 (b s33 s58)) s57))) (b (b s163 (b (b (b (b s2 (b s49 s49)) (b s1 s162)) l) (b (b (b s4 (b s10 s201)) (b s4 (b s10 s13))) s4))) (b s133 (b (b (b (b s1 s162) s170) l) (b (b (b s4 s96) s45) s10)))))) (by decide +kernel)
theorem t10074 : cover 66 (IBox.mk 9 4 1 4 2 3 5 3) = true :=
  cover_of_split t10038 t10073
theorem t10075 : cover 67 (IBox.mk 9 4 0 3 2 3 5 3) = true :=
  cover_of_split t10013 t10074
theorem t10076 : cover 68 (IBox.mk 4 3 0 3 2 3 5 3) = true :=
  cover_of_split t10010 t10075
theorem t10077 : cover 69 (IBox.mk 4 3 0 3 2 3 2 2) = true :=
  cover_of_split t9933 t10076
theorem t10088 : cover 68 (IBox.mk 4 3 0 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s238 s206) (b s238 (b s61 s17)))) (by decide +kernel)
theorem t10091 : cover 66 (IBox.mk 8 4 0 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b s51 s48) s107)) (by decide +kernel)
theorem t10128 : cover 65 (IBox.mk 8 4 1 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b (b s25 s81) (b s86 s81)) (b (b (b s69 (b s25 s9)) (b (b s168 (b (b s2 s167) (b s1 (b s1 s49)))) (b s16 (b (b s44 s227) (b s44 s227))))) (b (b s47 (b s25 s89)) (b (b (b s58 s63) (b s199 s91)) (b s16 (b (b s44 s227) (b s2 s227)))))))) (by decide +kernel)
theorem t10155 : cover 65 (IBox.mk 8 4 1 4 7 4 5 3) = true :=
  coverC_sound (c := (b s34 (b (b (b (b s25 s51) s80) (b (b s16 (b (b s23 (b s5 s26)) (b s23 (b s2 s26)))) (b s16 s34))) (b (b (b s25 s51) s80) (b (b s16 (b (b s4 (b s2 s201)) (b s4 s79))) (b s16 (b s106 s106))))))) (by decide +kernel)
theorem t10156 : cover 66 (IBox.mk 8 4 1 4 3 3 5 3) = true :=
  cover_of_split t10128 t10155
theorem t10157 : cover 67 (IBox.mk 8 4 0 3 3 3 5 3) = true :=
  cover_of_split t10091 t10156
theorem t10160 : cover 66 (IBox.mk 9 4 0 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b s51 s48) s107)) (by decide +kernel)
theorem t10191 : cover 65 (IBox.mk 9 4 1 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b (b s86 s81) (b s86 s81)) (b (b (b s139 s69) (b (b (b s63 (b s10 s89)) s103) (b s16 (b (b s2 s213) (b s2 (b s73 s10)))))) (b (b s85 s171) (b (b (b (b s10 s86) (b s10 s86)) s25) (b s16 (b s159 (b s1 s20)))))))) (by decide +kernel)
theorem t10216 : cover 65 (IBox.mk 9 4 1 4 7 4 5 3) = true :=
  coverC_sound (c := (b s34 (b (b (b (b s25 s51) (b s4 s84)) (b (b s16 (b s110 s110)) (b s16 (b s106 s106)))) (b (b s69 s90) (b (b s16 s71) (b s16 (b s106 s106))))))) (by decide +kernel)
theorem t10217 : cover 66 (IBox.mk 9 4 1 4 3 3 5 3) = true :=
  cover_of_split t10191 t10216
theorem t10218 : cover 67 (IBox.mk 9 4 0 3 3 3 5 3) = true :=
  cover_of_split t10160 t10217
theorem t10219 : cover 68 (IBox.mk 4 3 0 3 3 3 5 3) = true :=
  cover_of_split t10157 t10218
theorem t10220 : cover 69 (IBox.mk 4 3 0 3 3 3 2 2) = true :=
  cover_of_split t10088 t10219
theorem t10221 : cover 70 (IBox.mk 4 3 0 3 1 2 2 2) = true :=
  cover_of_split t10077 t10220
theorem t10250 : cover 67 (IBox.mk 8 4 1 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s45 (b (b s177 s102) (b s239 s177))) (b s16 (b s36 (b s8 s22)))) (b (b s16 (b (b s211 s104) (b s102 (b s80 s126)))) (b s16 (b s30 s36))))) (by decide +kernel)
theorem t10273 : cover 66 (IBox.mk 9 4 2 4 2 3 4 3) = true :=
  coverC_sound (c := (b (b s109 (b (b s93 (b s111 s80)) (b s93 s93))) (b s16 (b (b s219 s8) (b (b (b l s32) s2) (b s126 s1)))))) (by decide +kernel)
theorem t10292 : cover 66 (IBox.mk 9 4 3 4 2 3 4 3) = true :=
  coverC_sound (c := (b (b s45 (b (b s206 s102) (b s93 s239))) (b s16 (b s36 (b s219 s22))))) (by decide +kernel)
theorem t10293 : cover 67 (IBox.mk 9 4 1 3 2 3 4 3) = true :=
  cover_of_split t10273 t10292
theorem t10294 : cover 68 (IBox.mk 4 3 1 3 2 3 4 3) = true :=
  cover_of_split t10250 t10293
theorem t10321 : cover 62 (IBox.mk 16 5 4 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b s108 s55) (b (b (b s57 s61) (b s64 s114)) (b (b (b s32 s84) s57) (b s64 s64)))) (b s16 (b (b s81 s102) (b s81 s102))))) (by decide +kernel)
theorem t10342 : cover 62 (IBox.mk 16 5 5 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b s109 (b (b (b s40 s94) s53) (b (b s40 (b s50 s16)) s187))) (b s16 (b (b s183 (b s17 s21)) s174)))) (by decide +kernel)
theorem t10343 : cover 63 (IBox.mk 16 5 2 4 4 4 10 4) = true :=
  cover_of_split t10321 t10342
theorem t10376 : cover 62 (IBox.mk 17 5 4 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b s55 (b s25 s86)) (b (b (b s160 s57) (b s193 s64)) (b (b s160 s57) (b s121 (b s16 s225))))) (b s16 (b (b (b s80 s63) s177) (b (b s56 (b s1 s32)) (b (b s50 s16) s80)))))) (by decide +kernel)
theorem t10401 : cover 62 (IBox.mk 17 5 5 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b s125 (b s8 s46)) (b (b s137 (b s40 s43)) (b s122 s123))) (b s16 (b s174 (b s101 (b (b s2 s116) s17)))))) (by decide +kernel)
theorem t10402 : cover 63 (IBox.mk 17 5 2 4 4 4 10 4) = true :=
  cover_of_split t10376 t10401
theorem t10403 : cover 64 (IBox.mk 8 4 2 4 4 4 10 4) = true :=
  cover_of_split t10343 t10402
theorem t10434 : cover 64 (IBox.mk 8 4 2 4 4 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b s74 s1) s136) l) (b (b (b s220 s141) (b s220 s141)) l)) (b s76 s150)) (b (b s144 (b (b (b (b s82 s40) (b s152 s40)) (b s163 s142)) l)) (b s152 (b s175 l))))) (by decide +kernel)
theorem t10435 : cover 65 (IBox.mk 8 4 2 4 4 4 5 3) = true :=
  cover_of_split t10403 t10434
theorem t10466 : cover 64 (IBox.mk 8 4 2 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s16 (b (b s8 s46) (b s86 s219))) s64) (b (b s16 (b s125 s55)) s111)) (b (b (b s16 (b (b s86 s87) (b s105 s124))) s173) (b (b s16 (b (b s86 s8) (b s87 s86))) s64)))) (by decide +kernel)
theorem t10501 : cover 62 (IBox.mk 16 5 4 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s203 s143) s122) (b (b s140 s160) s122)) s30) (b (b (b s195 (b s114 s80)) (b s195 s93)) (b s208 s136)))) (by decide +kernel)
theorem t10522 : cover 62 (IBox.mk 16 5 5 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s209 s209) l) (b (b (b (b s176 s17) s154) (b (b s99 s80) (b s49 s31))) s30))) (by decide +kernel)
theorem t10523 : cover 63 (IBox.mk 16 5 2 4 5 4 11 4) = true :=
  cover_of_split t10501 t10522
theorem t10558 : cover 62 (IBox.mk 17 5 4 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s140 s160) s122) (b (b s40 (b s16 s46)) (b s40 (b s16 s73)))) s44) (b (b (b s195 s93) (b s195 (b s64 s56))) (b s136 s4)))) (by decide +kernel)
theorem t10579 : cover 62 (IBox.mk 17 5 5 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s123 s142) (b s123 s138)) l) (b (b (b (b s216 s80) (b s43 s4)) (b (b s140 s80) s53)) s30))) (by decide +kernel)
theorem t10580 : cover 63 (IBox.mk 17 5 2 4 5 4 11 4) = true :=
  cover_of_split t10558 t10579
theorem t10581 : cover 64 (IBox.mk 8 4 2 4 5 4 11 4) = true :=
  cover_of_split t10523 t10580
theorem t10582 : cover 65 (IBox.mk 8 4 2 4 5 4 5 3) = true :=
  cover_of_split t10466 t10581
theorem t10583 : cover 66 (IBox.mk 8 4 2 4 2 3 5 3) = true :=
  cover_of_split t10435 t10582
theorem t10618 : cover 65 (IBox.mk 8 4 3 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s45 (b (b (b s73 s10) s13) (b s20 s13))) (b s16 (b (b s7 s23) (b (b s1 s21) s4)))) (b s121 s112)) (b (b (b (b s44 (b s46 s1)) (b (b (b l s75) s52) (b s132 s74))) (b s16 (b (b (b s10 s17) s4) (b (b s10 s180) s44)))) (b s121 (b s16 (b s84 s194))))) (b s148 (b s189 s1)))) (by decide +kernel)
theorem t10655 : cover 65 (IBox.mk 8 4 3 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b s30 s36)) s114) (b s173 s94)) (b (b (b s16 (b s125 (b s8 s46))) s64) (b s129 s114))) (b (b (b (b (b s148 (b s189 s1)) l) (b s190 l)) s120) (b (b (b s175 l) (b (b (b s224 s44) (b (b s43 s10) s20)) l)) (b s73 s144))))) (by decide +kernel)
theorem t10656 : cover 66 (IBox.mk 8 4 3 4 2 3 5 3) = true :=
  cover_of_split t10618 t10655
theorem t10657 : cover 67 (IBox.mk 8 4 1 3 2 3 5 3) = true :=
  cover_of_split t10583 t10656
theorem t10696 : cover 62 (IBox.mk 18 5 4 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s89 s87) (b s86 s104)) (b (b (b (b s16 s46) s57) (b s121 (b s16 s153))) (b (b (b s16 s10) s69) (b s121 s119)))) (b s41 (b (b s101 s93) (b s195 (b s64 s94)))))) (by decide +kernel)
theorem t10731 : cover 62 (IBox.mk 18 5 5 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b s21 s2) s8) (b s124 (b s126 s2))) (b (b s122 s123) (b s122 (b s147 s40)))) (b s45 (b (b (b s111 s80) (b s99 s80)) (b s93 s214))))) (by decide +kernel)
theorem t10732 : cover 63 (IBox.mk 18 5 2 4 4 4 10 4) = true :=
  cover_of_split t10696 t10731
theorem t10755 : cover 61 (IBox.mk 19 5 4 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b s105 s211) (b s105 s102)) (b (b (b s140 (b s32 s25)) (b (b s45 s30) s119)) (b (b s40 (b s16 s46)) (b (b s41 s1) s119))))) (by decide +kernel)
theorem t10774 : cover 61 (IBox.mk 19 5 4 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b s62 s106) (b (b s195 (b s129 (b s50 s16))) (b s195 (b (b s16 (b s30 s16)) s64))))) (by decide +kernel)
theorem t10775 : cover 62 (IBox.mk 19 5 4 5 4 4 10 4) = true :=
  cover_of_split t10755 t10774
theorem t10812 : cover 62 (IBox.mk 19 5 5 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s104 s124) (b (b s80 s126) s98)) (b (b s122 s141) (b (b s40 (b s16 s73)) s141))) (b s109 (b (b (b s64 s56) s214) (b (b s64 s111) (b s121 s56)))))) (by decide +kernel)
theorem t10813 : cover 63 (IBox.mk 19 5 2 4 4 4 10 4) = true :=
  cover_of_split t10775 t10812
theorem t10814 : cover 64 (IBox.mk 9 4 2 4 4 4 10 4) = true :=
  cover_of_split t10732 t10813
theorem t10833 : cover 64 (IBox.mk 9 4 2 4 4 4 11 4) = true :=
  coverC_sound (c := (b (b (b s40 (b (b (b s167 s132) (b s167 s132)) l)) s142) (b (b s40 (b (b (b s92 s223) (b s13 s78)) l)) s132))) (by decide +kernel)
theorem t10834 : cover 65 (IBox.mk 9 4 2 4 4 4 5 3) = true :=
  cover_of_split t10814 t10833
theorem t10859 : cover 63 (IBox.mk 18 5 2 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s105 s104) (b s105 (b s17 s21)))) (b s16 (b s30 s62))) (b (b s16 (b s179 (b s104 s124))) s173))) (by decide +kernel)
theorem t10886 : cover 63 (IBox.mk 19 5 2 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s105 s102) (b s238 s102))) (b s16 (b s36 (b s22 s46)))) (b (b s16 (b (b (b s17 s21) s98) (b s102 (b s17 s126)))) s217))) (by decide +kernel)
theorem t10887 : cover 64 (IBox.mk 9 4 2 4 5 4 10 4) = true :=
  cover_of_split t10859 t10886
theorem t10914 : cover 62 (IBox.mk 18 5 4 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s40 (b s16 s10)) (b (b s45 l) s140)) (b (b s40 s140) s230)) s4) (b (b (b (b s69 s94) (b s64 s114)) (b (b s69 s56) (b s64 s64))) s16))) (by decide +kernel)
theorem t10937 : cover 62 (IBox.mk 18 5 5 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s123 s132) (b s123 s132)) l) (b (b (b (b s40 s56) s53) (b (b s40 s114) s187)) s1))) (by decide +kernel)
theorem t10938 : cover 63 (IBox.mk 18 5 2 4 5 4 11 4) = true :=
  cover_of_split t10914 t10937
theorem t10967 : cover 62 (IBox.mk 19 5 4 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s161 s40) (b (b (b s83 s84) l) s40)) (b s220 (b s72 s40))) s1) (b (b (b (b (b s32 s46) s56) (b s64 s71)) (b (b (b s16 s10) (b s23 s25)) (b s121 (b s16 s225)))) s16))) (by decide +kernel)
theorem t10990 : cover 62 (IBox.mk 19 5 5 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s147 s40) s78) s145) l) (b (b (b s122 (b s40 s75)) (b s122 s123)) l))) (by decide +kernel)
theorem t10991 : cover 63 (IBox.mk 19 5 2 4 5 4 11 4) = true :=
  cover_of_split t10967 t10990
theorem t10992 : cover 64 (IBox.mk 9 4 2 4 5 4 11 4) = true :=
  cover_of_split t10938 t10991
theorem t10993 : cover 65 (IBox.mk 9 4 2 4 5 4 5 3) = true :=
  cover_of_split t10887 t10992
theorem t10994 : cover 66 (IBox.mk 9 4 2 4 2 3 5 3) = true :=
  cover_of_split t10834 t10993
theorem t11035 : cover 64 (IBox.mk 9 4 3 4 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b s84 (b s23 s2)) (b (b s132 s13) (b s132 s2))) (b s16 (b (b (b s22 s31) s44) (b (b s75 s159) s224)))) (b (b (b s4 s22) s30) (b s16 (b s194 s194)))) (b (b (b (b s9 s9) (b s155 s155)) (b s117 (b (b s215 (b s43 s10)) (b (b s40 (b s2 s30)) s53)))) (b (b (b s22 s38) s73) (b s16 (b (b s20 s2) s68)))))) (by decide +kernel)
theorem t11036 : cover 64 (IBox.mk 9 4 3 4 4 4 11 4) = true :=
  coverC_sound (c := (b s136 s4)) (by decide +kernel)
theorem t11037 : cover 65 (IBox.mk 9 4 3 4 4 4 5 3) = true :=
  cover_of_split t11035 t11036
theorem t11070 : cover 64 (IBox.mk 9 4 3 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s16 (b (b (b s21 s2) s8) (b s124 (b s21 s2)))) s64) (b (b s16 s118) s64)) (b (b (b s16 (b (b s124 s204) (b s98 s204))) s173) (b (b s16 (b s103 s103)) s64)))) (by decide +kernel)
theorem t11091 : cover 64 (IBox.mk 9 4 3 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s40 (b (b (b s53 s13) (b (b s147 s10) s13)) l)) s138) (b (b s40 (b (b (b (b s76 s49) s13) (b (b s76 s43) s92)) l)) s132))) (by decide +kernel)
theorem t11092 : cover 65 (IBox.mk 9 4 3 4 5 4 5 3) = true :=
  cover_of_split t11070 t11091
theorem t11093 : cover 66 (IBox.mk 9 4 3 4 2 3 5 3) = true :=
  cover_of_split t11037 t11092
theorem t11094 : cover 67 (IBox.mk 9 4 1 3 2 3 5 3) = true :=
  cover_of_split t10994 t11093
theorem t11095 : cover 68 (IBox.mk 4 3 1 3 2 3 5 3) = true :=
  cover_of_split t10657 t11094
theorem t11096 : cover 69 (IBox.mk 4 3 1 3 2 3 2 2) = true :=
  cover_of_split t10294 t11095
theorem t11109 : cover 68 (IBox.mk 4 3 1 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s206 s102) (b s240 s206))) (by decide +kernel)
theorem t11116 : cover 64 (IBox.mk 8 4 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b s174 s174)) (by decide +kernel)
theorem t11141 : cover 62 (IBox.mk 16 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s165 s124) (b s98 s98)) (b (b (b s161 s40) s141) (b s220 (b s152 s40)))) (b s109 (b (b (b s40 s171) s123) (b (b s40 s47) s123))))) (by decide +kernel)
theorem t11160 : cover 62 (IBox.mk 16 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b s179 s179) (b (b s74 s1) s46)) (b s45 (b (b (b s40 s43) (b s1 s49)) (b s123 s78))))) (by decide +kernel)
theorem t11161 : cover 63 (IBox.mk 16 5 2 4 6 4 11 4) = true :=
  cover_of_split t11141 t11160
theorem t11186 : cover 62 (IBox.mk 17 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s98 (b s17 s21)) (b (b s17 s24) s18)) (b (b (b s82 s40) s142) (b (b s49 s161) s138))) (b s192 (b (b (b s40 s139) s123) (b (b s40 (b s32 s1)) s123))))) (by decide +kernel)
theorem t11205 : cover 62 (IBox.mk 17 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s98 s124) (b (b s17 s21) s98)) s60) (b s109 (b (b s123 s78) s145)))) (by decide +kernel)
theorem t11206 : cover 63 (IBox.mk 17 5 2 4 6 4 11 4) = true :=
  cover_of_split t11186 t11205
theorem t11207 : cover 64 (IBox.mk 8 4 2 4 6 4 11 4) = true :=
  cover_of_split t11161 t11206
theorem t11208 : cover 65 (IBox.mk 8 4 2 4 6 4 5 3) = true :=
  cover_of_split t11116 t11207
theorem t11209 : cover 64 (IBox.mk 8 4 2 4 7 4 10 4) = true :=
  coverC_sound (c := s192) (by decide +kernel)
theorem t11240 : cover 63 (IBox.mk 16 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s102 s178) (b (b (b s1 s84) s17) s178))) (b s16 (b (b s105 s87) (b s105 s124)))) (b (b s16 (b (b s154 s4) (b (b s10 s74) s44))) (b s16 (b (b s219 s46) (b (b s21 s2) s4)))))) (by decide +kernel)
theorem t11271 : cover 63 (IBox.mk 17 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b s63 s17) s178) (b (b s58 s17) (b (b s4 s73) s17)))) (b s16 (b (b s105 s124) (b s105 s124)))) (b (b s16 (b (b s96 s44) s130)) (b s16 (b (b s87 s4) (b s124 s23)))))) (by decide +kernel)
theorem t11272 : cover 64 (IBox.mk 8 4 2 4 7 4 11 4) = true :=
  cover_of_split t11240 t11271
theorem t11273 : cover 65 (IBox.mk 8 4 2 4 7 4 5 3) = true :=
  cover_of_split t11209 t11272
theorem t11274 : cover 66 (IBox.mk 8 4 2 4 3 3 5 3) = true :=
  cover_of_split t11208 t11273
theorem t11301 : cover 65 (IBox.mk 8 4 3 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s17 s12) s98) (b s102 (b s17 s31))) (b (b (b (b (b (b (b s21 s2) s4) s47) s73) s64) (b (b s118 l) s40)) (b (b (b (b s103 s103) s1) (b s45 s16)) (b (b s143 l) s40))))) (by decide +kernel)
theorem t11324 : cover 65 (IBox.mk 8 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b s109 (b (b (b s112 s129) (b s64 s186)) (b (b (b s16 (b s194 s194)) (b s16 s185)) (b s64 s186))))) (by decide +kernel)
theorem t11325 : cover 66 (IBox.mk 8 4 3 4 3 3 5 3) = true :=
  cover_of_split t11301 t11324
theorem t11326 : cover 67 (IBox.mk 8 4 1 3 3 3 5 3) = true :=
  cover_of_split t11274 t11325
theorem t11337 : cover 64 (IBox.mk 9 4 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b s177 s102) (b s206 s206))) (by decide +kernel)
theorem t11358 : cover 62 (IBox.mk 18 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s81 s102) (b s81 s102)) (b (b s167 s223) (b s221 s78))) (b s192 (b s146 s146)))) (by decide +kernel)
theorem t11377 : cover 62 (IBox.mk 18 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s18 (b s17 s21)) (b s102 (b s180 s17))) s16) (b s192 (b s145 s145)))) (by decide +kernel)
theorem t11378 : cover 63 (IBox.mk 18 5 2 4 6 4 11 4) = true :=
  cover_of_split t11358 t11377
theorem t11401 : cover 62 (IBox.mk 19 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s81 s102) (b s81 s177)) (b (b s92 s78) (b s13 s78))) (b (b (b s46 s219) (b s46 s219)) (b (b (b s161 s40) s123) (b s220 s123))))) (by decide +kernel)
theorem t11416 : cover 62 (IBox.mk 19 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s102 s178) (b s102 s178)) s16) (b (b s36 (b s8 s22)) (b (b s141 s13) (b (b s152 s40) s2))))) (by decide +kernel)
theorem t11417 : cover 63 (IBox.mk 19 5 2 4 6 4 11 4) = true :=
  cover_of_split t11401 t11416
theorem t11418 : cover 64 (IBox.mk 9 4 2 4 6 4 11 4) = true :=
  cover_of_split t11378 t11417
theorem t11419 : cover 65 (IBox.mk 9 4 2 4 6 4 5 3) = true :=
  cover_of_split t11337 t11418
theorem t11420 : cover 64 (IBox.mk 9 4 2 4 7 4 10 4) = true :=
  coverC_sound (c := (b s39 s226)) (by decide +kernel)
theorem t11451 : cover 63 (IBox.mk 18 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b s16 s228) (b s83 s17)) (b (b s83 s26) (b s76 s80)))) (b s16 (b (b s105 s124) (b s105 s124)))) (b (b s16 (b (b s35 s44) (b s224 s44))) (b s16 (b (b s204 s23) (b s204 s23)))))) (by decide +kernel)
theorem t11482 : cover 63 (IBox.mk 19 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b s83 s58) s215) (b (b s49 s50) s215))) (b s16 (b (b s105 s124) (b s105 s98)))) (b (b s16 (b (b (b s75 s1) s224) (b s53 s224))) (b s16 (b (b s204 s23) (b s204 s23)))))) (by decide +kernel)
theorem t11483 : cover 64 (IBox.mk 9 4 2 4 7 4 11 4) = true :=
  cover_of_split t11451 t11482
theorem t11484 : cover 65 (IBox.mk 9 4 2 4 7 4 5 3) = true :=
  cover_of_split t11420 t11483
theorem t11485 : cover 66 (IBox.mk 9 4 2 4 3 3 5 3) = true :=
  cover_of_split t11419 t11484
theorem t11520 : cover 65 (IBox.mk 9 4 3 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b s174 s174) (b (b (b (b (b (b s79 s4) (b (b s1 s21) s4)) l) (b s109 s16)) (b s181 (b s45 l))) (b (b (b (b s128 (b s154 s4)) l) (b s192 s116)) (b s181 s42))))) (by decide +kernel)
theorem t11543 : cover 65 (IBox.mk 9 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b s192 (b (b (b (b s16 (b s194 s194)) s88) (b s121 s64)) (b (b (b s16 (b s83 s46)) s88) (b s121 s119))))) (by decide +kernel)
theorem t11544 : cover 66 (IBox.mk 9 4 3 4 3 3 5 3) = true :=
  cover_of_split t11520 t11543
theorem t11545 : cover 67 (IBox.mk 9 4 1 3 3 3 5 3) = true :=
  cover_of_split t11485 t11544
theorem t11546 : cover 68 (IBox.mk 4 3 1 3 3 3 5 3) = true :=
  cover_of_split t11326 t11545
theorem t11547 : cover 69 (IBox.mk 4 3 1 3 3 3 2 2) = true :=
  cover_of_split t11109 t11546
theorem t11548 : cover 70 (IBox.mk 4 3 1 3 1 2 2 2) = true :=
  cover_of_split t11096 t11547
theorem t11549 : cover 71 (IBox.mk 4 3 0 2 1 2 2 2) = true :=
  cover_of_split t10221 t11548
theorem t11586 : cover 68 (IBox.mk 5 3 0 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s69 s90) (b (b s95 (b (b s46 (b s80 s63)) (b s46 (b s56 s63)))) (b s16 s168))) (b (b s90 (b s25 s23)) (b (b (b s20 s33) (b (b s46 (b s56 s63)) (b s46 (b s57 s63)))) (b s16 (b (b s1 s219) (b s1 s86))))))) (by decide +kernel)
theorem t11587 : cover 66 (IBox.mk 10 4 0 4 2 3 5 3) = true :=
  coverC_sound (c := (b s139 s69)) (by decide +kernel)
theorem t11606 : cover 65 (IBox.mk 10 4 1 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s83 s16) (b (b s95 (b (b s1 s20) s91)) (b s16 (b (b s10 s23) (b s1 (b s10 s13)))))) (b (b s49 s16) (b (b s95 (b s91 s3)) (b s16 (b (b s1 s96) s188))))) (b (b s1 (b l s82)) s199))) (by decide +kernel)
theorem t11633 : cover 65 (IBox.mk 10 4 1 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s63 s63) (b (b s16 s168) s57)) (b (b s63 s63) (b (b s16 s168) s57))) (b (b s167 (b (b (b s91 s91) l) (b (b s237 s237) s1))) (b (b l s82) (b s85 (b (b (b s2 s30) s159) l)))))) (by decide +kernel)
theorem t11634 : cover 66 (IBox.mk 10 4 1 4 2 3 5 3) = true :=
  cover_of_split t11606 t11633
theorem t11635 : cover 67 (IBox.mk 10 4 0 3 2 3 5 3) = true :=
  cover_of_split t11587 t11634
theorem t11676 : cover 67 (IBox.mk 11 4 0 3 2 3 5 3) = true :=
  coverC_sound (c := (b (b s85 s171) (b (b (b (b (b s49 (b s25 s10)) (b (b s168 s25) (b s16 (b s188 s188)))) (b (b s49 s49) (b (b (b s50 s23) s25) (b s16 (b s50 s23))))) s113) (b (b (b (b s58 s63) (b (b s16 s168) s57)) (b (b s50 s63) (b (b s16 (b s151 s151)) s57))) (b (b s13 (b s85 (b (b (b s1 s20) s91) l))) (b s2 (b s82 (b (b s91 s3) l)))))))) (by decide +kernel)
theorem t11677 : cover 68 (IBox.mk 5 3 0 3 2 3 5 3) = true :=
  cover_of_split t11635 t11676
theorem t11678 : cover 69 (IBox.mk 5 3 0 3 2 3 2 2) = true :=
  cover_of_split t11586 t11677
theorem t11689 : cover 68 (IBox.mk 5 3 0 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s238 (b s57 s17)) (b s169 (b s57 s17)))) (by decide +kernel)
theorem t11692 : cover 66 (IBox.mk 10 4 0 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b s157 s25) (b s25 (b s3 s13)))) (by decide +kernel)
theorem t11715 : cover 65 (IBox.mk 10 4 1 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b (b s86 s81) (b s86 s81)) (b (b (b s85 (b s25 s10)) (b (b (b (b s10 s68) s59) s25) (b s95 (b s199 s91)))) (b (b s85 s139) (b (b (b (b s10 s23) (b s10 s23)) s4) (b s95 s84)))))) (by decide +kernel)
theorem t11740 : cover 65 (IBox.mk 10 4 1 4 7 4 5 3) = true :=
  coverC_sound (c := (b (b s62 s62) (b (b (b s69 s90) (b (b s16 (b s45 s237)) (b s16 (b s11 s11)))) (b (b s69 s90) (b (b s16 (b s237 s237)) (b s16 (b s11 s11))))))) (by decide +kernel)
theorem t11741 : cover 66 (IBox.mk 10 4 1 4 3 3 5 3) = true :=
  cover_of_split t11715 t11740
theorem t11742 : cover 67 (IBox.mk 10 4 0 3 3 3 5 3) = true :=
  cover_of_split t11692 t11741
theorem t11745 : cover 66 (IBox.mk 11 4 0 4 3 3 5 3) = true :=
  coverC_sound (c := (b s69 s69)) (by decide +kernel)
theorem t11780 : cover 66 (IBox.mk 11 4 1 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s86 s81) (b s86 s81)) (b (b s164 (b (b (b (b s10 s23) s11) s1) (b s95 s25))) (b s164 (b (b s100 s1) (b s95 s46))))) (b (b s62 s106) (b (b (b s47 s90) (b (b s16 (b s188 s23)) (b s16 (b s11 s11)))) (b (b s139 s63) (b (b s16 s222) (b s16 s100))))))) (by decide +kernel)
theorem t11781 : cover 67 (IBox.mk 11 4 0 3 3 3 5 3) = true :=
  cover_of_split t11745 t11780
theorem t11782 : cover 68 (IBox.mk 5 3 0 3 3 3 5 3) = true :=
  cover_of_split t11742 t11781
theorem t11783 : cover 69 (IBox.mk 5 3 0 3 3 3 2 2) = true :=
  cover_of_split t11689 t11782
theorem t11784 : cover 70 (IBox.mk 5 3 0 3 1 2 2 2) = true :=
  cover_of_split t11678 t11783
theorem t11811 : cover 66 (IBox.mk 10 4 2 4 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s36 (b s219 s22)) (b (b (b (b s16 s65) s56) (b s64 s94)) (b (b (b s16 (b s20 s33)) s57) (b s173 s114)))) (b s16 (b s179 (b s241 s124))))) (by decide +kernel)
theorem t11836 : cover 66 (IBox.mk 10 4 3 4 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s30 s36) (b (b s93 s214) (b (b s64 s94) (b s41 s80)))) (b s16 (b (b s242 s219) (b s124 s242))))) (by decide +kernel)
theorem t11837 : cover 67 (IBox.mk 10 4 1 3 2 3 4 3) = true :=
  cover_of_split t11811 t11836
theorem t11870 : cover 65 (IBox.mk 11 4 2 4 4 4 4 3) = true :=
  coverC_sound (c := (b (b (b (b s24 s1) s243) (b s197 s124)) (b (b (b (b s16 (b s58 (b s10 s8))) s57) (b (b s16 (b s108 s125)) s64)) (b (b (b s16 (b (b s10 (b s24 s2)) s196)) s64) (b (b s16 (b (b s219 s46) (b s87 s243))) s64))))) (by decide +kernel)
theorem t11879 : cover 65 (IBox.mk 11 4 2 4 5 4 4 3) = true :=
  coverC_sound (c := (b s16 (b (b s202 s244) (b (b s80 s24) s211)))) (by decide +kernel)
theorem t11880 : cover 66 (IBox.mk 11 4 2 4 2 3 4 3) = true :=
  cover_of_split t11870 t11879
theorem t11909 : cover 66 (IBox.mk 11 4 3 4 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b (b s8 s22) (b (b s126 s1) s8)) (b (b (b s64 s111) (b s41 s56)) (b (b (b s16 s90) s64) (b s41 s111)))) (b s16 (b s179 (b s244 s124))))) (by decide +kernel)
theorem t11910 : cover 67 (IBox.mk 11 4 1 3 2 3 4 3) = true :=
  cover_of_split t11880 t11909
theorem t11911 : cover 68 (IBox.mk 5 3 1 3 2 3 4 3) = true :=
  cover_of_split t11837 t11910
theorem t11932 : cover 61 (IBox.mk 20 5 4 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b s197 s177) (b s238 (b s61 s80))) (b (b (b s161 (b s16 s10)) (b s115 s64)) (b (b s85 s140) (b s115 (b s65 s16)))))) (by decide +kernel)
theorem t11955 : cover 61 (IBox.mk 20 5 4 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b s22 s8) (b s22 s86)) (b (b (b s69 s94) (b (b s16 s143) s64)) (b (b s69 s56) (b (b s16 (b s84 s25)) (b s16 s99)))))) (by decide +kernel)
theorem t11956 : cover 62 (IBox.mk 20 5 4 5 4 4 10 4) = true :=
  cover_of_split t11932 t11955
theorem t11973 : cover 61 (IBox.mk 20 5 5 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b s102 s183) (b s206 s178)) (b (b (b (b s153 l) s140) s141) (b (b s72 s40) s141)))) (by decide +kernel)
theorem t11990 : cover 61 (IBox.mk 20 5 5 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b s125 (b s8 s46)) (b (b (b (b s16 s60) s64) (b s140 s64)) (b (b s64 s71) s137)))) (by decide +kernel)
theorem t11991 : cover 62 (IBox.mk 20 5 5 5 4 4 10 4) = true :=
  cover_of_split t11973 t11990
theorem t11992 : cover 63 (IBox.mk 20 5 2 4 4 4 10 4) = true :=
  cover_of_split t11956 t11991
theorem t12015 : cover 61 (IBox.mk 21 5 4 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b s238 s93) (b (b s63 s24) (b s64 s94))) (b (b (b s85 s140) (b (b s71 l) (b s41 s16))) (b s220 (b (b (b s237 s25) l) (b (b s11 s11) s25)))))) (by decide +kernel)
theorem t12036 : cover 61 (IBox.mk 21 5 4 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b s46 (b (b l s32) s2)) (b s46 s124)) (b (b (b s69 s56) (b (b s16 s69) s129)) (b (b s47 s69) (b (b s16 (b s25 s23)) (b s16 (b s11 s11))))))) (by decide +kernel)
theorem t12037 : cover 62 (IBox.mk 21 5 4 5 4 4 10 4) = true :=
  cover_of_split t12015 t12036
theorem t12064 : cover 61 (IBox.mk 21 5 5 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b s111 s80) (b s99 s80)) (b s93 (b s41 s80))) (b (b (b s72 (b s117 l)) (b s152 s40)) (b (b s72 (b (b s30 s116) l)) s132)))) (by decide +kernel)
theorem t12085 : cover 61 (IBox.mk 21 5 5 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b s126 s2) s219) (b s124 s87)) (b (b (b s64 s186) s137) (b (b s64 (b s16 (b s44 s84))) s137)))) (by decide +kernel)
theorem t12086 : cover 62 (IBox.mk 21 5 5 5 4 4 10 4) = true :=
  cover_of_split t12064 t12085
theorem t12087 : cover 63 (IBox.mk 21 5 2 4 4 4 10 4) = true :=
  cover_of_split t12037 t12086
theorem t12088 : cover 64 (IBox.mk 10 4 2 4 4 4 10 4) = true :=
  cover_of_split t11992 t12087
theorem t12101 : cover 64 (IBox.mk 10 4 2 4 4 4 11 4) = true :=
  coverC_sound (c := (b (b (b s161 (b (b (b s13 s78) s170) l)) s132) (b (b s85 (b (b s170 s91) l)) s132))) (by decide +kernel)
theorem t12102 : cover 65 (IBox.mk 10 4 2 4 4 4 5 3) = true :=
  cover_of_split t12088 t12101
theorem t12133 : cover 63 (IBox.mk 20 5 2 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s238 s177) (b (b s63 s24) s206))) (b s16 (b (b s22 s8) (b s22 s219)))) (b (b s16 (b s174 (b s177 s102))) (b s16 (b s125 (b s8 s46)))))) (by decide +kernel)
theorem t12152 : cover 62 (IBox.mk 21 5 4 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b s65 (b (b s81 s195) (b s81 s93))) (b s16 (b (b s46 (b (b l s32) s2)) (b s46 s124))))) (by decide +kernel)
theorem t12175 : cover 62 (IBox.mk 21 5 5 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b s16 (b (b s239 s206) (b s93 (b (b s50 s16) s80)))) (b s16 (b (b s243 s219) (b s124 s243))))) (by decide +kernel)
theorem t12176 : cover 63 (IBox.mk 21 5 2 4 5 4 10 4) = true :=
  cover_of_split t12152 t12175
theorem t12177 : cover 64 (IBox.mk 10 4 2 4 5 4 10 4) = true :=
  cover_of_split t12133 t12176
theorem t12208 : cover 62 (IBox.mk 20 5 4 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s220 (b s72 (b s117 l))) (b (b s49 s161) (b s40 s42))) l) (b (b (b (b s140 s69) (b s121 s64)) (b (b s140 s171) (b s216 s64))) s84))) (by decide +kernel)
theorem t12231 : cover 62 (IBox.mk 20 5 5 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s145 s145) l) (b (b (b s122 s123) (b s122 s123)) l))) (by decide +kernel)
theorem t12232 : cover 63 (IBox.mk 20 5 2 4 5 4 11 4) = true :=
  cover_of_split t12208 t12231
theorem t12259 : cover 62 (IBox.mk 21 5 4 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s167 (b s40 (b (b s30 s11) l))) (b s167 (b s40 (b (b s50 s25) l)))) l) (b (b (b (b s40 (b s25 s10)) (b s203 s64)) (b (b s40 s139) (b (b s16 s10) s64))) s25))) (by decide +kernel)
theorem t12278 : cover 62 (IBox.mk 21 5 5 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s134 s40) s189) (b s142 s13)) l) (b (b (b (b s40 s216) s123) (b (b s40 s140) s123)) l))) (by decide +kernel)
theorem t12279 : cover 63 (IBox.mk 21 5 2 4 5 4 11 4) = true :=
  cover_of_split t12259 t12278
theorem t12280 : cover 64 (IBox.mk 10 4 2 4 5 4 11 4) = true :=
  cover_of_split t12232 t12279
theorem t12281 : cover 65 (IBox.mk 10 4 2 4 5 4 5 3) = true :=
  cover_of_split t12177 t12280
theorem t12282 : cover 66 (IBox.mk 10 4 2 4 2 3 5 3) = true :=
  cover_of_split t12102 t12281
theorem t12303 : cover 63 (IBox.mk 20 5 3 4 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b s27 s28) (b s29 s27)) s149) (b s212 (b (b (b s40 (b s20 s1)) (b s40 s22)) (b s123 (b s76 (b s50 l)))))) (b (b s39 l) (b s117 (b s136 s208))))) (by decide +kernel)
theorem t12328 : cover 63 (IBox.mk 21 5 3 4 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b s29 s29) (b s158 s29)) s149) (b (b s55 (b s219 s8)) (b s209 s209))) (b (b s36 l) (b (b s108 s125) s149)))) (by decide +kernel)
theorem t12329 : cover 64 (IBox.mk 10 4 3 4 4 4 10 4) = true :=
  cover_of_split t12303 t12328
theorem t12330 : cover 64 (IBox.mk 10 4 3 4 4 4 11 4) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t12331 : cover 65 (IBox.mk 10 4 3 4 4 4 5 3) = true :=
  cover_of_split t12329 t12330
theorem t12350 : cover 63 (IBox.mk 20 5 3 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s183 (b s74 s5)) (b s102 (b s4 s12)))) s217) (b (b s16 (b s103 s103)) s173))) (by decide +kernel)
theorem t12375 : cover 63 (IBox.mk 21 5 3 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s102 (b s10 s17)) (b s206 (b s10 s17)))) (b s16 (b s125 (b s219 s46)))) (b (b s16 (b s225 s130)) (b s16 s191)))) (by decide +kernel)
theorem t12376 : cover 64 (IBox.mk 10 4 3 4 5 4 10 4) = true :=
  cover_of_split t12350 t12375
theorem t12399 : cover 64 (IBox.mk 10 4 3 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s40 (b (b s145 (b s141 s135)) l)) s132) (b (b s147 (b (b (b s142 s13) (b s138 s2)) l)) s78))) (by decide +kernel)
theorem t12400 : cover 65 (IBox.mk 10 4 3 4 5 4 5 3) = true :=
  cover_of_split t12376 t12399
theorem t12401 : cover 66 (IBox.mk 10 4 3 4 2 3 5 3) = true :=
  cover_of_split t12331 t12400
theorem t12402 : cover 67 (IBox.mk 10 4 1 3 2 3 5 3) = true :=
  cover_of_split t12282 t12401
theorem t12429 : cover 61 (IBox.mk 22 5 4 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b s169 (b (b s16 s65) s61)) (b (b s63 s63) (b (b s16 (b s20 s33)) s57))) (b (b s133 (b (b (b s157 s91) l) (b (b (b s10 s23) (b s10 s23)) s4))) (b s167 (b (b (b (b s1 s52) s170) l) (b (b (b s4 s7) (b s4 s235)) s4)))))) (by decide +kernel)
theorem t12454 : cover 61 (IBox.mk 22 5 4 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b s46 s202) (b s46 (b s80 s24))) (b (b (b (b s32 s1) s69) (b (b s65 (b s91 s23)) (b s16 s111))) (b (b s140 s69) (b (b (b s20 s33) s16) (b s16 s66)))))) (by decide +kernel)
end Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
