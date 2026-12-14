import Conjectures.Erdos.P1017.CoverBase

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
open Erdos1017.MiddleE2LargeUniversal.FixedPoint
theorem t12482 : cover 61 (IBox.mk 22 5 5 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b s64 s56) (b s41 s94)) (b (b s64 s64) (b (b s30 s44) s114))) (b (b (b s40 (b s143 l)) (b l s72)) (b (b s40 s181) s132)))) (by decide +kernel)
theorem t12507 : cover 61 (IBox.mk 22 5 5 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b s104 s124) (b s211 s104)) (b (b (b s121 s112) (b s40 s193)) (b (b (b s117 s30) s119) s122)))) (by decide +kernel)
theorem t12508 : cover 62 (IBox.mk 22 5 5 5 4 4 10 4) = true :=
  cover_of_split t12482 t12507
theorem t12538 : cover 61 (IBox.mk 23 5 4 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b s94 s63) (b (b s16 s100) s57)) (b (b s90 s63) (b (b s16 (b s7 s7)) (b s32 s65)))) (b (b s167 (b (b (b s170 s170) l) (b (b (b s2 s96) (b s2 s35)) s4))) (b s92 (b (b s15 l) (b (b (b s2 s213) (b s2 s227)) s10)))))) (by decide +kernel)
theorem t12563 : cover 61 (IBox.mk 23 5 4 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b s25 (b s94 s26)) (b s86 (b s56 s26))) (b (b (b s40 s47) (b (b (b s33 s58) s25) (b s16 (b s237 s188)))) (b (b s85 s139) (b (b (b (b s1 s219) (b s1 s86)) s25) (b s16 (b (b s1 (b s73 s1)) s159))))))) (by decide +kernel)
theorem t12564 : cover 62 (IBox.mk 23 5 4 5 4 4 10 4) = true :=
  cover_of_split t12538 t12563
theorem t12595 : cover 61 (IBox.mk 23 5 5 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b s46 s25)) s64) (b s76 s64)) (b (b (b s16 (b s25 s9)) s64) (b s1 s64))) (b (b (b s40 (b (b s194 s194) l)) s132) (b (b s147 (b (b (b s35 s2) (b s77 s2)) l)) s132)))) (by decide +kernel)
theorem t12622 : cover 61 (IBox.mk 23 5 5 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b s102 s211) (b s177 s102)) (b (b (b (b (b s108 (b s46 s10)) s30) s119) (b s182 s121)) (b (b (b s64 s30) s119) (b (b (b s44 s83) l) s121))))) (by decide +kernel)
theorem t12623 : cover 62 (IBox.mk 23 5 5 5 4 4 10 4) = true :=
  cover_of_split t12595 t12622
theorem t12624 : cover 63 (IBox.mk 23 5 2 4 4 4 10 4) = true :=
  cover_of_split t12564 t12623
theorem t12632 : cover 64 (IBox.mk 11 4 2 4 4 4 11 4) = true :=
  coverC_sound (c := (b (b (b s49 (b s103 l)) s78) (b (b s49 s161) s78))) (by decide +kernel)
theorem t12652 : cover 62 (IBox.mk 22 5 4 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s20 s33) (b (b s81 (b (b s16 s65) s94)) (b s81 (b (b s16 s95) s56)))) (b s16 (b (b s46 s124) (b s46 s98))))) (by decide +kernel)
theorem t12679 : cover 62 (IBox.mk 22 5 5 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b s117 (b (b s93 s93) (b (b s173 s94) s93))) (b s16 (b s179 s179)))) (by decide +kernel)
theorem t12680 : cover 63 (IBox.mk 22 5 2 4 5 4 10 4) = true :=
  cover_of_split t12652 t12679
theorem t12705 : cover 62 (IBox.mk 23 5 4 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s33 (b s1 s8)) (b (b s169 (b (b s16 (b s20 s50)) s57)) (b (b (b s2 s25) s63) (b (b s16 (b s50 s151)) s57)))) (b s16 (b (b s46 (b s80 s24)) (b s86 s81))))) (by decide +kernel)
theorem t12734 : cover 62 (IBox.mk 23 5 5 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b s212 (b (b (b s129 s114) (b s64 s56)) (b (b (b s16 s118) s64) (b s64 (b s50 s16))))) (b s16 (b (b s98 s124) (b s183 s98))))) (by decide +kernel)
theorem t12735 : cover 63 (IBox.mk 23 5 2 4 5 4 10 4) = true :=
  cover_of_split t12705 t12734
theorem t12736 : cover 64 (IBox.mk 11 4 2 4 5 4 10 4) = true :=
  cover_of_split t12680 t12735
theorem t12775 : cover 63 (IBox.mk 22 5 2 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b l s82) (b s85 (b (b s25 s23) l))) (b s74 (b s85 (b s222 l)))) l) (b (b (b (b s161 s139) (b (b s65 s1) s143)) (b s164 (b (b s95 l) s160))) s4)) (b (b (b (b s138 s2) s155) l) (b (b s146 (b s230 s123)) l)))) (by decide +kernel)
theorem t12814 : cover 63 (IBox.mk 23 5 2 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s13 (b s85 (b s222 l))) (b s2 (b s49 (b (b s23 s2) l)))) l) (b (b (b s164 (b (b (b s20 s50) l) s160)) (b s163 (b (b s100 l) s203))) s4)) (b (b (b s155 s148) l) (b (b (b s230 (b s147 s40)) (b (b (b (b s83 s46) l) s40) s141)) l)))) (by decide +kernel)
theorem t12815 : cover 64 (IBox.mk 11 4 2 4 5 4 11 4) = true :=
  cover_of_split t12775 t12814
theorem t12816 : cover 65 (IBox.mk 11 4 2 4 5 4 5 3) = true :=
  cover_of_split t12736 t12815
theorem t12848 : cover 63 (IBox.mk 22 5 3 4 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b s158 s158) (b (b l s94) (b l (b s1 s116)))) (b (b s189 s1) s136)) (b (b (b s124 s243) s179) (b s209 (b s123 s205)))) (b (b s108 l) (b (b (b s8 s46) (b (b s126 s2) s219)) s149)))) (by decide +kernel)
theorem t12885 : cover 63 (IBox.mk 23 5 3 4 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b l (b s50 s16)) (b l s176)) (b s67 (b l (b s11 s30)))) s16) (b (b (b s244 s124) (b s183 s202)) (b (b s123 s138) (b s123 s132)))) (b s73 (b (b (b s124 s204) (b s124 s204)) s175)))) (by decide +kernel)
theorem t12886 : cover 64 (IBox.mk 11 4 3 4 4 4 10 4) = true :=
  cover_of_split t12848 t12885
theorem t12887 : cover 64 (IBox.mk 11 4 3 4 4 4 11 4) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t12888 : cover 65 (IBox.mk 11 4 3 4 4 4 5 3) = true :=
  cover_of_split t12886 t12887
theorem t12919 : cover 63 (IBox.mk 22 5 3 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s45 (b (b (b (b s11 s116) s80) (b s49 s17)) (b s214 (b s43 s159)))) (b s16 (b (b (b s126 s1) s219) (b s124 s87)))) (b (b s16 (b (b s35 s44) (b s224 s35))) (b s16 (b (b s46 s10) (b s219 s4)))))) (by decide +kernel)
theorem t12954 : cover 63 (IBox.mk 23 5 3 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s41 (b (b s214 s215) (b (b s121 s56) s215))) (b s16 (b s179 (b s104 s124)))) (b (b s45 (b (b s53 s224) (b s53 s30))) (b s16 (b (b s204 s4) (b s204 s23)))))) (by decide +kernel)
theorem t12955 : cover 64 (IBox.mk 11 4 3 4 5 4 10 4) = true :=
  cover_of_split t12919 t12954
theorem t12972 : cover 64 (IBox.mk 11 4 3 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s76 (b (b (b s138 s1) s155) l)) s78) (b (b s76 s150) s78))) (by decide +kernel)
theorem t12973 : cover 65 (IBox.mk 11 4 3 4 5 4 5 3) = true :=
  cover_of_split t12955 t12972
theorem t12974 : cover 66 (IBox.mk 11 4 3 4 2 3 5 3) = true :=
  cover_of_split t12888 t12973
theorem t12992 : cover 68 (IBox.mk 5 3 1 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s245 s240) (b (b s173 s17) s245))) (by decide +kernel)
theorem t13007 : cover 64 (IBox.mk 10 4 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b s57 s17) s239) (b s93 s245))) (by decide +kernel)
theorem t13032 : cover 62 (IBox.mk 20 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s81 s206) (b s81 (b s61 s80))) (b (b s13 s135) s91)) (b (b (b s46 s87) (b s46 s124)) (b (b (b s82 s40) s123) (b (b s49 s161) s123))))) (by decide +kernel)
theorem t13051 : cover 62 (IBox.mk 20 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s177 s178) (b s206 (b s237 s17))) s16) (b (b (b s219 s8) (b s87 s219)) (b (b s142 s2) (b s138 s1))))) (by decide +kernel)
theorem t13052 : cover 63 (IBox.mk 20 5 2 4 6 4 11 4) = true :=
  cover_of_split t13032 t13051
theorem t13077 : cover 62 (IBox.mk 21 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s169 s93) (b (b s63 (b l s32)) s93)) s103) (b (b (b s8 s124) (b s219 s124)) (b (b s167 s123) (b s221 (b s161 s40)))))) (by decide +kernel)
theorem t13102 : cover 62 (IBox.mk 21 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s111 s80) (b s83 s17)) (b s93 (b s43 s80))) s30) (b (b (b s124 s242) s179) (b (b s223 s1) s148)))) (by decide +kernel)
theorem t13103 : cover 63 (IBox.mk 21 5 2 4 6 4 11 4) = true :=
  cover_of_split t13077 t13102
theorem t13104 : cover 64 (IBox.mk 10 4 2 4 6 4 11 4) = true :=
  cover_of_split t13052 t13103
theorem t13105 : cover 65 (IBox.mk 10 4 2 4 6 4 5 3) = true :=
  cover_of_split t13007 t13104
theorem t13108 : cover 64 (IBox.mk 10 4 2 4 7 4 10 4) = true :=
  coverC_sound (c := (b (b s219 s37) (b s246 (b s21 l)))) (by decide +kernel)
theorem t13143 : cover 63 (IBox.mk 20 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b s49 s4) s215) (b (b s49 s4) (b s40 s50)))) (b s16 (b (b s105 s98) (b (b s201 s2) s98)))) (b (b s16 (b (b s53 (b s43 s10)) (b s53 s77))) (b s16 (b (b s68 s4) (b s172 s4)))))) (by decide +kernel)
theorem t13178 : cover 63 (IBox.mk 21 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s227 (b s40 s20)) (b s227 (b s40 s83)))) (b s16 (b (b s86 s98) (b s25 (b s17 s26))))) (b (b s16 (b (b s53 s77) (b s53 s77))) (b s16 (b (b s79 s4) (b s79 s4)))))) (by decide +kernel)
theorem t13179 : cover 64 (IBox.mk 10 4 2 4 7 4 11 4) = true :=
  cover_of_split t13143 t13178
theorem t13180 : cover 65 (IBox.mk 10 4 2 4 7 4 5 3) = true :=
  cover_of_split t13108 t13179
theorem t13181 : cover 66 (IBox.mk 10 4 2 4 3 3 5 3) = true :=
  cover_of_split t13105 t13180
theorem t13222 : cover 65 (IBox.mk 10 4 3 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b (b s206 s102) (b s239 s177)) (b (b (b (b (b (b s154 s44) (b s96 s44)) l) (b (b s36 (b s8 s10)) s30)) (b (b (b s84 s194) l) s42)) (b (b (b (b (b s35 s44) (b s224 s35)) l) (b (b (b s219 s10) (b (b s31 s1) s4)) s30)) (b (b (b s194 s84) l) s42))))) (by decide +kernel)
theorem t13243 : cover 65 (IBox.mk 10 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b (b s36 s39) (b (b (b s119 s88) (b s121 s119)) (b (b (b s16 s210) s88) (b s121 s119))))) (by decide +kernel)
theorem t13244 : cover 66 (IBox.mk 10 4 3 4 3 3 5 3) = true :=
  cover_of_split t13222 t13243
theorem t13245 : cover 67 (IBox.mk 10 4 1 3 3 3 5 3) = true :=
  cover_of_split t13181 t13244
theorem t13260 : cover 64 (IBox.mk 11 4 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s16 s95) s80) (b s71 s80)) (b (b (b s16 (b s20 s33)) s80) (b s129 s80)))) (by decide +kernel)
theorem t13285 : cover 62 (IBox.mk 22 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s58 s17) s93) (b (b (b s2 s10) s26) (b s64 s56))) s16) (b (b (b s86 s104) (b s86 s98)) (b (b s92 s200) (b s13 s200))))) (by decide +kernel)
theorem t13308 : cover 62 (IBox.mk 22 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s93 (b s40 s80)) (b s93 s215)) s30) (b (b s179 s179) s149))) (by decide +kernel)
theorem t13309 : cover 63 (IBox.mk 22 5 2 4 6 4 11 4) = true :=
  cover_of_split t13285 t13308
theorem t13334 : cover 62 (IBox.mk 23 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s83 s63) (b (b s16 s110) s56)) (b (b s83 s58) (b s143 s57))) s84) (b (b (b s86 s98) (b (b s24 s2) s81)) (b (b s13 (b s49 s161)) (b s1 s133))))) (by decide +kernel)
theorem t13357 : cover 62 (IBox.mk 23 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s121 s56) s215) (b (b s121 s114) (b s40 s176))) s30) (b (b (b s98 s124) (b (b s17 s21) s98)) (b s148 s136)))) (by decide +kernel)
theorem t13358 : cover 63 (IBox.mk 23 5 2 4 6 4 11 4) = true :=
  cover_of_split t13334 t13357
theorem t13359 : cover 64 (IBox.mk 11 4 2 4 6 4 11 4) = true :=
  cover_of_split t13309 t13358
theorem t13360 : cover 65 (IBox.mk 11 4 2 4 6 4 5 3) = true :=
  cover_of_split t13260 t13359
theorem t13365 : cover 64 (IBox.mk 11 4 2 4 7 4 10 4) = true :=
  coverC_sound (c := (b (b s246 s242) s231)) (by decide +kernel)
theorem t13396 : cover 63 (IBox.mk 22 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s65 (b (b s227 s187) (b s227 s187))) (b s16 (b (b s25 (b s201 s26)) (b s23 (b s5 (b l s32)))))) (b (b s16 (b (b (b s40 s22) s77) (b s187 (b s152 s10)))) (b s16 (b s128 s128))))) (by decide +kernel)
theorem t13427 : cover 63 (IBox.mk 23 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s95 (b (b (b s82 s10) (b s40 s85)) (b s213 (b s40 s85)))) (b s16 (b (b s23 (b s5 s17)) (b s23 (b s50 s26))))) (b (b s117 (b (b (b s40 s75) s162) (b (b s40 s43) (b s1 s49)))) (b s16 (b s128 s103))))) (by decide +kernel)
theorem t13428 : cover 64 (IBox.mk 11 4 2 4 7 4 11 4) = true :=
  cover_of_split t13396 t13427
theorem t13429 : cover 65 (IBox.mk 11 4 2 4 7 4 5 3) = true :=
  cover_of_split t13365 t13428
theorem t13430 : cover 66 (IBox.mk 11 4 2 4 3 3 5 3) = true :=
  cover_of_split t13360 t13429
theorem t13445 : cover 64 (IBox.mk 11 4 3 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b s245 s239) (b (b s71 s80) s245))) (by decide +kernel)
theorem t13482 : cover 64 (IBox.mk 11 4 3 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b s43 s10) s224) (b s53 s247)) l) (b (b (b s204 s4) (b s204 s23)) s30)) (b s72 (b s118 l))) (b (b (b (b (b s53 s77) (b s53 s77)) l) (b (b (b s204 s23) (b s204 s23)) s30)) (b (b (b s46 s136) l) s115)))) (by decide +kernel)
theorem t13483 : cover 65 (IBox.mk 11 4 3 4 6 4 5 3) = true :=
  cover_of_split t13445 t13482
theorem t13506 : cover 65 (IBox.mk 11 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b (b (b s37 s38) (b (b s31 s1) s37)) (b (b (b (b s16 s175) (b s16 s143)) (b (b s16 s73) s64)) (b (b (b s16 s60) s112) (b s140 s64))))) (by decide +kernel)
theorem t13507 : cover 66 (IBox.mk 11 4 3 4 3 3 5 3) = true :=
  cover_of_split t13483 t13506
theorem t13508 : cover 67 (IBox.mk 11 4 1 3 3 3 5 3) = true :=
  cover_of_split t13430 t13507
theorem t13509 : cover 68 (IBox.mk 5 3 1 3 3 3 5 3) = true :=
  cover_of_split t13245 t13508
theorem t13510 : cover 69 (IBox.mk 5 3 1 3 3 3 2 2) = true :=
  cover_of_split t12992 t13509
theorem t13538 : cover 70 (IBox.mk 4 3 0 3 1 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b s1 (b s1 s85)) s170) l) (b (b (b s133 (b (b (b s91 s4) l) (b (b (b s92 (b s82 s40)) (b s74 (b s49 s161))) l))) (b s167 (b s161 (b (b (b s13 s167) (b s1 s221)) l)))) l))) (by decide +kernel)
theorem t13569 : cover 70 (IBox.mk 4 3 1 3 1 2 3 2) = true :=
  coverC_sound (c := (b (b (b s148 (b s189 s1)) l) (b (b (b (b s144 (b (b (b (b s147 (b (b s208 (b s74 s1)) l)) s78) (b (b s76 (b s175 l)) s78)) l)) s142) (b (b s40 (b (b (b (b s134 s40) s189) (b s200 s13)) l)) s223)) l))) (by decide +kernel)
theorem t13570 : cover 71 (IBox.mk 4 3 0 2 1 2 3 2) = true :=
  cover_of_split t13538 t13569
theorem t13601 : cover 71 (IBox.mk 5 3 0 2 1 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b s91 s14) l) (b (b (b s92 (b s85 (b (b s199 s91) l))) (b s13 (b s82 (b (b s23 s2) l)))) l)) (b (b (b s136 s4) l) (b (b (b (b s40 (b (b (b s205 s2) (b (b s10 s161) s1)) l)) s78) (b (b s40 (b (b (b (b s1 s82) s1) s208) l)) s78)) l)))) (by decide +kernel)
theorem t13602 : cover 72 (IBox.mk 2 2 0 2 1 2 3 2) = true :=
  cover_of_split t13570 t13601
theorem t13605 : cover 73 (IBox.mk 2 2 1 2 0 2 1 1) = true :=
  coverC_sound (c := s1) (by decide +kernel)
theorem t13632 : cover 68 (IBox.mk 4 3 2 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b (b s16 (b (b s23 s3) (b s79 s3))) s173) (b (b s16 (b s89 s8)) s64)) (b (b (b s16 (b (b (b l s12) s6) (b s29 (b l s12)))) s217) (b (b s16 (b s8 (b s27 l))) s173)))) (by decide +kernel)
theorem t13671 : cover 67 (IBox.mk 8 4 2 3 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s67 s132) (b s67 s132)) s30) (b (b (b s93 s93) (b (b s186 s94) s93)) (b s148 s136))) (b (b (b (b s78 l) (b s78 l)) l) (b (b (b (b (b s20 s1) s80) (b s49 s2)) (b (b s40 s80) (b s75 s10))) s44)))) (by decide +kernel)
theorem t13712 : cover 67 (IBox.mk 9 4 2 3 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s67 s132) (b (b l s121) s132)) s1) (b (b (b (b (b s16 (b s44 s83)) s114) (b s64 s94)) (b (b s112 s64) (b s64 s114))) s60)) (b (b (b (b s78 l) (b s189 l)) l) (b (b (b (b s40 s80) s53) (b (b s40 s94) s53)) s1)))) (by decide +kernel)
theorem t13713 : cover 68 (IBox.mk 4 3 2 3 2 3 5 3) = true :=
  cover_of_split t13671 t13712
theorem t13714 : cover 69 (IBox.mk 4 3 2 3 2 3 2 2) = true :=
  cover_of_split t13632 t13713
theorem t13721 : cover 68 (IBox.mk 4 3 2 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s183 s202) (b s102 s211))) (by decide +kernel)
theorem t13750 : cover 66 (IBox.mk 8 4 4 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b s179 (b s98 s124)) (b (b s123 (b s152 s40)) (b (b s144 s40) s142))) (b s45 (b (b (b s40 (b s30 s116)) s187) (b s122 s187))))) (by decide +kernel)
theorem t13765 : cover 66 (IBox.mk 8 4 5 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s124 (b s21 s2)) s179) s175) (b s16 (b (b s53 s30) (b (b s40 s22) s20))))) (by decide +kernel)
theorem t13766 : cover 67 (IBox.mk 8 4 2 3 3 3 5 3) = true :=
  cover_of_split t13750 t13765
theorem t13795 : cover 66 (IBox.mk 9 4 4 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s17 s21) s98) (b s102 (b s17 s21))) (b (b s123 s138) (b s123 s132))) (b (b s44 s108) (b (b s122 (b s40 s76)) (b s122 s123))))) (by decide +kernel)
theorem t13810 : cover 66 (IBox.mk 9 4 5 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b s179 (b s104 s124)) s60) (b s16 (b (b s187 s13) (b (b s147 s49) s52))))) (by decide +kernel)
theorem t13811 : cover 67 (IBox.mk 9 4 2 3 3 3 5 3) = true :=
  cover_of_split t13795 t13810
theorem t13812 : cover 68 (IBox.mk 4 3 2 3 3 3 5 3) = true :=
  cover_of_split t13766 t13811
theorem t13813 : cover 69 (IBox.mk 4 3 2 3 3 3 2 2) = true :=
  cover_of_split t13721 t13812
theorem t13814 : cover 70 (IBox.mk 4 3 2 3 1 2 2 2) = true :=
  cover_of_split t13714 t13813
theorem t13835 : cover 69 (IBox.mk 4 3 3 3 2 3 2 2) = true :=
  coverC_sound (c := (b (b (b (b s1 s64) (b l s114)) (b s67 s67)) (b (b (b l (b (b s194 (b s224 s2)) l)) (b l s72)) (b (b l (b (b (b s77 s2) (b s77 s13)) l)) s132)))) (by decide +kernel)
theorem t13860 : cover 69 (IBox.mk 4 3 3 3 3 3 2 2) = true :=
  coverC_sound (c := (b (b s179 (b s244 s124)) (b (b (b (b (b (b s136 s10) s60) s73) s119) (b s42 s140)) (b (b (b (b s103 s103) s1) s64) (b (b (b s30 s116) l) s40))))) (by decide +kernel)
theorem t13861 : cover 70 (IBox.mk 4 3 3 3 1 2 2 2) = true :=
  cover_of_split t13835 t13860
theorem t13862 : cover 71 (IBox.mk 4 3 1 2 1 2 2 2) = true :=
  cover_of_split t13814 t13861
theorem t13881 : cover 67 (IBox.mk 10 4 2 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s29 s29) (b s158 s158))) (b s16 (b s36 (b s219 s38)))) (b (b s116 (b (b (b l s31) l) (b (b l s31) l))) s217))) (by decide +kernel)
theorem t13906 : cover 67 (IBox.mk 11 4 2 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s158 s158) (b (b l s114) (b l s94)))) (b s16 (b (b s131 s243) s231))) (b (b s30 (b (b (b l (b s1 s73)) l) s70)) (b s16 (b s39 (b s243 s38)))))) (by decide +kernel)
theorem t13907 : cover 68 (IBox.mk 5 3 2 3 2 3 4 3) = true :=
  cover_of_split t13881 t13906
theorem t13950 : cover 67 (IBox.mk 10 4 2 3 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b l (b s45 s30)) s132) (b (b l (b s130 s30)) s132)) l) (b (b (b (b (b s16 s171) s64) (b s121 s64)) (b (b s119 s173) (b s121 s64))) s16)) (b (b s108 l) (b (b (b (b s40 (b s20 s116)) (b s40 s22)) (b s122 (b s40 s75))) l)))) (by decide +kernel)
theorem t13979 : cover 66 (IBox.mk 11 4 4 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b l (b (b s44 s83) s30)) s132) (b (b l (b (b s84 (b s23 s2)) s73)) (b l (b s153 l)))) l) (b (b (b (b s119 s129) (b s121 s64)) (b (b s119 (b s16 s118)) (b s121 s64))) s16))) (by decide +kernel)
theorem t13994 : cover 66 (IBox.mk 11 4 5 4 2 3 5 3) = true :=
  coverC_sound (c := (b s134 (b (b (b s122 s123) (b s122 s123)) l))) (by decide +kernel)
theorem t13995 : cover 67 (IBox.mk 11 4 2 3 2 3 5 3) = true :=
  cover_of_split t13979 t13994
theorem t13996 : cover 68 (IBox.mk 5 3 2 3 2 3 5 3) = true :=
  cover_of_split t13950 t13995
theorem t13997 : cover 69 (IBox.mk 5 3 2 3 2 3 2 2) = true :=
  cover_of_split t13907 t13996
theorem t14010 : cover 68 (IBox.mk 5 3 2 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s206 s102) (b s240 s206))) (by decide +kernel)
theorem t14037 : cover 66 (IBox.mk 10 4 4 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s102 s183) s174) (b (b (b s40 s182) s223) (b (b s76 (b s225 l)) s78))) (b s212 (b (b (b s40 s216) s123) (b (b s40 s140) s123))))) (by decide +kernel)
theorem t14054 : cover 66 (IBox.mk 10 4 5 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s98 s104) (b s183 (b s31 s5))) s16) (b s130 (b (b (b s76 s76) s92) (b s141 s92))))) (by decide +kernel)
theorem t14055 : cover 67 (IBox.mk 10 4 2 3 3 3 5 3) = true :=
  cover_of_split t14037 t14054
theorem t14082 : cover 66 (IBox.mk 11 4 4 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s177 s102) (b s239 s177)) (b s145 (b (b s76 (b s153 l)) s78))) (b s192 (b s146 s146)))) (by decide +kernel)
theorem t14101 : cover 66 (IBox.mk 11 4 5 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s102 (b s159 s21)) (b s102 s178)) s16) (b s109 (b (b s141 (b l s75)) (b s141 s189))))) (by decide +kernel)
theorem t14102 : cover 67 (IBox.mk 11 4 2 3 3 3 5 3) = true :=
  cover_of_split t14082 t14101
theorem t14103 : cover 68 (IBox.mk 5 3 2 3 3 3 5 3) = true :=
  cover_of_split t14055 t14102
theorem t14104 : cover 69 (IBox.mk 5 3 2 3 3 3 2 2) = true :=
  cover_of_split t14010 t14103
theorem t14105 : cover 70 (IBox.mk 5 3 2 3 1 2 2 2) = true :=
  cover_of_split t13997 t14104
theorem t14136 : cover 69 (IBox.mk 5 3 3 3 2 3 2 2) = true :=
  coverC_sound (c := (b (b (b (b l s173) s67) (b (b l (b s16 s191)) s67)) (b (b (b l (b (b (b s77 s13) (b (b s76 s22) s13)) l)) s223) (b (b l (b (b (b (b s152 s75) s52) (b s138 (b l s75))) l)) s78)))) (by decide +kernel)
theorem t14163 : cover 69 (IBox.mk 5 3 3 3 3 3 2 2) = true :=
  coverC_sound (c := (b (b (b s202 s124) (b (b s80 s31) s202)) (b (b (b (b (b s103 s103) l) s64) (b s181 s40)) (b (b (b (b (b s79 s4) (b s79 s4)) l) s64) (b s181 s40))))) (by decide +kernel)
theorem t14164 : cover 70 (IBox.mk 5 3 3 3 1 2 2 2) = true :=
  cover_of_split t14136 t14163
theorem t14165 : cover 71 (IBox.mk 5 3 1 2 1 2 2 2) = true :=
  cover_of_split t14105 t14164
theorem t14166 : cover 72 (IBox.mk 2 2 1 2 1 2 2 2) = true :=
  cover_of_split t13862 t14165
theorem t14169 : cover 72 (IBox.mk 2 2 1 2 1 2 3 2) = true :=
  coverC_sound (c := (b (b (b s152 s40) s1) (b s142 s1))) (by decide +kernel)
theorem t14170 : cover 73 (IBox.mk 2 2 1 2 1 2 1 1) = true :=
  cover_of_split t14166 t14169
theorem t14171 : cover 74 (IBox.mk 2 2 1 2 0 1 1 1) = true :=
  cover_of_split t13605 t14170
theorem t14225 : cover 73 (IBox.mk 3 2 0 2 0 2 1 1) = true :=
  coverC_sound (c := (b (b (b (b s16 (b (b (b s1 (b l (b (b s28 s2) s113))) (b l (b l s69))) (b (b s1 (b l s139)) (b l (b l s85))))) (b l (b (b (b (b l (b (b (b (b l s176) l) (b (b l s45) l)) (b (b (b l s41) l) s232))) l) (b (b l (b (b s232 s233) (b s232 (b s74 l)))) l)) (b (b (b l (b (b (b (b l (b s30 s4)) l) (b s156 l)) l)) l) (b (b l (b s108 l)) l))))) (b (b s16 (b (b (b l s31) s6) (b (b l s74) s14))) (b l (b (b (b (b l (b s108 s73)) l) s22) s108)))) (b (b (b s49 s49) l) (b s213 l)))) (by decide +kernel)
theorem t14264 : cover 68 (IBox.mk 6 3 0 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s83 (b s46 s25)) (b (b (b s33 s58) (b (b s46 (b s57 s63)) (b s46 (b s57 s63)))) (b s16 (b (b s10 s86) s196)))) (b (b s16 s90) (b (b s168 (b (b s2 (b s69 s63)) (b s2 (b s69 s63)))) (b s16 (b s196 (b s1 s105))))))) (by decide +kernel)
theorem t14297 : cover 67 (IBox.mk 12 4 0 3 2 3 5 3) = true :=
  coverC_sound (c := (b s11 (b (b (b (b s30 (b (b s222 s10) (b s16 s89))) (b s13 (b (b s222 s1) s160))) s25) (b (b (b s16 (b (b s16 (b s151 s50)) (b s25 s65))) (b s16 (b (b s16 s100) (b s25 s95)))) (b s198 s198))))) (by decide +kernel)
theorem t14324 : cover 67 (IBox.mk 13 4 0 3 2 3 5 3) = true :=
  coverC_sound (c := (b (b s1 s49) (b (b (b (b s2 (b (b s9 l) (b s65 s46))) (b s2 (b s85 (b s95 s1)))) s46) (b (b (b s4 (b (b s16 (b s23 s3)) (b s25 s95))) (b s4 (b (b s16 s89) (b s25 s95)))) (b s199 s14))))) (by decide +kernel)
theorem t14325 : cover 68 (IBox.mk 6 3 0 3 2 3 5 3) = true :=
  cover_of_split t14297 t14324
theorem t14326 : cover 69 (IBox.mk 6 3 0 3 2 3 2 2) = true :=
  cover_of_split t14264 t14325
theorem t14337 : cover 68 (IBox.mk 6 3 0 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s169 s195) (b s169 s93))) (by decide +kernel)
theorem t14376 : cover 67 (IBox.mk 12 4 0 3 3 3 5 3) = true :=
  coverC_sound (c := (b (b s139 s69) (b (b (b (b s25 s206) (b s25 s206)) (b (b s30 (b (b s100 l) (b s95 s10))) (b s30 (b (b s222 l) (b s95 s1))))) (b (b s106 s236) (b (b s11 (b s160 (b s16 s100))) (b s11 (b s160 (b s16 (b s50 s23))))))))) (by decide +kernel)
theorem t14411 : cover 67 (IBox.mk 13 4 0 3 3 3 5 3) = true :=
  coverC_sound (c := (b (b s47 s69) (b (b (b (b s23 s101) (b s23 s101)) (b (b s2 (b (b s89 l) (b s95 l))) (b s2 (b s85 (b (b s20 s4) l))))) (b (b s236 s236) (b (b s30 (b s203 (b s84 (b s23 s2)))) (b s30 (b s140 s69))))))) (by decide +kernel)
theorem t14412 : cover 68 (IBox.mk 6 3 0 3 3 3 5 3) = true :=
  cover_of_split t14376 t14411
theorem t14413 : cover 69 (IBox.mk 6 3 0 3 3 3 2 2) = true :=
  cover_of_split t14337 t14412
theorem t14414 : cover 70 (IBox.mk 6 3 0 3 1 2 2 2) = true :=
  cover_of_split t14326 t14413
theorem t14421 : cover 64 (IBox.mk 12 4 2 4 4 4 8 4) = true :=
  coverC_sound (c := (b (b s197 s241) (b (b s94 s5) s244))) (by decide +kernel)
theorem t14460 : cover 64 (IBox.mk 12 4 2 4 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b (b s16 (b (b s10 s197) (b s10 s238))) (b s16 s95)) (b (b s16 (b (b s124 s23) (b s244 s23))) (b s16 s176))) (b (b (b s65 (b (b s22 s238) (b s22 (b (b s1 s32) s26)))) (b s16 s34)) (b (b s45 (b (b s183 s6) (b s206 (b l s12)))) (b s16 (b s30 s36)))))) (by decide +kernel)
theorem t14461 : cover 65 (IBox.mk 12 4 2 4 4 4 4 3) = true :=
  cover_of_split t14421 t14460
theorem t14474 : cover 65 (IBox.mk 12 4 2 4 5 4 4 3) = true :=
  coverC_sound (c := (b s45 (b (b (b s56 s26) s177) (b (b s57 s26) s239)))) (by decide +kernel)
theorem t14475 : cover 66 (IBox.mk 12 4 2 4 2 3 4 3) = true :=
  cover_of_split t14461 t14474
theorem t14512 : cover 66 (IBox.mk 12 4 3 4 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b (b s124 (b s31 s1)) (b s241 s204)) (b (b (b (b s16 (b s25 s9)) s64) (b (b s30 s73) s64)) (b (b (b s16 (b s9 (b s27 s28))) s173) (b s152 s64)))) (b s16 (b (b s211 s244) (b s177 s211))))) (by decide +kernel)
theorem t14513 : cover 67 (IBox.mk 12 4 1 3 2 3 4 3) = true :=
  cover_of_split t14475 t14512
theorem t14524 : cover 64 (IBox.mk 13 4 2 4 4 4 8 4) = true :=
  coverC_sound (c := (b (b (b s56 s24) (b s56 s21)) (b (b s57 s63) s245))) (by decide +kernel)
theorem t14557 : cover 63 (IBox.mk 26 5 2 4 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b s95 (b (b s46 (b s56 s63)) (b s2 (b (b s4 s84) s63)))) (b s16 s168)) (b (b (b s44 s35) (b (b (b s193 s80) s29) (b (b (b s116 s30) s80) s158))) (b s16 (b s125 (b s219 s8)))))) (by decide +kernel)
theorem t14592 : cover 63 (IBox.mk 27 5 2 4 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b s34 (b (b s2 (b s69 s63)) (b s2 (b s69 s63)))) (b s16 (b s58 (b s1 s8)))) (b (b (b s35 (b s8 s1)) (b (b (b s41 s94) s158) (b (b s41 s111) (b l s56)))) (b s16 (b (b s131 s243) s179))))) (by decide +kernel)
theorem t14593 : cover 64 (IBox.mk 13 4 2 4 4 4 9 4) = true :=
  cover_of_split t14557 t14592
theorem t14594 : cover 65 (IBox.mk 13 4 2 4 4 4 4 3) = true :=
  cover_of_split t14524 t14593
theorem t14611 : cover 65 (IBox.mk 13 4 2 4 5 4 4 3) = true :=
  coverC_sound (c := (b s109 (b (b (b s57 s63) s245) (b s195 s93)))) (by decide +kernel)
theorem t14612 : cover 66 (IBox.mk 13 4 2 4 2 3 4 3) = true :=
  cover_of_split t14594 t14611
theorem t14653 : cover 65 (IBox.mk 13 4 3 4 4 4 4 3) = true :=
  coverC_sound (c := (b (b (b (b s94 s3) s96) (b (b s114 s12) s79)) (b (b (b (b s16 (b (b s29 s27) (b s29 (b l s31)))) s217) (b s1 s129)) (b (b (b s16 (b (b s158 (b l (b s1 s73))) (b s158 s13))) (b s16 (b (b s8 s22) (b (b s126 s1) s219)))) (b l (b s16 s192)))))) (by decide +kernel)
theorem t14668 : cover 65 (IBox.mk 13 4 3 4 5 4 4 3) = true :=
  coverC_sound (c := (b s45 (b (b s239 s177) (b s245 s240)))) (by decide +kernel)
theorem t14669 : cover 66 (IBox.mk 13 4 3 4 2 3 4 3) = true :=
  cover_of_split t14653 t14668
theorem t14670 : cover 67 (IBox.mk 13 4 1 3 2 3 4 3) = true :=
  cover_of_split t14612 t14669
theorem t14671 : cover 68 (IBox.mk 6 3 1 3 2 3 4 3) = true :=
  cover_of_split t14513 t14670
theorem t14700 : cover 61 (IBox.mk 24 5 4 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b s90 s63) (b (b s16 (b s7 s7)) (b s16 (b s20 s33)))) (b (b s69 s63) (b (b s16 (b (b s1 s6) (b s1 s6))) (b s16 (b s33 s58))))) (b (b s13 (b s85 (b (b (b s1 (b s82 s10)) (b s1 (b s73 s10))) s1))) (b s13 (b s85 (b (b s159 (b s1 s162)) l)))))) (by decide +kernel)
theorem t14731 : cover 61 (IBox.mk 24 5 4 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b s86 (b s57 s63)) (b s86 s195)) (b (b (b s85 s139) (b (b (b s59 s59) s25) (b s95 (b s159 s91)))) (b s164 (b (b (b (b s10 s96) (b s1 s96)) s25) (b s95 (b s91 s14))))))) (by decide +kernel)
theorem t14732 : cover 62 (IBox.mk 24 5 4 5 4 4 10 4) = true :=
  cover_of_split t14700 t14731
theorem t14773 : cover 61 (IBox.mk 24 5 5 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b s89 (b s27 s2))) s129) (b l s71)) (b (b (b s16 (b (b s29 s2) (b s29 s2))) (b s16 (b s36 s125))) (b l (b s16 s109)))) (b (b (b s76 (b (b (b s30 s13) (b s33 s13)) l)) s132) (b (b s76 (b (b (b (b l (b s50 l)) s2) s155) l)) s78)))) (by decide +kernel)
theorem t14814 : cover 61 (IBox.mk 24 5 5 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b s240 s206) (b s93 (b s111 s80))) (b (b (b (b (b s103 s103) s73) (b s45 s210)) (b s181 s121)) (b (b (b (b (b s235 s4) (b s154 s44)) s1) (b s109 s60)) (b s181 (b s117 s1)))))) (by decide +kernel)
theorem t14815 : cover 62 (IBox.mk 24 5 5 5 4 4 10 4) = true :=
  cover_of_split t14773 t14814
theorem t14816 : cover 63 (IBox.mk 24 5 2 4 4 4 10 4) = true :=
  cover_of_split t14732 t14815
theorem t14841 : cover 61 (IBox.mk 25 5 4 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b s16 s63) (b (b s16 (b (b s1 (b l s201)) (b s2 s21))) (b s16 s168))) (b (b s4 s63) (b (b s16 (b s79 s79)) (b s16 (b s58 s63))))) (b (b s1 (b s85 (b (b s199 s14) l))) (b s1 (b s49 (b s113 l)))))) (by decide +kernel)
theorem t14864 : cover 61 (IBox.mk 25 5 4 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b s105 s195) (b s105 s195)) (b (b s133 (b (b (b (b s1 s96) (b s1 s96)) s4) (b s34 s25))) (b s167 (b (b (b s188 s188) s1) (b (b s33 s58) s25)))))) (by decide +kernel)
theorem t14865 : cover 62 (IBox.mk 25 5 4 5 4 4 10 4) = true :=
  cover_of_split t14841 t14864
theorem t14904 : cover 60 (IBox.mk 25 5 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s16 (b (b s158 s1) (b (b l s159) l))) (b s16 (b (b s219 s8) (b s124 s243)))) (b l (b s16 (b (b s46 s10) s60)))) (b (b (b (b s4 s22) (b (b (b l s176) l) (b (b l s41) l))) (b s16 (b s179 (b s244 s124)))) (b l (b s16 (b s103 s103)))))) (by decide +kernel)
theorem t14919 : cover 60 (IBox.mk 25 5 5 5 8 5 21 5) = true :=
  coverC_sound (c := (b (b (b s76 (b (b s155 (b s223 s1)) l)) s78) (b (b s76 (b (b s148 (b s135 s1)) l)) s78))) (by decide +kernel)
theorem t14920 : cover 61 (IBox.mk 25 5 5 5 8 5 10 4) = true :=
  cover_of_split t14904 t14919
theorem t14935 : cover 60 (IBox.mk 25 5 5 5 9 5 20 5) = true :=
  coverC_sound (c := (b (b s93 s93) (b (b s173 s56) s93))) (by decide +kernel)
theorem t14968 : cover 60 (IBox.mk 25 5 5 5 9 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b (b s154 s44) (b (b s49 s31) s35)) l) (b (b s36 (b s8 s46)) s16)) (b (b s171 l) s42)) (b (b (b (b (b (b s40 s4) (b s75 s1)) (b s53 s77)) l) (b (b (b s243 s46) (b s124 s46)) s16)) (b (b (b s46 s136) l) (b s118 l))))) (by decide +kernel)
theorem t14969 : cover 61 (IBox.mk 25 5 5 5 9 5 10 4) = true :=
  cover_of_split t14935 t14968
theorem t14970 : cover 62 (IBox.mk 25 5 5 5 4 4 10 4) = true :=
  cover_of_split t14920 t14969
theorem t14971 : cover 63 (IBox.mk 25 5 2 4 4 4 10 4) = true :=
  cover_of_split t14865 t14970
theorem t14972 : cover 64 (IBox.mk 12 4 2 4 4 4 10 4) = true :=
  cover_of_split t14816 t14971
theorem t14975 : cover 64 (IBox.mk 12 4 2 4 4 4 11 4) = true :=
  coverC_sound (c := (b (b s163 s78) (b s167 s78))) (by decide +kernel)
theorem t14976 : cover 65 (IBox.mk 12 4 2 4 4 4 5 3) = true :=
  cover_of_split t14972 t14975
theorem t15003 : cover 62 (IBox.mk 24 5 4 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s1 s219) (b s10 (b s24 s2))) (b (b (b s90 s63) (b (b s16 (b s151 s151)) s57)) (b (b s16 s63) (b (b s16 s100) (b s25 s95))))) (b s16 (b (b s86 s81) (b s86 (b s94 s26)))))) (by decide +kernel)
theorem t15036 : cover 62 (IBox.mk 24 5 5 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s8 s22) (b s243 s8)) (b (b (b s88 s64) (b s119 s64)) (b (b s88 s173) (b s119 s64)))) (b s16 (b (b s102 s183) s174)))) (by decide +kernel)
theorem t15037 : cover 63 (IBox.mk 24 5 2 4 5 4 10 4) = true :=
  cover_of_split t15003 t15036
theorem t15066 : cover 62 (IBox.mk 25 5 4 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s196 s196) (b (b (b (b s23 s1) s63) (b (b s16 (b s50 s188)) (b s32 s95))) (b (b s139 s63) (b (b s16 (b s188 s50)) (b s16 s95))))) (b s16 (b (b (b s24 s2) (b s56 s26)) (b s105 (b s56 s63)))))) (by decide +kernel)
theorem t15095 : cover 61 (IBox.mk 25 5 5 5 10 5 10 4) = true :=
  coverC_sound (c := (b (b (b s124 s243) s179) (b (b (b (b s16 (b s194 s194)) (b s16 (b s108 s30))) (b s64 s186)) (b (b (b s16 (b (b s35 s2) (b s224 s2))) (b s16 (b s30 s16))) (b s64 s186))))) (by decide +kernel)
theorem t15110 : cover 61 (IBox.mk 25 5 5 5 11 5 10 4) = true :=
  coverC_sound (c := (b s16 (b (b s206 s177) (b s240 s206)))) (by decide +kernel)
theorem t15111 : cover 62 (IBox.mk 25 5 5 5 5 4 10 4) = true :=
  cover_of_split t15095 t15110
theorem t15112 : cover 63 (IBox.mk 25 5 2 4 5 4 10 4) = true :=
  cover_of_split t15066 t15111
theorem t15113 : cover 64 (IBox.mk 12 4 2 4 5 4 10 4) = true :=
  cover_of_split t15037 t15112
theorem t15148 : cover 63 (IBox.mk 24 5 2 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s1 s163) s198) l) (b (b (b s133 (b (b s100 l) s203)) (b s167 (b (b (b s50 s23) l) (b s65 s1)))) s4)) (b s150 (b (b (b (b s72 s40) s141) (b (b s72 (b s45 l)) s141)) l)))) (by decide +kernel)
theorem t15179 : cover 63 (IBox.mk 25 5 2 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s198 s170) l) (b (b (b s92 (b (b (b s23 s3) l) (b s95 s1))) (b s13 (b s85 (b s95 l)))) s1)) (b (b (b s148 (b s189 s1)) l) (b (b (b (b s72 s42) s141) (b (b s144 (b (b s30 s44) l)) s142)) l)))) (by decide +kernel)
theorem t15180 : cover 64 (IBox.mk 12 4 2 4 5 4 11 4) = true :=
  cover_of_split t15148 t15179
theorem t15181 : cover 65 (IBox.mk 12 4 2 4 5 4 5 3) = true :=
  cover_of_split t15113 t15180
theorem t15182 : cover 66 (IBox.mk 12 4 2 4 2 3 5 3) = true :=
  cover_of_split t14976 t15181
theorem t15221 : cover 63 (IBox.mk 24 5 3 4 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b s67 (b l (b s116 s30))) (b s67 (b l s41))) s116) (b (b (b s102 s183) (b s239 s177)) (b (b s123 s132) (b (b s147 s40) s132)))) (b l (b (b (b s202 (b s31 s3)) (b s183 (b s159 s21))) s16)))) (by decide +kernel)
theorem t15254 : cover 62 (IBox.mk 25 5 6 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s67 (b l (b s30 s73))) (b (b l (b s16 (b s46 s25))) s78)) s30) (b (b (b s93 s239) (b s93 s93)) (b (b (b s76 s182) s223) s145)))) (by decide +kernel)
theorem t15267 : cover 62 (IBox.mk 25 5 7 5 4 4 10 4) = true :=
  coverC_sound (c := (b l (b (b (b s177 (b s188 s17)) (b (b (b s50 s16) s17) (b s83 s17))) s16))) (by decide +kernel)
theorem t15268 : cover 63 (IBox.mk 25 5 3 4 4 4 10 4) = true :=
  cover_of_split t15254 t15267
theorem t15269 : cover 64 (IBox.mk 12 4 3 4 4 4 10 4) = true :=
  cover_of_split t15221 t15268
theorem t15270 : cover 64 (IBox.mk 12 4 3 4 4 4 11 4) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t15271 : cover 65 (IBox.mk 12 4 3 4 4 4 5 3) = true :=
  cover_of_split t15269 t15270
theorem t15306 : cover 63 (IBox.mk 24 5 3 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s192 (b (b (b s121 s111) (b s40 s176)) (b (b s140 s64) (b s40 (b s11 s73))))) (b s16 (b (b s98 s104) (b s183 s98)))) (b (b s109 (b (b s53 s20) (b s187 s52))) (b s16 (b (b s204 s23) (b (b s74 s3) s23)))))) (by decide +kernel)
theorem t15331 : cover 62 (IBox.mk 25 5 6 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s219 s22) (b s242 s219)) (b (b s137 (b s40 s140)) (b s137 s123))) (b s16 (b (b s102 s183) (b s177 s102))))) (by decide +kernel)
theorem t15346 : cover 62 (IBox.mk 25 5 7 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b s192 (b (b (b s40 s43) s92) (b s141 (b l s43)))) (b s16 (b (b s172 s23) (b (b s10 s12) s44))))) (by decide +kernel)
theorem t15347 : cover 63 (IBox.mk 25 5 3 4 5 4 10 4) = true :=
  cover_of_split t15331 t15346
theorem t15348 : cover 64 (IBox.mk 12 4 3 4 5 4 10 4) = true :=
  cover_of_split t15306 t15347
theorem t15361 : cover 64 (IBox.mk 12 4 3 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s76 s150) s78) (b (b s76 (b (b (b s189 s1) s136) l)) s135))) (by decide +kernel)
theorem t15362 : cover 65 (IBox.mk 12 4 3 4 5 4 5 3) = true :=
  cover_of_split t15348 t15361
theorem t15363 : cover 66 (IBox.mk 12 4 3 4 2 3 5 3) = true :=
  cover_of_split t15271 t15362
theorem t15364 : cover 67 (IBox.mk 12 4 1 3 2 3 5 3) = true :=
  cover_of_split t15182 t15363
theorem t15383 : cover 61 (IBox.mk 26 5 4 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b s10 s63) (b (b s16 (b s91 s91)) (b s16 (b (b s1 s68) s63)))) (b s126 (b (b (b s4 s3) s15) (b s16 (b s63 s151))))) (b s198 s198))) (by decide +kernel)
theorem t15406 : cover 61 (IBox.mk 26 5 4 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b s197 (b s57 s56)) (b s197 (b (b s25 s95) s56))) (b (b (b s1 s85) (b (b (b s188 s159) s1) (b (b s58 s50) s25))) (b s74 (b (b (b s91 s14) l) (b (b s50 s151) s4)))))) (by decide +kernel)
theorem t15407 : cover 62 (IBox.mk 26 5 4 5 4 4 10 4) = true :=
  cover_of_split t15383 t15406
theorem t15430 : cover 59 (IBox.mk 52 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s22 s38) (b (b (b l (b s30 s44)) l) (b (b l (b s30 s4)) l))) (b s16 (b (b (b s80 s24) s202) (b s177 (b s159 s12))))) (b l (b s16 (b s103 (b (b s10 s21) s2)))))) (by decide +kernel)
theorem t15457 : cover 59 (IBox.mk 53 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s38 (b s28 l)) (b (b s78 l) (b s78 l))) (b s117 (b (b (b s61 s17) (b s176 s17)) (b s195 (b (b s11 s30) s80))))) (b l (b s16 (b (b (b s10 s180) s2) (b (b s49 s31) s2)))))) (by decide +kernel)
theorem t15458 : cover 60 (IBox.mk 26 5 5 5 8 5 20 5) = true :=
  cover_of_split t15430 t15457
theorem t15465 : cover 60 (IBox.mk 26 5 5 5 8 5 21 5) = true :=
  coverC_sound (c := (b (b (b s73 (b (b s208 s208) l)) s78) (b (b l (b s175 l)) s74))) (by decide +kernel)
theorem t15466 : cover 61 (IBox.mk 26 5 5 5 8 5 10 4) = true :=
  cover_of_split t15458 t15465
theorem t15489 : cover 60 (IBox.mk 26 5 5 5 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b s217 s111) (b s173 s114)) (b (b (b s16 (b s125 (b s219 s8))) s64) (b (b s16 (b s108 s125)) s64)))) (by decide +kernel)
theorem t15530 : cover 60 (IBox.mk 26 5 5 5 9 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b s40 s22) s77) (b (b s40 (b s23 l)) (b s76 s49))) l) (b (b (b s124 s23) (b (b s228 s3) s23)) s16)) (b (b s210 l) s115)) (b (b (b (b (b (b s40 s85) (b s152 s43)) (b (b s85 (b s32 l)) s142)) l) (b (b (b s238 (b s10 s3)) (b (b s50 s26) (b s10 s21))) s116)) (b (b (b s208 (b s189 s1)) l) (b (b s16 s225) l))))) (by decide +kernel)
theorem t15531 : cover 61 (IBox.mk 26 5 5 5 9 5 10 4) = true :=
  cover_of_split t15489 t15530
theorem t15532 : cover 62 (IBox.mk 26 5 5 5 4 4 10 4) = true :=
  cover_of_split t15466 t15531
theorem t15533 : cover 63 (IBox.mk 26 5 2 4 4 4 10 4) = true :=
  cover_of_split t15407 t15532
theorem t15574 : cover 62 (IBox.mk 27 5 4 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s156 (b (b s9 s113) (b s16 (b (b s1 s96) (b s1 s96))))) (b s92 (b s69 (b s16 (b s188 s188))))) (b (b l s92) s14)) (b (b (b s197 (b (b s32 s95) s57)) (b s197 (b (b s16 s34) s57))) (b (b s13 (b (b (b s14 s3) l) (b s100 s1))) (b s2 (b s85 (b s100 s1))))))) (by decide +kernel)
theorem t15603 : cover 59 (IBox.mk 54 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b (b s6 l) (b s6 l)) (b (b s189 l) s22)) (b (b s30 s36) (b (b (b s69 s80) s214) (b (b (b s32 s25) s56) (b s216 s94))))) (b l (b s130 (b (b (b s147 s159) s2) (b (b s76 s159) s13)))))) (by decide +kernel)
theorem t15634 : cover 59 (IBox.mk 55 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s70 s22) s73) (b (b s125 (b s219 s8)) (b (b (b s160 s57) (b s140 s114)) (b (b s160 s69) s137)))) (b l (b (b s35 (b s46 s1)) (b (b (b s76 (b s2 s30)) s13) (b (b s76 (b s50 s1)) s92)))))) (by decide +kernel)
theorem t15635 : cover 60 (IBox.mk 27 5 5 5 8 5 20 5) = true :=
  cover_of_split t15603 t15634
theorem t15638 : cover 60 (IBox.mk 27 5 5 5 8 5 21 5) = true :=
  coverC_sound (c := (b (b s132 s2) s155)) (by decide +kernel)
theorem t15639 : cover 61 (IBox.mk 27 5 5 5 8 5 10 4) = true :=
  cover_of_split t15635 t15638
theorem t15680 : cover 60 (IBox.mk 27 5 5 5 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s16 (b (b s105 s243) (b s105 s124))) s64) (b (b s16 (b (b s8 s46) (b (b s126 s1) s219))) s64)) (b (b (b s16 (b (b (b s63 s3) s124) (b s238 s244))) s173) (b (b s16 (b (b s124 s204) (b s124 s204))) s71)))) (by decide +kernel)
theorem t15705 : cover 59 (IBox.mk 54 6 5 5 9 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b s220 s138) (b s220 s132)) l) (b (b (b (b s16 s26) s154) (b (b s103 s26) (b s49 s31))) s30)) (b (b s175 l) (b (b s130 (b s35 s4)) l)))) (by decide +kernel)
theorem t15732 : cover 59 (IBox.mk 55 6 5 5 9 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b s164 s132) (b s163 s132)) l) (b (b (b (b s47 s63) (b s43 s159)) (b (b s139 s63) s215)) s30)) (b s40 (b (b (b s224 s2) (b s53 s2)) l)))) (by decide +kernel)
theorem t15733 : cover 60 (IBox.mk 27 5 5 5 9 5 21 5) = true :=
  cover_of_split t15705 t15732
theorem t15734 : cover 61 (IBox.mk 27 5 5 5 9 5 10 4) = true :=
  cover_of_split t15680 t15733
theorem t15735 : cover 62 (IBox.mk 27 5 5 5 4 4 10 4) = true :=
  cover_of_split t15639 t15734
theorem t15736 : cover 63 (IBox.mk 27 5 2 4 4 4 10 4) = true :=
  cover_of_split t15574 t15735
theorem t15737 : cover 64 (IBox.mk 13 4 2 4 4 4 10 4) = true :=
  cover_of_split t15533 t15736
theorem t15740 : cover 64 (IBox.mk 13 4 2 4 4 4 11 4) = true :=
  coverC_sound (c := (b (b s167 s74) (b s92 s2))) (by decide +kernel)
theorem t15741 : cover 65 (IBox.mk 13 4 2 4 4 4 5 3) = true :=
  cover_of_split t15737 t15740
theorem t15770 : cover 62 (IBox.mk 26 5 4 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s10 s197) (b s10 s197)) (b (b (b s85 s20) (b (b s16 (b s23 s3)) (b s16 s95))) (b (b s85 s4) (b (b s16 s89) (b s16 s100))))) (b s95 (b (b s105 s195) (b s105 s195))))) (by decide +kernel)
theorem t15809 : cover 61 (IBox.mk 26 5 5 5 10 5 10 4) = true :=
  coverC_sound (c := (b (b s179 (b s202 s244)) (b (b (b (b s45 (b (b s213 s2) (b s213 s13))) (b s16 (b s16 s103))) (b s64 (b s16 (b s83 s84)))) (b (b (b s109 (b (b s62 s13) (b (b s1 s49) s13))) (b s16 (b s103 s103))) (b (b s117 s116) s112))))) (by decide +kernel)
theorem t15826 : cover 61 (IBox.mk 26 5 5 5 11 5 10 4) = true :=
  coverC_sound (c := (b s45 (b (b s93 s240) (b (b s71 s80) s93)))) (by decide +kernel)
theorem t15827 : cover 62 (IBox.mk 26 5 5 5 5 4 10 4) = true :=
  cover_of_split t15809 t15826
theorem t15828 : cover 63 (IBox.mk 26 5 2 4 5 4 10 4) = true :=
  cover_of_split t15770 t15827
theorem t15857 : cover 62 (IBox.mk 27 5 4 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s22 s197) (b s22 (b s63 s3))) (b (b s227 (b s160 (b s16 s100))) (b (b s82 s10) (b (b s65 s25) (b s16 s9))))) (b s95 (b (b (b s201 s2) s195) (b s68 s195))))) (by decide +kernel)
theorem t15866 : cover 60 (IBox.mk 27 5 5 5 10 5 20 5) = true :=
  coverC_sound (c := (b (b s183 s202) (b s206 s102))) (by decide +kernel)
theorem t15899 : cover 60 (IBox.mk 27 5 5 5 10 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b s36 (b s8 s22)) (b (b (b l s85) s2) (b (b l s85) s1))) (b s16 (b (b s235 s4) (b s96 s44)))) (b (b s109 s30) (b s16 (b s84 s46)))) (b (b (b (b (b s219 s8) (b s105 s243)) (b (b (b l s85) s1) s208)) (b s16 (b s130 (b s224 s44)))) (b (b (b s108 (b s219 s10)) s30) s119)))) (by decide +kernel)
theorem t15900 : cover 61 (IBox.mk 27 5 5 5 10 5 10 4) = true :=
  cover_of_split t15866 t15899
theorem t15919 : cover 61 (IBox.mk 27 5 5 5 11 5 10 4) = true :=
  coverC_sound (c := (b s109 (b (b (b s129 s80) (b s71 s80)) (b (b (b s16 s191) s56) (b s129 s80))))) (by decide +kernel)
theorem t15920 : cover 62 (IBox.mk 27 5 5 5 5 4 10 4) = true :=
  cover_of_split t15900 t15919
theorem t15921 : cover 63 (IBox.mk 27 5 2 4 5 4 10 4) = true :=
  cover_of_split t15857 t15920
theorem t15922 : cover 64 (IBox.mk 13 4 2 4 5 4 10 4) = true :=
  cover_of_split t15828 t15921
theorem t15971 : cover 64 (IBox.mk 13 4 2 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s15 l) (b (b (b s13 (b s85 (b (b s20 s4) l))) (b s1 s164)) s1)) (b (b s175 l) (b (b (b (b s40 (b (b s83 s84) l)) s138) (b (b s40 s181) s132)) l))) (b (b (b s89 l) (b (b (b s1 s163) s198) l)) (b s40 (b (b (b (b s40 s181) s132) (b (b s147 s181) s78)) l))))) (by decide +kernel)
theorem t15972 : cover 65 (IBox.mk 13 4 2 4 5 4 5 3) = true :=
  cover_of_split t15922 t15971
theorem t15973 : cover 66 (IBox.mk 13 4 2 4 2 3 5 3) = true :=
  cover_of_split t15741 t15972
theorem t16010 : cover 62 (IBox.mk 26 5 6 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b l (b s16 s69)) s78) (b (b l (b s16 s69)) s2)) s30) (b (b (b (b s71 s94) s93) (b (b s129 s114) (b s71 s94))) (b (b s120 s78) (b s120 s78))))) (by decide +kernel)
theorem t16025 : cover 62 (IBox.mk 26 5 7 5 4 4 10 4) = true :=
  coverC_sound (c := (b l (b (b (b s93 (b s43 s17)) (b s93 (b s40 s80))) s16))) (by decide +kernel)
theorem t16026 : cover 63 (IBox.mk 26 5 3 4 4 4 10 4) = true :=
  cover_of_split t16010 t16025
theorem t16061 : cover 62 (IBox.mk 27 5 6 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b l (b s16 s171)) s1) (b (b l (b s16 (b s136 s70))) s1)) s30) (b (b (b (b (b s16 (b s30 s116)) s64) (b s186 s114)) (b (b (b s16 (b s16 s103)) s64) (b (b s16 s90) s64))) (b (b (b s10 s72) s78) (b (b s1 s144) s13))))) (by decide +kernel)
theorem t16076 : cover 62 (IBox.mk 27 5 7 5 4 4 10 4) = true :=
  coverC_sound (c := (b l (b (b (b (b s64 s56) (b s147 s80)) (b (b s121 s111) (b s76 s56))) s16))) (by decide +kernel)
theorem t16077 : cover 63 (IBox.mk 27 5 3 4 4 4 10 4) = true :=
  cover_of_split t16061 t16076
theorem t16078 : cover 64 (IBox.mk 13 4 3 4 4 4 10 4) = true :=
  cover_of_split t16026 t16077
theorem t16079 : cover 64 (IBox.mk 13 4 3 4 4 4 11 4) = true :=
  coverC_sound (c := s116) (by decide +kernel)
theorem t16080 : cover 65 (IBox.mk 13 4 3 4 4 4 5 3) = true :=
  cover_of_split t16078 t16079
theorem t16115 : cover 62 (IBox.mk 26 5 6 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s124 s242) s179) (b (b s137 s123) (b s137 s123))) (b s16 (b (b s206 s177) (b s240 s239))))) (by decide +kernel)
theorem t16132 : cover 62 (IBox.mk 26 5 7 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s219 s8) (b s242 s219)) (b s145 s145)) (b s16 (b (b (b s10 s17) s44) (b (b s22 s17) s44))))) (by decide +kernel)
theorem t16133 : cover 63 (IBox.mk 26 5 3 4 5 4 10 4) = true :=
  cover_of_split t16115 t16132
theorem t16170 : cover 62 (IBox.mk 27 5 6 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s244 s124) (b s211 s244)) (b (b (b (b s117 l) s121) s123) (b (b s42 s121) s123))) (b s45 (b (b s93 (b s121 s17)) (b s93 s214))))) (by decide +kernel)
theorem t16193 : cover 62 (IBox.mk 27 5 7 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s231 s179) (b s145 (b (b s152 s40) s78))) (b s16 (b (b (b s75 s31) s35) (b (b s40 s31) (b s75 s1)))))) (by decide +kernel)
theorem t16194 : cover 63 (IBox.mk 27 5 3 4 5 4 10 4) = true :=
  cover_of_split t16170 t16193
theorem t16195 : cover 64 (IBox.mk 13 4 3 4 5 4 10 4) = true :=
  cover_of_split t16133 t16194
theorem t16198 : cover 64 (IBox.mk 13 4 3 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s10 s144) s13) (b s138 s2))) (by decide +kernel)
theorem t16199 : cover 65 (IBox.mk 13 4 3 4 5 4 5 3) = true :=
  cover_of_split t16195 t16198
theorem t16200 : cover 66 (IBox.mk 13 4 3 4 2 3 5 3) = true :=
  cover_of_split t16080 t16199
theorem t16201 : cover 67 (IBox.mk 13 4 1 3 2 3 5 3) = true :=
  cover_of_split t15973 t16200
theorem t16202 : cover 68 (IBox.mk 6 3 1 3 2 3 5 3) = true :=
  cover_of_split t15364 t16201
theorem t16203 : cover 69 (IBox.mk 6 3 1 3 2 3 2 2) = true :=
  cover_of_split t14671 t16202
theorem t16224 : cover 68 (IBox.mk 6 3 1 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b (b s217 s80) (b s173 s17)) (b (b (b s16 s192) s80) (b s217 s80)))) (by decide +kernel)
theorem t16245 : cover 64 (IBox.mk 12 4 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s16 s34) s94) (b s217 s80)) (b (b (b s16 s168) s56) (b (b s16 (b s36 (b s219 s22))) s94)))) (by decide +kernel)
theorem t16270 : cover 62 (IBox.mk 24 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s49 s20) (b s160 s57)) (b (b (b s23 l) s4) (b s160 s57))) s25) (b (b (b s105 s81) (b s105 s81)) (b s198 (b s1 s221))))) (by decide +kernel)
theorem t16295 : cover 62 (IBox.mk 24 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s121 s64) (b s40 s99)) (b (b s121 s64) (b s40 s216))) s30) (b (b (b s18 s98) (b s102 (b s17 s12))) s55))) (by decide +kernel)
theorem t16296 : cover 63 (IBox.mk 24 5 2 4 6 4 11 4) = true :=
  cover_of_split t16270 t16295
theorem t16319 : cover 62 (IBox.mk 25 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s227 (b s160 (b s25 s84))) (b s227 (b s203 s69))) s25) (b (b (b (b s201 s2) s81) (b s68 s81)) (b s199 s91)))) (by decide +kernel)
theorem t16342 : cover 62 (IBox.mk 25 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s216 s64) (b s40 s140)) (b (b s140 s64) s123)) s73) (b (b s174 s174) s16))) (by decide +kernel)
theorem t16343 : cover 63 (IBox.mk 25 5 2 4 6 4 11 4) = true :=
  cover_of_split t16319 t16342
theorem t16344 : cover 64 (IBox.mk 12 4 2 4 6 4 11 4) = true :=
  cover_of_split t16296 t16343
theorem t16345 : cover 65 (IBox.mk 12 4 2 4 6 4 5 3) = true :=
  cover_of_split t16245 t16344
theorem t16352 : cover 64 (IBox.mk 12 4 2 4 7 4 10 4) = true :=
  coverC_sound (c := (b s179 s179)) (by decide +kernel)
theorem t16381 : cover 63 (IBox.mk 24 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s34 (b (b s30 (b s40 s85)) (b s30 (b s161 s85)))) (b s16 (b (b s4 (b s4 s26)) (b s4 (b s4 s201))))) (b (b s109 (b (b s123 s78) (b s123 s78))) (b s16 (b s225 s225))))) (by decide +kernel)
theorem t16406 : cover 63 (IBox.mk 25 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s34 (b (b s13 s164) (b s13 s164))) (b s16 (b (b s4 s235) (b s4 s96)))) (b (b s192 (b s145 s145)) (b s16 s190)))) (by decide +kernel)
theorem t16407 : cover 64 (IBox.mk 12 4 2 4 7 4 11 4) = true :=
  cover_of_split t16381 t16406
theorem t16408 : cover 65 (IBox.mk 12 4 2 4 7 4 5 3) = true :=
  cover_of_split t16352 t16407
theorem t16409 : cover 66 (IBox.mk 12 4 2 4 3 3 5 3) = true :=
  cover_of_split t16345 t16408
theorem t16426 : cover 64 (IBox.mk 12 4 3 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b s173 s80) s93) (b (b s217 s80) (b s173 s80)))) (by decide +kernel)
theorem t16465 : cover 64 (IBox.mk 12 4 3 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b s187 s77) (b (b s40 s75) (b s76 s22))) l) (b (b (b (b s207 s3) s23) (b s172 s4)) s1)) (b (b s210 l) s115)) (b (b (b (b (b (b s40 s43) s162) (b s123 (b s1 s43))) l) (b (b s128 (b (b s10 s17) s4)) l)) (b (b s175 l) s115)))) (by decide +kernel)
theorem t16466 : cover 65 (IBox.mk 12 4 3 4 6 4 5 3) = true :=
  cover_of_split t16426 t16465
theorem t16491 : cover 65 (IBox.mk 12 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b (b (b s131 (b s21 l)) (b s131 s242)) (b (b (b (b s45 s16) s112) s137) (b (b (b s41 s16) s112) s122)))) (by decide +kernel)
theorem t16492 : cover 66 (IBox.mk 12 4 3 4 3 3 5 3) = true :=
  cover_of_split t16466 t16491
theorem t16493 : cover 67 (IBox.mk 12 4 1 3 3 3 5 3) = true :=
  cover_of_split t16409 t16492
theorem t16526 : cover 64 (IBox.mk 13 4 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s16 (b s236 s236)) s61) (b (b s16 (b (b s243 s219) (b s131 s243))) s56)) (b (b (b s16 (b (b s10 s86) s196)) s57) (b (b s16 (b s231 s179)) s111)))) (by decide +kernel)
theorem t16549 : cover 62 (IBox.mk 26 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s227 (b s140 s69)) (b s213 (b s140 (b s16 s46)))) s25) (b (b (b s25 s81) (b s23 (b s63 (b l s32)))) (b s91 s2)))) (by decide +kernel)
theorem t16574 : cover 62 (IBox.mk 26 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s137 s123) (b s137 s123)) s1) (b (b (b s177 s102) (b s206 (b (b s2 s30) s17))) s16))) (by decide +kernel)
end Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
