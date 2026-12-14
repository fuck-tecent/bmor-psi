import Conjectures.Erdos.P1017.CoverBase

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
open Erdos1017.MiddleE2LargeUniversal.FixedPoint
theorem t16596 : cover 62 (IBox.mk 27 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s30 (b s40 s203)) (b s20 (b s40 s140))) s4) (b (b (b s23 (b (b s2 s25) s17)) (b s23 (b s90 s17))) s25))) (by decide +kernel)
theorem t16625 : cover 62 (IBox.mk 27 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s122 s123) (b (b (b s117 l) s121) s123)) l) (b (b (b s240 (b s176 s17)) (b s245 (b s41 s17))) s16))) (by decide +kernel)
theorem t16626 : cover 63 (IBox.mk 27 5 2 4 6 4 11 4) = true :=
  cover_of_split t16596 t16625
theorem t16635 : cover 64 (IBox.mk 13 4 2 4 7 4 10 4) = true :=
  coverC_sound (c := (b s179 s179)) (by decide +kernel)
theorem t16656 : cover 63 (IBox.mk 26 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s33 s62) (b (b s2 (b s82 s85)) (b s1 s133))) (b s16 (b (b s4 s96) s45))) (b (b (b s36 s39) (b (b s141 s135) (b s141 s13))) (b s16 s190)))) (by decide +kernel)
theorem t16679 : cover 63 (IBox.mk 27 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s62 s62) (b s198 (b s1 s162))) (b s16 (b s45 s237))) (b (b (b s226 (b s243 s37)) (b (b (b s152 s40) s2) (b s142 s2))) (b s16 (b (b s35 s44) (b s224 s44)))))) (by decide +kernel)
theorem t16680 : cover 64 (IBox.mk 13 4 2 4 7 4 11 4) = true :=
  cover_of_split t16656 t16679
theorem t16681 : cover 65 (IBox.mk 13 4 2 4 7 4 5 3) = true :=
  cover_of_split t16635 t16680
theorem t16707 : cover 64 (IBox.mk 13 4 3 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s16 (b s36 s226)) s94) (b s217 s80)) (b (b (b s16 (b (b s243 s37) (b s131 s243))) s56) (b (b s16 (b s36 s39)) s80)))) (by decide +kernel)
theorem t16746 : cover 64 (IBox.mk 13 4 3 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b s123 s138) (b s123 s132)) l) (b (b (b s154 s44) (b s154 s44)) l)) (b s40 (b (b s84 s194) l))) (b (b (b (b (b (b s147 s40) s78) s145) l) (b (b (b s154 s44) (b (b s49 s31) s44)) l)) (b s40 (b (b s194 s194) l))))) (by decide +kernel)
theorem t16747 : cover 65 (IBox.mk 13 4 3 4 6 4 5 3) = true :=
  cover_of_split t16707 t16746
theorem t16776 : cover 65 (IBox.mk 13 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b (b s231 s231) (b (b (b (b s212 s16) (b s16 (b (b s44 s1) s83))) (b (b s117 l) s121)) (b (b (b s192 s30) s119) (b s42 s121))))) (by decide +kernel)
theorem t16777 : cover 66 (IBox.mk 13 4 3 4 3 3 5 3) = true :=
  cover_of_split t16747 t16776
theorem t16811 : cover 68 (IBox.mk 7 3 0 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s30 s59) (b (b s168 (b (b s2 (b s55 (b s2 s25))) (b s2 (b s44 s90)))) (b s16 (b (b s1 s197) (b s1 s197))))) (b s5 (b (b (b s58 s23) (b (b s1 (b s1 s90)) (b s1 (b l s59)))) (b s16 (b (b s1 s197) (b s1 s197))))))) (by decide +kernel)
theorem t16844 : cover 68 (IBox.mk 7 3 0 3 2 3 5 3) = true :=
  coverC_sound (c := (b (b s74 (b (b (b (b s1 (b s82 (b (b s20 s2) s1))) s198) s1) (b (b (b s4 (b s160 (b s25 (b s20 s2)))) (b s2 (b (b s25 s10) s69))) s25))) (b s2 (b (b (b (b l (b l s85)) (b l s74)) s1) (b (b (b s2 (b s139 s69)) (b s2 (b s85 (b s25 s10)))) s46))))) (by decide +kernel)
theorem t16845 : cover 69 (IBox.mk 7 3 0 3 2 3 2 2) = true :=
  cover_of_split t16811 t16844
theorem t16856 : cover 68 (IBox.mk 7 3 0 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s169 (b (b s16 s95) s80)) (b (b s33 s13) (b (b s16 s95) s80)))) (by decide +kernel)
theorem t16881 : cover 67 (IBox.mk 14 4 0 3 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b s46 s1) s171) (b (b (b (b s23 (b s61 s63)) (b s23 (b s69 s63))) (b (b s1 s163) s198)) (b (b s236 s236) (b (b s30 (b s139 s171)) (b s30 (b s85 (b s25 s10)))))))) (by decide +kernel)
theorem t16898 : cover 67 (IBox.mk 15 4 0 3 3 3 5 3) = true :=
  coverC_sound (c := (b (b s10 s35) (b (b (b (b s23 (b s69 s63)) (b s23 (b s69 s63))) (b (b l (b s1 s82)) s14)) (b (b s236 s236) (b (b s13 (b s85 s139)) (b s2 s164)))))) (by decide +kernel)
theorem t16899 : cover 68 (IBox.mk 7 3 0 3 3 3 5 3) = true :=
  cover_of_split t16881 t16898
theorem t16900 : cover 69 (IBox.mk 7 3 0 3 3 3 2 2) = true :=
  cover_of_split t16856 t16899
theorem t16901 : cover 70 (IBox.mk 7 3 0 3 1 2 2 2) = true :=
  cover_of_split t16845 t16900
theorem t16916 : cover 64 (IBox.mk 14 4 2 4 4 4 8 4) = true :=
  coverC_sound (c := (b (b (b s57 s63) s93) (b (b s57 s63) s93))) (by decide +kernel)
theorem t16955 : cover 63 (IBox.mk 28 5 2 4 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b (b s33 s58) (b (b s2 (b s69 s63)) (b s2 (b s55 s63)))) (b s16 (b (b s1 s86) (b s1 s86)))) (b (b (b (b s243 s2) (b s204 s2)) (b (b (b (b s30 s62) s64) (b l s111)) (b (b (b s30 s73) s64) s67))) (b s16 (b (b s241 s124) (b s202 s244)))))) (by decide +kernel)
theorem t16992 : cover 63 (IBox.mk 29 5 2 4 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b s168 (b (b s3 (b s30 (b s2 s25))) (b s2 (b s4 s90)))) (b s16 (b (b s1 s105) (b s1 s197)))) (b (b (b (b (b s159 s2) s3) (b s235 s3)) (b (b (b s73 s64) s67) (b (b l (b s16 s99)) (b l s186)))) (b s45 (b (b (b s56 s126) s211) (b (b s61 s17) s206)))))) (by decide +kernel)
theorem t16993 : cover 64 (IBox.mk 14 4 2 4 4 4 9 4) = true :=
  cover_of_split t16955 t16992
theorem t16994 : cover 65 (IBox.mk 14 4 2 4 4 4 4 3) = true :=
  cover_of_split t16916 t16993
theorem t17013 : cover 65 (IBox.mk 14 4 2 4 5 4 4 3) = true :=
  coverC_sound (c := (b s192 (b (b s195 (b s71 s80)) (b s195 (b (b s16 s109) s94))))) (by decide +kernel)
theorem t17014 : cover 66 (IBox.mk 14 4 2 4 2 3 4 3) = true :=
  cover_of_split t16994 t17013
theorem t17025 : cover 64 (IBox.mk 14 4 3 4 4 4 8 4) = true :=
  coverC_sound (c := (b (b s245 (b l s12)) (b s93 s29))) (by decide +kernel)
theorem t17048 : cover 63 (IBox.mk 28 5 3 4 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b s90 (b (b (b l s114) s2) (b s67 s1))) (b s16 (b (b s124 s242) s179))) (b l (b s16 (b (b s219 s22) (b s242 s243)))))) (by decide +kernel)
theorem t17075 : cover 63 (IBox.mk 29 5 3 4 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b (b s25 s8) (b (b s67 l) (b (b l s121) l))) (b s16 (b (b s244 s241) (b s211 s244)))) (b l (b s16 (b (b s124 (b s31 s1)) (b s241 s204)))))) (by decide +kernel)
theorem t17076 : cover 64 (IBox.mk 14 4 3 4 4 4 9 4) = true :=
  cover_of_split t17048 t17075
theorem t17077 : cover 65 (IBox.mk 14 4 3 4 4 4 4 3) = true :=
  cover_of_split t17025 t17076
theorem t17094 : cover 65 (IBox.mk 14 4 3 4 5 4 4 3) = true :=
  coverC_sound (c := (b s109 (b (b s93 s245) (b (b (b s16 s176) s80) s93)))) (by decide +kernel)
theorem t17095 : cover 66 (IBox.mk 14 4 3 4 2 3 4 3) = true :=
  cover_of_split t17077 t17094
theorem t17096 : cover 67 (IBox.mk 14 4 1 3 2 3 4 3) = true :=
  cover_of_split t17014 t17095
theorem t17111 : cover 64 (IBox.mk 15 4 2 4 4 4 8 4) = true :=
  coverC_sound (c := (b (b (b s57 s63) (b s186 s56)) (b (b (b s25 s84) s63) (b s64 s111)))) (by decide +kernel)
theorem t17122 : cover 62 (IBox.mk 30 5 4 5 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b s58 s7) (b (b s1 (b s1 (b s4 s84))) (b s1 (b l s69)))) (b s16 (b (b s1 s197) (b s1 s197))))) (by decide +kernel)
theorem t17161 : cover 62 (IBox.mk 30 5 5 5 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b (b (b s1 s24) s6) (b (b l s26) s29)) (b (b (b l (b s16 (b s62 s106))) s67) (b (b l (b s16 (b s236 (b s22 s219)))) (b l (b s16 (b s46 s25)))))) (b s109 (b (b (b (b s32 s16) s80) s240) (b s93 s93))))) (by decide +kernel)
theorem t17162 : cover 63 (IBox.mk 30 5 2 4 4 4 9 4) = true :=
  cover_of_split t17122 t17161
theorem t17173 : cover 62 (IBox.mk 31 5 4 5 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b s7 s28) (b (b s1 (b l s69)) (b l (b l s69)))) (b s16 (b (b s10 s197) (b s10 s197))))) (by decide +kernel)
theorem t17210 : cover 61 (IBox.mk 31 5 5 5 8 5 9 4) = true :=
  coverC_sound (c := (b (b (b (b l (b s1 s32)) s158) (b (b l s94) s158)) (b (b (b l (b s16 (b (b s22 s204) (b s22 (b s159 s2))))) (b l (b s16 (b s89 s9)))) (b (b l (b s65 (b (b s1 (b s159 s5)) (b s2 (b s116 s26))))) (b l (b s16 (b (b s28 s3) (b s27 s28)))))))) (by decide +kernel)
theorem t17227 : cover 61 (IBox.mk 31 5 5 5 9 5 9 4) = true :=
  coverC_sound (c := (b (b s36 s39) (b (b (b (b s16 s65) s94) s93) (b (b (b s16 s95) s56) (b s173 s94))))) (by decide +kernel)
theorem t17228 : cover 62 (IBox.mk 31 5 5 5 4 4 9 4) = true :=
  cover_of_split t17210 t17227
theorem t17229 : cover 63 (IBox.mk 31 5 2 4 4 4 9 4) = true :=
  cover_of_split t17173 t17228
theorem t17230 : cover 64 (IBox.mk 15 4 2 4 4 4 9 4) = true :=
  cover_of_split t17162 t17229
theorem t17231 : cover 65 (IBox.mk 15 4 2 4 4 4 4 3) = true :=
  cover_of_split t17111 t17230
theorem t17256 : cover 65 (IBox.mk 15 4 2 4 5 4 4 3) = true :=
  coverC_sound (c := (b (b (b s22 s37) (b s22 (b s12 l))) (b (b (b (b s25 s95) s80) (b (b s16 (b s36 s39)) s114)) (b (b (b s32 s95) s56) (b (b s16 (b (b s219 s38) (b s246 (b s126 s1)))) s64))))) (by decide +kernel)
theorem t17257 : cover 66 (IBox.mk 15 4 2 4 2 3 4 3) = true :=
  cover_of_split t17231 t17256
theorem t17268 : cover 64 (IBox.mk 15 4 3 4 4 4 8 4) = true :=
  coverC_sound (c := (b (b (b s193 s80) s158) (b (b s41 s114) (b l s94)))) (by decide +kernel)
theorem t17301 : cover 63 (IBox.mk 30 5 3 4 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b (b (b s28 l) (b s27 l)) (b (b (b l s41) l) (b (b l s41) l))) (b s176 (b (b s239 (b s94 s126)) (b s245 s239)))) (b l (b s16 (b (b s202 (b s159 s2)) (b (b s94 s12) s235)))))) (by decide +kernel)
theorem t17340 : cover 63 (IBox.mk 31 5 3 4 4 4 9 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b l s31) l) (b (b l s159) l)) (b (b (b l (b s30 s36)) l) (b (b l s41) l))) (b (b s30 s36) (b (b s93 s245) (b s93 s93)))) (b l (b s117 (b (b (b (b s50 s16) s17) (b s73 s12)) (b s245 (b s1 s17))))))) (by decide +kernel)
theorem t17341 : cover 64 (IBox.mk 15 4 3 4 4 4 9 4) = true :=
  cover_of_split t17301 t17340
theorem t17342 : cover 65 (IBox.mk 15 4 3 4 4 4 4 3) = true :=
  cover_of_split t17268 t17341
theorem t17365 : cover 65 (IBox.mk 15 4 3 4 5 4 4 3) = true :=
  coverC_sound (c := (b (b s36 s226) (b (b (b (b s16 s109) s94) (b s173 s80)) (b (b (b s16 (b s36 s226)) s114) (b s217 s94))))) (by decide +kernel)
theorem t17366 : cover 66 (IBox.mk 15 4 3 4 2 3 4 3) = true :=
  cover_of_split t17342 t17365
theorem t17367 : cover 67 (IBox.mk 15 4 1 3 2 3 4 3) = true :=
  cover_of_split t17257 t17366
theorem t17368 : cover 68 (IBox.mk 7 3 1 3 2 3 4 3) = true :=
  cover_of_split t17096 t17367
theorem t17397 : cover 62 (IBox.mk 28 5 4 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s92 (b s171 (b s16 (b s188 s5)))) (b s92 (b s16 (b s95 (b s3 s14))))) s113) (b (b (b (b s20 s5) (b (b s16 (b s33 s50)) s57)) (b (b s4 s5) (b (b s16 s100) s57))) (b (b s1 (b s85 (b (b s5 s3) l))) (b s1 (b s49 (b s9 l))))))) (by decide +kernel)
theorem t17434 : cover 59 (IBox.mk 56 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b s152 (b (b (b s105 s243) (b s105 s124)) (b (b (b (b s16 s46) s69) s137) (b (b (b s16 s10) s69) s137)))) (b l (b (b (b s8 s2) (b (b s31 s1) s2)) (b (b s141 (b l s43)) (b (b s152 s40) s132)))))) (by decide +kernel)
theorem t17469 : cover 59 (IBox.mk 57 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b s1 (b (b (b s197 s124) (b s197 s202)) (b (b (b s140 s69) s137) (b (b s139 s171) (b s40 s193))))) (b l (b (b (b s204 s3) (b (b (b s1 s73) s2) s3)) (b (b s138 s132) (b s132 s132)))))) (by decide +kernel)
theorem t17470 : cover 60 (IBox.mk 28 5 5 5 8 5 20 5) = true :=
  cover_of_split t17434 t17469
theorem t17473 : cover 60 (IBox.mk 28 5 5 5 8 5 21 5) = true :=
  coverC_sound (c := (b s155 (b s223 s1))) (by decide +kernel)
theorem t17474 : cover 61 (IBox.mk 28 5 5 5 8 5 10 4) = true :=
  cover_of_split t17470 t17473
theorem t17499 : cover 59 (IBox.mk 56 6 5 5 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b (b s1 s32) s26) (b s80 s126)) (b (b s94 s26) s177))) s217) (b (b s16 (b (b s202 s25) (b s183 s235))) s129))) (by decide +kernel)
theorem t17534 : cover 59 (IBox.mk 57 6 5 5 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b s117 (b (b (b s90 s63) (b (b s50 s16) s17)) (b (b s90 s63) s93))) (b s16 (b s125 (b s46 s8)))) (b (b s45 (b (b s206 (b s10 s17)) (b s240 (b s49 s17)))) (b s16 s192)))) (by decide +kernel)
theorem t17535 : cover 60 (IBox.mk 28 5 5 5 9 5 20 5) = true :=
  cover_of_split t17499 t17534
theorem t17558 : cover 59 (IBox.mk 56 6 5 5 9 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b s133 s78) (b s167 s78)) l) (b (b (b (b s139 (b s2 s25)) (b s40 s4)) (b (b s85 s16) s187)) s30)) (b s40 (b (b (b (b s147 s10) s13) (b s77 s13)) l)))) (by decide +kernel)
theorem t17583 : cover 59 (IBox.mk 57 6 5 5 9 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b s221 s78) (b s74 s78)) l) (b (b (b (b s85 s83) (b s40 s43)) (b (b s85 s139) s123)) s4)) (b s40 (b (b (b (b s76 s49) s52) (b (b s76 s43) (b l s75))) l)))) (by decide +kernel)
theorem t17584 : cover 60 (IBox.mk 28 5 5 5 9 5 21 5) = true :=
  cover_of_split t17558 t17583
theorem t17585 : cover 61 (IBox.mk 28 5 5 5 9 5 10 4) = true :=
  cover_of_split t17535 t17584
theorem t17586 : cover 62 (IBox.mk 28 5 5 5 4 4 10 4) = true :=
  cover_of_split t17474 t17585
theorem t17587 : cover 63 (IBox.mk 28 5 2 4 4 4 10 4) = true :=
  cover_of_split t17397 t17586
theorem t17610 : cover 62 (IBox.mk 29 5 4 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s13 (b s4 (b (b s20 s4) s89))) (b s1 (b s4 s160))) s25) (b (b (b s235 (b (b s16 s100) s57)) (b s96 (b (b s16 s48) s57))) (b s198 (b l s167))))) (by decide +kernel)
theorem t17643 : cover 59 (IBox.mk 58 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b l (b (b (b s197 s183) (b s238 s239)) (b (b (b s85 (b s25 s10)) s122) (b (b s85 s140) (b (b s153 l) s121))))) (b l (b (b (b s235 s28) (b (b s1 s17) s27)) (b (b s132 s132) (b s132 s132)))))) (by decide +kernel)
theorem t17680 : cover 59 (IBox.mk 59 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b l (b (b (b s238 s93) (b (b s63 s24) s93)) (b (b (b s85 s139) (b (b s125 l) s121)) (b (b s82 s85) (b (b s36 l) (b s117 s30)))))) (b l (b (b (b s29 s29) (b s158 s29)) (b (b s132 s132) (b s132 s132)))))) (by decide +kernel)
theorem t17681 : cover 60 (IBox.mk 29 5 5 5 8 5 20 5) = true :=
  cover_of_split t17643 t17680
theorem t17682 : cover 60 (IBox.mk 29 5 5 5 8 5 21 5) = true :=
  coverC_sound (c := (b (b s135 s1) s208)) (by decide +kernel)
theorem t17683 : cover 61 (IBox.mk 29 5 5 5 8 5 10 4) = true :=
  cover_of_split t17681 t17682
theorem t17702 : cover 58 (IBox.mk 58 6 10 6 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b s30 s36) (b (b (b s69 s63) s93) (b (b s69 s63) (b s64 s94)))) (b s16 (b (b s46 (b s126 s1)) (b s8 s124))))) (by decide +kernel)
theorem t17721 : cover 58 (IBox.mk 58 6 11 6 9 5 20 5) = true :=
  coverC_sound (c := (b (b s109 (b (b (b s193 s80) (b s43 s80)) (b s214 (b s40 (b s1 s116))))) (b s16 (b (b s219 s46) (b s242 s219))))) (by decide +kernel)
theorem t17722 : cover 59 (IBox.mk 58 6 5 5 9 5 20 5) = true :=
  cover_of_split t17702 t17721
theorem t17743 : cover 58 (IBox.mk 59 6 10 6 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b s36 (b s22 s219)) (b (b (b s171 s63) (b s64 s111)) (b (b (b s25 s10) s63) (b (b s16 s153) s64)))) (b s16 (b (b s86 s124) (b s86 s244))))) (by decide +kernel)
theorem t17766 : cover 58 (IBox.mk 59 6 11 6 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b s36 s125) (b (b (b s121 s56) s215) (b (b s121 s111) (b s40 s176)))) (b s16 (b (b s124 s242) s179)))) (by decide +kernel)
theorem t17767 : cover 59 (IBox.mk 59 6 5 5 9 5 20 5) = true :=
  cover_of_split t17743 t17766
theorem t17768 : cover 60 (IBox.mk 29 5 5 5 9 5 20 5) = true :=
  cover_of_split t17722 t17767
theorem t17811 : cover 60 (IBox.mk 29 5 5 5 9 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b (b s13 s189) s51) l) (b (b (b (b s85 s139) s123) (b (b s82 s85) s123)) s1)) (b s147 (b (b s145 (b s205 s78)) l))) (b (b (b s103 l) (b (b (b s133 s123) (b s167 s123)) l)) (b s76 (b (b (b s138 s13) (b s132 s2)) l))))) (by decide +kernel)
theorem t17812 : cover 61 (IBox.mk 29 5 5 5 9 5 10 4) = true :=
  cover_of_split t17768 t17811
theorem t17813 : cover 62 (IBox.mk 29 5 5 5 4 4 10 4) = true :=
  cover_of_split t17683 t17812
theorem t17814 : cover 63 (IBox.mk 29 5 2 4 4 4 10 4) = true :=
  cover_of_split t17610 t17813
theorem t17815 : cover 64 (IBox.mk 14 4 2 4 4 4 10 4) = true :=
  cover_of_split t17587 t17814
theorem t17816 : cover 64 (IBox.mk 14 4 2 4 4 4 11 4) = true :=
  coverC_sound (c := s210) (by decide +kernel)
theorem t17817 : cover 65 (IBox.mk 14 4 2 4 4 4 5 3) = true :=
  cover_of_split t17815 t17816
theorem t17846 : cover 62 (IBox.mk 28 5 4 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s22 s238) (b s22 s238)) (b (b s30 (b (b s95 s4) (b s16 s89))) (b s30 (b (b s95 s1) s160)))) (b (b s20 s33) (b (b s25 s195) (b s96 s195))))) (by decide +kernel)
theorem t17861 : cover 60 (IBox.mk 28 5 5 5 10 5 20 5) = true :=
  coverC_sound (c := (b (b s240 s206) (b s93 s240))) (by decide +kernel)
theorem t17882 : cover 59 (IBox.mk 56 6 5 5 10 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b s105 s124) (b s105 s124)) (b (b s74 s1) s136)) (b s16 (b (b s224 s224) (b s227 s247)))) (b (b (b (b s136 s4) s47) s30) s119))) (by decide +kernel)
theorem t17903 : cover 59 (IBox.mk 57 6 5 5 10 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b s197 s124) (b s197 s202)) (b s136 s4)) (b s41 (b (b (b s82 s10) s77) (b (b s73 s10) (b s152 s10))))) (b (b (b s103 (b s7 s4)) s30) (b s45 (b s46 s136))))) (by decide +kernel)
theorem t17904 : cover 60 (IBox.mk 28 5 5 5 10 5 21 5) = true :=
  cover_of_split t17882 t17903
theorem t17905 : cover 61 (IBox.mk 28 5 5 5 10 5 10 4) = true :=
  cover_of_split t17861 t17904
theorem t17928 : cover 61 (IBox.mk 28 5 5 5 11 5 10 4) = true :=
  coverC_sound (c := (b s192 (b (b (b (b s16 (b (b s46 s10) s60)) s111) (b s129 s56)) (b (b (b s16 (b s60 s47)) s64) (b (b s16 s118) s111))))) (by decide +kernel)
theorem t17929 : cover 62 (IBox.mk 28 5 5 5 5 4 10 4) = true :=
  cover_of_split t17905 t17928
theorem t17930 : cover 63 (IBox.mk 28 5 2 4 5 4 10 4) = true :=
  cover_of_split t17846 t17929
theorem t17961 : cover 62 (IBox.mk 29 5 4 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s22 s81) (b s46 s81)) (b (b s13 (b (b s95 s1) s160)) (b s13 (b s85 (b s16 s10))))) (b s34 (b (b s96 (b s69 s80)) (b s44 (b s69 s94)))))) (by decide +kernel)
theorem t17976 : cover 60 (IBox.mk 29 5 5 5 10 5 20 5) = true :=
  coverC_sound (c := (b (b s93 s93) (b (b (b s16 s65) s80) s93))) (by decide +kernel)
theorem t18001 : cover 59 (IBox.mk 58 6 5 5 10 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b (b s58 s5) s183) (b (b s20 s5) (b (b s2 s30) s17))) s16) (b (b s30 s36) (b (b s30 s62) (b s30 (b s1 s49))))) (b (b (b (b (b s10 s21) s44) (b (b s10 s180) s44)) s1) (b s41 s175)))) (by decide +kernel)
theorem t18030 : cover 59 (IBox.mk 59 6 5 5 10 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b (b s4 s5) (b s99 s17)) (b (b s4 s201) s214)) s16) (b (b s36 (b s22 s8)) (b (b s13 (b l s43)) (b s13 s132)))) (b (b (b (b (b s49 s31) s44) (b (b s43 s31) s224)) l) (b s192 s16)))) (by decide +kernel)
theorem t18031 : cover 60 (IBox.mk 29 5 5 5 10 5 21 5) = true :=
  cover_of_split t18001 t18030
theorem t18032 : cover 61 (IBox.mk 29 5 5 5 10 5 10 4) = true :=
  cover_of_split t17976 t18031
theorem t18059 : cover 61 (IBox.mk 29 5 5 5 11 5 10 4) = true :=
  coverC_sound (c := (b (b (b s219 s38) (b (b s24 s1) s219)) (b (b (b (b s16 (b s222 s222)) s64) (b s88 s64)) (b (b (b s16 (b s222 s45)) (b s16 s65)) (b s112 s64))))) (by decide +kernel)
theorem t18060 : cover 62 (IBox.mk 29 5 5 5 5 4 10 4) = true :=
  cover_of_split t18032 t18059
theorem t18061 : cover 63 (IBox.mk 29 5 2 4 5 4 10 4) = true :=
  cover_of_split t17961 t18060
theorem t18062 : cover 64 (IBox.mk 14 4 2 4 5 4 10 4) = true :=
  cover_of_split t17930 t18061
theorem t18089 : cover 64 (IBox.mk 14 4 2 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s85 (b (b s198 (b l s92)) l)) (b s40 (b (b (b s120 s78) (b s120 s78)) l))) (b (b s85 (b s15 l)) (b s40 (b (b (b s200 s78) (b s200 s189)) l))))) (by decide +kernel)
theorem t18090 : cover 65 (IBox.mk 14 4 2 4 5 4 5 3) = true :=
  cover_of_split t18062 t18089
theorem t18091 : cover 66 (IBox.mk 14 4 2 4 2 3 5 3) = true :=
  cover_of_split t17817 t18090
theorem t18136 : cover 62 (IBox.mk 28 5 6 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b l (b s153 (b (b s92 l) (b s78 l)))) l) (b (b l (b (b s46 s8) (b (b s78 l) (b s135 l)))) l)) s30) (b (b (b (b (b s16 (b s103 (b s96 s4))) s71) (b s119 s64)) (b (b (b s16 (b s130 (b s35 s44))) (b s16 s109)) (b s119 s71))) (b (b s132 s2) s155)))) (by decide +kernel)
theorem t18155 : cover 62 (IBox.mk 28 5 7 5 4 4 10 4) = true :=
  coverC_sound (c := (b l (b (b (b (b s121 s64) (b s76 (b s11 s116))) (b (b s121 s64) (b s76 s121))) s30))) (by decide +kernel)
theorem t18156 : cover 63 (IBox.mk 28 5 3 4 4 4 10 4) = true :=
  cover_of_split t18136 t18155
theorem t18171 : cover 61 (IBox.mk 29 5 6 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b l (b (b s38 (b s28 l)) (b s70 s22))) l) (b (b l (b (b (b s27 l) (b (b l s31) l)) s30)) l)) s10)) (by decide +kernel)
theorem t18208 : cover 61 (IBox.mk 29 5 6 5 9 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b s45 (b (b (b s75 s1) s35) (b s53 s44))) (b s16 (b s108 (b s8 s10)))) (b s119 s129)) (b (b (b s109 (b (b s53 s20) (b (b s40 s22) s13))) (b s16 (b (b s243 s4) (b s204 s4)))) (b (b s117 (b s46 s136)) (b s16 (b s30 s116))))) (b s155 (b s223 s1)))) (by decide +kernel)
theorem t18209 : cover 62 (IBox.mk 29 5 6 5 4 4 10 4) = true :=
  cover_of_split t18171 t18208
theorem t18226 : cover 62 (IBox.mk 29 5 7 5 4 4 10 4) = true :=
  coverC_sound (c := (b l (b (b (b (b s121 s64) (b s76 s121)) (b (b (b s16 s73) s64) (b s152 s121))) s30))) (by decide +kernel)
theorem t18227 : cover 63 (IBox.mk 29 5 3 4 4 4 10 4) = true :=
  cover_of_split t18209 t18226
theorem t18228 : cover 64 (IBox.mk 14 4 3 4 4 4 10 4) = true :=
  cover_of_split t18156 t18227
theorem t18229 : cover 64 (IBox.mk 14 4 3 4 4 4 11 4) = true :=
  coverC_sound (c := s30) (by decide +kernel)
theorem t18230 : cover 65 (IBox.mk 14 4 3 4 4 4 5 3) = true :=
  cover_of_split t18228 t18229
theorem t18251 : cover 61 (IBox.mk 28 5 6 5 10 5 10 4) = true :=
  coverC_sound (c := (b (b (b s102 s211) (b s206 s177)) (b (b (b (b (b s83 s84) l) s121) s123) (b (b s181 s121) s123)))) (by decide +kernel)
theorem t18268 : cover 61 (IBox.mk 28 5 6 5 11 5 10 4) = true :=
  coverC_sound (c := (b s109 (b (b s93 s214) (b (b s64 s56) s214)))) (by decide +kernel)
theorem t18269 : cover 62 (IBox.mk 28 5 6 5 5 4 10 4) = true :=
  cover_of_split t18251 t18268
theorem t18290 : cover 62 (IBox.mk 28 5 7 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s244 s124) (b s211 s244)) (b (b s142 s189) (b s138 s13))) (b s176 (b (b s215 s248) (b s215 s53))))) (by decide +kernel)
theorem t18291 : cover 63 (IBox.mk 28 5 3 4 5 4 10 4) = true :=
  cover_of_split t18269 t18290
theorem t18318 : cover 61 (IBox.mk 29 5 6 5 10 5 10 4) = true :=
  coverC_sound (c := (b (b (b s240 s239) (b s93 s245)) (b (b (b (b (b s84 s194) l) (b s45 s73)) s123) (b (b (b (b s194 s194) l) (b s41 s1)) (b s40 (b s45 l)))))) (by decide +kernel)
theorem t18335 : cover 61 (IBox.mk 29 5 6 5 11 5 10 4) = true :=
  coverC_sound (c := (b (b s36 s39) (b (b (b s119 s111) (b (b s16 s73) s56)) (b (b s64 s64) (b s140 s111))))) (by decide +kernel)
theorem t18336 : cover 62 (IBox.mk 29 5 6 5 5 4 10 4) = true :=
  cover_of_split t18318 t18335
theorem t18359 : cover 62 (IBox.mk 29 5 7 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s177 s211) (b s239 s177)) (b (b s132 s2) s155)) (b s109 (b (b (b s40 (b s1 s73)) s53) (b (b s40 s83) s53))))) (by decide +kernel)
theorem t18360 : cover 63 (IBox.mk 29 5 3 4 5 4 10 4) = true :=
  cover_of_split t18336 t18359
theorem t18361 : cover 64 (IBox.mk 14 4 3 4 5 4 10 4) = true :=
  cover_of_split t18291 t18360
theorem t18364 : cover 64 (IBox.mk 14 4 3 4 5 4 11 4) = true :=
  coverC_sound (c := (b s155 s155)) (by decide +kernel)
theorem t18365 : cover 65 (IBox.mk 14 4 3 4 5 4 5 3) = true :=
  cover_of_split t18361 t18364
theorem t18366 : cover 66 (IBox.mk 14 4 3 4 2 3 5 3) = true :=
  cover_of_split t18230 t18365
theorem t18367 : cover 67 (IBox.mk 14 4 1 3 2 3 5 3) = true :=
  cover_of_split t18091 t18366
theorem t18386 : cover 62 (IBox.mk 30 5 4 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s1 (b l (b s84 s46))) (b s1 (b l (b (b s2 s3) s1)))) s25) (b (b (b s96 (b (b s16 s9) s57)) (b s44 (b s160 (b s25 s65)))) (b (b l s92) s14)))) (by decide +kernel)
theorem t18425 : cover 59 (IBox.mk 60 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b l (b (b (b (b (b s2 s25) s63) (b s193 s94)) (b (b s90 s63) (b (b s116 s30) s114))) (b (b s167 (b (b s36 l) (b s41 s1))) (b s167 (b (b (b s70 s22) l) (b s118 l)))))) (b l (b (b (b s158 s158) (b (b l s94) s158)) (b (b s132 s78) (b s132 s78)))))) (by decide +kernel)
theorem t18464 : cover 59 (IBox.mk 61 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b l (b (b (b (b s16 s63) (b s41 s64)) (b (b s44 s63) (b s41 s64))) (b (b s221 (b s76 s115)) (b s13 (b s152 (b (b s16 s237) l)))))) (b l (b (b (b (b l s111) (b l s56)) (b s67 (b l s111))) (b (b (b l s72) s78) (b (b l s72) s78)))))) (by decide +kernel)
theorem t18465 : cover 60 (IBox.mk 30 5 5 5 8 5 20 5) = true :=
  cover_of_split t18425 t18464
theorem t18466 : cover 60 (IBox.mk 30 5 5 5 8 5 21 5) = true :=
  coverC_sound (c := (b s208 s208)) (by decide +kernel)
theorem t18467 : cover 61 (IBox.mk 30 5 5 5 8 5 10 4) = true :=
  cover_of_split t18465 t18466
theorem t18492 : cover 58 (IBox.mk 60 6 10 6 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s22 s242) (b s46 s124)) (b (b (b s139 s63) (b s119 s64)) (b (b s139 (b s2 s46)) (b s64 s71)))) (b s16 (b (b s105 s211) (b s105 s177))))) (by decide +kernel)
theorem t18521 : cover 58 (IBox.mk 60 6 11 6 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s243 s8) (b s131 s243)) (b (b (b s121 s64) s122) (b (b s140 s64) s122))) (b s16 (b (b s244 s124) (b s211 s202))))) (by decide +kernel)
theorem t18522 : cover 59 (IBox.mk 60 6 5 5 9 5 20 5) = true :=
  cover_of_split t18492 t18521
theorem t18551 : cover 58 (IBox.mk 61 6 10 6 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s46 s241) (b s46 s202)) (b (b (b s85 s116) (b s64 (b s16 s225))) (b (b s85 s83) (b (b s65 s84) s64)))) (b s65 (b (b s197 s206) (b s197 (b (b s32 s16) s80)))))) (by decide +kernel)
theorem t18586 : cover 58 (IBox.mk 61 6 11 6 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b s179 (b s241 s124)) (b (b s137 (b s40 s140)) (b s137 s123))) (b s16 (b (b s206 s183) (b s240 s206))))) (by decide +kernel)
theorem t18587 : cover 59 (IBox.mk 61 6 5 5 9 5 20 5) = true :=
  cover_of_split t18551 t18586
theorem t18588 : cover 60 (IBox.mk 30 5 5 5 9 5 20 5) = true :=
  cover_of_split t18522 t18587
theorem t18623 : cover 60 (IBox.mk 30 5 5 5 9 5 21 5) = true :=
  coverC_sound (c := (b (b (b s40 (b (b (b s221 s123) (b s74 (b s147 s40))) l)) (b s76 (b (b s155 s155) l))) (b (b s161 (b (b (b s13 (b s134 s40)) (b s13 s200)) l)) (b s76 (b (b (b s223 s1) s148) l))))) (by decide +kernel)
theorem t18624 : cover 61 (IBox.mk 30 5 5 5 9 5 10 4) = true :=
  cover_of_split t18588 t18623
theorem t18625 : cover 62 (IBox.mk 30 5 5 5 4 4 10 4) = true :=
  cover_of_split t18467 t18624
theorem t18626 : cover 63 (IBox.mk 30 5 2 4 4 4 10 4) = true :=
  cover_of_split t18386 t18625
theorem t18643 : cover 62 (IBox.mk 31 5 4 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b l (b l s139)) (b l (b l s85))) s10) (b (b (b s44 (b s160 (b s25 s68))) (b s2 (b s203 s69))) s113))) (by decide +kernel)
theorem t18676 : cover 59 (IBox.mk 62 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b l (b (b (b (b s4 s63) (b s41 s64)) (b (b s1 s63) (b (b s30 s73) (b s16 s95)))) (b (b s13 (b s1 (b (b s237 s25) l))) (b s2 (b l (b (b s23 s91) l)))))) (b l (b (b (b s67 s67) (b (b l s71) s67)) (b (b (b l s72) s135) (b (b l s144) s13)))))) (by decide +kernel)
theorem t18709 : cover 59 (IBox.mk 63 6 5 5 8 5 20 5) = true :=
  coverC_sound (c := (b (b l (b (b (b (b l s63) (b s152 (b s16 s34))) (b (b l s63) (b s1 (b s16 (b (b s1 s8) (b s1 s219)))))) (b (b s1 (b l (b (b s91 s170) l))) (b s1 (b l (b (b s170 (b l s92)) l)))))) (b l (b (b (b (b l s186) (b l s193)) (b (b l (b s16 (b s44 s46))) (b l (b s116 s30)))) (b (b s132 s2) s155))))) (by decide +kernel)
theorem t18710 : cover 60 (IBox.mk 31 5 5 5 8 5 20 5) = true :=
  cover_of_split t18676 t18709
theorem t18711 : cover 60 (IBox.mk 31 5 5 5 8 5 21 5) = true :=
  coverC_sound (c := (b (b s74 s1) s46)) (by decide +kernel)
theorem t18712 : cover 61 (IBox.mk 31 5 5 5 8 5 10 4) = true :=
  cover_of_split t18710 t18711
theorem t18745 : cover 58 (IBox.mk 62 6 10 6 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s46 (b s94 s24)) (b s89 (b s56 s26))) (b (b (b s85 s139) (b (b s95 s25) (b s16 s222))) (b s163 (b (b (b s30 s11) s46) (b s16 s222))))) (b (b s20 s33) (b (b (b s58 s2) s93) (b (b s20 s2) s93))))) (by decide +kernel)
theorem t18782 : cover 58 (IBox.mk 62 6 11 6 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s202 s244) (b s177 s211)) (b (b (b (b s117 l) s64) s123) (b (b s42 s64) s123))) (b s41 (b (b s93 s240) (b s93 s93))))) (by decide +kernel)
theorem t18783 : cover 59 (IBox.mk 62 6 5 5 9 5 20 5) = true :=
  cover_of_split t18745 t18782
theorem t18820 : cover 58 (IBox.mk 63 6 10 6 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s86 (b s57 s63)) (b s86 s195)) (b (b s167 (b (b (b s11 s151) s4) (b s16 (b s23 s3)))) (b s167 (b (b (b s151 (b s1 s96)) s4) (b s65 s25))))) (b (b s33 (b s1 s8)) (b (b (b s4 s3) (b (b s16 s95) s56)) (b (b s4 s5) (b (b s16 s95) s57)))))) (by decide +kernel)
theorem t18847 : cover 57 (IBox.mk 63 6 11 6 18 6 20 5) = true :=
  coverC_sound (c := (b (b (b s240 s206) (b s93 s240)) (b (b (b (b (b s83 s84) l) s193) (b (b s153 l) s40)) (b (b s181 s121) s123)))) (by decide +kernel)
theorem t18864 : cover 57 (IBox.mk 63 6 11 6 19 6 20 5) = true :=
  coverC_sound (c := (b s212 (b (b (b s71 s94) s93) (b (b (b s16 s225) s114) (b s193 s94))))) (by decide +kernel)
theorem t18865 : cover 58 (IBox.mk 63 6 11 6 9 5 20 5) = true :=
  cover_of_split t18847 t18864
theorem t18866 : cover 59 (IBox.mk 63 6 5 5 9 5 20 5) = true :=
  cover_of_split t18820 t18865
theorem t18867 : cover 60 (IBox.mk 31 5 5 5 9 5 20 5) = true :=
  cover_of_split t18783 t18866
theorem t18890 : cover 60 (IBox.mk 31 5 5 5 9 5 21 5) = true :=
  coverC_sound (c := (b (b (b s85 (b (b (b s1 s200) (b s1 (b s49 s161))) l)) (b s76 s150)) (b (b s85 (b (b (b s1 s133) (b s1 (b s1 s85))) l)) (b s10 (b (b s148 s136) l))))) (by decide +kernel)
theorem t18891 : cover 61 (IBox.mk 31 5 5 5 9 5 10 4) = true :=
  cover_of_split t18867 t18890
theorem t18892 : cover 62 (IBox.mk 31 5 5 5 4 4 10 4) = true :=
  cover_of_split t18712 t18891
theorem t18893 : cover 63 (IBox.mk 31 5 2 4 4 4 10 4) = true :=
  cover_of_split t18643 t18892
theorem t18894 : cover 64 (IBox.mk 15 4 2 4 4 4 10 4) = true :=
  cover_of_split t18626 t18893
theorem t18895 : cover 64 (IBox.mk 15 4 2 4 4 4 11 4) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t18896 : cover 65 (IBox.mk 15 4 2 4 4 4 5 3) = true :=
  cover_of_split t18894 t18895
theorem t18921 : cover 62 (IBox.mk 30 5 4 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s46 (b s56 s26)) (b s46 (b s56 s63))) (b (b s2 (b s85 s140)) (b s1 (b s85 (b s84 s1))))) (b s34 (b (b s44 (b s69 (b s4 s84))) (b s44 (b s171 s90)))))) (by decide +kernel)
theorem t18940 : cover 60 (IBox.mk 30 5 5 5 10 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s16 (b s20 s33)) s56) (b s173 s80)) (b (b (b s16 (b s62 s62)) s61) (b s217 s56)))) (by decide +kernel)
theorem t18977 : cover 59 (IBox.mk 60 6 5 5 10 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b (b s10 s13) s214) (b (b s22 s2) (b (b s16 s10) s80))) s25) (b (b (b s22 s243) (b s22 s131)) (b (b s13 s78) (b s1 s78)))) (b (b (b (b s215 (b s43 s1)) (b s215 s53)) l) (b (b (b s8 s22) (b s243 s219)) s16)))) (by decide +kernel)
theorem t19012 : cover 59 (IBox.mk 61 6 5 5 10 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b (b s49 s4) (b s140 s56)) (b s213 (b s40 s61))) s25) (b (b (b s46 s124) (b s46 s124)) (b s170 s170))) (b (b (b (b (b s40 s4) s53) (b s187 (b s76 s22))) l) (b (b (b s131 s136) (b s124 s25)) s16)))) (by decide +kernel)
theorem t19013 : cover 60 (IBox.mk 30 5 5 5 10 5 21 5) = true :=
  cover_of_split t18977 t19012
theorem t19014 : cover 61 (IBox.mk 30 5 5 5 10 5 10 4) = true :=
  cover_of_split t18940 t19013
theorem t19049 : cover 61 (IBox.mk 30 5 5 5 11 5 10 4) = true :=
  coverC_sound (c := (b (b (b s124 s242) s179) (b (b (b (b s16 (b s45 s130)) (b s16 (b s20 s62))) (b (b s16 (b s194 s194)) s173)) (b (b (b s16 (b (b s44 s224) (b s44 (b (b s23 l) s1)))) (b s16 (b s62 s62))) (b (b s16 (b (b s35 s2) (b s224 s2))) s129))))) (by decide +kernel)
theorem t19050 : cover 62 (IBox.mk 30 5 5 5 5 4 10 4) = true :=
  cover_of_split t19014 t19049
theorem t19051 : cover 63 (IBox.mk 30 5 2 4 5 4 10 4) = true :=
  cover_of_split t18921 t19050
theorem t19074 : cover 62 (IBox.mk 31 5 4 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s46 (b s56 s63)) (b s4 (b s61 s63))) (b (b s1 (b s82 s85)) (b s1 s133))) (b (b s33 s58) (b (b s44 (b (b s25 s10) s90)) (b s2 (b (b s84 s1) (b s23 s25))))))) (by decide +kernel)
theorem t19105 : cover 60 (IBox.mk 31 5 5 5 10 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s16 (b s236 (b s10 (b s24 s1)))) s57) (b (b s16 (b s36 (b s219 s38))) s111)) (b (b (b s16 (b s196 (b s22 s105))) s57) (b (b s16 (b (b s242 s243) s231)) s64)))) (by decide +kernel)
theorem t19140 : cover 59 (IBox.mk 62 6 5 5 10 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b (b s73 s10) (b s40 (b s32 s25))) (b s30 (b s40 s160))) s46) (b (b (b s46 s244) (b s4 s202)) (b s170 s91))) (b (b (b (b (b s40 s43) (b s76 s75)) s209) l) (b (b (b s124 s23) (b s244 s23)) s16)))) (by decide +kernel)
theorem t19183 : cover 59 (IBox.mk 63 6 5 5 10 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b (b s30 (b s40 (b s16 s46))) (b s13 (b s40 s203))) s4) (b (b (b s4 s81) (b s4 (b s90 s26))) s89)) (b (b (b s209 (b s123 (b s134 s40))) l) (b (b (b s211 (b s10 s3)) (b (b (b s2 s30) s17) (b s10 s21))) s30)))) (by decide +kernel)
theorem t19184 : cover 60 (IBox.mk 31 5 5 5 10 5 21 5) = true :=
  cover_of_split t19140 t19183
theorem t19185 : cover 61 (IBox.mk 31 5 5 5 10 5 10 4) = true :=
  cover_of_split t19105 t19184
theorem t19192 : cover 60 (IBox.mk 31 5 5 5 11 5 20 5) = true :=
  coverC_sound (c := (b s179 (b s244 s241))) (by decide +kernel)
theorem t19229 : cover 60 (IBox.mk 31 5 5 5 11 5 21 5) = true :=
  coverC_sound (c := (b (b (b (b s65 (b (b s2 (b (b s32 l) s10)) (b s2 s227))) (b s16 (b s236 s236))) (b (b s45 (b (b s247 s2) (b s30 s2))) (b s16 (b s30 s116)))) (b (b (b (b s20 s33) (b (b s2 s227) (b s1 (b s85 s49)))) (b s16 (b (b s10 s136) s59))) (b (b s41 (b (b s20 s2) s68)) (b s16 s118))))) (by decide +kernel)
theorem t19230 : cover 61 (IBox.mk 31 5 5 5 11 5 10 4) = true :=
  cover_of_split t19192 t19229
theorem t19231 : cover 62 (IBox.mk 31 5 5 5 5 4 10 4) = true :=
  cover_of_split t19185 t19230
theorem t19232 : cover 63 (IBox.mk 31 5 2 4 5 4 10 4) = true :=
  cover_of_split t19074 t19231
theorem t19233 : cover 64 (IBox.mk 15 4 2 4 5 4 10 4) = true :=
  cover_of_split t19051 t19232
theorem t19250 : cover 64 (IBox.mk 15 4 2 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b s133 (b s147 (b (b (b s142 s13) (b (b s1 s85) s2)) l))) (b s167 (b s76 (b (b (b (b l s85) s1) (b (b l s85) s1)) l))))) (by decide +kernel)
theorem t19251 : cover 65 (IBox.mk 15 4 2 4 5 4 5 3) = true :=
  cover_of_split t19233 t19250
theorem t19252 : cover 66 (IBox.mk 15 4 2 4 2 3 5 3) = true :=
  cover_of_split t18896 t19251
theorem t19259 : cover 61 (IBox.mk 30 5 6 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b l (b (b (b (b l s31) l) (b (b l (b s1 s73)) l)) s1)) l) (b (b l (b (b s70 s22) l)) l)) l)) (by decide +kernel)
theorem t19280 : cover 59 (IBox.mk 60 6 6 5 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s36 (b s8 s22)) (b (b (b s40 s75) s52) (b (b s147 s40) (b l s75)))) (b s16 (b (b s204 s23) (b (b s159 s2) s23)))) (b (b (b s30 s35) s60) s88))) (by decide +kernel)
theorem t19307 : cover 59 (IBox.mk 61 6 6 5 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b (b (b s126 s1) s219) (b s124 s242)) (b (b s141 s132) s145)) (b s16 (b (b (b s159 s5) s96) (b (b s4 s12) s235)))) (b (b (b s35 (b s219 s2)) s16) (b s16 (b s84 s194))))) (by decide +kernel)
theorem t19308 : cover 60 (IBox.mk 30 5 6 5 9 5 20 5) = true :=
  cover_of_split t19280 t19307
theorem t19309 : cover 60 (IBox.mk 30 5 6 5 9 5 21 5) = true :=
  coverC_sound (c := s149) (by decide +kernel)
theorem t19310 : cover 61 (IBox.mk 30 5 6 5 9 5 10 4) = true :=
  cover_of_split t19308 t19309
theorem t19311 : cover 62 (IBox.mk 30 5 6 5 4 4 10 4) = true :=
  cover_of_split t19259 t19310
theorem t19326 : cover 62 (IBox.mk 30 5 7 5 4 4 10 4) = true :=
  coverC_sound (c := (b l (b (b (b (b s140 (b s16 s153)) (b s1 s121)) (b (b s40 (b s16 s60)) (b l s140))) s30))) (by decide +kernel)
theorem t19327 : cover 63 (IBox.mk 30 5 3 4 4 4 10 4) = true :=
  cover_of_split t19311 t19326
theorem t19328 : cover 61 (IBox.mk 31 5 6 5 8 5 10 4) = true :=
  coverC_sound (c := (b (b (b s135 l) s22) l)) (by decide +kernel)
theorem t19363 : cover 59 (IBox.mk 62 6 6 5 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b s179 (b s244 s241)) (b s145 s145)) (b s45 (b (b (b s49 s17) (b s22 s2)) (b (b s43 s17) (b s75 s1))))) (b (b (b (b (b s31 s1) s2) (b s204 s2)) s16) (b s16 (b s194 (b s35 s2)))))) (by decide +kernel)
theorem t19398 : cover 59 (IBox.mk 63 6 6 5 9 5 20 5) = true :=
  coverC_sound (c := (b (b (b (b (b s211 s244) (b s206 (b s94 s126))) (b (b s142 s78) (b s138 s189))) (b s109 (b (b (b s40 s80) s248) (b (b s40 s80) s53)))) (b (b (b (b s96 s3) (b s235 s3)) s16) (b s45 (b (b (b s75 s1) s2) (b s247 s2)))))) (by decide +kernel)
theorem t19399 : cover 60 (IBox.mk 31 5 6 5 9 5 20 5) = true :=
  cover_of_split t19363 t19398
theorem t19400 : cover 60 (IBox.mk 31 5 6 5 9 5 21 5) = true :=
  coverC_sound (c := s149) (by decide +kernel)
theorem t19401 : cover 61 (IBox.mk 31 5 6 5 9 5 10 4) = true :=
  cover_of_split t19399 t19400
theorem t19402 : cover 62 (IBox.mk 31 5 6 5 4 4 10 4) = true :=
  cover_of_split t19328 t19401
theorem t19417 : cover 62 (IBox.mk 31 5 7 5 4 4 10 4) = true :=
  coverC_sound (c := (b l (b (b (b (b (b (b s46 s25) l) s64) s132) (b (b (b s171 l) s64) s132)) s30))) (by decide +kernel)
theorem t19418 : cover 63 (IBox.mk 31 5 3 4 4 4 10 4) = true :=
  cover_of_split t19402 t19417
theorem t19419 : cover 64 (IBox.mk 15 4 3 4 4 4 10 4) = true :=
  cover_of_split t19327 t19418
theorem t19420 : cover 64 (IBox.mk 15 4 3 4 4 4 11 4) = true :=
  coverC_sound (c := s30) (by decide +kernel)
theorem t19421 : cover 65 (IBox.mk 15 4 3 4 4 4 5 3) = true :=
  cover_of_split t19419 t19420
theorem t19448 : cover 61 (IBox.mk 30 5 6 5 10 5 10 4) = true :=
  coverC_sound (c := (b (b (b s93 s93) (b (b s173 s94) (b s71 s80))) (b (b (b (b (b s84 s25) l) s42) (b s76 s182)) (b (b (b s210 l) (b s118 l)) s141)))) (by decide +kernel)
theorem t19467 : cover 61 (IBox.mk 30 5 6 5 11 5 10 4) = true :=
  coverC_sound (c := (b (b (b s219 s38) (b s242 s243)) (b (b (b s64 s64) s137) (b (b s64 s186) s137)))) (by decide +kernel)
theorem t19468 : cover 62 (IBox.mk 30 5 6 5 5 4 10 4) = true :=
  cover_of_split t19448 t19467
theorem t19497 : cover 62 (IBox.mk 30 5 7 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s245 s239) (b s93 s245)) (b s155 s148)) (b (b s36 s39) (b (b (b s40 s43) s187) (b s123 (b s147 s43)))))) (by decide +kernel)
theorem t19498 : cover 63 (IBox.mk 30 5 3 4 5 4 10 4) = true :=
  cover_of_split t19468 t19497
theorem t19533 : cover 61 (IBox.mk 31 5 6 5 10 5 10 4) = true :=
  coverC_sound (c := (b (b (b (b s217 s114) (b s129 s94)) (b (b (b s16 (b s39 (b s243 s8))) s64) (b s129 s114))) (b (b (b (b (b (b s52 s1) (b (b l s75) s1)) l) s115) s120) (b (b s150 (b (b s16 s225) l)) s120)))) (by decide +kernel)
theorem t19556 : cover 61 (IBox.mk 31 5 6 5 11 5 10 4) = true :=
  coverC_sound (c := (b (b s231 s179) (b (b (b s64 s186) s137) (b (b (b s45 s30) s186) s122)))) (by decide +kernel)
theorem t19557 : cover 62 (IBox.mk 31 5 6 5 5 4 10 4) = true :=
  cover_of_split t19533 t19556
theorem t19586 : cover 62 (IBox.mk 31 5 7 5 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b s71 s80) s93) (b (b s186 s94) s93)) s149) (b (b (b s243 s38) (b s131 s243)) (b s209 s209)))) (by decide +kernel)
theorem t19587 : cover 63 (IBox.mk 31 5 3 4 5 4 10 4) = true :=
  cover_of_split t19557 t19586
theorem t19588 : cover 64 (IBox.mk 15 4 3 4 5 4 10 4) = true :=
  cover_of_split t19498 t19587
theorem t19589 : cover 64 (IBox.mk 15 4 3 4 5 4 11 4) = true :=
  coverC_sound (c := s149) (by decide +kernel)
theorem t19590 : cover 65 (IBox.mk 15 4 3 4 5 4 5 3) = true :=
  cover_of_split t19588 t19589
theorem t19591 : cover 66 (IBox.mk 15 4 3 4 2 3 5 3) = true :=
  cover_of_split t19421 t19590
theorem t19592 : cover 67 (IBox.mk 15 4 1 3 2 3 5 3) = true :=
  cover_of_split t19252 t19591
theorem t19593 : cover 68 (IBox.mk 7 3 1 3 2 3 5 3) = true :=
  cover_of_split t18367 t19592
theorem t19594 : cover 69 (IBox.mk 7 3 1 3 2 3 2 2) = true :=
  cover_of_split t17368 t19593
theorem t19623 : cover 68 (IBox.mk 7 3 1 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b (b (b s16 (b (b s38 s38) (b s219 (b s21 l)))) s80) (b (b s16 (b s36 s39)) s80)) (b (b (b s16 (b (b s219 s131) (b s246 s131))) s94) (b (b s16 (b (b (b s21 l) s38) (b s131 (b s21 l)))) s80)))) (by decide +kernel)
theorem t19662 : cover 64 (IBox.mk 14 4 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s16 (b s196 s196)) s57) (b (b s16 (b s179 (b s104 s124))) s64)) (b (b (b s16 (b s196 s196)) s57) (b (b s16 (b (b s202 s104) (b s81 s202))) s173)))) (by decide +kernel)
theorem t19675 : cover 62 (IBox.mk 28 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s13 (b s85 s140)) (b s13 s220)) s1) (b (b (b s4 (b s153 s26)) (b s4 (b s116 s26))) s25))) (by decide +kernel)
theorem t19706 : cover 62 (IBox.mk 28 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s42 s121) s123) (b (b s42 s216) s123)) l) (b (b (b s93 (b s121 s17)) (b s93 (b s216 s80))) s116))) (by decide +kernel)
theorem t19707 : cover 63 (IBox.mk 28 5 2 4 6 4 11 4) = true :=
  cover_of_split t19675 t19706
theorem t19746 : cover 63 (IBox.mk 29 5 2 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s1 (b s85 s161)) (b s1 (b s82 s85))) s1) (b (b (b s4 (b (b s23 s1) s63)) (b s4 (b s139 s58))) s46)) (b (b (b (b (b (b (b s30 s16) l) s203) s123) (b (b (b (b s16 s32) l) s140) (b s72 s40))) l) (b (b (b s93 (b s140 s80)) (b s93 (b s40 s80))) s30)))) (by decide +kernel)
theorem t19747 : cover 64 (IBox.mk 14 4 2 4 6 4 11 4) = true :=
  cover_of_split t19707 t19746
theorem t19748 : cover 65 (IBox.mk 14 4 2 4 6 4 5 3) = true :=
  cover_of_split t19662 t19747
theorem t19755 : cover 64 (IBox.mk 14 4 2 4 7 4 10 4) = true :=
  coverC_sound (c := (b s179 (b s241 s104))) (by decide +kernel)
theorem t19778 : cover 63 (IBox.mk 28 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s10 s8) s236) (b s199 s91)) (b s16 (b s237 s237))) (b (b (b (b s131 s219) (b s131 s242)) (b (b s138 s1) (b s223 s1))) (b s16 (b (b s224 s224) (b (b s43 s1) s224)))))) (by decide +kernel)
theorem t19801 : cover 63 (IBox.mk 29 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s236 s236) s113) (b s16 (b (b s1 s35) s188))) (b (b (b s231 s231) (b s148 s208)) (b s16 (b (b s248 (b s75 s1)) (b s248 s247)))))) (by decide +kernel)
theorem t19802 : cover 64 (IBox.mk 14 4 2 4 7 4 11 4) = true :=
  cover_of_split t19778 t19801
theorem t19803 : cover 65 (IBox.mk 14 4 2 4 7 4 5 3) = true :=
  cover_of_split t19755 t19802
theorem t19804 : cover 66 (IBox.mk 14 4 2 4 3 3 5 3) = true :=
  cover_of_split t19748 t19803
theorem t19843 : cover 64 (IBox.mk 14 4 3 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s16 (b s231 s179)) s111) (b (b s16 (b (b s243 s38) (b s131 s219))) s56)) (b (b (b s16 (b s179 (b s104 s124))) s64) (b (b s16 (b (b s124 (b s74 s1)) (b s124 s25))) s114)))) (by decide +kernel)
theorem t19884 : cover 64 (IBox.mk 14 4 3 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s145 s145) l) (b (b (b (b s75 s207) s224) (b (b s40 s2) (b s75 s1))) l)) (b s40 (b (b s194 (b s35 s2)) l))) (b (b (b (b (b s141 s135) (b s142 s13)) l) (b (b (b s53 s248) (b s53 s248)) l)) (b s40 (b (b s194 s84) l))))) (by decide +kernel)
theorem t19885 : cover 65 (IBox.mk 14 4 3 4 6 4 5 3) = true :=
  cover_of_split t19843 t19884
theorem t19914 : cover 65 (IBox.mk 14 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b (b s179 s179) (b (b (b (b (b s39 (b s37 s10)) s30) s119) (b s42 s121)) (b (b (b (b (b s243 s10) (b s131 s10)) s30) s119) (b s42 s216))))) (by decide +kernel)
theorem t19915 : cover 66 (IBox.mk 14 4 3 4 3 3 5 3) = true :=
  cover_of_split t19885 t19914
theorem t19916 : cover 67 (IBox.mk 14 4 1 3 3 3 5 3) = true :=
  cover_of_split t19804 t19915
theorem t19939 : cover 63 (IBox.mk 30 5 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b s196 s196)) s57) (b (b s16 (b (b s102 s183) (b s206 s102))) (b s16 s109)))) (by decide +kernel)
theorem t19968 : cover 63 (IBox.mk 31 5 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s10 s197) (b s10 s197))) (b s25 s95)) (b (b s16 (b (b (b s61 s17) s206) (b (b s57 s17) s240))) (b s16 s192)))) (by decide +kernel)
theorem t19969 : cover 64 (IBox.mk 15 4 2 4 6 4 10 4) = true :=
  cover_of_split t19939 t19968
theorem t20008 : cover 63 (IBox.mk 30 5 2 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s1 s133) s198) l) (b (b (b s4 (b s85 s20)) (b s2 (b s85 s4))) s10)) (b (b (b (b (b (b s69 l) s40) s123) (b (b (b s222 l) (b s65 l)) s123)) l) (b (b (b (b s143 s56) (b s40 s80)) (b (b s160 s56) (b s40 s176))) s30)))) (by decide +kernel)
theorem t20045 : cover 63 (IBox.mk 31 5 2 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b l (b s1 s49)) s14) l) (b (b (b s2 s227) (b s1 s227)) s1)) (b (b (b (b (b (b s222 l) (b s95 l)) (b s40 (b s45 l))) (b (b (b (b s23 s3) l) (b s95 l)) (b s147 s182))) l) (b (b (b (b s203 s57) (b s40 s176)) (b (b s203 s69) (b s40 (b s11 s30)))) s30)))) (by decide +kernel)
theorem t20046 : cover 64 (IBox.mk 15 4 2 4 6 4 11 4) = true :=
  cover_of_split t20008 t20045
theorem t20047 : cover 65 (IBox.mk 15 4 2 4 6 4 5 3) = true :=
  cover_of_split t19969 t20046
theorem t20054 : cover 64 (IBox.mk 15 4 2 4 7 4 10 4) = true :=
  coverC_sound (c := (b (b s202 s202) (b s202 s211))) (by decide +kernel)
theorem t20077 : cover 63 (IBox.mk 30 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s236 s236) s25) (b s16 (b s188 s50))) (b (b (b s179 s179) (b s208 s208)) (b s16 (b (b s53 (b s73 s1)) (b (b s161 s10) s44)))))) (by decide +kernel)
theorem t20098 : cover 63 (IBox.mk 31 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s236 s59) s25) (b s16 s9)) (b (b (b s179 (b s98 s124)) s175) (b s16 (b (b s227 s20) (b s227 s13)))))) (by decide +kernel)
theorem t20099 : cover 64 (IBox.mk 15 4 2 4 7 4 11 4) = true :=
  cover_of_split t20077 t20098
theorem t20100 : cover 65 (IBox.mk 15 4 2 4 7 4 5 3) = true :=
  cover_of_split t20054 t20099
theorem t20101 : cover 66 (IBox.mk 15 4 2 4 3 3 5 3) = true :=
  cover_of_split t20047 t20100
theorem t20120 : cover 63 (IBox.mk 30 5 3 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s202 s104) (b s183 s202))) s71) (b (b s16 (b (b s124 s23) (b s124 s23))) s64))) (by decide +kernel)
theorem t20145 : cover 63 (IBox.mk 31 5 3 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s102 s183) (b s206 s102))) (b s16 s109)) (b (b s16 (b (b s202 s23) (b (b s159 s31) s235))) s71))) (by decide +kernel)
theorem t20146 : cover 64 (IBox.mk 15 4 3 4 6 4 10 4) = true :=
  cover_of_split t20120 t20145
theorem t20181 : cover 64 (IBox.mk 15 4 3 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b s138 s2) (b s138 s1)) l) (b (b s54 s54) l)) (b s76 (b (b s83 s136) l))) (b (b (b (b s155 s148) l) (b (b (b (b s40 s22) (b s147 s10)) (b s187 s77)) l)) (b s76 (b s210 l))))) (by decide +kernel)
theorem t20182 : cover 65 (IBox.mk 15 4 3 4 6 4 5 3) = true :=
  cover_of_split t20146 t20181
theorem t20213 : cover 65 (IBox.mk 15 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b (b s179 (b s244 s124)) (b (b (b (b (b (b (b s31 s1) s4) (b s204 s4)) s30) (b s16 s60)) (b (b (b s30 s116) l) s140)) (b (b (b (b (b s204 s4) (b s204 s23)) s73) s64) (b (b s118 l) s40))))) (by decide +kernel)
theorem t20214 : cover 66 (IBox.mk 15 4 3 4 3 3 5 3) = true :=
  cover_of_split t20182 t20213
theorem t20215 : cover 67 (IBox.mk 15 4 1 3 3 3 5 3) = true :=
  cover_of_split t20101 t20214
theorem t20216 : cover 68 (IBox.mk 7 3 1 3 3 3 5 3) = true :=
  cover_of_split t19916 t20215
theorem t20217 : cover 69 (IBox.mk 7 3 1 3 3 3 2 2) = true :=
  cover_of_split t19623 t20216
theorem t20218 : cover 70 (IBox.mk 7 3 1 3 1 2 2 2) = true :=
  cover_of_split t19594 t20217
theorem t20219 : cover 71 (IBox.mk 7 3 0 2 1 2 2 2) = true :=
  cover_of_split t16901 t20218
theorem t20251 : cover 72 (IBox.mk 3 2 0 2 1 2 3 2) = true :=
  coverC_sound (c := (b (b (b s85 (b (b (b s1 s133) s198) l)) (b s40 (b (b (b (b s76 (b (b s208 (b s74 s1)) l)) s78) (b (b s76 (b s210 l)) s78)) l))) (b (b s85 (b (b (b l s74) s14) l)) (b s40 (b (b (b (b s134 s40) s13) (b s200 s1)) l))))) (by decide +kernel)
theorem t20254 : cover 73 (IBox.mk 3 2 1 2 0 2 1 1) = true :=
  coverC_sound (c := s1) (by decide +kernel)
theorem t20283 : cover 67 (IBox.mk 12 4 2 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b (b s46 s25) (b (b s67 (b l s114)) (b s67 s67))) (b s16 (b s179 (b s244 s124)))) (b (b s30 s36) (b s16 (b (b s131 s243) s231))))) (by decide +kernel)
theorem t20316 : cover 67 (IBox.mk 13 4 2 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b (b s89 s9) (b (b (b l s71) s67) (b s67 (b l s121)))) (b s16 (b (b s211 s244) (b s206 s211)))) (b (b s36 s30) (b s16 (b s179 (b s244 s241)))))) (by decide +kernel)
theorem t20317 : cover 68 (IBox.mk 6 3 2 3 2 3 4 3) = true :=
  cover_of_split t20283 t20316
theorem t20356 : cover 66 (IBox.mk 12 4 4 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b l (b (b (b s23 s2) (b s7 s2)) s1)) (b l (b s36 l))) (b (b l (b (b (b (b s1 s21) s2) (b (b l s31) s2)) l)) (b l (b s36 l)))) l) (b (b (b (b (b s45 s175) s88) (b (b s16 s10) s119)) (b (b (b s109 s16) (b s16 s143)) (b (b s45 l) (b s16 s60)))) s16))) (by decide +kernel)
theorem t20369 : cover 66 (IBox.mk 12 4 5 4 2 3 5 3) = true :=
  coverC_sound (c := (b s1 (b (b (b s122 s123) (b (b s40 s140) s123)) l))) (by decide +kernel)
theorem t20370 : cover 67 (IBox.mk 12 4 2 3 2 3 5 3) = true :=
  cover_of_split t20356 t20369
theorem t20407 : cover 66 (IBox.mk 13 4 4 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b l (b (b s89 s68) l)) (b l (b s36 l))) (b (b l (b (b s51 s51) l)) (b l (b s36 l)))) l) (b (b (b (b (b (b s36 (b s8 s22)) s16) (b s16 (b s194 s194))) (b s42 s64)) (b (b (b (b (b s243 s46) (b s131 s4)) s16) (b s16 (b s194 (b s35 s2)))) (b (b (b s30 s116) l) s64))) s30))) (by decide +kernel)
theorem t20418 : cover 66 (IBox.mk 13 4 5 4 2 3 5 3) = true :=
  coverC_sound (c := (b l (b (b (b s123 (b s147 s40)) s209) l))) (by decide +kernel)
theorem t20419 : cover 67 (IBox.mk 13 4 2 3 2 3 5 3) = true :=
  cover_of_split t20407 t20418
theorem t20420 : cover 68 (IBox.mk 6 3 2 3 2 3 5 3) = true :=
  cover_of_split t20370 t20419
theorem t20421 : cover 69 (IBox.mk 6 3 2 3 2 3 2 2) = true :=
  cover_of_split t20317 t20420
theorem t20436 : cover 68 (IBox.mk 6 3 2 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s245 (b (b s30 s16) s17)) (b (b s186 s17) s245))) (by decide +kernel)
theorem t20467 : cover 66 (IBox.mk 12 4 4 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s245 s206) (b s93 s240)) (b (b s120 s135) (b (b s152 s144) s13))) (b (b s226 s226) (b s146 s146)))) (by decide +kernel)
theorem t20484 : cover 66 (IBox.mk 12 4 5 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s177 s178) (b s206 (b (b s1 s73) s17))) s116) (b s192 (b (b s205 s13) (b s142 s2))))) (by decide +kernel)
theorem t20485 : cover 67 (IBox.mk 12 4 2 3 3 3 5 3) = true :=
  cover_of_split t20467 t20484
theorem t20516 : cover 66 (IBox.mk 13 4 4 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s173 s80) s245) (b (b s129 s80) (b s186 s80))) (b (b s142 s2) (b s138 s2))) (b (b (b s233 s37) (b s131 (b s21 l))) (b s146 (b (b (b s45 l) s40) s123))))) (by decide +kernel)
theorem t20535 : cover 66 (IBox.mk 13 4 5 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s240 (b s83 s17)) (b s245 (b s76 s17))) s30) (b (b s36 s39) (b (b s138 s1) s155)))) (by decide +kernel)
theorem t20536 : cover 67 (IBox.mk 13 4 2 3 3 3 5 3) = true :=
  cover_of_split t20516 t20535
theorem t20537 : cover 68 (IBox.mk 6 3 2 3 3 3 5 3) = true :=
  cover_of_split t20485 t20536
theorem t20538 : cover 69 (IBox.mk 6 3 2 3 3 3 2 2) = true :=
  cover_of_split t20436 t20537
theorem t20539 : cover 70 (IBox.mk 6 3 2 3 1 2 2 2) = true :=
  cover_of_split t20421 t20538
theorem t20576 : cover 69 (IBox.mk 6 3 3 3 2 3 2 2) = true :=
  coverC_sound (c := (b (b (b (b l (b s16 (b (b s38 s10) (b s243 s1)))) s67) (b (b l (b s16 (b (b (b s31 s1) s2) (b s204 s2)))) (b l (b s16 s153)))) (b (b (b l (b (b (b s138 s13) (b s132 s2)) l)) s78) (b (b l (b (b (b s132 s2) s155) l)) s78)))) (by decide +kernel)
theorem t20609 : cover 69 (IBox.mk 6 3 3 3 3 3 2 2) = true :=
  coverC_sound (c := (b (b (b s177 s202) (b s239 (b s94 s31))) (b (b (b (b (b (b s154 s4) (b (b s10 s207) s44)) l) (b s117 s30)) (b s181 s40)) (b (b (b (b (b s96 s44) (b s224 s44)) l) (b s191 s30)) (b (b (b s194 s84) l) (b s45 l)))))) (by decide +kernel)
theorem t20610 : cover 70 (IBox.mk 6 3 3 3 1 2 2 2) = true :=
  cover_of_split t20576 t20609
theorem t20611 : cover 71 (IBox.mk 6 3 1 2 1 2 2 2) = true :=
  cover_of_split t20539 t20610
theorem t20642 : cover 66 (IBox.mk 14 4 4 4 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b (b s6 s3) (b s29 s27)) (b (b (b l (b s16 s153)) (b l (b s116 s30))) (b (b l (b s16 s69)) (b l (b s30 s62))))) (b s45 (b (b s240 s206) (b s245 s240))))) (by decide +kernel)
theorem t20655 : cover 66 (IBox.mk 14 4 5 4 2 3 4 3) = true :=
  coverC_sound (c := (b s76 (b s16 (b (b s211 s244) (b s206 s211))))) (by decide +kernel)
theorem t20656 : cover 67 (IBox.mk 14 4 2 3 2 3 4 3) = true :=
  cover_of_split t20642 t20655
theorem t20695 : cover 66 (IBox.mk 15 4 4 4 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b (b s29 (b l s31)) (b s158 (b l s159))) (b (b (b l (b s16 (b s9 s9))) (b l s109)) (b (b l (b s16 (b (b s6 s3) (b (b l s12) s6)))) (b l (b s30 s44))))) (b (b s30 s36) (b (b s93 s245) (b (b s173 s80) s93))))) (by decide +kernel)
end Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
