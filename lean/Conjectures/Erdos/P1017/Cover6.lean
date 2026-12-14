import Conjectures.Erdos.P1017.CoverBase

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
open Erdos1017.MiddleE2LargeUniversal.FixedPoint
theorem t20714 : cover 66 (IBox.mk 15 4 5 4 2 3 4 3) = true :=
  coverC_sound (c := (b s1 (b s45 (b (b s240 s206) (b s245 s240))))) (by decide +kernel)
theorem t20737 : cover 65 (IBox.mk 14 4 4 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b l (b (b (b s92 s13) (b (b l s43) (b l s75))) l)) s78) (b (b l (b (b (b s132 s223) (b s132 s78)) l)) s2)) l)) (by decide +kernel)
theorem t20768 : cover 65 (IBox.mk 14 4 4 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b s124 s23) (b (b s180 s2) s23)) s116) (b s16 (b (b (b s75 s1) s2) s194))) (b s115 s64)) (b (b (b (b (b (b s159 s3) s23) (b (b s159 s21) s235)) s30) (b s130 (b (b s20 s2) (b s20 s2)))) (b s115 s121))) s30)) (by decide +kernel)
theorem t20769 : cover 66 (IBox.mk 14 4 4 4 2 3 5 3) = true :=
  cover_of_split t20737 t20768
theorem t20780 : cover 66 (IBox.mk 14 4 5 4 2 3 5 3) = true :=
  coverC_sound (c := (b l (b (b (b (b (b s153 l) s40) s141) (b (b s72 s40) s141)) l))) (by decide +kernel)
theorem t20781 : cover 67 (IBox.mk 14 4 2 3 2 3 5 3) = true :=
  cover_of_split t20769 t20780
theorem t20802 : cover 65 (IBox.mk 15 4 4 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b l (b (b (b s132 s78) (b s132 s78)) l)) s1) (b (b l (b (b (b s132 s78) (b s132 s189)) l)) s1)) l)) (by decide +kernel)
theorem t20841 : cover 64 (IBox.mk 15 4 4 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b (b s2 s30) s17) (b s10 s21)) (b (b s99 s17) (b s22 s31))) s30) (b s109 (b s136 s208))) (b (b (b s225 s225) l) (b s45 s30))) (b (b (b (b (b (b s140 s17) (b s75 s31)) (b (b s40 s80) (b s40 s74))) s30) (b (b s36 s39) (b (b (b l s75) s1) s148))) (b (b (b (b s224 s2) (b (b s43 s1) s2)) l) (b s109 s30))))) (by decide +kernel)
theorem t20842 : cover 64 (IBox.mk 15 4 4 4 5 4 11 4) = true :=
  coverC_sound (c := s30) (by decide +kernel)
theorem t20843 : cover 65 (IBox.mk 15 4 4 4 5 4 5 3) = true :=
  cover_of_split t20841 t20842
theorem t20844 : cover 66 (IBox.mk 15 4 4 4 2 3 5 3) = true :=
  cover_of_split t20802 t20843
theorem t20857 : cover 66 (IBox.mk 15 4 5 4 2 3 5 3) = true :=
  coverC_sound (c := (b l (b (b (b (b s72 s40) s141) (b (b s72 (b s45 l)) s205)) l))) (by decide +kernel)
theorem t20858 : cover 67 (IBox.mk 15 4 2 3 2 3 5 3) = true :=
  cover_of_split t20844 t20857
theorem t20859 : cover 68 (IBox.mk 7 3 2 3 2 3 5 3) = true :=
  cover_of_split t20781 t20858
theorem t20881 : cover 68 (IBox.mk 7 3 2 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b (b (b s16 s109) s17) (b s71 s17)) (b (b (b s16 (b s36 s39)) s80) (b (b s16 s109) s17)))) (by decide +kernel)
theorem t20916 : cover 66 (IBox.mk 14 4 4 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s129 s80) (b s186 s80)) (b (b (b s16 s118) s56) (b s186 s80))) (b s155 s148)) (b (b (b s131 (b s12 l)) (b s131 s131)) (b (b s230 (b s147 s40)) (b s230 s141))))) (by decide +kernel)
theorem t20935 : cover 66 (IBox.mk 14 4 5 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s93 (b s40 s17)) (b s93 (b s40 s17))) s30) (b (b s226 (b (b s21 l) s37)) s149))) (by decide +kernel)
theorem t20936 : cover 67 (IBox.mk 14 4 2 3 3 3 5 3) = true :=
  cover_of_split t20916 t20935
theorem t20973 : cover 66 (IBox.mk 15 4 4 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s88 s114) (b (b s16 (b s44 s46)) s94)) (b (b s88 s111) (b s119 s56))) s149) (b (b s231 s231) (b s209 s209)))) (by decide +kernel)
theorem t20992 : cover 66 (IBox.mk 15 4 5 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s214 s215) (b s214 s215)) s30) (b (b (b s232 s37) (b s131 s233)) s149))) (by decide +kernel)
theorem t20993 : cover 67 (IBox.mk 15 4 2 3 3 3 5 3) = true :=
  cover_of_split t20973 t20992
theorem t20994 : cover 68 (IBox.mk 7 3 2 3 3 3 5 3) = true :=
  cover_of_split t20936 t20993
theorem t20995 : cover 69 (IBox.mk 7 3 2 3 3 3 2 2) = true :=
  cover_of_split t20881 t20994
theorem t21041 : cover 69 (IBox.mk 7 3 3 3 2 3 2 2) = true :=
  coverC_sound (c := (b (b (b (b l (b s16 (b (b (b s159 s2) s3) (b (b s159 s3) s3)))) (b l (b s16 (b s25 s89)))) (b (b l (b s16 (b (b s235 s3) (b (b s49 s12) s6)))) (b l (b s16 (b s89 s89))))) (b (b (b l (b (b (b s223 s1) s148) l)) s78) (b (b l s150) s74)))) (by decide +kernel)
theorem t21084 : cover 69 (IBox.mk 7 3 3 3 3 3 2 2) = true :=
  coverC_sound (c := (b (b (b s245 s206) (b (b s71 s17) s240)) (b (b (b (b (b (b (b s75 s1) s35) (b s248 (b s75 s1))) l) (b s191 s30)) (b (b (b s84 s25) l) (b s117 l))) (b (b (b (b (b s248 s247) (b s53 s247)) l) (b (b s108 (b s37 s10)) s30)) (b s72 s42))))) (by decide +kernel)
theorem t21085 : cover 70 (IBox.mk 7 3 3 3 1 2 2 2) = true :=
  cover_of_split t21041 t21084
theorem t21090 : cover 72 (IBox.mk 3 2 1 2 1 2 3 2) = true :=
  coverC_sound (c := (b (b s223 s1) s148)) (by decide +kernel)
theorem t21120 : cover 76 (IBox.mk 1 1 0 1 1 1 0 1) = true :=
  coverC_sound (c := (b (b (b (b l (b (b (b s126 l) s37) (b s232 s233))) l) (b (b l (b s36 s39)) l)) (b (b (b l (b (b s232 (b s12 l)) s249)) l) (b (b l (b s226 (b (b s21 l) s22))) l)))) (by decide +kernel)
theorem t21121 : cover 68 (IBox.mk 4 3 0 3 4 3 4 3) = true :=
  coverC_sound (c := (b s62 s62)) (by decide +kernel)
theorem t21140 : cover 67 (IBox.mk 8 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s25 s100) s57) (b (b s16 (b (b s18 s102) (b (b s17 s228) s102))) (b s16 (b (b s46 s105) (b s46 s105)))))) (by decide +kernel)
theorem t21159 : cover 67 (IBox.mk 9 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s25 (b s50 s23)) s57) (b (b s16 (b (b (b s228 s26) s102) (b s169 s102))) (b s16 (b (b s46 s105) (b s46 s246)))))) (by decide +kernel)
theorem t21160 : cover 68 (IBox.mk 4 3 0 3 4 3 5 3) = true :=
  cover_of_split t21140 t21159
theorem t21161 : cover 69 (IBox.mk 4 3 0 3 4 3 2 2) = true :=
  cover_of_split t21121 t21160
theorem t21170 : cover 69 (IBox.mk 4 3 0 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 s218)) (by decide +kernel)
theorem t21171 : cover 70 (IBox.mk 4 3 0 3 2 2 2 2) = true :=
  cover_of_split t21161 t21170
theorem t21172 : cover 68 (IBox.mk 4 3 1 3 4 3 4 3) = true :=
  coverC_sound (c := s191) (by decide +kernel)
theorem t21209 : cover 67 (IBox.mk 8 4 1 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b s174 (b s206 s102))) (b s16 (b (b s124 (b s31 s1)) (b s124 s242)))) (b (b s16 (b s174 s174)) (b s30 (b s226 (b s37 s38)))))) (by decide +kernel)
theorem t21250 : cover 67 (IBox.mk 9 4 1 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s206 s102) (b s206 s206))) (b s16 (b s231 s231))) (b (b s16 (b s174 s174)) (b s11 (b (b s37 s37) (b s37 s37)))))) (by decide +kernel)
theorem t21251 : cover 68 (IBox.mk 4 3 1 3 4 3 5 3) = true :=
  cover_of_split t21209 t21250
theorem t21252 : cover 69 (IBox.mk 4 3 1 3 4 3 2 2) = true :=
  cover_of_split t21172 t21251
theorem t21261 : cover 69 (IBox.mk 4 3 1 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 s218)) (by decide +kernel)
theorem t21262 : cover 70 (IBox.mk 4 3 1 3 2 2 2 2) = true :=
  cover_of_split t21252 t21261
theorem t21263 : cover 71 (IBox.mk 4 3 0 2 2 2 2 2) = true :=
  cover_of_split t21171 t21262
theorem t21264 : cover 68 (IBox.mk 5 3 0 3 4 3 4 3) = true :=
  coverC_sound (c := s192) (by decide +kernel)
theorem t21283 : cover 67 (IBox.mk 10 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b s50 s5)) (b s25 s65)) (b (b s16 (b (b s169 s102) (b (b s63 s201) s102))) (b s16 (b (b s46 s246) (b s22 s246)))))) (by decide +kernel)
theorem t21304 : cover 67 (IBox.mk 11 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 s48) (b s25 s95)) (b (b s16 (b (b s238 s177) (b (b s50 s5) s206))) (b s16 (b (b s22 s246) (b s22 s246)))))) (by decide +kernel)
theorem t21305 : cover 68 (IBox.mk 5 3 0 3 4 3 5 3) = true :=
  cover_of_split t21283 t21304
theorem t21306 : cover 69 (IBox.mk 5 3 0 3 4 3 2 2) = true :=
  cover_of_split t21264 t21305
theorem t21315 : cover 69 (IBox.mk 5 3 0 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 s218)) (by decide +kernel)
theorem t21316 : cover 70 (IBox.mk 5 3 0 3 2 2 2 2) = true :=
  cover_of_split t21306 t21315
theorem t21317 : cover 68 (IBox.mk 5 3 1 3 4 3 4 3) = true :=
  coverC_sound (c := s192) (by decide +kernel)
theorem t21360 : cover 67 (IBox.mk 10 4 1 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b (b s4 s95) s17) s206) (b (b (b s25 s99) s17) (b (b s4 s130) s17)))) (b s16 (b s231 s231))) (b (b s16 (b s174 (b s177 s102))) (b s16 (b (b s37 s37) (b s37 s37)))))) (by decide +kernel)
theorem t21391 : cover 66 (IBox.mk 11 4 2 4 4 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b (b (b (b s25 (b s62 s62)) s17) (b (b s30 s41) s17)) (b (b (b s16 (b s62 s62)) s17) (b (b s11 s191) s17)))) (b s16 (b s231 s231)))) (by decide +kernel)
theorem t21410 : cover 66 (IBox.mk 11 4 3 4 4 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b (b s206 s102) (b (b (b s4 s130) s17) s102))) (b s16 (b (b s233 s37) (b s233 s37))))) (by decide +kernel)
theorem t21411 : cover 67 (IBox.mk 11 4 1 3 4 3 5 3) = true :=
  cover_of_split t21391 t21410
theorem t21412 : cover 68 (IBox.mk 5 3 1 3 4 3 5 3) = true :=
  cover_of_split t21360 t21411
theorem t21413 : cover 69 (IBox.mk 5 3 1 3 4 3 2 2) = true :=
  cover_of_split t21317 t21412
theorem t21422 : cover 69 (IBox.mk 5 3 1 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 (b s19 (b (b s17 s180) (b s17 s207))))) (by decide +kernel)
theorem t21423 : cover 70 (IBox.mk 5 3 1 3 2 2 2 2) = true :=
  cover_of_split t21413 t21422
theorem t21424 : cover 71 (IBox.mk 5 3 0 2 2 2 2 2) = true :=
  cover_of_split t21316 t21423
theorem t21425 : cover 72 (IBox.mk 2 2 0 2 2 2 2 2) = true :=
  cover_of_split t21263 t21424
theorem t21460 : cover 67 (IBox.mk 8 4 0 3 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b s48 l) (b (b s159 s159) l)) (b (b (b (b (b s40 (b s100 l)) (b (b (b (b s2 s213) (b s2 s30)) l) s115)) (b (b s161 (b (b s50 s23) l)) (b (b (b (b s2 s30) s91) l) s115))) l) (b (b (b (b s40 s47) (b (b (b s106 s30) s10) s160)) (b (b s161 s139) (b (b s41 s1) (b s16 s46)))) s1)))) (by decide +kernel)
theorem t21491 : cover 67 (IBox.mk 9 4 0 3 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s5 s3) l) (b (b s159 s159) l)) (b (b (b (b (b s85 (b (b s23 s3) l)) (b (b (b s91 s91) l) s115)) (b s163 (b s40 (b s66 l)))) l) (b (b (b s164 (b s42 s203)) (b s164 (b s42 s140))) s1)))) (by decide +kernel)
theorem t21492 : cover 68 (IBox.mk 4 3 0 3 4 3 6 3) = true :=
  cover_of_split t21460 t21491
theorem t21493 : cover 68 (IBox.mk 4 3 0 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t21494 : cover 69 (IBox.mk 4 3 0 3 4 3 3 2) = true :=
  cover_of_split t21492 t21493
theorem t21509 : cover 66 (IBox.mk 8 4 0 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s2 (b s50 s63)) (b s2 (b s50 s63))) s4) (b (b (b s172 s18) (b s157 s18)) s16))) (by decide +kernel)
theorem t21536 : cover 66 (IBox.mk 8 4 1 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s57 (b s4 (b s50 s4))) (b (b s16 s103) (b s4 s64))) (b (b s69 s56) (b s64 (b s4 s66)))) s46) (b s218 s16))) (by decide +kernel)
theorem t21537 : cover 67 (IBox.mk 8 4 0 3 5 3 6 3) = true :=
  cover_of_split t21509 t21536
theorem t21578 : cover 67 (IBox.mk 9 4 0 3 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s2 (b s4 s63)) (b s2 (b s10 s50))) s1) (b (b (b s25 s18) (b s23 s18)) s84)) (b (b (b (b (b s47 s56) (b s64 (b s4 (b s25 s23)))) (b (b (b s25 s10) s80) (b s160 s56))) s4) (b s218 s16)))) (by decide +kernel)
theorem t21579 : cover 68 (IBox.mk 4 3 0 3 5 3 6 3) = true :=
  cover_of_split t21537 t21578
theorem t21580 : cover 68 (IBox.mk 4 3 0 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t21581 : cover 69 (IBox.mk 4 3 0 3 5 3 3 2) = true :=
  cover_of_split t21579 t21580
theorem t21582 : cover 70 (IBox.mk 4 3 0 3 2 2 3 2) = true :=
  cover_of_split t21494 t21581
theorem t21617 : cover 65 (IBox.mk 8 4 2 4 8 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b (b s40 s85) (b s76 s49)) (b s164 (b s152 s76))) l) (b (b s225 s130) l)) (b s72 s181)) (b (b (b (b (b s164 (b s10 s43)) (b s163 (b s1 s76))) l) (b s190 l)) (b s40 s181))) l)) (by decide +kernel)
theorem t21640 : cover 65 (IBox.mk 8 4 2 4 9 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b s86 s4) (b s86 s4)) l) s121) (b s234 s40)) (b (b (b (b s47 s47) l) s121) (b s234 s40))) l)) (by decide +kernel)
theorem t21641 : cover 66 (IBox.mk 8 4 2 4 4 3 6 3) = true :=
  cover_of_split t21617 t21640
theorem t21656 : cover 66 (IBox.mk 8 4 3 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s142 s1) (b (b s1 s147) s1)) l) (b (b (b s230 s141) (b (b (b s225 l) s40) s141)) l))) (by decide +kernel)
theorem t21657 : cover 67 (IBox.mk 8 4 1 3 4 3 6 3) = true :=
  cover_of_split t21641 t21656
theorem t21704 : cover 66 (IBox.mk 9 4 2 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b (b s133 s78) (b s221 s78)) l) (b s190 l)) (b s40 (b (b s84 (b s44 s1)) l))) (b (b (b (b (b (b s1 s49) s78) (b s74 s135)) l) (b s190 l)) (b s40 (b (b s83 s83) l)))) l) (b (b (b (b (b (b s103 s103) l) s216) (b s234 s40)) (b (b s115 s203) (b s234 s40))) l))) (by decide +kernel)
theorem t21717 : cover 66 (IBox.mk 9 4 3 4 4 3 6 3) = true :=
  coverC_sound (c := (b s150 (b (b s209 (b s123 (b s152 s40))) l))) (by decide +kernel)
theorem t21718 : cover 67 (IBox.mk 9 4 1 3 4 3 6 3) = true :=
  cover_of_split t21704 t21717
theorem t21719 : cover 68 (IBox.mk 4 3 1 3 4 3 6 3) = true :=
  cover_of_split t21657 t21718
theorem t21720 : cover 68 (IBox.mk 4 3 1 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t21721 : cover 69 (IBox.mk 4 3 1 3 4 3 3 2) = true :=
  cover_of_split t21719 t21720
theorem t21746 : cover 66 (IBox.mk 8 4 2 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s119 (b s4 s97)) (b (b s16 s73) s56)) (b (b (b s16 s60) (b s4 s97)) (b s140 (b s10 s116)))) l) (b s218 s30))) (by decide +kernel)
theorem t21761 : cover 66 (IBox.mk 8 4 3 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b s54 s54) l) (b (b (b s184 s4) (b s184 s4)) l))) (by decide +kernel)
theorem t21762 : cover 67 (IBox.mk 8 4 1 3 5 3 6 3) = true :=
  cover_of_split t21746 t21761
theorem t21801 : cover 67 (IBox.mk 9 4 1 3 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s64 (b s4 (b s84 s46))) s215) (b (b s64 (b s4 s55)) s215)) l) (b s218 s30)) (b (b (b s54 s54) l) (b (b (b (b s13 s17) s4) (b (b s2 s31) s4)) l)))) (by decide +kernel)
theorem t21802 : cover 68 (IBox.mk 4 3 1 3 5 3 6 3) = true :=
  cover_of_split t21762 t21801
theorem t21803 : cover 68 (IBox.mk 4 3 1 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t21804 : cover 69 (IBox.mk 4 3 1 3 5 3 3 2) = true :=
  cover_of_split t21802 t21803
theorem t21805 : cover 70 (IBox.mk 4 3 1 3 2 2 3 2) = true :=
  cover_of_split t21721 t21804
theorem t21806 : cover 71 (IBox.mk 4 3 0 2 2 2 3 2) = true :=
  cover_of_split t21582 t21805
theorem t21835 : cover 67 (IBox.mk 10 4 0 3 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b s89 l) (b (b s159 s31) l)) (b (b (b (b s167 (b s161 (b (b s32 s23) l))) (b (b s1 s82) (b s85 (b s222 l)))) l) (b (b (b s164 (b s42 s140)) (b s164 (b (b (b s30 s20) l) s40))) l)))) (by decide +kernel)
theorem t21854 : cover 67 (IBox.mk 11 4 0 3 4 3 6 3) = true :=
  coverC_sound (c := (b (b s85 (b (b s31 s21) l)) (b (b (b (b s74 s200) (b s13 s133)) l) (b (b (b s164 (b (b s95 l) s40)) (b (b s82 s85) s123)) l)))) (by decide +kernel)
theorem t21855 : cover 68 (IBox.mk 5 3 0 3 4 3 6 3) = true :=
  cover_of_split t21835 t21854
theorem t21856 : cover 68 (IBox.mk 5 3 0 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t21857 : cover 69 (IBox.mk 5 3 0 3 4 3 3 2) = true :=
  cover_of_split t21855 t21856
theorem t21888 : cover 67 (IBox.mk 10 4 0 3 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s1 (b s10 s20)) s159) l) (b (b (b s23 s18) (b s4 (b s201 s17))) s4)) (b (b (b (b (b s139 s58) (b s203 (b s10 s16))) (b (b s85 s50) (b (b s16 s10) (b s1 s84)))) s10) (b s218 s84)))) (by decide +kernel)
theorem t21915 : cover 67 (IBox.mk 11 4 0 3 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s159 s159) l) (b (b (b s1 (b s5 s17)) (b s1 (b s2 s228))) s1)) (b (b (b (b (b s85 s4) (b s140 s58)) (b s227 (b s40 s50))) s1) (b (b (b (b s228 s17) s18) (b (b s5 s17) s18)) s4)))) (by decide +kernel)
theorem t21916 : cover 68 (IBox.mk 5 3 0 3 5 3 6 3) = true :=
  cover_of_split t21888 t21915
theorem t21917 : cover 68 (IBox.mk 5 3 0 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t21918 : cover 69 (IBox.mk 5 3 0 3 5 3 3 2) = true :=
  cover_of_split t21916 t21917
theorem t21919 : cover 70 (IBox.mk 5 3 0 3 2 2 3 2) = true :=
  cover_of_split t21857 t21918
theorem t21954 : cover 66 (IBox.mk 10 4 2 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b s51 s25) l) (b s190 l)) s120) (b (b s40 (b s190 l)) s120)) l) (b (b (b (b s115 s140) (b s234 s40)) (b (b s115 s40) (b s234 s40))) l))) (by decide +kernel)
theorem t21967 : cover 66 (IBox.mk 10 4 3 4 4 3 6 3) = true :=
  coverC_sound (c := (b s150 (b (b (b s123 s142) (b s123 (b s1 s76))) l))) (by decide +kernel)
theorem t21968 : cover 67 (IBox.mk 10 4 1 3 4 3 6 3) = true :=
  cover_of_split t21954 t21967
theorem t22011 : cover 67 (IBox.mk 11 4 1 3 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s40 (b (b s45 s237) l)) s120) (b (b s40 (b (b s237 s32) l)) s141)) l) (b (b (b (b s115 s40) (b (b (b s83 s83) l) s40)) (b (b s115 s40) (b (b (b s83 s83) l) s40))) l)) (b (b (b (b s74 s1) s46) l) (b (b (b s123 s78) (b s123 s78)) l)))) (by decide +kernel)
theorem t22012 : cover 68 (IBox.mk 5 3 1 3 4 3 6 3) = true :=
  cover_of_split t21968 t22011
theorem t22013 : cover 68 (IBox.mk 5 3 1 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t22014 : cover 69 (IBox.mk 5 3 1 3 4 3 3 2) = true :=
  cover_of_split t22012 t22013
theorem t22053 : cover 67 (IBox.mk 10 4 1 3 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s93 s215) (b (b s216 s80) s215)) l) (b s218 s30)) (b (b (b s54 s54) l) (b (b s128 s128) l)))) (by decide +kernel)
theorem t22092 : cover 67 (IBox.mk 11 4 1 3 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s203 s80) (b s40 s4)) (b (b s203 s80) s53)) l) (b (b (b s18 (b s180 s17)) (b s18 s184)) s10)) (b (b (b (b s53 s248) (b s53 s248)) l) (b (b s128 (b s199 s4)) l)))) (by decide +kernel)
theorem t22093 : cover 68 (IBox.mk 5 3 1 3 5 3 6 3) = true :=
  cover_of_split t22053 t22092
theorem t22094 : cover 68 (IBox.mk 5 3 1 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t22095 : cover 69 (IBox.mk 5 3 1 3 5 3 3 2) = true :=
  cover_of_split t22093 t22094
theorem t22096 : cover 70 (IBox.mk 5 3 1 3 2 2 3 2) = true :=
  cover_of_split t22014 t22095
theorem t22097 : cover 71 (IBox.mk 5 3 0 2 2 2 3 2) = true :=
  cover_of_split t21919 t22096
theorem t22098 : cover 72 (IBox.mk 2 2 0 2 2 2 3 2) = true :=
  cover_of_split t21806 t22097
theorem t22099 : cover 73 (IBox.mk 2 2 0 2 2 2 1 1) = true :=
  cover_of_split t21425 t22098
theorem t22104 : cover 72 (IBox.mk 2 2 0 2 3 2 2 2) = true :=
  coverC_sound (c := (b s179 s249)) (by decide +kernel)
theorem t22133 : cover 67 (IBox.mk 8 4 0 3 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s86 s124) (b s37 s232)) (b (b (b l s82) (b s1 (b s83 l))) (b s92 s92))) (b s25 (b (b l (b s40 s82)) (b l (b s40 s73))))) (b (b (b (b s124 s232) s249) (b (b s162 s162) (b s92 s92))) (b s16 (b (b s53 (b s76 l)) (b s53 (b s134 l))))))) (by decide +kernel)
theorem t22154 : cover 67 (IBox.mk 9 4 0 3 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s24 l) s232) (b (b s201 l) (b s207 l))) (b s51 s4)) (b s25 (b (b l s227) (b l (b s49 l))))) (b (b (b (b (b s180 l) s37) (b s37 s37)) (b s51 s91)) (b s16 (b (b (b s147 l) s73) (b (b s49 l) s73)))))) (by decide +kernel)
theorem t22155 : cover 68 (IBox.mk 4 3 0 3 6 3 6 3) = true :=
  cover_of_split t22133 t22154
theorem t22156 : cover 68 (IBox.mk 4 3 0 3 6 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t22157 : cover 69 (IBox.mk 4 3 0 3 6 3 3 2) = true :=
  cover_of_split t22155 t22156
theorem t22162 : cover 69 (IBox.mk 4 3 0 3 7 3 3 2) = true :=
  coverC_sound (c := (b (b (b s49 (b (b s10 s16) l)) (b l (b s80 l))) l)) (by decide +kernel)
theorem t22163 : cover 70 (IBox.mk 4 3 0 3 3 2 3 2) = true :=
  cover_of_split t22157 t22162
theorem t22192 : cover 70 (IBox.mk 4 3 1 3 3 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b (b s232 (b s207 l)) (b (b s207 l) s37)) s16) (b s16 (b (b s73 s1) (b s73 s1)))) (b (b (b s226 s36) l) s121)) (b (b (b (b s226 s36) s16) s64) (b (b s192 l) s121))) l) (b (b (b (b (b s10 s16) l) (b s188 l)) (b (b s80 l) s75)) l))) (by decide +kernel)
theorem t22193 : cover 71 (IBox.mk 4 3 0 2 3 2 3 2) = true :=
  cover_of_split t22163 t22192
theorem t22216 : cover 70 (IBox.mk 5 3 0 3 3 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b (b s22 s37) s52) s84) (b s25 (b s189 s74))) (b (b (b s226 s36) s16) (b s16 (b (b s73 s1) (b s73 s1))))) (b (b (b (b s52 s2) s25) s4) (b s64 s118))) l) (b (b (b l s232) (b l (b s26 l))) l))) (by decide +kernel)
theorem t22235 : cover 70 (IBox.mk 5 3 1 3 3 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b s36 s35) s16) s64) (b (b (b s35 s4) l) s121)) (b (b s121 (b s83 s16)) (b s40 s83))) l) (b (b (b s233 s22) (b s70 s1)) l))) (by decide +kernel)
theorem t22236 : cover 71 (IBox.mk 5 3 0 2 3 2 3 2) = true :=
  cover_of_split t22216 t22235
theorem t22237 : cover 72 (IBox.mk 2 2 0 2 3 2 3 2) = true :=
  cover_of_split t22193 t22236
theorem t22238 : cover 73 (IBox.mk 2 2 0 2 3 2 1 1) = true :=
  cover_of_split t22104 t22237
theorem t22239 : cover 74 (IBox.mk 2 2 0 2 1 1 1 1) = true :=
  cover_of_split t22099 t22238
theorem t22240 : cover 68 (IBox.mk 4 3 2 3 4 3 4 3) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t22259 : cover 67 (IBox.mk 8 4 2 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s18 s184) (b s18 s184))) (b s4 s192)) (b (b s16 (b s128 (b s199 s4))) (b s1 s191)))) (by decide +kernel)
theorem t22276 : cover 67 (IBox.mk 9 4 2 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s102 s184) (b s102 (b s13 s17)))) (b s4 s192)) (b (b s16 (b s103 s16)) (b s1 s191)))) (by decide +kernel)
theorem t22277 : cover 68 (IBox.mk 4 3 2 3 4 3 5 3) = true :=
  cover_of_split t22259 t22276
theorem t22278 : cover 69 (IBox.mk 4 3 2 3 4 3 2 2) = true :=
  cover_of_split t22240 t22277
theorem t22287 : cover 69 (IBox.mk 4 3 2 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 (b (b s18 s98) (b (b s17 s31) s98)))) (by decide +kernel)
theorem t22288 : cover 70 (IBox.mk 4 3 2 3 2 2 2 2) = true :=
  cover_of_split t22278 t22287
theorem t22319 : cover 70 (IBox.mk 4 3 3 3 2 2 2 2) = true :=
  coverC_sound (c := (b (b s16 (b (b (b (b s16 s143) s80) s93) (b (b s112 s80) s93))) (b s30 (b (b (b s17 s13) s124) s179)))) (by decide +kernel)
theorem t22320 : cover 71 (IBox.mk 4 3 1 2 2 2 2 2) = true :=
  cover_of_split t22288 t22319
theorem t22357 : cover 69 (IBox.mk 5 3 2 3 4 3 2 2) = true :=
  coverC_sound (c := (b s130 (b (b (b (b s16 (b (b s102 (b s4 s17)) (b s102 (b s10 s180)))) (b s4 s192)) (b s88 (b s1 s191))) (b (b (b s16 (b (b s102 s154) (b (b (b s1 s116) s17) s154))) (b s4 s192)) (b (b s16 (b s16 s225)) (b s1 s191)))))) (by decide +kernel)
theorem t22366 : cover 69 (IBox.mk 5 3 2 3 5 3 2 2) = true :=
  coverC_sound (c := (b s83 (b (b (b s17 s207) (b s17 s13)) (b (b s17 s13) s124)))) (by decide +kernel)
theorem t22367 : cover 70 (IBox.mk 5 3 2 3 2 2 2 2) = true :=
  cover_of_split t22357 t22366
theorem t22398 : cover 70 (IBox.mk 5 3 3 3 2 2 2 2) = true :=
  coverC_sound (c := (b (b s16 (b (b (b s112 s80) s93) (b (b s112 s80) s214))) (b s10 (b s179 (b s124 s232))))) (by decide +kernel)
theorem t22399 : cover 71 (IBox.mk 5 3 1 2 2 2 2 2) = true :=
  cover_of_split t22367 t22398
theorem t22400 : cover 72 (IBox.mk 2 2 1 2 2 2 2 2) = true :=
  cover_of_split t22320 t22399
theorem t22439 : cover 71 (IBox.mk 4 3 1 2 2 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b s76 (b (b (b s135 s1) s136) l)) s74) (b (b s76 s144) s13)) l) (b (b (b (b (b (b (b s53 s13) (b s53 s2)) l) s115) (b s40 s182)) (b (b (b (b (b (b s147 s10) s2) (b s77 s2)) l) s234) (b s147 (b s225 l)))) l)) (b s76 s150))) (by decide +kernel)
theorem t22466 : cover 71 (IBox.mk 5 3 1 2 2 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b s141 s1) (b s205 s1)) l) (b (b (b (b (b (b (b s247 s2) (b s247 s2)) l) s234) s141) (b (b (b (b (b s247 s1) (b s44 s1)) l) s234) s141)) l)) (b s76 (b (b s148 (b s74 s1)) l)))) (by decide +kernel)
theorem t22467 : cover 72 (IBox.mk 2 2 1 2 2 2 3 2) = true :=
  cover_of_split t22439 t22466
theorem t22468 : cover 73 (IBox.mk 2 2 1 2 2 2 1 1) = true :=
  cover_of_split t22400 t22467
theorem t22503 : cover 73 (IBox.mk 2 2 1 2 3 2 1 1) = true :=
  coverC_sound (c := (b (b s249 s249) (b (b (b (b (b (b (b s40 s147) s53) (b (b s40 s76) s53)) l) (b (b s152 s10) l)) (b (b (b (b (b s147 l) s73) (b (b s134 l) s1)) l) l)) (b (b (b (b (b (b s40 s73) (b s40 l)) (b s53 (b s76 l))) l) s134) (b (b (b (b s73 s1) (b s73 s1)) l) l))))) (by decide +kernel)
theorem t22504 : cover 74 (IBox.mk 2 2 1 2 1 1 1 1) = true :=
  cover_of_split t22468 t22503
theorem t22505 : cover 75 (IBox.mk 2 2 0 1 1 1 1 1) = true :=
  cover_of_split t22239 t22504
theorem t22506 : cover 68 (IBox.mk 6 3 0 3 4 3 4 3) = true :=
  coverC_sound (c := s192) (by decide +kernel)
theorem t22529 : cover 67 (IBox.mk 12 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s84 s48) (b s32 (b s20 s13))) (b (b s16 (b (b (b s50 s5) s206) (b (b s50 s5) s206))) (b s16 (b (b s22 s246) (b s46 s246)))))) (by decide +kernel)
theorem t22552 : cover 67 (IBox.mk 13 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b s107 (b s25 s51)) (b (b s16 (b (b (b s50 s5) s206) (b (b s20 s5) s206))) (b s16 (b (b s46 s246) (b s46 s246)))))) (by decide +kernel)
theorem t22553 : cover 68 (IBox.mk 6 3 0 3 4 3 5 3) = true :=
  cover_of_split t22529 t22552
theorem t22554 : cover 69 (IBox.mk 6 3 0 3 4 3 2 2) = true :=
  cover_of_split t22506 t22553
theorem t22563 : cover 69 (IBox.mk 6 3 0 3 5 3 2 2) = true :=
  coverC_sound (c := (b s116 (b (b s81 (b s17 s156)) (b (b s63 s13) s124)))) (by decide +kernel)
theorem t22564 : cover 70 (IBox.mk 6 3 0 3 2 2 2 2) = true :=
  cover_of_split t22554 t22563
theorem t22565 : cover 68 (IBox.mk 6 3 1 3 4 3 4 3) = true :=
  coverC_sound (c := s192) (by decide +kernel)
theorem t22600 : cover 66 (IBox.mk 12 4 2 4 4 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b (b (b (b s16 (b s62 s62)) s17) (b (b s16 s191) s17)) (b (b (b s16 (b s62 s62)) s80) (b (b s16 s191) s17)))) (b s16 (b s231 s231)))) (by decide +kernel)
theorem t22623 : cover 66 (IBox.mk 12 4 3 4 4 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b (b (b (b s20 s117) s17) s206) (b (b (b s11 s41) s17) s206))) (b s16 (b (b s233 s37) (b s233 s37))))) (by decide +kernel)
theorem t22624 : cover 67 (IBox.mk 12 4 1 3 4 3 5 3) = true :=
  cover_of_split t22600 t22623
theorem t22659 : cover 66 (IBox.mk 13 4 2 4 4 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b (b (b (b s16 (b s62 s62)) s80) (b (b s16 s191) s17)) (b (b (b s16 (b s62 s62)) s80) (b (b s16 (b s108 s30)) s17)))) (b s16 (b s231 s231)))) (by decide +kernel)
theorem t22682 : cover 66 (IBox.mk 13 4 3 4 4 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b (b (b s129 s17) s206) (b (b s129 s17) (b (b s30 s16) s17)))) (b s16 (b (b s232 s37) (b s232 s37))))) (by decide +kernel)
theorem t22683 : cover 67 (IBox.mk 13 4 1 3 4 3 5 3) = true :=
  cover_of_split t22659 t22682
theorem t22684 : cover 68 (IBox.mk 6 3 1 3 4 3 5 3) = true :=
  cover_of_split t22624 t22683
theorem t22685 : cover 69 (IBox.mk 6 3 1 3 4 3 2 2) = true :=
  cover_of_split t22565 t22684
theorem t22694 : cover 69 (IBox.mk 6 3 1 3 5 3 2 2) = true :=
  coverC_sound (c := (b s44 (b (b (b s17 s13) s124) s179))) (by decide +kernel)
theorem t22695 : cover 70 (IBox.mk 6 3 1 3 2 2 2 2) = true :=
  cover_of_split t22685 t22694
theorem t22696 : cover 71 (IBox.mk 6 3 0 2 2 2 2 2) = true :=
  cover_of_split t22564 t22695
theorem t22733 : cover 69 (IBox.mk 7 3 0 3 4 3 2 2) = true :=
  coverC_sound (c := (b (b (b s22 s37) (b s22 s37)) (b (b (b (b s25 s89) (b s25 s68)) (b (b s16 (b (b s235 (b (b s4 s84) s17)) (b (b s10 s13) (b s90 s17)))) (b s16 (b (b s46 s246) (b s46 s246))))) (b (b s108 (b s25 s22)) (b (b s16 (b (b s4 (b s153 s228)) (b s4 (b s116 s26)))) (b s16 (b (b s46 s246) (b s46 s246)))))))) (by decide +kernel)
theorem t22740 : cover 69 (IBox.mk 7 3 0 3 5 3 2 2) = true :=
  coverC_sound (c := (b s10 (b (b s105 s124) (b (b s52 l) s232)))) (by decide +kernel)
theorem t22741 : cover 70 (IBox.mk 7 3 0 3 2 2 2 2) = true :=
  cover_of_split t22733 t22740
theorem t22742 : cover 68 (IBox.mk 7 3 1 3 4 3 4 3) = true :=
  coverC_sound (c := (b s226 s226)) (by decide +kernel)
theorem t22771 : cover 66 (IBox.mk 14 4 2 4 4 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b (b (b s129 s80) (b s129 s80)) (b (b s129 s80) (b (b s16 s185) s80)))) (b s16 (b s231 s231)))) (by decide +kernel)
theorem t22794 : cover 66 (IBox.mk 14 4 3 4 4 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b (b (b s129 s17) s245) (b (b s129 s17) s245))) (b s16 (b (b s232 s37) (b s232 (b s21 l)))))) (by decide +kernel)
theorem t22795 : cover 67 (IBox.mk 14 4 1 3 4 3 5 3) = true :=
  cover_of_split t22771 t22794
theorem t22826 : cover 66 (IBox.mk 15 4 2 4 4 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b (b (b (b s16 s95) s80) (b s88 s80)) (b (b (b s16 s100) s80) (b s88 s80)))) (b s16 (b s231 s231)))) (by decide +kernel)
theorem t22849 : cover 66 (IBox.mk 15 4 3 4 4 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b (b (b s186 s17) s245) (b (b (b s16 (b s44 s83)) s80) s245))) (b s16 (b (b s232 s233) (b s232 s233))))) (by decide +kernel)
theorem t22850 : cover 67 (IBox.mk 15 4 1 3 4 3 5 3) = true :=
  cover_of_split t22826 t22849
theorem t22851 : cover 68 (IBox.mk 7 3 1 3 4 3 5 3) = true :=
  cover_of_split t22795 t22850
theorem t22852 : cover 69 (IBox.mk 7 3 1 3 4 3 2 2) = true :=
  cover_of_split t22742 t22851
theorem t22857 : cover 69 (IBox.mk 7 3 1 3 5 3 2 2) = true :=
  coverC_sound (c := (b s1 (b s249 s249))) (by decide +kernel)
theorem t22858 : cover 70 (IBox.mk 7 3 1 3 2 2 2 2) = true :=
  cover_of_split t22852 t22857
theorem t22859 : cover 71 (IBox.mk 7 3 0 2 2 2 2 2) = true :=
  cover_of_split t22741 t22858
theorem t22860 : cover 72 (IBox.mk 3 2 0 2 2 2 2 2) = true :=
  cover_of_split t22696 t22859
theorem t22887 : cover 69 (IBox.mk 6 3 0 3 4 3 3 2) = true :=
  coverC_sound (c := (b (b (b (b s82 (b (b s14 s3) l)) (b (b (b (b s1 s221) s170) l) (b (b (b s163 s123) (b s167 s220)) l))) (b s167 (b (b (b s91 s23) l) (b (b (b s92 s220) (b s13 (b s49 s161))) l)))) l)) (by decide +kernel)
theorem t22928 : cover 69 (IBox.mk 6 3 0 3 5 3 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b s31 s31) l) (b (b (b l s79) s24) l)) (b (b (b (b s227 (b s40 s20)) (b s227 (b s40 s4))) l) (b (b (b (b s13 s17) (b s26 s17)) (b (b s2 s201) (b s201 s17))) s4))) (b (b (b (b s31 s21) l) (b s48 l)) (b (b (b (b s213 s53) (b s213 s53)) l) (b (b (b s79 (b s5 s207)) (b s23 s25)) s1)))) l)) (by decide +kernel)
theorem t22929 : cover 70 (IBox.mk 6 3 0 3 2 2 3 2) = true :=
  cover_of_split t22887 t22928
theorem t22968 : cover 67 (IBox.mk 12 4 1 3 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s85 (b (b s50 s23) l)) (b s134 s40)) (b (b s85 (b s222 l)) s142)) l) (b (b (b (b (b (b s16 s11) l) s40) (b (b (b s83 s83) l) s40)) (b (b (b s100 l) s40) (b (b (b s83 s83) l) s40))) l)) (b s144 (b (b s145 (b s141 s135)) l)))) (by decide +kernel)
theorem t22999 : cover 67 (IBox.mk 13 4 1 3 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s85 s161) (b s1 s147)) (b s163 s78)) l) (b (b (b (b (b s100 l) s40) (b (b (b s83 s46) l) s40)) (b (b (b (b s50 s23) l) s40) (b s72 s40))) l)) (b s40 (b (b (b s141 s13) (b s141 s2)) l)))) (by decide +kernel)
theorem t23000 : cover 68 (IBox.mk 6 3 1 3 4 3 6 3) = true :=
  cover_of_split t22968 t22999
theorem t23001 : cover 68 (IBox.mk 6 3 1 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t23002 : cover 69 (IBox.mk 6 3 1 3 4 3 3 2) = true :=
  cover_of_split t23000 t23001
theorem t23033 : cover 67 (IBox.mk 12 4 1 3 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s203 s63) s53) (b (b s140 s58) s53)) l) (b (b (b s18 s184) (b (b s17 s156) (b s31 s5))) s1)) (b (b (b (b s53 s248) (b s248 s248)) l) (b (b s103 s16) l)))) (by decide +kernel)
theorem t23062 : cover 67 (IBox.mk 13 4 1 3 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s40 s50) s53) (b (b s40 s20) s53)) l) (b (b (b (b s228 s13) s204) (b s105 s68)) l)) (b (b (b (b s248 s248) (b s248 (b s147 s1))) l) (b (b s116 s30) l)))) (by decide +kernel)
theorem t23063 : cover 68 (IBox.mk 6 3 1 3 5 3 6 3) = true :=
  cover_of_split t23033 t23062
theorem t23064 : cover 68 (IBox.mk 6 3 1 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t23065 : cover 69 (IBox.mk 6 3 1 3 5 3 3 2) = true :=
  cover_of_split t23063 t23064
theorem t23066 : cover 70 (IBox.mk 6 3 1 3 2 2 3 2) = true :=
  cover_of_split t23002 t23065
theorem t23067 : cover 71 (IBox.mk 6 3 0 2 2 2 3 2) = true :=
  cover_of_split t22929 t23066
theorem t23104 : cover 70 (IBox.mk 7 3 0 3 2 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b s92 (b s85 (b (b s198 (b s1 (b s1 s82))) l))) (b s2 (b s85 (b (b s199 s14) l)))) l) (b (b (b (b (b s113 l) (b s70 l)) (b (b (b (b s213 s53) (b s30 (b s161 s10))) l) (b (b s110 s30) l))) (b (b (b s22 l) l) (b (b (b (b s13 s227) (b s13 (b s82 s10))) l) s42))) l))) (by decide +kernel)
theorem t23127 : cover 67 (IBox.mk 14 4 1 3 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s133 s78) (b s221 s78)) l) (b (b (b (b (b s222 l) s40) (b s72 s40)) (b s220 (b s144 s40))) l)) (b s40 (b (b (b (b s152 s40) s2) (b s142 s1)) l)))) (by decide +kernel)
theorem t23150 : cover 67 (IBox.mk 15 4 1 3 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s1 s49) s78) (b s13 s74)) l) (b (b (b s220 s123) (b (b s85 s161) s123)) l)) (b s40 (b (b (b (b s1 s76) s1) s148) l)))) (by decide +kernel)
theorem t23151 : cover 68 (IBox.mk 7 3 1 3 4 3 6 3) = true :=
  cover_of_split t23127 t23150
theorem t23152 : cover 68 (IBox.mk 7 3 1 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t23153 : cover 69 (IBox.mk 7 3 1 3 4 3 3 2) = true :=
  cover_of_split t23151 t23152
theorem t23196 : cover 69 (IBox.mk 7 3 1 3 5 3 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b (b s40 s4) s248) (b (b s40 s4) s248)) l) (b (b (b (b s201 l) s22) (b s37 s10)) l)) (b (b (b (b s248 s247) (b s248 s247)) l) s42)) (b (b (b (b (b s53 s248) (b s53 s248)) l) (b (b (b s70 s10) s108) l)) (b (b (b (b s248 s247) (b s248 s247)) l) s42))) l)) (by decide +kernel)
theorem t23197 : cover 70 (IBox.mk 7 3 1 3 2 2 3 2) = true :=
  cover_of_split t23153 t23196
theorem t23198 : cover 71 (IBox.mk 7 3 0 2 2 2 3 2) = true :=
  cover_of_split t23104 t23197
theorem t23199 : cover 72 (IBox.mk 3 2 0 2 2 2 3 2) = true :=
  cover_of_split t23067 t23198
theorem t23200 : cover 73 (IBox.mk 3 2 0 2 2 2 1 1) = true :=
  cover_of_split t22860 t23199
theorem t23203 : cover 72 (IBox.mk 3 2 0 2 3 2 2 2) = true :=
  coverC_sound (c := (b s249 (b (b s26 l) s232))) (by decide +kernel)
theorem t23234 : cover 71 (IBox.mk 6 3 0 2 3 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b s47 l) (b s64 (b s10 s16))) (b s49 (b (b s16 s46) s80))) l) (b (b (b l (b s201 l)) (b l s37)) l)) (b (b (b (b s214 s53) (b (b s121 (b s1 s116)) s53)) l) (b (b s35 s35) l)))) (by decide +kernel)
theorem t23255 : cover 71 (IBox.mk 7 3 0 2 3 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b l (b s203 s26)) (b l (b (b s84 s1) s26))) l) (b (b (b l s70) s52) l)) (b (b (b (b (b s121 s31) s248) (b (b (b s16 s10) s13) (b s40 l))) l) s40))) (by decide +kernel)
theorem t23256 : cover 72 (IBox.mk 3 2 0 2 3 2 3 2) = true :=
  cover_of_split t23234 t23255
theorem t23257 : cover 73 (IBox.mk 3 2 0 2 3 2 1 1) = true :=
  cover_of_split t23203 t23256
theorem t23258 : cover 74 (IBox.mk 3 2 0 2 1 1 1 1) = true :=
  cover_of_split t23200 t23257
theorem t23297 : cover 69 (IBox.mk 6 3 2 3 4 3 2 2) = true :=
  coverC_sound (c := (b (b s44 s108) (b (b (b (b s16 (b (b s178 s154) (b s178 s154))) (b s4 s192)) (b (b s16 (b s225 s225)) (b s1 s191))) (b (b (b s16 (b (b (b (b s2 s30) s17) (b s10 s13)) (b (b s176 s17) s96))) (b s30 s192)) (b (b s16 s190) (b s2 s41)))))) (by decide +kernel)
theorem t23304 : cover 69 (IBox.mk 6 3 2 3 5 3 2 2) = true :=
  coverC_sound (c := (b s1 (b s179 s249))) (by decide +kernel)
theorem t23305 : cover 70 (IBox.mk 6 3 2 3 2 2 2 2) = true :=
  cover_of_split t23297 t23304
theorem t23330 : cover 70 (IBox.mk 6 3 3 3 2 2 2 2) = true :=
  coverC_sound (c := (b (b s16 (b (b (b (b s16 (b s84 s83)) s80) s214) (b (b s119 s80) s214))) (b s1 (b s249 s249)))) (by decide +kernel)
theorem t23331 : cover 71 (IBox.mk 6 3 1 2 2 2 2 2) = true :=
  cover_of_split t23305 t23330
theorem t23370 : cover 69 (IBox.mk 7 3 2 3 4 3 2 2) = true :=
  coverC_sound (c := (b s212 (b (b (b (b s16 (b (b (b s83 s17) s44) (b (b s75 s17) s224))) (b s30 (b s226 s226))) (b (b s16 s190) (b s4 s41))) (b (b (b s16 (b (b (b s43 s17) s224) (b (b s40 s31) s224))) (b s30 (b s226 s226))) (b (b s16 s190) (b s4 s41)))))) (by decide +kernel)
theorem t23375 : cover 69 (IBox.mk 7 3 2 3 5 3 2 2) = true :=
  coverC_sound (c := (b s1 (b s249 s249))) (by decide +kernel)
theorem t23376 : cover 70 (IBox.mk 7 3 2 3 2 2 2 2) = true :=
  cover_of_split t23370 t23375
theorem t23399 : cover 70 (IBox.mk 7 3 3 3 2 2 2 2) = true :=
  coverC_sound (c := (b (b s16 (b (b (b s119 (b s1 s130)) s214) (b (b s119 (b s1 s130)) (b s216 s80)))) (b l (b s249 s249)))) (by decide +kernel)
theorem t23400 : cover 71 (IBox.mk 7 3 1 2 2 2 2 2) = true :=
  cover_of_split t23376 t23399
theorem t23401 : cover 72 (IBox.mk 3 2 1 2 2 2 2 2) = true :=
  cover_of_split t23331 t23400
theorem t23442 : cover 72 (IBox.mk 3 2 1 2 2 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b s142 s1) s148) l) (b (b (b (b (b (b s83 s83) l) s42) s141) (b (b s72 s42) s141)) l)) (b s76 (b (b s136 s4) l))) (b (b s150 (b (b (b (b s72 s182) (b s152 s40)) (b (b s72 (b s225 l)) s142)) l)) s141))) (by decide +kernel)
theorem t23443 : cover 73 (IBox.mk 3 2 1 2 2 2 1 1) = true :=
  cover_of_split t23401 t23442
theorem t23462 : cover 73 (IBox.mk 3 2 1 2 3 2 1 1) = true :=
  coverC_sound (c := (b (b s249 s249) (b (b (b (b (b (b s53 s152) (b (b s147 l) s73)) l) s10) (b s40 l)) (b (b (b (b (b (b s134 l) s73) (b s152 s1)) l) s10) (b s40 l))))) (by decide +kernel)
theorem t23463 : cover 74 (IBox.mk 3 2 1 2 1 1 1 1) = true :=
  cover_of_split t23443 t23462
theorem t23464 : cover 75 (IBox.mk 3 2 0 1 1 1 1 1) = true :=
  cover_of_split t23258 t23463
theorem t23465 : cover 76 (IBox.mk 1 1 0 1 1 1 1 1) = true :=
  cover_of_split t22505 t23464
theorem t23466 : cover 77 (IBox.mk 1 1 0 1 1 1 0 0) = true :=
  cover_of_split t21120 t23465
theorem t23502 : cover 76 (IBox.mk 1 1 1 1 0 1 0 1) = true :=
  coverC_sound (c := (b (b (b l (b l (b (b s18 (b l s14)) (b s18 s29)))) (b l (b l (b l (b (b l s14) l))))) (b (b l (b l (b (b (b (b l (b s38 s38)) s17) s29) (b (b (b l (b s38 (b s27 l))) s17) s29)))) (b l (b l (b (b s29 (b l s14)) (b s29 s29))))))) (by decide +kernel)
theorem t23503 : cover 73 (IBox.mk 2 2 2 2 0 2 1 1) = true :=
  coverC_sound (c := s1) (by decide +kernel)
theorem t23524 : cover 71 (IBox.mk 4 3 2 2 1 2 2 2) = true :=
  coverC_sound (c := (b (b (b (b (b s158 s2) (b (b l s99) s2)) s30) (b (b (b s124 (b s14 l)) s231) (b (b s123 (b s70 s70)) (b s123 (b s152 s40))))) (b s1 (b (b l (b (b s14 l) l)) (b l (b (b l s70) l)))))) (by decide +kernel)
theorem t23553 : cover 71 (IBox.mk 5 3 2 2 1 2 2 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b l (b s11 s30)) s1) (b (b l (b s116 s30)) s1)) s73) (b (b s179 s179) (b (b s123 s142) (b s123 s138)))) (b l (b (b (b (b s12 l) s22) (b s131 (b s207 l))) (b (b s189 s1) s136))))) (by decide +kernel)
theorem t23554 : cover 72 (IBox.mk 2 2 2 2 1 2 2 2) = true :=
  cover_of_split t23524 t23553
theorem t23555 : cover 72 (IBox.mk 2 2 2 2 1 2 3 2) = true :=
  coverC_sound (c := s30) (by decide +kernel)
theorem t23556 : cover 73 (IBox.mk 2 2 2 2 1 2 1 1) = true :=
  cover_of_split t23554 t23555
theorem t23557 : cover 74 (IBox.mk 2 2 2 2 0 1 1 1) = true :=
  cover_of_split t23503 t23556
theorem t23558 : cover 74 (IBox.mk 2 2 3 2 0 1 1 1) = true :=
  coverC_sound (c := (b l (b (b l (b (b l s136) l)) l))) (by decide +kernel)
theorem t23559 : cover 75 (IBox.mk 2 2 1 1 0 1 1 1) = true :=
  cover_of_split t23557 t23558
theorem t23560 : cover 73 (IBox.mk 3 2 2 2 0 2 1 1) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t23589 : cover 71 (IBox.mk 6 3 2 2 1 2 2 2) = true :=
  coverC_sound (c := (b (b (b (b (b (b l s41) s1) (b (b l (b s30 s44)) l)) l) (b (b (b s241 s124) (b s244 s241)) (b (b s123 s132) (b s123 s132)))) (b l (b (b (b s131 s22) (b s124 s10)) s60)))) (by decide +kernel)
theorem t23614 : cover 71 (IBox.mk 7 3 2 2 1 2 2 2) = true :=
  coverC_sound (c := (b (b (b (b (b s78 l) (b s135 l)) l) (b (b (b s202 s241) (b (b s56 s31) s244)) (b (b s141 s132) s145))) (b l (b (b (b s124 s4) (b s241 s4)) s16)))) (by decide +kernel)
theorem t23615 : cover 72 (IBox.mk 3 2 2 2 1 2 2 2) = true :=
  cover_of_split t23589 t23614
theorem t23616 : cover 72 (IBox.mk 3 2 2 2 1 2 3 2) = true :=
  coverC_sound (c := s30) (by decide +kernel)
theorem t23617 : cover 73 (IBox.mk 3 2 2 2 1 2 1 1) = true :=
  cover_of_split t23615 t23616
theorem t23618 : cover 74 (IBox.mk 3 2 2 2 0 1 1 1) = true :=
  cover_of_split t23560 t23617
theorem t23625 : cover 74 (IBox.mk 3 2 3 2 0 1 1 1) = true :=
  coverC_sound (c := (b l (b (b (b (b l s140) (b l s70)) (b s132 s132)) l))) (by decide +kernel)
theorem t23626 : cover 75 (IBox.mk 3 2 1 1 0 1 1 1) = true :=
  cover_of_split t23618 t23625
theorem t23627 : cover 76 (IBox.mk 1 1 1 1 0 1 1 1) = true :=
  cover_of_split t23559 t23626
theorem t23628 : cover 77 (IBox.mk 1 1 1 1 0 1 0 0) = true :=
  cover_of_split t23502 t23627
theorem t23633 : cover 76 (IBox.mk 1 1 1 1 1 1 0 1) = true :=
  coverC_sound (c := (b (b s232 (b s14 l)) (b (b (b l (b s35 s35)) l) s232))) (by decide +kernel)
theorem t23676 : cover 73 (IBox.mk 2 2 2 2 2 2 1 1) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b (b (b s40 s17) s44) (b (b s40 s17) s247))) (b s1 (b (b s124 (b s14 l)) (b s124 s233)))) (b (b s13 s135) (b l s74))) (b (b (b s16 (b (b (b s40 s31) s247) (b (b s40 s31) s248))) (b s1 (b (b s232 s233) (b s232 s233)))) (b (b s16 (b (b s35 s44) (b s224 s44))) (b s1 s130)))) (b (b s135 l) s70))) (by decide +kernel)
theorem t23683 : cover 73 (IBox.mk 2 2 2 2 3 2 1 1) = true :=
  coverC_sound (c := (b (b (b s232 (b s14 l)) (b s232 s233)) (b (b (b s40 l) l) (b (b s147 l) l)))) (by decide +kernel)
theorem t23684 : cover 74 (IBox.mk 2 2 2 2 1 1 1 1) = true :=
  cover_of_split t23676 t23683
theorem t23685 : cover 74 (IBox.mk 2 2 3 2 1 1 1 1) = true :=
  coverC_sound (c := (b (b (b l (b (b s51 s14) l)) l) s10)) (by decide +kernel)
theorem t23686 : cover 75 (IBox.mk 2 2 1 1 1 1 1 1) = true :=
  cover_of_split t23684 t23685
theorem t23735 : cover 73 (IBox.mk 3 2 2 2 2 2 1 1) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b (b (b s40 s31) s248) (b (b s40 s31) s248))) (b l (b (b s232 s233) (b s232 s22)))) (b (b s16 (b (b s224 s44) (b s224 s4))) (b l s130))) (b (b (b s16 (b (b (b s40 s74) s248) (b (b s40 s2) s248))) (b l (b (b s232 s22) (b s232 s10)))) (b (b s16 (b (b s247 s2) (b s247 s2))) (b l s130)))) s30)) (by decide +kernel)
theorem t23740 : cover 73 (IBox.mk 3 2 2 2 3 2 1 1) = true :=
  coverC_sound (c := (b (b (b s232 s70) (b s232 s22)) (b (b (b s76 l) l) (b (b s76 l) l)))) (by decide +kernel)
theorem t23741 : cover 74 (IBox.mk 3 2 2 2 1 1 1 1) = true :=
  cover_of_split t23735 t23740
theorem t23756 : cover 74 (IBox.mk 3 2 3 2 1 1 1 1) = true :=
  coverC_sound (c := (b (b (b (b (b s119 s17) (b s70 s14)) (b s245 (b s40 s31))) l) s10)) (by decide +kernel)
theorem t23757 : cover 75 (IBox.mk 3 2 1 1 1 1 1 1) = true :=
  cover_of_split t23741 t23756
theorem t23758 : cover 76 (IBox.mk 1 1 1 1 1 1 1 1) = true :=
  cover_of_split t23686 t23757
theorem t23759 : cover 77 (IBox.mk 1 1 1 1 1 1 0 0) = true :=
  cover_of_split t23633 t23758
theorem t23760 : cover 78 (IBox.mk 1 1 1 1 0 0 0 0) = true :=
  cover_of_split t23628 t23759
end Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
