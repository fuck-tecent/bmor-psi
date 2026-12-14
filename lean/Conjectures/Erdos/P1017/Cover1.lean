import Conjectures.Erdos.P1017.CoverBase

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
open Erdos1017.MiddleE2LargeUniversal.FixedPoint
theorem t18 : cover 75 (IBox.mk 0 2 0 1 0 1 0 1) = true :=
  coverC_sound (c := (b (b (b l (b (b (b s3 s6) l) (b (b s5 (b l (b s7 s7))) (b l (b l (b s8 s9)))))) (b l (b (b (b s12 s12) s15) s19))) (b l (b l (b l (b s15 l)))))) (by decide +kernel)
theorem t73 : cover 74 (IBox.mk 1 2 0 2 0 1 0 1) = true :=
  coverC_sound (c := (b (b l (b (b (b s21 (b l (b (b s22 (b l s24)) (b s1 (b l s26))))) (b l (b l (b (b s27 s28) (b s29 s14))))) (b (b s31 (b l (b (b s3 (b l s26)) (b s3 (b l (b l s32)))))) (b l (b l (b (b s29 s1) (b s29 l))))))) (b l (b (b (b (b l s34) s17) (b (b l (b s35 s36)) s17)) (b (b (b l (b (b s1 s37) (b s1 (b s24 s2)))) s17) (b (b l (b s39 (b (b s12 l) (b s21 l)))) s17)))))) (by decide +kernel)
theorem t86 : cover 74 (IBox.mk 1 2 1 2 0 1 0 1) = true :=
  coverC_sound (c := (b l (b l (b (b (b (b l (b s4 s35)) s17) s15) (b (b (b l (b s36 s39)) s17) s18))))) (by decide +kernel)
theorem t87 : cover 75 (IBox.mk 1 2 0 1 0 1 0 1) = true :=
  cover_of_split t73 t86
theorem t88 : cover 76 (IBox.mk 0 1 0 1 0 1 0 1) = true :=
  cover_of_split t18 t87
theorem t117 : cover 71 (IBox.mk 0 3 0 2 0 2 2 2) = true :=
  coverC_sound (c := (b (b (b (b s40 s42) (b s43 (b s45 l))) (b (b (b (b s23 s7) l) (b (b (b s23 s25) (b s2 s25)) (b l (b s11 s11)))) (b (b (b s46 s25) l) (b (b s47 (b s48 (b s3 s5))) (b l (b (b s49 (b s20 s50)) (b s49 s16))))))) (b l (b (b l (b (b l s51) l)) (b l (b (b l (b s52 s52)) l)))))) (by decide +kernel)
theorem t120 : cover 69 (IBox.mk 1 3 0 3 0 3 2 2) = true :=
  coverC_sound (c := s54) (by decide +kernel)
theorem t133 : cover 68 (IBox.mk 1 3 0 3 1 3 4 3) = true :=
  coverC_sound (c := (b (b (b s55 s56) (b l (b s16 (b s20 s50)))) (b (b s30 s57) (b l (b s16 (b s58 s59)))))) (by decide +kernel)
theorem t176 : cover 68 (IBox.mk 1 3 0 3 1 3 5 3) = true :=
  coverC_sound (c := (b (b (b s60 (b s48 (b s5 s3))) (b l (b (b (b s20 (b s46 s32)) (b s50 (b s16 s61))) (b (b s4 s62) (b s4 (b s49 (b s63 l))))))) (b (b s30 (b s48 s9)) (b l (b (b (b s11 (b (b s30 s4) s64)) (b s11 (b (b s30 s4) (b s16 s65)))) (b (b s4 (b s49 (b s66 l))) (b s20 (b s49 (b s66 l))))))))) (by decide +kernel)
theorem t177 : cover 69 (IBox.mk 1 3 0 3 1 3 2 2) = true :=
  cover_of_split t133 t176
theorem t178 : cover 70 (IBox.mk 1 3 0 3 0 2 2 2) = true :=
  cover_of_split t120 t177
theorem t209 : cover 70 (IBox.mk 1 3 1 3 0 2 2 2) = true :=
  coverC_sound (c := (b s1 (b (b (b s67 (b l s51)) (b (b l (b s16 (b s46 s25))) (b l (b s30 s62)))) (b (b (b l (b (b s25 s68) s69)) (b l (b s52 l))) (b (b l (b (b (b (b l (b s11 s13)) (b l s70)) (b (b l s71) (b l (b s16 s11)))) (b (b s52 s2) (b (b l s72) (b l s70))))) (b l (b (b s22 (b s74 l)) l))))))) (by decide +kernel)
theorem t210 : cover 71 (IBox.mk 1 3 0 2 0 2 2 2) = true :=
  cover_of_split t178 t209
theorem t211 : cover 72 (IBox.mk 0 2 0 2 0 2 2 2) = true :=
  cover_of_split t117 t210
theorem t220 : cover 72 (IBox.mk 0 2 0 2 0 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b s75 s76) l) (b (b s70 s51) l)) (b l s70)) (b (b (b s77 l) s40) s78))) (by decide +kernel)
theorem t221 : cover 73 (IBox.mk 0 2 0 2 0 2 1 1) = true :=
  cover_of_split t211 t220
theorem t254 : cover 69 (IBox.mk 0 3 0 3 2 3 2 2) = true :=
  coverC_sound (c := (b (b (b (b s79 s28) l) (b s81 (b (b s3 s11) (b s1 s11)))) (b (b (b (b s3 s28) (b s5 s6)) l) (b (b (b s48 s48) (b s16 s48)) (b (b (b (b s23 l) (b s25 (b s23 s12))) (b s49 (b s11 (b s25 s68)))) (b (b s82 (b s25 (b s6 s2))) (b s43 (b (b s4 s83) (b (b s11 (b s22 s84)) (b s11 (b s49 s16))))))))))) (by decide +kernel)
theorem t293 : cover 69 (IBox.mk 0 3 0 3 3 3 2 2) = true :=
  coverC_sound (c := (b (b s85 (b s86 s87)) (b (b (b (b s11 s17) (b s11 (b s22 s16))) l) (b (b s88 s88) (b (b (b s10 s62) (b (b (b s46 s89) l) (b (b s47 (b s25 s51)) (b (b s11 (b s49 s16)) (b s11 (b s49 s16)))))) (b s11 (b (b (b s7 s7) l) (b (b s90 s63) (b (b s11 (b s73 s30)) (b s1 s11)))))))))) (by decide +kernel)
theorem t294 : cover 70 (IBox.mk 0 3 0 3 1 2 2 2) = true :=
  cover_of_split t254 t293
theorem t319 : cover 70 (IBox.mk 0 3 1 3 1 2 2 2) = true :=
  coverC_sound (c := (b (b (b l (b (b s91 s14) l)) (b l (b (b (b s92 s92) (b (b l s82) (b l (b (b s1 (b s13 s52)) l)))) l))) (b (b l (b (b s14 s1) l)) (b l (b (b (b s13 (b l (b (b (b s13 s92) (b s13 s92)) l))) (b s13 (b l (b (b s91 s14) l)))) l))))) (by decide +kernel)
theorem t320 : cover 71 (IBox.mk 0 3 0 2 1 2 2 2) = true :=
  cover_of_split t294 t319
theorem t333 : cover 68 (IBox.mk 1 3 0 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s80 s63) s93) (b (b s94 s80) (b (b s16 s65) s56)))) (by decide +kernel)
theorem t340 : cover 66 (IBox.mk 2 4 0 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b s5 s50) s48) (b s95 (b s5 s32)))) (by decide +kernel)
theorem t367 : cover 65 (IBox.mk 2 4 1 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b s25 (b (b s1 s11) s17)) (b s25 (b s94 s80))) (b (b s11 (b (b (b s1 s84) s20) (b (b s96 s16) s97))) (b s16 (b (b s64 s16) (b s64 (b s84 s25))))))) (by decide +kernel)
theorem t392 : cover 65 (IBox.mk 2 4 1 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b s25 s98) (b s89 (b s17 s24))) (b (b s56 (b s88 s88)) (b (b s83 s16) (b (b s99 s64) s88))))) (by decide +kernel)
theorem t393 : cover 66 (IBox.mk 2 4 1 4 2 3 5 3) = true :=
  cover_of_split t367 t392
theorem t394 : cover 67 (IBox.mk 2 4 0 3 2 3 5 3) = true :=
  cover_of_split t340 t393
theorem t401 : cover 66 (IBox.mk 3 4 0 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b s100 s48) (b s95 s66))) (by decide +kernel)
theorem t430 : cover 65 (IBox.mk 3 4 1 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s4 s5) s101) (b (b s4 s5) (b s57 s94))) (b (b s16 (b (b s64 s16) (b s64 s69))) (b s16 (b (b s64 s4) (b s64 s16)))))) (by decide +kernel)
theorem t459 : cover 65 (IBox.mk 3 4 1 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b s86 (b s17 s26)) (b s86 s102)) (b (b (b s83 s47) (b (b (b s11 s11) s64) s88)) (b (b s83 s47) (b (b (b s11 (b s10 s23)) (b s16 (b s4 s33))) (b s95 (b (b s4 (b s10 s84)) (b s4 (b s49 s103))))))))) (by decide +kernel)
theorem t460 : cover 66 (IBox.mk 3 4 1 4 2 3 5 3) = true :=
  cover_of_split t430 t459
theorem t461 : cover 67 (IBox.mk 3 4 0 3 2 3 5 3) = true :=
  cover_of_split t401 t460
theorem t462 : cover 68 (IBox.mk 1 3 0 3 2 3 5 3) = true :=
  cover_of_split t394 t461
theorem t463 : cover 69 (IBox.mk 1 3 0 3 2 3 2 2) = true :=
  cover_of_split t333 t462
theorem t470 : cover 68 (IBox.mk 1 3 0 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b (b s24 s2) s104) (b s105 s98))) (by decide +kernel)
theorem t477 : cover 66 (IBox.mk 2 4 0 4 3 3 5 3) = true :=
  coverC_sound (c := (b s88 (b s16 (b (b s4 s96) (b s4 s96))))) (by decide +kernel)
theorem t502 : cover 65 (IBox.mk 2 4 1 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b s62 s106) (b (b (b (b s25 s7) s107) (b s88 s88)) (b (b (b s25 s9) s107) (b s88 (b s16 (b s16 (b s23 (b s1 s14))))))))) (by decide +kernel)
theorem t519 : cover 65 (IBox.mk 2 4 1 4 7 4 5 3) = true :=
  coverC_sound (c := (b s16 (b (b (b s90 s63) (b (b s16 s109) s80)) (b (b s90 s63) (b (b s16 (b (b s22 s46) s55)) s94))))) (by decide +kernel)
theorem t520 : cover 66 (IBox.mk 2 4 1 4 3 3 5 3) = true :=
  cover_of_split t502 t519
theorem t521 : cover 67 (IBox.mk 2 4 0 3 3 3 5 3) = true :=
  cover_of_split t477 t520
theorem t528 : cover 66 (IBox.mk 3 4 0 4 3 3 5 3) = true :=
  coverC_sound (c := (b s88 (b s16 (b (b s4 s96) (b s4 s96))))) (by decide +kernel)
theorem t571 : cover 65 (IBox.mk 3 4 1 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b (b s22 s46) (b s22 s86)) (b (b (b (b s25 s9) s107) (b (b s16 (b s110 (b s4 (b s23 s50)))) (b s16 (b (b s23 (b s21 s12)) (b s23 (b s12 s17)))))) (b (b s107 s107) (b (b s16 (b (b s4 (b s32 s63)) (b s4 (b s90 (b s1 s32))))) (b s16 (b (b s25 s18) (b s25 s18)))))))) (by decide +kernel)
theorem t592 : cover 65 (IBox.mk 3 4 1 4 7 4 5 3) = true :=
  coverC_sound (c := (b s16 (b (b (b s90 s63) (b (b s16 (b (b s46 s25) (b s46 s89))) s56)) (b (b s90 s63) (b (b s16 (b (b s46 s86) (b s46 s86))) s56))))) (by decide +kernel)
theorem t593 : cover 66 (IBox.mk 3 4 1 4 3 3 5 3) = true :=
  cover_of_split t571 t592
theorem t594 : cover 67 (IBox.mk 3 4 0 3 3 3 5 3) = true :=
  cover_of_split t528 t593
theorem t595 : cover 68 (IBox.mk 1 3 0 3 3 3 5 3) = true :=
  cover_of_split t521 t594
theorem t596 : cover 69 (IBox.mk 1 3 0 3 3 3 2 2) = true :=
  cover_of_split t470 t595
theorem t597 : cover 70 (IBox.mk 1 3 0 3 1 2 2 2) = true :=
  cover_of_split t463 t596
theorem t610 : cover 68 (IBox.mk 1 3 1 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s111 s80) (b s91 s14)) (b (b s64 s94) s93))) (by decide +kernel)
theorem t653 : cover 66 (IBox.mk 2 4 2 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s10 s6) s4) (b (b s91 s17) (b s10 s12))) (b (b s33 s4) (b (b s22 (b s57 s11)) (b s1 (b s52 l))))) (b (b (b s87 s25) (b s98 (b s12 s3))) (b (b (b (b s11 (b s22 s84)) s88) (b s70 (b s13 s92))) (b (b (b s45 s97) s88) (b (b s16 s11) s112)))))) (by decide +kernel)
theorem t658 : cover 66 (IBox.mk 2 4 3 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b l (b s23 l)) s92) (b (b l (b s113 l)) (b l (b (b s70 s51) l))))) (by decide +kernel)
theorem t659 : cover 67 (IBox.mk 2 4 1 3 2 3 5 3) = true :=
  cover_of_split t653 t658
theorem t692 : cover 65 (IBox.mk 3 4 2 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s94 s80) (b (b s1 s11) s80)) (b (b s111 s80) (b s114 s80))) (b (b (b (b s57 l) (b s64 s16)) (b (b s52 l) (b (b s84 s16) l))) (b (b s115 (b s64 s30)) (b s72 s115))))) (by decide +kernel)
theorem t725 : cover 65 (IBox.mk 3 4 2 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s17 s12) s98) (b s18 (b s17 s12))) (b (b (b (b (b s30 s116) s97) s88) (b (b s117 s30) (b s16 (b s83 s46)))) (b (b (b s64 (b s83 s46)) (b s45 s64)) (b (b s118 s30) s119))))) (by decide +kernel)
theorem t726 : cover 66 (IBox.mk 3 4 2 4 2 3 5 3) = true :=
  cover_of_split t692 t725
theorem t761 : cover 66 (IBox.mk 3 4 3 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s91 s17) (b s1 s14)) (b (b s94 s80) (b (b s1 s50) s17))) (b (b (b s1 (b (b s22 s46) l)) s2) (b s120 s78))) (b (b (b s104 s113) (b (b s17 s21) s104)) (b (b s122 (b s70 s70)) (b (b s42 s121) s123))))) (by decide +kernel)
theorem t762 : cover 67 (IBox.mk 3 4 1 3 2 3 5 3) = true :=
  cover_of_split t726 t761
theorem t763 : cover 68 (IBox.mk 1 3 1 3 2 3 5 3) = true :=
  cover_of_split t659 t762
theorem t764 : cover 69 (IBox.mk 1 3 1 3 2 3 2 2) = true :=
  cover_of_split t610 t763
theorem t769 : cover 68 (IBox.mk 1 3 1 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s124 (b s14 s1)) (b s104 s124))) (by decide +kernel)
theorem t796 : cover 65 (IBox.mk 2 4 2 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b s35 s36) (b (b (b s88 s88) (b (b s13 s92) (b s13 s92))) (b (b s88 s88) (b s88 s88))))) (by decide +kernel)
theorem t813 : cover 65 (IBox.mk 2 4 2 4 7 4 5 3) = true :=
  coverC_sound (c := (b s16 (b (b (b (b s11 s117) s80) (b s91 s14)) (b (b (b s16 (b s30 s116)) s80) (b (b s11 s117) s80))))) (by decide +kernel)
theorem t814 : cover 66 (IBox.mk 2 4 2 4 3 3 5 3) = true :=
  cover_of_split t796 t813
theorem t821 : cover 66 (IBox.mk 2 4 3 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b s13 (b l (b (b (b s13 s52) (b s13 s92)) l))) (b s13 (b l (b (b s91 s14) l))))) (by decide +kernel)
theorem t822 : cover 67 (IBox.mk 2 4 1 3 3 3 5 3) = true :=
  cover_of_split t814 t821
theorem t865 : cover 65 (IBox.mk 3 4 2 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b s125 s55) (b (b (b s88 (b s16 (b s16 (b (b s1 s14) s4)))) (b s88 s88)) (b (b (b s16 (b s16 (b (b s10 s91) s20))) (b s16 (b (b (b s14 s17) (b s1 s126)) (b s18 (b s126 s17))))) (b s88 (b s16 (b s16 s128))))))) (by decide +kernel)
theorem t890 : cover 65 (IBox.mk 3 4 2 4 7 4 5 3) = true :=
  coverC_sound (c := (b s16 (b (b (b (b s16 (b s60 s55)) s80) (b s129 s80)) (b (b (b s16 (b (b s89 s46) (b s86 s89))) s56) (b (b s16 (b s125 s55)) s80))))) (by decide +kernel)
theorem t891 : cover 66 (IBox.mk 3 4 2 4 3 3 5 3) = true :=
  cover_of_split t865 t890
theorem t926 : cover 66 (IBox.mk 3 4 3 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b s35 s36) (b (b (b s119 s88) (b s51 (b s13 s52))) (b (b s119 s88) (b s121 (b s16 s60))))) (b s16 (b (b (b (b s11 s117) s80) (b s91 s14)) (b (b s129 s80) (b (b s11 s130) s80)))))) (by decide +kernel)
theorem t927 : cover 67 (IBox.mk 3 4 1 3 3 3 5 3) = true :=
  cover_of_split t891 t926
theorem t928 : cover 68 (IBox.mk 1 3 1 3 3 3 5 3) = true :=
  cover_of_split t822 t927
theorem t929 : cover 69 (IBox.mk 1 3 1 3 3 3 2 2) = true :=
  cover_of_split t769 t928
theorem t930 : cover 70 (IBox.mk 1 3 1 3 1 2 2 2) = true :=
  cover_of_split t764 t929
theorem t931 : cover 71 (IBox.mk 1 3 0 2 1 2 2 2) = true :=
  cover_of_split t597 t930
theorem t932 : cover 72 (IBox.mk 0 2 0 2 1 2 2 2) = true :=
  cover_of_split t320 t931
theorem t975 : cover 70 (IBox.mk 0 3 0 3 1 2 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b s22 (b s28 l)) l) (b (b s85 (b (b s5 s3) l)) (b s43 (b (b s75 (b s30 (b l s43))) l)))) l) (b (b (b (b (b s6 l) s131) l) (b (b (b s48 l) (b s64 s10)) (b (b (b s76 (b (b s49 (b s7 l)) (b (b (b s22 s25) l) (b (b s49 s16) l)))) l) (b (b (b (b s25 (b s6 s2)) l) (b (b (b s48 s10) (b s48 s25)) (b (b (b s49 s16) l) (b (b s49 (b s20 s4)) s30)))) l)))) l))) (by decide +kernel)
theorem t986 : cover 70 (IBox.mk 0 3 1 3 1 2 3 2) = true :=
  coverC_sound (c := (b (b (b l (b (b s70 s70) l)) l) (b (b l (b (b (b (b l (b (b s70 (b s52 l)) l)) l) (b (b l (b (b (b s92 l) (b s92 l)) l)) l)) l)) l))) (by decide +kernel)
theorem t987 : cover 71 (IBox.mk 0 3 0 2 1 2 3 2) = true :=
  cover_of_split t975 t986
theorem t1006 : cover 69 (IBox.mk 1 3 0 3 2 3 3 2) = true :=
  coverC_sound (c := (b (b (b (b s82 (b s89 l)) (b s40 (b (b (b s30 s132) (b s13 s78)) l))) (b s133 (b s40 (b (b (b s13 s135) (b s13 s74)) l)))) l)) (by decide +kernel)
theorem t1009 : cover 66 (IBox.mk 2 4 0 4 3 3 6 3) = true :=
  coverC_sound (c := (b (b s48 l) (b s64 s1))) (by decide +kernel)
theorem t1022 : cover 65 (IBox.mk 2 4 1 4 6 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b s49 (b s9 l)) (b s72 s115)) (b (b s49 (b s48 l)) (b s72 (b (b s16 (b s4 s33)) l)))) l)) (by decide +kernel)
theorem t1061 : cover 65 (IBox.mk 2 4 1 4 7 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s48 s1) (b s48 s46)) (b (b (b s16 (b s50 s4)) l) (b (b (b s11 s33) (b (b s4 s83) (b s136 (b s30 s20)))) s30))) (b (b (b s48 l) (b s48 s4)) (b (b (b (b s30 (b s10 s75)) (b s30 (b s75 s43))) l) (b (b (b (b s4 s84) (b s43 (b s16 s11))) (b s56 s137)) s10)))) l)) (by decide +kernel)
theorem t1062 : cover 66 (IBox.mk 2 4 1 4 3 3 6 3) = true :=
  cover_of_split t1022 t1061
theorem t1063 : cover 67 (IBox.mk 2 4 0 3 3 3 6 3) = true :=
  cover_of_split t1009 t1062
theorem t1066 : cover 66 (IBox.mk 3 4 0 4 3 3 6 3) = true :=
  coverC_sound (c := (b (b s66 l) s115)) (by decide +kernel)
theorem t1087 : cover 65 (IBox.mk 3 4 1 4 6 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b s49 (b s9 l)) (b s40 (b (b (b s20 (b s10 s76)) (b s20 s138)) l))) (b (b s49 (b s89 l)) (b s40 (b (b (b s20 s132) (b s13 s92)) l)))) l)) (by decide +kernel)
theorem t1114 : cover 63 (IBox.mk 6 5 1 4 7 4 12 4) = true :=
  coverC_sound (c := (b (b (b s48 l) (b s48 s1)) (b (b (b (b s30 s123) (b s30 s123)) l) (b (b (b (b s83 s103) s122) (b (b s49 s47) s122)) l)))) (by decide +kernel)
theorem t1137 : cover 63 (IBox.mk 7 5 1 4 7 4 12 4) = true :=
  coverC_sound (c := (b (b (b s48 l) (b s48 s1)) (b (b (b (b s30 s123) (b s62 s123)) l) (b (b (b (b s49 (b s25 s10)) (b s40 (b s16 s10))) (b (b s49 s139) (b s40 s140))) l)))) (by decide +kernel)
theorem t1138 : cover 64 (IBox.mk 3 4 1 4 7 4 12 4) = true :=
  cover_of_split t1114 t1137
theorem t1139 : cover 64 (IBox.mk 3 4 1 4 7 4 13 4) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t1140 : cover 65 (IBox.mk 3 4 1 4 7 4 6 3) = true :=
  cover_of_split t1138 t1139
theorem t1141 : cover 66 (IBox.mk 3 4 1 4 3 3 6 3) = true :=
  cover_of_split t1087 t1140
theorem t1142 : cover 67 (IBox.mk 3 4 0 3 3 3 6 3) = true :=
  cover_of_split t1066 t1141
theorem t1143 : cover 68 (IBox.mk 1 3 0 3 3 3 6 3) = true :=
  cover_of_split t1063 t1142
theorem t1144 : cover 68 (IBox.mk 1 3 0 3 3 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t1145 : cover 69 (IBox.mk 1 3 0 3 3 3 3 2) = true :=
  cover_of_split t1143 t1144
theorem t1146 : cover 70 (IBox.mk 1 3 0 3 1 2 3 2) = true :=
  cover_of_split t1006 t1145
theorem t1151 : cover 69 (IBox.mk 1 3 1 3 2 3 3 2) = true :=
  coverC_sound (c := (b (b (b s141 s1) (b s142 s1)) l)) (by decide +kernel)
theorem t1184 : cover 67 (IBox.mk 2 4 1 3 3 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s120 (b l s70)) (b s120 s135)) l) (b (b (b (b s115 s115) (b s70 (b s92 l))) (b (b (b s143 l) (b (b (b (b s1 s70) s4) (b (b (b s50 l) s40) (b s1 s43))) l)) (b s40 (b (b s84 (b s33 s2)) l)))) l)) (b s70 (b (b l (b (b s1 s70) l)) l)))) (by decide +kernel)
theorem t1191 : cover 65 (IBox.mk 3 4 2 4 6 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b s76 s144) s13) (b s141 s2)) l)) (by decide +kernel)
theorem t1216 : cover 63 (IBox.mk 6 5 2 4 7 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b s1 s43) s13) s145) l) (b (b (b s123 (b s43 s40)) s146) l)) (b s40 (b (b (b s142 s2) (b s142 s1)) l)))) (by decide +kernel)
theorem t1241 : cover 63 (IBox.mk 7 5 2 4 7 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b (b s141 s135) (b s141 s13)) l) (b (b s146 s146) l)) (b s147 (b (b (b (b s1 s76) s1) s148) l)))) (by decide +kernel)
theorem t1242 : cover 64 (IBox.mk 3 4 2 4 7 4 12 4) = true :=
  cover_of_split t1216 t1241
theorem t1243 : cover 64 (IBox.mk 3 4 2 4 7 4 13 4) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t1244 : cover 65 (IBox.mk 3 4 2 4 7 4 6 3) = true :=
  cover_of_split t1242 t1243
theorem t1245 : cover 66 (IBox.mk 3 4 2 4 3 3 6 3) = true :=
  cover_of_split t1191 t1244
theorem t1250 : cover 66 (IBox.mk 3 4 3 4 3 3 6 3) = true :=
  coverC_sound (c := (b s76 s150)) (by decide +kernel)
theorem t1251 : cover 67 (IBox.mk 3 4 1 3 3 3 6 3) = true :=
  cover_of_split t1245 t1250
theorem t1252 : cover 68 (IBox.mk 1 3 1 3 3 3 6 3) = true :=
  cover_of_split t1184 t1251
theorem t1253 : cover 68 (IBox.mk 1 3 1 3 3 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t1254 : cover 69 (IBox.mk 1 3 1 3 3 3 3 2) = true :=
  cover_of_split t1252 t1253
theorem t1255 : cover 70 (IBox.mk 1 3 1 3 1 2 3 2) = true :=
  cover_of_split t1151 t1254
theorem t1256 : cover 71 (IBox.mk 1 3 0 2 1 2 3 2) = true :=
  cover_of_split t1146 t1255
theorem t1257 : cover 72 (IBox.mk 0 2 0 2 1 2 3 2) = true :=
  cover_of_split t987 t1256
theorem t1258 : cover 73 (IBox.mk 0 2 0 2 1 2 1 1) = true :=
  cover_of_split t932 t1257
theorem t1259 : cover 74 (IBox.mk 0 2 0 2 0 1 1 1) = true :=
  cover_of_split t221 t1258
theorem t1288 : cover 74 (IBox.mk 0 2 1 2 0 1 1 1) = true :=
  coverC_sound (c := (b (b s52 l) (b (b l (b (b (b (b l (b (b s51 s14) l)) (b l (b (b (b (b l (b (b s10 s14) l)) s13) (b (b l (b s113 l)) (b l (b (b s70 s70) l)))) l))) (b (b l (b (b s14 s1) l)) (b l (b (b (b s13 (b l (b (b s70 s136) l))) (b s13 (b l (b (b s91 s14) l)))) l)))) l)) (b l (b (b s70 (b (b l (b (b l s70) l)) l)) l))))) (by decide +kernel)
theorem t1289 : cover 75 (IBox.mk 0 2 0 1 0 1 1 1) = true :=
  cover_of_split t1259 t1288
theorem t1290 : cover 69 (IBox.mk 2 3 0 3 0 3 2 2) = true :=
  coverC_sound (c := s41) (by decide +kernel)
theorem t1309 : cover 68 (IBox.mk 2 3 0 3 1 3 4 3) = true :=
  coverC_sound (c := (b (b (b s4 s57) (b l (b s16 (b (b s10 s86) (b s4 (b s5 s3)))))) (b (b l s57) (b l (b s16 (b (b s46 (b s50 s24)) (b s46 (b s1 s26)))))))) (by decide +kernel)
theorem t1356 : cover 68 (IBox.mk 2 3 0 3 1 3 5 3) = true :=
  coverC_sound (c := (b (b (b s10 (b (b s5 s3) s25)) (b l (b (b (b s16 (b s41 (b s16 s100))) (b s16 (b (b s30 s73) (b s16 (b s50 s151))))) (b (b s20 (b s73 (b s69 l))) (b s13 (b l (b (b s23 s91) l))))))) (b (b l (b s9 s25)) (b l (b (b (b s16 (b s152 (b s16 (b s63 s59)))) (b s153 (b l (b s16 (b s59 s59))))) (b (b s13 (b l (b (b s91 s91) l))) (b s13 (b l (b s103 l))))))))) (by decide +kernel)
theorem t1357 : cover 69 (IBox.mk 2 3 0 3 1 3 2 2) = true :=
  cover_of_split t1309 t1356
theorem t1358 : cover 70 (IBox.mk 2 3 0 3 0 2 2 2) = true :=
  cover_of_split t1290 t1357
theorem t1359 : cover 69 (IBox.mk 2 3 1 3 0 3 2 2) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t1376 : cover 68 (IBox.mk 2 3 1 3 1 3 4 3) = true :=
  coverC_sound (c := (b (b (b l (b s16 (b s9 s9))) (b l (b s30 s36))) (b (b l (b s16 (b (b s27 s28) (b s29 (b l s12))))) (b l s41)))) (by decide +kernel)
theorem t1423 : cover 68 (IBox.mk 2 3 1 3 1 3 5 3) = true :=
  coverC_sound (c := (b (b (b l (b (b (b (b l (b s16 (b s44 s84))) s67) (b (b l s112) (b l (b s16 (b s46 s25))))) (b (b (b l s72) s78) (b (b l s144) s13)))) s78) (b (b l (b (b (b (b l s112) (b l (b s16 s125))) (b (b l (b s16 (b (b (b s1 s14) s2) (b s154 s2)))) (b l (b s16 s36)))) (b (b s132 s2) s155))) s2))) (by decide +kernel)
theorem t1424 : cover 69 (IBox.mk 2 3 1 3 1 3 2 2) = true :=
  cover_of_split t1376 t1423
theorem t1425 : cover 70 (IBox.mk 2 3 1 3 0 2 2 2) = true :=
  cover_of_split t1359 t1424
theorem t1426 : cover 71 (IBox.mk 2 3 0 2 0 2 2 2) = true :=
  cover_of_split t1358 t1425
theorem t1427 : cover 69 (IBox.mk 3 3 0 3 0 3 2 2) = true :=
  coverC_sound (c := s41) (by decide +kernel)
theorem t1446 : cover 68 (IBox.mk 3 3 0 3 1 3 4 3) = true :=
  coverC_sound (c := (b (b (b l s57) (b l (b s16 (b (b s2 (b l s63)) (b s3 (b l s63)))))) (b (b l s57) (b l (b s110 (b (b s3 (b l s63)) (b s3 (b l (b s1 s32))))))))) (by decide +kernel)
theorem t1495 : cover 68 (IBox.mk 3 3 0 3 1 3 5 3) = true :=
  coverC_sound (c := (b (b (b l (b s9 s46)) (b l (b (b (b s156 (b l (b s16 (b (b s4 s84) (b s4 s84))))) (b s156 (b l (b s16 (b (b s2 (b s4 s5)) (b s2 (b s10 s50))))))) (b (b s1 (b l s85)) (b s1 (b l s85)))))) (b (b l (b (b s3 s23) s1)) (b l (b (b (b s156 (b l (b s16 (b (b s2 (b s10 s20)) (b s2 s11))))) (b s156 (b l (b (b s20 s4) (b s157 s157))))) (b (b s1 (b l s82)) s91)))))) (by decide +kernel)
theorem t1496 : cover 69 (IBox.mk 3 3 0 3 1 3 2 2) = true :=
  cover_of_split t1446 t1495
theorem t1497 : cover 70 (IBox.mk 3 3 0 3 0 2 2 2) = true :=
  cover_of_split t1427 t1496
theorem t1498 : cover 69 (IBox.mk 3 3 1 3 0 3 2 2) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t1523 : cover 68 (IBox.mk 3 3 1 3 1 3 4 3) = true :=
  coverC_sound (c := (b (b (b l (b s16 (b (b s158 s29) (b s158 (b l s159))))) s74) (b (b l (b s90 (b (b (b l s94) (b l s159)) (b (b l s111) (b l s99))))) s2))) (by decide +kernel)
theorem t1552 : cover 67 (IBox.mk 6 4 1 3 1 3 5 3) = true :=
  coverC_sound (c := (b (b l (b (b (b (b l (b s16 (b (b s29 s2) (b s158 (b l s159))))) (b l (b s30 s36))) (b (b l (b s16 (b (b s158 (b l s159)) (b (b l s56) (b l (b s2 s30)))))) (b l (b s30 (b s70 s70))))) (b s155 s148))) s1)) (by decide +kernel)
theorem t1585 : cover 67 (IBox.mk 7 4 1 3 1 3 5 3) = true :=
  coverC_sound (c := (b (b l (b (b (b (b l (b (b s46 s25) (b (b (b l s57) (b l (b s50 s30))) (b (b l (b s32 s16)) (b l s121))))) (b l (b s62 (b (b s92 l) s22)))) (b (b l (b (b s89 s9) (b (b (b l s160) (b l s140)) (b (b l s160) s132)))) (b l (b s36 s73)))) (b (b s78 l) (b s78 l)))) l)) (by decide +kernel)
theorem t1586 : cover 68 (IBox.mk 3 3 1 3 1 3 5 3) = true :=
  cover_of_split t1552 t1585
theorem t1587 : cover 69 (IBox.mk 3 3 1 3 1 3 2 2) = true :=
  cover_of_split t1523 t1586
theorem t1588 : cover 70 (IBox.mk 3 3 1 3 0 2 2 2) = true :=
  cover_of_split t1498 t1587
theorem t1589 : cover 71 (IBox.mk 3 3 0 2 0 2 2 2) = true :=
  cover_of_split t1497 t1588
theorem t1590 : cover 72 (IBox.mk 1 2 0 2 0 2 2 2) = true :=
  cover_of_split t1426 t1589
theorem t1597 : cover 72 (IBox.mk 1 2 0 2 0 2 3 2) = true :=
  coverC_sound (c := (b s145 (b (b s76 s161) s78))) (by decide +kernel)
theorem t1598 : cover 73 (IBox.mk 1 2 0 2 0 2 1 1) = true :=
  cover_of_split t1590 t1597
theorem t1615 : cover 68 (IBox.mk 2 3 0 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b s101 (b (b s16 (b s20 s33)) s57)) (b (b s61 s80) (b (b s16 (b s58 s63)) (b s32 s16))))) (by decide +kernel)
theorem t1622 : cover 66 (IBox.mk 4 4 0 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b s100 s48) (b s100 (b s32 s50)))) (by decide +kernel)
theorem t1657 : cover 65 (IBox.mk 4 4 1 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s4 s5) (b (b s32 s16) s61)) (b (b s4 s50) (b (b s16 s95) s57))) (b (b s11 (b (b s64 s4) (b (b s110 (b s4 (b s23 s5))) s16))) (b s106 (b (b (b (b s4 s11) (b s4 s162)) s1) (b (b (b s4 (b s50 s151)) (b s4 (b s50 s63))) s16)))))) (by decide +kernel)
theorem t1664 : cover 64 (IBox.mk 4 4 1 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b s105 s102) (b s105 s102))) (by decide +kernel)
theorem t1695 : cover 64 (IBox.mk 4 4 1 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 s47) (b (b (b (b s4 s86) (b s4 (b s24 s3))) (b (b s4 (b s22 s49)) (b s2 s163))) (b (b s20 s58) (b (b s4 (b s85 (b s25 s10))) (b s4 s164))))) (b (b s16 s47) (b (b (b (b s4 s165) (b s4 s166)) (b (b s2 s133) (b s2 s167))) (b (b s58 s63) (b (b s4 s164) (b s4 s164))))))) (by decide +kernel)
theorem t1696 : cover 65 (IBox.mk 4 4 1 4 5 4 5 3) = true :=
  cover_of_split t1664 t1695
theorem t1697 : cover 66 (IBox.mk 4 4 1 4 2 3 5 3) = true :=
  cover_of_split t1657 t1696
theorem t1698 : cover 67 (IBox.mk 4 4 0 3 2 3 5 3) = true :=
  cover_of_split t1622 t1697
theorem t1705 : cover 66 (IBox.mk 5 4 0 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b s100 s48) (b s100 s100))) (by decide +kernel)
theorem t1748 : cover 65 (IBox.mk 5 4 1 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s23 s50) (b (b s16 s168) s57)) (b s100 (b (b s16 (b s58 s63)) (b s25 s65)))) (b (b (b s10 s83) (b (b (b (b s4 s162) (b s2 s162)) l) (b (b (b s4 (b s32 s63)) (b s4 (b s16 s63))) s25))) (b s162 (b (b (b (b s2 s162) (b s2 (b s49 s49))) l) (b (b (b s4 (b (b s23 s1) s63)) (b s4 (b s139 s63))) s25)))))) (by decide +kernel)
theorem t1759 : cover 64 (IBox.mk 5 4 1 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b s165 s101) (b s165 s101))) (by decide +kernel)
theorem t1788 : cover 64 (IBox.mk 5 4 1 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 s47) (b (b (b (b s4 s166) (b s4 s169)) (b (b s1 (b s1 s85)) s170)) (b (b s63 s59) (b (b s4 s164) (b s4 s164))))) (b (b s16 s47) (b (b (b (b s4 s169) (b s4 s169)) (b s91 s91)) (b (b (b s10 s86) (b s10 s86)) (b (b s4 s164) (b s4 (b s85 (b s32 l))))))))) (by decide +kernel)
theorem t1789 : cover 65 (IBox.mk 5 4 1 4 5 4 5 3) = true :=
  cover_of_split t1759 t1788
theorem t1790 : cover 66 (IBox.mk 5 4 1 4 2 3 5 3) = true :=
  cover_of_split t1748 t1789
theorem t1791 : cover 67 (IBox.mk 5 4 0 3 2 3 5 3) = true :=
  cover_of_split t1705 t1790
theorem t1792 : cover 68 (IBox.mk 2 3 0 3 2 3 5 3) = true :=
  cover_of_split t1698 t1791
theorem t1793 : cover 69 (IBox.mk 2 3 0 3 2 3 2 2) = true :=
  cover_of_split t1615 t1792
theorem t1800 : cover 68 (IBox.mk 2 3 0 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s105 (b s80 s24)) (b s105 s81))) (by decide +kernel)
theorem t1807 : cover 66 (IBox.mk 4 4 0 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b s65 (b s1 s20))) (b s16 (b (b s4 s84) (b s1 s84))))) (by decide +kernel)
theorem t1810 : cover 64 (IBox.mk 4 4 1 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b s22 s86) (b s46 s105))) (by decide +kernel)
theorem t1837 : cover 63 (IBox.mk 8 5 1 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b s107 s107) (b (b s16 (b (b s4 (b (b s23 s25) s80)) (b s4 (b s69 s94)))) (b s16 (b (b s25 s18) (b s25 s102)))))) (by decide +kernel)
theorem t1864 : cover 63 (IBox.mk 9 5 1 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b s107 s107) (b (b s16 (b (b s23 (b s69 s56)) (b s23 (b s171 s56)))) (b s16 (b (b s25 s102) (b s25 s102)))))) (by decide +kernel)
theorem t1865 : cover 64 (IBox.mk 4 4 1 4 6 4 11 4) = true :=
  cover_of_split t1837 t1864
theorem t1866 : cover 65 (IBox.mk 4 4 1 4 6 4 5 3) = true :=
  cover_of_split t1810 t1865
theorem t1891 : cover 65 (IBox.mk 4 4 1 4 7 4 5 3) = true :=
  coverC_sound (c := (b s16 (b (b (b s69 (b s1 s32)) (b (b s16 (b (b s46 s105) (b s46 s105))) (b s23 s95))) (b (b s69 s80) (b (b s16 (b (b s46 s105) (b s46 s105))) (b s25 (b s20 s33))))))) (by decide +kernel)
theorem t1892 : cover 66 (IBox.mk 4 4 1 4 3 3 5 3) = true :=
  cover_of_split t1866 t1891
theorem t1893 : cover 67 (IBox.mk 4 4 0 3 3 3 5 3) = true :=
  cover_of_split t1807 t1892
theorem t1900 : cover 66 (IBox.mk 5 4 0 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b (b s1 s20) (b s1 s20))) (b s16 (b (b s1 s84) (b s1 s84))))) (by decide +kernel)
theorem t1903 : cover 64 (IBox.mk 5 4 1 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b s46 s105) (b s46 s105))) (by decide +kernel)
theorem t1930 : cover 63 (IBox.mk 10 5 1 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b s107 s107) (b (b s65 (b (b s11 (b s47 s56)) (b s11 (b s140 s69)))) (b s16 (b (b s25 s102) (b s25 s102)))))) (by decide +kernel)
theorem t1955 : cover 63 (IBox.mk 11 5 1 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b s107 s107) (b (b s95 (b (b s30 (b s140 s171)) (b s30 (b s40 s47)))) (b s16 (b (b s25 s102) (b s172 s102)))))) (by decide +kernel)
theorem t1956 : cover 64 (IBox.mk 5 4 1 4 6 4 11 4) = true :=
  cover_of_split t1930 t1955
theorem t1957 : cover 65 (IBox.mk 5 4 1 4 6 4 5 3) = true :=
  cover_of_split t1903 t1956
theorem t1982 : cover 65 (IBox.mk 5 4 1 4 7 4 5 3) = true :=
  coverC_sound (c := (b s65 (b (b (b s69 s80) (b (b s16 (b (b s46 (b s26 s3)) (b s46 s165))) (b s25 s34))) (b (b (b s25 s51) s80) (b (b s16 (b (b s25 s165) (b s25 s98))) (b s25 s34)))))) (by decide +kernel)
theorem t1983 : cover 66 (IBox.mk 5 4 1 4 3 3 5 3) = true :=
  cover_of_split t1957 t1982
theorem t1984 : cover 67 (IBox.mk 5 4 0 3 3 3 5 3) = true :=
  cover_of_split t1900 t1983
theorem t1985 : cover 68 (IBox.mk 2 3 0 3 3 3 5 3) = true :=
  cover_of_split t1893 t1984
theorem t1986 : cover 69 (IBox.mk 2 3 0 3 3 3 2 2) = true :=
  cover_of_split t1800 t1985
theorem t1987 : cover 70 (IBox.mk 2 3 0 3 1 2 2 2) = true :=
  cover_of_split t1793 t1986
theorem t2006 : cover 68 (IBox.mk 2 3 1 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b s129 (b s50 s16)) (b s71 s56)) (b (b (b s16 (b s125 s55)) s64) (b (b s16 (b s30 s36)) s111)))) (by decide +kernel)
theorem t2041 : cover 65 (IBox.mk 4 4 2 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s64 s56) s93) (b (b s173 s111) (b s64 s114))) (b (b (b s115 (b s64 s30)) (b s72 s115)) (b (b (b s143 l) (b (b s16 (b s151 s4)) s30)) (b s144 (b s143 l)))))) (by decide +kernel)
theorem t2048 : cover 64 (IBox.mk 4 4 2 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b s102 s18) s174)) (by decide +kernel)
theorem t2063 : cover 63 (IBox.mk 8 5 2 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s16 s103) s55) (b s109 (b (b s33 s4) (b (b s70 s43) s33)))) (b (b s64 s30) (b s45 s55)))) (by decide +kernel)
theorem t2088 : cover 63 (IBox.mk 9 5 2 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s172 s4) (b (b s31 s12) s7)) (b (b (b l s70) s1) s148)) (b (b s125 s55) (b (b (b s43 s40) (b s22 s40)) (b s123 s142)))) (b (b s64 s30) (b s109 s175)))) (by decide +kernel)
theorem t2089 : cover 64 (IBox.mk 4 4 2 4 5 4 11 4) = true :=
  cover_of_split t2063 t2088
theorem t2090 : cover 65 (IBox.mk 4 4 2 4 5 4 5 3) = true :=
  cover_of_split t2048 t2089
theorem t2091 : cover 66 (IBox.mk 4 4 2 4 2 3 5 3) = true :=
  cover_of_split t2041 t2090
theorem t2112 : cover 65 (IBox.mk 4 4 3 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s50 s16) s80) s101) (b (b s64 s94) (b s111 s80))) (b (b s120 s78) (b (b s10 s144) s13)))) (by decide +kernel)
theorem t2131 : cover 65 (IBox.mk 4 4 3 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b s18 (b s17 s21)) (b s102 s18)) (b (b (b (b s118 l) s121) s123) (b (b (b s143 l) (b s176 s10)) (b s144 s40))))) (by decide +kernel)
theorem t2132 : cover 66 (IBox.mk 4 4 3 4 2 3 5 3) = true :=
  cover_of_split t2112 t2131
theorem t2133 : cover 67 (IBox.mk 4 4 1 3 2 3 5 3) = true :=
  cover_of_split t2091 t2132
theorem t2156 : cover 64 (IBox.mk 5 4 2 4 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b (b s16 (b s116 s60)) s64) (b s129 s64)) (b (b (b s16 (b s47 (b (b s21 s2) s89))) s173) (b s88 s64)))) (by decide +kernel)
theorem t2203 : cover 64 (IBox.mk 5 4 2 4 4 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b s20 s2) (b (b s10 s76) s2)) l) (b (b (b (b s46 s159) s4) (b (b s76 s80) s20)) s30)) (b s40 (b (b s84 (b s20 s2)) l))) (b (b (b (b (b (b s76 s43) s2) s145) l) (b (b (b (b s40 s56) (b s43 s22)) (b (b s40 s111) (b s40 s75))) s73)) (b s40 (b (b (b s108 s13) (b (b s76 s22) s13)) l))))) (by decide +kernel)
theorem t2204 : cover 65 (IBox.mk 5 4 2 4 4 4 5 3) = true :=
  cover_of_split t2156 t2203
theorem t2213 : cover 64 (IBox.mk 5 4 2 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b s177 s102) (b (b s114 s80) s177))) (by decide +kernel)
theorem t2244 : cover 63 (IBox.mk 10 5 2 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s18 (b s14 s12)) (b s102 s18)) s175) (b (b (b s89 s46) (b s86 s89)) (b (b s123 s138) (b s123 s132)))) (b (b (b (b s79 s4) (b (b s1 s17) s4)) s73) (b (b s125 s55) s16)))) (by decide +kernel)
theorem t2279 : cover 63 (IBox.mk 11 5 2 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s174 (b s102 s178)) s16) (b (b (b s87 (b s21 s2)) s179) (b (b s123 s78) s145))) (b (b (b (b (b s1 s180) s4) (b s154 s4)) s1) (b (b (b s89 s46) (b (b s21 s2) s86)) s16)))) (by decide +kernel)
theorem t2280 : cover 64 (IBox.mk 5 4 2 4 5 4 11 4) = true :=
  cover_of_split t2244 t2279
theorem t2281 : cover 65 (IBox.mk 5 4 2 4 5 4 5 3) = true :=
  cover_of_split t2213 t2280
theorem t2282 : cover 66 (IBox.mk 5 4 2 4 2 3 5 3) = true :=
  cover_of_split t2204 t2281
theorem t2303 : cover 65 (IBox.mk 5 4 3 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s71 s114) (b s64 s56)) (b (b (b s16 (b s30 s116)) s64) (b s64 s111))) (b (b s138 s2) s155))) (by decide +kernel)
theorem t2324 : cover 65 (IBox.mk 5 4 3 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b s174 s174) (b (b (b s181 s42) (b s40 s182)) (b (b s181 (b s118 l)) (b s40 (b (b s44 s83) l)))))) (by decide +kernel)
theorem t2325 : cover 66 (IBox.mk 5 4 3 4 2 3 5 3) = true :=
  cover_of_split t2303 t2324
theorem t2326 : cover 67 (IBox.mk 5 4 1 3 2 3 5 3) = true :=
  cover_of_split t2282 t2325
theorem t2327 : cover 68 (IBox.mk 2 3 1 3 2 3 5 3) = true :=
  cover_of_split t2133 t2326
theorem t2328 : cover 69 (IBox.mk 2 3 1 3 2 3 2 2) = true :=
  cover_of_split t2006 t2327
theorem t2335 : cover 68 (IBox.mk 2 3 1 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s98 s104) (b s183 s98))) (by decide +kernel)
theorem t2338 : cover 64 (IBox.mk 4 4 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b s86 s46) (b (b s126 s2) s86))) (by decide +kernel)
theorem t2371 : cover 63 (IBox.mk 8 5 2 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b s99 s80) s108) (b (b s140 s80) (b s75 s10)))) (b s16 (b s19 (b s18 (b s180 s17))))) (b (b s16 (b (b s20 s4) (b s108 s20))) (b s16 (b s128 s128))))) (by decide +kernel)
theorem t2402 : cover 63 (IBox.mk 9 5 2 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b s40 s94) s53) (b (b s40 (b s4 s116)) (b s40 s22)))) (b s16 (b (b s102 s184) (b s102 s178)))) (b (b s16 (b (b (b s75 s10) s20) (b s53 s13))) (b s16 (b s128 s128))))) (by decide +kernel)
theorem t2403 : cover 64 (IBox.mk 4 4 2 4 6 4 11 4) = true :=
  cover_of_split t2371 t2402
theorem t2404 : cover 65 (IBox.mk 4 4 2 4 6 4 5 3) = true :=
  cover_of_split t2338 t2403
theorem t2441 : cover 65 (IBox.mk 4 4 2 4 7 4 5 3) = true :=
  coverC_sound (c := (b s16 (b (b (b (b s16 (b (b (b s21 s2) s86) (b s87 s86))) (b s4 s45)) (b (b s16 (b s171 (b s86 s46))) s94)) (b (b (b s16 (b (b s124 s87) s179)) (b s20 s117)) (b (b s16 (b (b s86 s25) (b s87 s23))) s56))))) (by decide +kernel)
theorem t2442 : cover 66 (IBox.mk 4 4 2 4 3 3 5 3) = true :=
  cover_of_split t2404 t2441
theorem t2463 : cover 65 (IBox.mk 4 4 3 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b s125 (b s8 s46)) (b (b (b s119 s112) (b s140 s64)) (b (b s64 s112) s137)))) (by decide +kernel)
theorem t2484 : cover 65 (IBox.mk 4 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b s16 (b (b (b (b s16 s185) s80) (b s186 s80)) (b (b s88 s80) (b (b s16 (b s44 s83)) s80))))) (by decide +kernel)
theorem t2485 : cover 66 (IBox.mk 4 4 3 4 3 3 5 3) = true :=
  cover_of_split t2463 t2484
theorem t2486 : cover 67 (IBox.mk 4 4 1 3 3 3 5 3) = true :=
  cover_of_split t2442 t2485
theorem t2493 : cover 64 (IBox.mk 5 4 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b s124 s87) s179)) (by decide +kernel)
theorem t2526 : cover 63 (IBox.mk 10 5 2 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b s40 (b s11 s30)) s187) (b s122 (b s40 s43)))) (b s16 (b (b s102 s178) (b s102 (b s188 s17))))) (b (b s16 (b (b (b s147 s22) s13) (b (b s76 s49) s52))) (b s16 (b (b s96 s4) s130))))) (by decide +kernel)
theorem t2565 : cover 63 (IBox.mk 11 5 2 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b s41 (b (b s122 s123) (b (b s40 (b s16 s73)) s123))) (b s16 (b (b s177 (b s4 s17)) (b s101 (b s22 s17))))) (b (b s45 (b (b (b s76 s43) s92) (b s141 s189))) (b s16 s190)))) (by decide +kernel)
theorem t2566 : cover 64 (IBox.mk 5 4 2 4 6 4 11 4) = true :=
  cover_of_split t2526 t2565
theorem t2567 : cover 65 (IBox.mk 5 4 2 4 6 4 5 3) = true :=
  cover_of_split t2493 t2566
theorem t2568 : cover 64 (IBox.mk 5 4 2 4 7 4 10 4) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t2589 : cover 63 (IBox.mk 10 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s98 s124) (b s98 s104))) (b s16 s191)) (b (b s16 (b (b s124 s23) (b s124 s23))) (b s4 s45)))) (by decide +kernel)
theorem t2610 : cover 63 (IBox.mk 11 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b s17 s21) s98) (b (b s17 s12) s98))) (b s16 s192)) (b (b s16 (b (b (b s180 s2) s23) (b (b s31 s5) s23))) (b s30 s41)))) (by decide +kernel)
theorem t2611 : cover 64 (IBox.mk 5 4 2 4 7 4 11 4) = true :=
  cover_of_split t2589 t2610
theorem t2612 : cover 65 (IBox.mk 5 4 2 4 7 4 5 3) = true :=
  cover_of_split t2568 t2611
theorem t2613 : cover 66 (IBox.mk 5 4 2 4 3 3 5 3) = true :=
  cover_of_split t2567 t2612
theorem t2636 : cover 65 (IBox.mk 5 4 3 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b (b s86 s8) (b s87 s86)) (b (b (b s64 s112) (b s40 s193)) (b (b s64 (b s16 (b s194 s83))) s122)))) (by decide +kernel)
theorem t2657 : cover 65 (IBox.mk 5 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b s16 (b (b (b s88 s56) (b (b s16 (b s83 s83)) s80)) (b (b s88 s56) (b s119 s94))))) (by decide +kernel)
theorem t2658 : cover 66 (IBox.mk 5 4 3 4 3 3 5 3) = true :=
  cover_of_split t2636 t2657
theorem t2659 : cover 67 (IBox.mk 5 4 1 3 3 3 5 3) = true :=
  cover_of_split t2613 t2658
theorem t2660 : cover 68 (IBox.mk 2 3 1 3 3 3 5 3) = true :=
  cover_of_split t2486 t2659
theorem t2661 : cover 69 (IBox.mk 2 3 1 3 3 3 2 2) = true :=
  cover_of_split t2335 t2660
theorem t2662 : cover 70 (IBox.mk 2 3 1 3 1 2 2 2) = true :=
  cover_of_split t2328 t2661
theorem t2663 : cover 71 (IBox.mk 2 3 0 2 1 2 2 2) = true :=
  cover_of_split t1987 t2662
theorem t2686 : cover 68 (IBox.mk 3 3 0 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b s195 (b (b s16 (b (b s10 s86) (b s10 (b s24 s2)))) (b s16 s65))) (b (b s57 s94) (b (b s16 (b s196 (b s10 s197))) (b s16 s95))))) (by decide +kernel)
theorem t2691 : cover 66 (IBox.mk 6 4 0 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b s100 s9) (b s100 s100))) (by decide +kernel)
theorem t2732 : cover 65 (IBox.mk 6 4 1 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s32 s50) (b (b s16 (b s63 s63)) (b s32 s95))) (b (b s16 s50) (b (b s16 (b (b s1 s86) (b s10 s86))) (b s16 (b s20 s58))))) (b (b s162 (b (b (b (b s2 s162) s198) l) (b (b (b s4 (b s85 s32)) (b s4 (b s85 s83))) s4))) (b s162 (b (b (b s170 s199) l) (b (b (b s4 (b s85 s83)) (b s4 s164)) s10)))))) (by decide +kernel)
theorem t2743 : cover 64 (IBox.mk 6 4 1 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b s165 s195) (b s169 s195))) (by decide +kernel)
theorem t2774 : cover 64 (IBox.mk 6 4 1 4 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s116 s47) (b (b (b (b s4 s169) (b s4 s169)) s16) (b (b (b s10 s86) s196) (b (b s2 s200) (b s2 s167))))) (b (b s83 s47) (b (b (b (b s4 (b s63 s63)) (b s4 (b s58 s63))) s25) (b (b s196 s196) (b (b s2 s167) s170)))))) (by decide +kernel)
theorem t2775 : cover 65 (IBox.mk 6 4 1 4 5 4 5 3) = true :=
  cover_of_split t2743 t2774
theorem t2776 : cover 66 (IBox.mk 6 4 1 4 2 3 5 3) = true :=
  cover_of_split t2732 t2775
theorem t2777 : cover 67 (IBox.mk 6 4 0 3 2 3 5 3) = true :=
  cover_of_split t2691 t2776
theorem t2782 : cover 66 (IBox.mk 7 4 0 4 2 3 5 3) = true :=
  coverC_sound (c := (b (b s100 s25) (b s100 s100))) (by decide +kernel)
theorem t2825 : cover 65 (IBox.mk 7 4 1 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s16 s50) (b (b s16 (b (b s10 s86) (b s10 (b s24 s2)))) (b s16 s168))) (b (b s16 s50) (b (b s16 (b (b s10 s165) (b s10 (b s50 s5)))) (b s16 s168)))) (b (b s162 (b (b (b s91 s4) l) (b (b (b s2 s164) (b s2 (b s82 s85))) s1))) (b s92 (b s85 (b (b (b s2 s133) s198) l)))))) (by decide +kernel)
theorem t2864 : cover 65 (IBox.mk 7 4 1 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b s169 s195) (b s169 (b s57 s94))) (b (b (b s49 s47) (b (b (b (b s4 (b s20 s63)) (b s4 (b s46 s63))) s25) (b (b (b s4 (b s26 s3)) (b s4 s165)) (b s199 s91)))) (b (b s49 s139) (b (b (b (b s4 (b s49 s58)) (b s4 (b s49 s20))) s4) (b (b (b s4 s165) (b s4 s165)) s103)))))) (by decide +kernel)
theorem t2865 : cover 66 (IBox.mk 7 4 1 4 2 3 5 3) = true :=
  cover_of_split t2825 t2864
theorem t2866 : cover 67 (IBox.mk 7 4 0 3 2 3 5 3) = true :=
  cover_of_split t2782 t2865
theorem t2867 : cover 68 (IBox.mk 3 3 0 3 2 3 5 3) = true :=
  cover_of_split t2777 t2866
theorem t2868 : cover 69 (IBox.mk 3 3 0 3 2 3 2 2) = true :=
  cover_of_split t2686 t2867
theorem t2875 : cover 68 (IBox.mk 3 3 0 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s105 (b s80 (b l s32))) (b s165 s177))) (by decide +kernel)
theorem t2882 : cover 66 (IBox.mk 6 4 0 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b s16 (b s159 (b s1 s11))) (b s84 (b (b s1 s84) (b s1 s84))))) (by decide +kernel)
theorem t2885 : cover 64 (IBox.mk 6 4 1 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b s46 (b s26 s3)) (b s46 s98))) (by decide +kernel)
theorem t2908 : cover 63 (IBox.mk 12 5 1 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b s107 s107) (b (b s95 (b (b s30 (b s40 s139)) (b s30 (b s40 s139)))) (b s16 (b (b s172 (b s63 s80)) (b s79 (b s58 s80))))))) (by decide +kernel)
theorem t2929 : cover 63 (IBox.mk 13 5 1 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b s25 s9) s107) (b (b s34 (b (b s30 (b s40 s85)) (b s30 (b s40 s85)))) (b s16 (b (b s91 (b s32 s80)) (b s23 (b s83 s63))))))) (by decide +kernel)
theorem t2930 : cover 64 (IBox.mk 6 4 1 4 6 4 11 4) = true :=
  cover_of_split t2908 t2929
theorem t2931 : cover 65 (IBox.mk 6 4 1 4 6 4 5 3) = true :=
  cover_of_split t2885 t2930
theorem t2956 : cover 65 (IBox.mk 6 4 1 4 7 4 5 3) = true :=
  coverC_sound (c := (b (b s20 s33) (b (b (b (b s25 s51) s80) (b (b s16 (b (b s25 s98) (b s25 s98))) (b s25 s34))) (b (b (b s25 s51) s80) (b (b s16 (b (b s25 s98) (b s25 s98))) (b s25 s34)))))) (by decide +kernel)
theorem t2957 : cover 66 (IBox.mk 6 4 1 4 3 3 5 3) = true :=
  cover_of_split t2931 t2956
theorem t2958 : cover 67 (IBox.mk 6 4 0 3 3 3 5 3) = true :=
  cover_of_split t2882 t2957
theorem t2963 : cover 66 (IBox.mk 7 4 0 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b s65 s100) (b s25 s100))) (by decide +kernel)
theorem t2998 : cover 65 (IBox.mk 7 4 1 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b (b s25 s98) (b s25 s98)) (b (b (b (b s25 s89) s107) (b (b (b s33 s58) (b (b s30 s164) (b s20 s164))) (b s16 (b (b s4 (b s83 s58)) (b s4 (b s49 s50)))))) (b (b s69 s107) (b (b s168 (b (b s13 s200) (b s13 s133))) (b s16 (b (b s4 (b s49 s4)) (b s44 (b (b s23 l) s4))))))))) (by decide +kernel)
theorem t3025 : cover 65 (IBox.mk 7 4 1 4 7 4 5 3) = true :=
  coverC_sound (c := (b s34 (b (b (b (b s25 s51) s80) (b (b s16 (b (b s25 s98) (b s68 (b s17 s26)))) (b s25 s34))) (b (b (b s25 s51) s80) (b (b s16 (b (b s25 s166) (b s23 (b s201 s26)))) (b s16 s34)))))) (by decide +kernel)
theorem t3026 : cover 66 (IBox.mk 7 4 1 4 3 3 5 3) = true :=
  cover_of_split t2998 t3025
theorem t3027 : cover 67 (IBox.mk 7 4 0 3 3 3 5 3) = true :=
  cover_of_split t2963 t3026
theorem t3028 : cover 68 (IBox.mk 3 3 0 3 3 3 5 3) = true :=
  cover_of_split t2958 t3027
theorem t3029 : cover 69 (IBox.mk 3 3 0 3 3 3 2 2) = true :=
  cover_of_split t2875 t3028
theorem t3030 : cover 70 (IBox.mk 3 3 0 3 1 2 2 2) = true :=
  cover_of_split t2868 t3029
theorem t3073 : cover 68 (IBox.mk 3 3 1 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b (b s16 (b (b (b s21 s2) s8) (b s124 s87))) s71) (b (b s16 (b s55 (b s86 s8))) s64)) (b (b (b s16 (b (b s104 s124) (b s183 s202))) (b s16 s109)) (b (b s16 (b (b s124 (b s21 s2)) (b s104 s124))) s71)))) (by decide +kernel)
theorem t3094 : cover 63 (IBox.mk 12 5 2 4 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s104 (b s126 s2)) (b s98 s104))) (b s16 (b s108 s55))) (b (b s16 (b (b s89 s23) (b s87 s23))) s129))) (by decide +kernel)
theorem t3121 : cover 63 (IBox.mk 13 5 2 4 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s102 (b s17 s126)) s174)) (b s16 (b s55 (b s86 s89)))) (b (b s16 (b (b (b s31 s5) s23) (b (b s31 s12) (b s1 s21)))) (b s16 (b s125 s55))))) (by decide +kernel)
theorem t3122 : cover 64 (IBox.mk 6 4 2 4 4 4 10 4) = true :=
  cover_of_split t3094 t3121
theorem t3155 : cover 63 (IBox.mk 12 5 2 4 4 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s145 (b (b s134 s40) s78)) l) (b (b (b s122 s123) (b s122 s123)) s1)) (b s40 (b (b (b (b s76 s75) s92) (b (b s134 s40) s189)) l)))) (by decide +kernel)
theorem t3182 : cover 63 (IBox.mk 13 5 2 4 4 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s142 s13) (b s138 s2)) l) (b (b (b (b s40 s203) s123) (b (b s40 s203) s123)) l)) (b s76 (b (b (b s142 s13) (b s138 s2)) l)))) (by decide +kernel)
theorem t3183 : cover 64 (IBox.mk 6 4 2 4 4 4 11 4) = true :=
  cover_of_split t3155 t3182
theorem t3184 : cover 65 (IBox.mk 6 4 2 4 4 4 5 3) = true :=
  cover_of_split t3122 t3183
theorem t3199 : cover 64 (IBox.mk 6 4 2 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b s93 (b (b s50 s16) s80)) (b s93 s93))) (by decide +kernel)
theorem t3228 : cover 62 (IBox.mk 12 5 4 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s94 s80) s178) (b (b s114 s80) (b s176 s80))) s16) (b (b (b s98 s104) (b (b s17 s12) s98)) (b s145 s145)))) (by decide +kernel)
theorem t3243 : cover 62 (IBox.mk 12 5 5 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s154 s44) (b s154 s44)) l) (b (b (b s124 (b s21 s2)) (b s104 s204)) s16))) (by decide +kernel)
theorem t3244 : cover 63 (IBox.mk 12 5 2 4 5 4 11 4) = true :=
  cover_of_split t3228 t3243
theorem t3273 : cover 62 (IBox.mk 13 5 4 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s93 (b (b s11 s30) s80)) (b (b s64 s56) (b (b s16 s73) s80))) s16) (b (b (b s18 (b s17 s12)) (b s102 s18)) (b (b s200 s74) (b s205 s2))))) (by decide +kernel)
theorem t3290 : cover 62 (IBox.mk 13 5 5 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s49 s159) s108) (b (b s43 s4) (b s75 s10))) l) (b (b (b s98 (b s2 s3)) (b (b s17 s12) s79)) s116))) (by decide +kernel)
theorem t3291 : cover 63 (IBox.mk 13 5 2 4 5 4 11 4) = true :=
  cover_of_split t3273 t3290
theorem t3292 : cover 64 (IBox.mk 6 4 2 4 5 4 11 4) = true :=
  cover_of_split t3244 t3291
theorem t3293 : cover 65 (IBox.mk 6 4 2 4 5 4 5 3) = true :=
  cover_of_split t3199 t3292
theorem t3294 : cover 66 (IBox.mk 6 4 2 4 2 3 5 3) = true :=
  cover_of_split t3184 t3293
theorem t3319 : cover 65 (IBox.mk 6 4 3 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b s112 s71) (b s119 s64)) (b (b s112 (b s16 s109)) (b s119 (b s16 s176)))) (b s155 s148))) (by decide +kernel)
theorem t3346 : cover 65 (IBox.mk 6 4 3 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b s206 s102) (b (b s111 s80) s101)) (b (b (b (b (b s194 s194) l) (b (b s103 s103) l)) (b s40 s181)) (b (b (b (b s194 (b s20 s1)) l) s115) (b s76 (b (b s84 s46) l)))))) (by decide +kernel)
theorem t3347 : cover 66 (IBox.mk 6 4 3 4 2 3 5 3) = true :=
  cover_of_split t3319 t3346
theorem t3348 : cover 67 (IBox.mk 6 4 1 3 2 3 5 3) = true :=
  cover_of_split t3294 t3347
theorem t3385 : cover 63 (IBox.mk 14 5 2 4 4 4 10 4) = true :=
  coverC_sound (c := (b (b (b s16 (b s174 (b s101 (b s94 s80)))) (b s16 (b (b (b s24 s2) (b s21 s2)) (b (b s26 s3) s124)))) (b (b s16 (b (b s178 s154) (b s178 s154))) (b s16 (b (b s89 s46) (b (b s126 s2) s86)))))) (by decide +kernel)
theorem t3412 : cover 62 (IBox.mk 15 5 4 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b s117 (b (b s195 (b (b s50 s16) s80)) (b (b s57 s56) (b s64 s94)))) (b s16 (b (b s98 s98) (b s81 (b s17 s12)))))) (by decide +kernel)
theorem t3431 : cover 62 (IBox.mk 15 5 5 5 4 4 10 4) = true :=
  coverC_sound (c := (b (b s45 (b (b (b (b s4 s73) s80) (b s10 s207)) (b (b s43 s80) (b s75 s4)))) (b s16 (b (b s124 s87) (b s98 s104))))) (by decide +kernel)
theorem t3432 : cover 63 (IBox.mk 15 5 2 4 4 4 10 4) = true :=
  cover_of_split t3412 t3431
theorem t3433 : cover 64 (IBox.mk 7 4 2 4 4 4 10 4) = true :=
  cover_of_split t3385 t3432
theorem t3474 : cover 64 (IBox.mk 7 4 2 4 4 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b l s161) s1) (b (b l s85) s1)) l) (b (b (b (b s40 (b s16 s10)) s123) s146) l)) (b s76 (b (b s155 s155) l))) (b (b (b (b s208 s208) l) (b (b s209 s209) l)) (b s76 s150)))) (by decide +kernel)
theorem t3475 : cover 65 (IBox.mk 7 4 2 4 4 4 5 3) = true :=
  cover_of_split t3433 t3474
theorem t3494 : cover 64 (IBox.mk 7 4 2 4 5 4 10 4) = true :=
  coverC_sound (c := (b (b (b s129 s56) (b s71 s94)) (b (b (b s16 (b s36 s125)) s111) (b (b s16 s109) s56)))) (by decide +kernel)
theorem t3523 : cover 62 (IBox.mk 14 5 4 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s64 s61) (b s140 s56)) (b (b s143 s57) (b s40 s111))) s116) (b (b s174 s174) (b (b s142 s2) (b (b s1 s85) s1))))) (by decide +kernel)
theorem t3542 : cover 62 (IBox.mk 14 5 5 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b s54 (b s187 (b s147 s22))) l) (b (b (b s18 (b s1 s17)) (b s102 (b s1 s180))) s30))) (by decide +kernel)
theorem t3543 : cover 63 (IBox.mk 14 5 2 4 5 4 11 4) = true :=
  cover_of_split t3523 t3542
theorem t3572 : cover 62 (IBox.mk 15 5 4 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s160 s57) s137) (b (b s160 (b s32 s16)) s122)) s30) (b (b (b s177 s102) (b s101 s177)) (b (b (b l s82) s1) s208)))) (by decide +kernel)
theorem t3591 : cover 62 (IBox.mk 15 5 5 5 5 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b (b s40 s43) (b s76 s75)) s209) l) (b (b (b (b (b s1 s116) s17) s154) (b s178 s154)) s30))) (by decide +kernel)
theorem t3592 : cover 63 (IBox.mk 15 5 2 4 5 4 11 4) = true :=
  cover_of_split t3572 t3591
theorem t3593 : cover 64 (IBox.mk 7 4 2 4 5 4 11 4) = true :=
  cover_of_split t3543 t3592
theorem t3594 : cover 65 (IBox.mk 7 4 2 4 5 4 5 3) = true :=
  cover_of_split t3494 t3593
theorem t3595 : cover 66 (IBox.mk 7 4 2 4 2 3 5 3) = true :=
  cover_of_split t3475 t3594
theorem t3626 : cover 65 (IBox.mk 7 4 3 4 4 4 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b s84 s194)) (b s16 (b s60 s60))) (b (b s16 (b s46 s10)) (b s16 (b s30 s116)))) (b (b (b s16 (b s194 (b s108 s2))) (b s16 (b (b s86 s23) (b s25 s23)))) (b s121 s112))) s149)) (by decide +kernel)
theorem t3653 : cover 65 (IBox.mk 7 4 3 4 5 4 5 3) = true :=
  coverC_sound (c := (b (b (b s93 (b s111 s80)) (b (b (b s16 s176) s94) s93)) (b (b (b (b s210 l) s115) s120) (b (b (b (b (b s52 s1) (b (b l s75) s1)) l) (b s186 l)) s120)))) (by decide +kernel)
theorem t3654 : cover 66 (IBox.mk 7 4 3 4 2 3 5 3) = true :=
  cover_of_split t3626 t3653
theorem t3655 : cover 67 (IBox.mk 7 4 1 3 2 3 5 3) = true :=
  cover_of_split t3595 t3654
theorem t3656 : cover 68 (IBox.mk 3 3 1 3 2 3 5 3) = true :=
  cover_of_split t3348 t3655
theorem t3657 : cover 69 (IBox.mk 3 3 1 3 2 3 2 2) = true :=
  cover_of_split t3073 t3656
theorem t3664 : cover 68 (IBox.mk 3 3 1 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s102 s211) s174)) (by decide +kernel)
theorem t3671 : cover 64 (IBox.mk 6 4 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b s104 s124) (b s98 s104))) (by decide +kernel)
theorem t3706 : cover 63 (IBox.mk 12 5 2 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b s212 (b (b (b s40 s140) s123) s146)) (b s16 (b (b (b s114 s80) (b s49 s159)) (b s93 (b s75 s159))))) (b (b s41 (b (b s141 s13) (b s142 s2))) (b s16 (b s130 (b s213 s44)))))) (by decide +kernel)
theorem t3743 : cover 63 (IBox.mk 13 5 2 4 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s125 (b s8 s46)) (b s146 s146)) (b s16 (b (b s214 s215) (b (b s216 s94) s215)))) (b (b s192 (b (b s138 s1) s155)) (b s16 (b (b (b s75 s10) s213) (b s53 (b s75 s10))))))) (by decide +kernel)
theorem t3744 : cover 64 (IBox.mk 6 4 2 4 6 4 11 4) = true :=
  cover_of_split t3706 t3743
theorem t3745 : cover 65 (IBox.mk 6 4 2 4 6 4 5 3) = true :=
  cover_of_split t3671 t3744
theorem t3746 : cover 64 (IBox.mk 6 4 2 4 7 4 10 4) = true :=
  coverC_sound (c := s117) (by decide +kernel)
theorem t3769 : cover 63 (IBox.mk 12 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s18 (b s17 s12)) s19)) (b s16 s192)) (b (b s16 (b (b (b s31 s5) s7) (b (b s31 s21) s23))) s217))) (by decide +kernel)
theorem t3792 : cover 63 (IBox.mk 13 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 s218) (b s16 (b s125 (b s8 s22)))) (b (b s16 (b (b (b s207 s17) s4) (b (b s2 s17) s4))) (b s16 s192)))) (by decide +kernel)
theorem t3793 : cover 64 (IBox.mk 6 4 2 4 7 4 11 4) = true :=
  cover_of_split t3769 t3792
theorem t3794 : cover 65 (IBox.mk 6 4 2 4 7 4 5 3) = true :=
  cover_of_split t3746 t3793
theorem t3795 : cover 66 (IBox.mk 6 4 2 4 3 3 5 3) = true :=
  cover_of_split t3745 t3794
theorem t3818 : cover 65 (IBox.mk 6 4 3 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b (b s124 s87) s179) (b (b (b (b s45 s30) (b s16 (b s83 s46))) s122) (b (b (b s109 s30) (b s16 (b s46 s136))) (b (b s45 l) s121))))) (by decide +kernel)
theorem t3839 : cover 65 (IBox.mk 6 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b s16 (b (b (b s88 (b s20 s130)) (b s119 s56)) (b (b s88 (b s11 s41)) (b s119 (b s4 s45)))))) (by decide +kernel)
theorem t3840 : cover 66 (IBox.mk 6 4 3 4 3 3 5 3) = true :=
  cover_of_split t3818 t3839
theorem t3841 : cover 67 (IBox.mk 6 4 1 3 3 3 5 3) = true :=
  cover_of_split t3795 t3840
theorem t3848 : cover 64 (IBox.mk 7 4 2 4 6 4 10 4) = true :=
  coverC_sound (c := (b (b (b s17 s12) s98) (b s102 (b s17 s12)))) (by decide +kernel)
theorem t3873 : cover 62 (IBox.mk 14 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s86 s8) (b (b s24 s2) s86)) (b s146 s209)) (b s16 (b (b (b s203 s56) (b s40 (b s1 s73))) (b (b s203 s56) (b s40 s83)))))) (by decide +kernel)
theorem t3886 : cover 62 (IBox.mk 14 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b s125 (b s8 s46)) s149) (b s16 (b (b s53 s77) (b s53 s77))))) (by decide +kernel)
theorem t3887 : cover 63 (IBox.mk 14 5 2 4 6 4 11 4) = true :=
  cover_of_split t3873 t3886
theorem t3916 : cover 62 (IBox.mk 15 5 4 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s105 s87) (b s105 s124)) (b s209 s209)) (b s130 (b (b (b (b s16 s10) (b s25 s84)) (b s40 s75)) (b (b s140 s69) (b s40 s43)))))) (by decide +kernel)
theorem t3933 : cover 62 (IBox.mk 15 5 5 5 6 4 11 4) = true :=
  coverC_sound (c := (b (b (b (b s86 s8) (b s124 (b s21 s2))) s149) (b s16 (b (b s187 (b s134 s10)) (b s187 s162))))) (by decide +kernel)
theorem t3934 : cover 63 (IBox.mk 15 5 2 4 6 4 11 4) = true :=
  cover_of_split t3916 t3933
theorem t3935 : cover 64 (IBox.mk 7 4 2 4 6 4 11 4) = true :=
  cover_of_split t3887 t3934
theorem t3936 : cover 65 (IBox.mk 7 4 2 4 6 4 5 3) = true :=
  cover_of_split t3848 t3935
theorem t3937 : cover 64 (IBox.mk 7 4 2 4 7 4 10 4) = true :=
  coverC_sound (c := s212) (by decide +kernel)
theorem t3962 : cover 63 (IBox.mk 14 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b s19 (b s102 s18))) (b s16 (b (b s219 s46) (b s86 s219)))) (b (b s16 (b (b (b s1 s17) s4) s128)) (b s16 s192)))) (by decide +kernel)
theorem t3989 : cover 63 (IBox.mk 15 5 2 4 7 4 11 4) = true :=
  coverC_sound (c := (b (b (b s16 (b s174 (b s102 s178))) (b s16 (b (b s86 s219) (b s105 s86)))) (b (b s16 (b s128 (b s154 s4))) (b s16 (b (b s8 s22) (b s219 s22)))))) (by decide +kernel)
theorem t3990 : cover 64 (IBox.mk 7 4 2 4 7 4 11 4) = true :=
  cover_of_split t3962 t3989
theorem t3991 : cover 65 (IBox.mk 7 4 2 4 7 4 5 3) = true :=
  cover_of_split t3937 t3990
theorem t3992 : cover 66 (IBox.mk 7 4 2 4 3 3 5 3) = true :=
  cover_of_split t3936 t3991
theorem t4017 : cover 65 (IBox.mk 7 4 3 4 6 4 5 3) = true :=
  coverC_sound (c := (b (b (b s104 s124) (b s98 s104)) (b (b (b (b s191 s30) (b s16 s210)) (b s42 s121)) (b (b (b (b (b s46 s10) (b s8 s4)) s30) (b s16 s175)) (b s42 s140))))) (by decide +kernel)
theorem t4038 : cover 65 (IBox.mk 7 4 3 4 7 4 5 3) = true :=
  coverC_sound (c := (b s130 (b (b (b s88 s129) (b (b s16 s60) (b s20 s130))) (b (b (b s16 s143) s129) (b s64 (b s11 s130)))))) (by decide +kernel)
theorem t4039 : cover 66 (IBox.mk 7 4 3 4 3 3 5 3) = true :=
  cover_of_split t4017 t4038
theorem t4040 : cover 67 (IBox.mk 7 4 1 3 3 3 5 3) = true :=
  cover_of_split t3992 t4039
theorem t4041 : cover 68 (IBox.mk 3 3 1 3 3 3 5 3) = true :=
  cover_of_split t3841 t4040
theorem t4042 : cover 69 (IBox.mk 3 3 1 3 3 3 2 2) = true :=
  cover_of_split t3664 t4041
theorem t4043 : cover 70 (IBox.mk 3 3 1 3 1 2 2 2) = true :=
  cover_of_split t3657 t4042
theorem t4044 : cover 71 (IBox.mk 3 3 0 2 1 2 2 2) = true :=
  cover_of_split t3030 t4043
theorem t4045 : cover 72 (IBox.mk 1 2 0 2 1 2 2 2) = true :=
  cover_of_split t2663 t4044
theorem t4054 : cover 69 (IBox.mk 2 3 0 3 2 3 3 2) = true :=
  coverC_sound (c := (b (b (b s167 (b s85 (b s103 l))) (b (b l s82) (b s82 s40))) l)) (by decide +kernel)
theorem t4057 : cover 66 (IBox.mk 4 4 0 4 3 3 6 3) = true :=
  coverC_sound (c := (b (b (b s25 s23) l) (b (b s65 (b s1 s20)) l))) (by decide +kernel)
theorem t4068 : cover 65 (IBox.mk 4 4 1 4 6 4 6 3) = true :=
  coverC_sound (c := (b (b (b s163 (b s40 (b (b (b s13 s92) (b s2 s74)) l))) (b s167 (b s85 (b s103 l)))) l)) (by decide +kernel)
theorem t4115 : cover 65 (IBox.mk 4 4 1 4 7 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s48 l) (b s48 l)) (b (b (b (b s162 s123) (b s162 s123)) l) (b (b (b (b (b s23 l) s85) s123) (b s164 s123)) l))) (b (b (b s9 l) (b s48 l)) (b (b (b (b s162 s220) (b s162 (b s82 s40))) l) (b (b (b s164 s123) (b s164 s123)) l)))) l)) (by decide +kernel)
end Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
