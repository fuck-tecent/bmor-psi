import Conjectures.Erdos.P1017.CoverBase

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
open Erdos1017.MiddleE2LargeUniversal.FixedPoint
theorem t4120 : cover 66 (IBox.mk 5 4 0 4 3 3 6 3) = true :=
  coverC_sound (c := (b (b s103 l) (b (b (b s1 s20) (b s1 s20)) l))) (by decide +kernel)
theorem t4167 : cover 66 (IBox.mk 5 4 1 4 3 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s221 s220) (b s92 s200)) l) (b (b (b (b (b s89 l) (b s48 l)) (b (b (b (b (b s1 s49) s200) (b s74 s167)) l) (b (b (b s164 s123) (b s164 s123)) l))) (b (b s85 (b s48 l)) (b (b (b (b s13 s221) (b s2 s92)) l) (b (b (b s164 s123) (b s163 s123)) l)))) l))) (by decide +kernel)
theorem t4168 : cover 67 (IBox.mk 5 4 0 3 3 3 6 3) = true :=
  cover_of_split t4120 t4167
theorem t4170 : cover 68 (IBox.mk 2 3 0 3 3 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t4177 : cover 69 (IBox.mk 2 3 1 3 2 3 3 2) = true :=
  coverC_sound (c := (b (b s155 s148) l)) (by decide +kernel)
theorem t4182 : cover 65 (IBox.mk 4 4 2 4 6 4 6 3) = true :=
  coverC_sound (c := (b (b (b s142 s1) (b s138 s1)) l)) (by decide +kernel)
theorem t4225 : cover 65 (IBox.mk 4 4 2 4 7 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b s141 s2) (b s142 s1)) l) (b (b (b s123 (b s147 s40)) s209) l)) (b s76 s150)) (b (b (b (b (b s138 s1) s148) l) (b (b s209 s209) l)) (b s76 (b (b (b s189 s1) s136) l)))) l)) (by decide +kernel)
theorem t4226 : cover 66 (IBox.mk 4 4 2 4 3 3 6 3) = true :=
  cover_of_split t4182 t4225
theorem t4229 : cover 66 (IBox.mk 4 4 3 4 3 3 6 3) = true :=
  coverC_sound (c := (b s76 (b (b s148 (b s135 s1)) l))) (by decide +kernel)
theorem t4230 : cover 67 (IBox.mk 4 4 1 3 3 3 6 3) = true :=
  cover_of_split t4226 t4229
theorem t4267 : cover 67 (IBox.mk 5 4 1 3 3 3 6 3) = true :=
  coverC_sound (c := (b (b s150 (b (b (b (b s150 (b (b s209 (b s123 s142)) l)) (b s76 s144)) (b (b (b (b s148 (b s74 s1)) l) (b (b (b s123 (b s1 s147)) (b s123 s78)) l)) s141)) l)) (b s76 (b s175 l)))) (by decide +kernel)
theorem t4268 : cover 68 (IBox.mk 2 3 1 3 3 3 6 3) = true :=
  cover_of_split t4230 t4267
theorem t4269 : cover 68 (IBox.mk 2 3 1 3 3 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t4270 : cover 69 (IBox.mk 2 3 1 3 3 3 3 2) = true :=
  cover_of_split t4268 t4269
theorem t4271 : cover 70 (IBox.mk 2 3 1 3 1 2 3 2) = true :=
  cover_of_split t4177 t4270
theorem t4277 : cover 69 (IBox.mk 3 3 0 3 2 3 3 2) = true :=
  coverC_sound (c := (b (b (b s13 s200) (b s2 s133)) l)) (by decide +kernel)
theorem t4312 : cover 67 (IBox.mk 6 4 0 3 3 3 6 3) = true :=
  coverC_sound (c := (b (b s161 (b (b (b s1 s20) (b s1 s20)) l)) (b (b (b (b s13 s167) (b s2 s221)) l) (b (b (b (b s85 (b s9 l)) (b (b (b s91 s91) l) (b (b (b s133 s220) (b s167 (b s82 s40))) l))) (b (b s82 (b s89 l)) (b s40 (b (b (b s92 s200) (b s13 s167)) l)))) l)))) (by decide +kernel)
theorem t4331 : cover 67 (IBox.mk 7 4 0 3 3 3 6 3) = true :=
  coverC_sound (c := (b (b s85 (b s222 l)) (b (b (b s170 s91) l) (b (b (b s133 (b s40 (b (b (b s13 s221) s170) l))) (b s167 (b s85 (b (b s91 s91) l)))) l)))) (by decide +kernel)
theorem t4332 : cover 68 (IBox.mk 3 3 0 3 3 3 6 3) = true :=
  cover_of_split t4312 t4331
theorem t4333 : cover 68 (IBox.mk 3 3 0 3 3 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t4334 : cover 69 (IBox.mk 3 3 0 3 3 3 3 2) = true :=
  cover_of_split t4332 t4333
theorem t4335 : cover 70 (IBox.mk 3 3 0 3 1 2 3 2) = true :=
  cover_of_split t4277 t4334
theorem t4338 : cover 69 (IBox.mk 3 3 1 3 2 3 3 2) = true :=
  coverC_sound (c := s150) (by decide +kernel)
theorem t4371 : cover 67 (IBox.mk 6 4 1 3 3 3 6 3) = true :=
  coverC_sound (c := (b (b s150 (b (b (b (b (b s175 l) (b (b (b s123 s78) s145) l)) s142) (b (b s40 (b (b s145 (b s200 s13)) l)) s138)) l)) s141)) (by decide +kernel)
theorem t4396 : cover 67 (IBox.mk 7 4 1 3 3 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s189 s1) s136) l) (b (b (b (b s40 (b (b (b s200 s2) (b s205 s2)) l)) s78) (b (b s40 (b (b (b s167 s1) (b (b s1 s82) s1)) l)) s78)) l)) (b s152 s40))) (by decide +kernel)
theorem t4397 : cover 68 (IBox.mk 3 3 1 3 3 3 6 3) = true :=
  cover_of_split t4371 t4396
theorem t4398 : cover 68 (IBox.mk 3 3 1 3 3 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t4399 : cover 69 (IBox.mk 3 3 1 3 3 3 3 2) = true :=
  cover_of_split t4397 t4398
theorem t4400 : cover 70 (IBox.mk 3 3 1 3 1 2 3 2) = true :=
  cover_of_split t4338 t4399
theorem t4401 : cover 71 (IBox.mk 3 3 0 2 1 2 3 2) = true :=
  cover_of_split t4335 t4400
theorem t4405 : cover 73 (IBox.mk 1 2 1 2 0 2 1 1) = true :=
  coverC_sound (c := s49) (by decide +kernel)
theorem t4418 : cover 68 (IBox.mk 2 3 2 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b s93 (b s51 s14)) (b (b s186 s56) s93))) (by decide +kernel)
theorem t4443 : cover 67 (IBox.mk 4 4 2 3 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s159 s80) (b l s6)) (b (b (b s20 s44) s80) s158)) s116) (b (b (b s98 s113) (b (b s17 s21) s98)) (b (b (b s134 s40) s13) (b s142 s13)))) (b (b s52 l) (b (b l (b (b s6 s2) l)) s13)))) (by decide +kernel)
theorem t4474 : cover 67 (IBox.mk 5 4 2 3 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s76 s80) (b l (b s1 s116))) (b (b s76 s56) (b l (b s2 s30)))) s30) (b (b (b s18 (b s17 s126)) (b s102 s18)) (b (b s138 s2) s155))) (b (b (b s68 s68) l) (b (b (b s98 s23) (b (b s31 s12) s79)) s30)))) (by decide +kernel)
theorem t4475 : cover 68 (IBox.mk 2 3 2 3 2 3 5 3) = true :=
  cover_of_split t4443 t4474
theorem t4476 : cover 69 (IBox.mk 2 3 2 3 2 3 2 2) = true :=
  cover_of_split t4418 t4475
theorem t4481 : cover 68 (IBox.mk 2 3 2 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s124 (b s14 s1)) s179)) (by decide +kernel)
theorem t4508 : cover 67 (IBox.mk 4 4 2 3 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b s212 (b (b s123 (b s37 s37)) s146)) (b s16 (b (b (b s114 s80) (b s10 s14)) (b (b s193 s80) (b s49 s159))))) (b (b s74 (b l (b (b s1 s43) l))) (b s13 s135)))) (by decide +kernel)
theorem t4543 : cover 67 (IBox.mk 5 4 2 3 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s36 (b s8 s22)) (b s146 s146)) (b s16 (b (b s214 (b s43 s159)) (b s214 s215)))) (b (b s212 (b (b s138 s1) (b s223 s1))) (b s16 (b (b s213 s44) (b (b s75 s10) s224)))))) (by decide +kernel)
theorem t4544 : cover 68 (IBox.mk 2 3 2 3 3 3 5 3) = true :=
  cover_of_split t4508 t4543
theorem t4545 : cover 69 (IBox.mk 2 3 2 3 3 3 2 2) = true :=
  cover_of_split t4481 t4544
theorem t4546 : cover 70 (IBox.mk 2 3 2 3 1 2 2 2) = true :=
  cover_of_split t4476 t4545
theorem t4553 : cover 70 (IBox.mk 2 3 3 3 1 2 2 2) = true :=
  coverC_sound (c := (b (b (b l (b (b s70 s91) l)) (b l (b (b l (b s92 l)) l))) (b (b l (b (b s14 s1) l)) (b l (b (b (b s74 s13) (b s13 s52)) l))))) (by decide +kernel)
theorem t4554 : cover 71 (IBox.mk 2 3 1 2 1 2 2 2) = true :=
  cover_of_split t4546 t4553
theorem t4573 : cover 68 (IBox.mk 3 3 2 3 2 3 4 3) = true :=
  coverC_sound (c := (b (b (b (b s16 (b s35 (b s46 s1))) s111) (b s64 s56)) (b (b (b s16 (b (b s8 s2) (b s68 s2))) s64) (b (b s16 s90) s64)))) (by decide +kernel)
theorem t4610 : cover 67 (IBox.mk 6 4 2 3 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s76 s64) (b l s99)) (b (b s134 s64) (b l s121))) s30) (b (b s174 (b s177 s102)) (b (b s223 s1) s148))) (b (b (b (b s52 s1) (b (b l s75) s1)) l) (b (b (b s184 s127) (b s178 s154)) s30)))) (by decide +kernel)
theorem t4651 : cover 67 (IBox.mk 7 4 2 3 2 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s1 s64) (b l s216)) (b s67 (b l s140))) s30) (b (b (b (b s114 s80) s177) (b s93 (b s114 s80))) s149)) (b (b (b s155 (b s78 l)) l) (b (b (b s178 s154) (b (b (b s2 s73) s17) s154)) s30)))) (by decide +kernel)
theorem t4652 : cover 68 (IBox.mk 3 3 2 3 2 3 5 3) = true :=
  cover_of_split t4610 t4651
theorem t4653 : cover 69 (IBox.mk 3 3 2 3 2 3 2 2) = true :=
  cover_of_split t4573 t4652
theorem t4660 : cover 68 (IBox.mk 3 3 2 3 3 3 4 3) = true :=
  coverC_sound (c := (b (b s98 s124) (b s211 s104))) (by decide +kernel)
theorem t4697 : cover 67 (IBox.mk 6 4 2 3 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b (b s219 s8) (b s87 s219)) (b s209 s209)) (b s16 (b (b s214 (b s40 s4)) (b (b (b s16 s73) s94) s53)))) (b (b (b s36 s125) s149) (b s16 (b (b s53 s213) (b s53 s77)))))) (by decide +kernel)
theorem t4726 : cover 66 (IBox.mk 7 4 4 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s124 s87) s179) (b s209 s209)) (b s16 (b (b (b s140 s56) s53) (b (b s40 s56) (b s40 s22)))))) (by decide +kernel)
theorem t4739 : cover 66 (IBox.mk 7 4 5 4 3 3 5 3) = true :=
  coverC_sound (c := (b (b (b (b s219 s46) (b s204 s219)) s149) (b s16 (b (b s53 s77) (b s53 (b s73 s10)))))) (by decide +kernel)
theorem t4740 : cover 67 (IBox.mk 7 4 2 3 3 3 5 3) = true :=
  cover_of_split t4726 t4739
theorem t4741 : cover 68 (IBox.mk 3 3 2 3 3 3 5 3) = true :=
  cover_of_split t4697 t4740
theorem t4742 : cover 69 (IBox.mk 3 3 2 3 3 3 2 2) = true :=
  cover_of_split t4660 t4741
theorem t4743 : cover 70 (IBox.mk 3 3 2 3 1 2 2 2) = true :=
  cover_of_split t4653 t4742
theorem t4778 : cover 70 (IBox.mk 3 3 3 3 1 2 2 2) = true :=
  coverC_sound (c := (b (b (b (b (b s152 s80) (b l s91)) (b (b s1 s114) (b l s94))) (b (b (b l s115) (b l (b s52 l))) (b (b l (b (b s225 s194) l)) (b l s72)))) (b (b (b s124 (b s14 l)) s179) (b (b (b (b s191 s30) s119) (b (b s74 l) s51)) (b (b (b s191 s30) (b s16 s210)) (b (b s117 l) s216)))))) (by decide +kernel)
theorem t4779 : cover 71 (IBox.mk 3 3 1 2 1 2 2 2) = true :=
  cover_of_split t4743 t4778
theorem t4780 : cover 72 (IBox.mk 1 2 1 2 1 2 2 2) = true :=
  cover_of_split t4554 t4779
theorem t4787 : cover 72 (IBox.mk 1 2 1 2 1 2 3 2) = true :=
  coverC_sound (c := (b (b (b s76 (b (b s148 s136) l)) s13) (b s141 s1))) (by decide +kernel)
theorem t4788 : cover 73 (IBox.mk 1 2 1 2 1 2 1 1) = true :=
  cover_of_split t4780 t4787
theorem t4789 : cover 74 (IBox.mk 1 2 1 2 0 1 1 1) = true :=
  cover_of_split t4405 t4788
theorem t4805 : cover 76 (IBox.mk 0 1 0 1 1 1 0 1) = true :=
  coverC_sound (c := (b (b (b (b l (b s35 s39)) s3) (b s14 l)) (b (b (b l (b s226 (b s37 s37))) s2) (b (b l (b s35 s36)) l)))) (by decide +kernel)
theorem t4844 : cover 70 (IBox.mk 0 3 0 3 2 2 2 2) = true :=
  coverC_sound (c := (b (b s11 (b (b (b (b s11 (b s49 s16)) (b s2 (b s10 s62))) l) (b (b (b s16 (b s90 (b s4 (b s2 s3)))) (b s25 (b s106 s106))) (b (b s11 (b (b (b s28 s6) l) (b (b (b l s32) s17) (b s12 s12)))) (b s11 (b (b s89 l) (b s86 s87))))))) (b s11 (b (b (b (b s1 s11) s12) l) (b s102 (b (b s1 s11) s12)))))) (by decide +kernel)
theorem t4855 : cover 70 (IBox.mk 0 3 1 3 2 2 2 2) = true :=
  coverC_sound (c := (b (b s13 (b l (b (b (b s13 (b l (b s15 l))) (b s1 (b l (b s22 l)))) l))) (b s13 (b l (b s15 l))))) (by decide +kernel)
theorem t4856 : cover 71 (IBox.mk 0 3 0 2 2 2 2 2) = true :=
  cover_of_split t4844 t4855
theorem t4857 : cover 68 (IBox.mk 1 3 0 3 4 3 4 3) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t4882 : cover 67 (IBox.mk 2 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s4 s172) (b s4 s172))) (b s25 (b s106 s106))) (b (b s16 s218) (b s16 (b (b s86 s124) (b s86 s124)))))) (by decide +kernel)
theorem t4905 : cover 67 (IBox.mk 3 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s4 s172) (b s4 (b s3 s5)))) (b s25 (b s62 s62))) (b (b s16 (b (b s18 s102) (b s18 s102))) (b s16 (b (b s86 s124) (b s86 s124)))))) (by decide +kernel)
theorem t4906 : cover 68 (IBox.mk 1 3 0 3 4 3 5 3) = true :=
  cover_of_split t4882 t4905
theorem t4907 : cover 69 (IBox.mk 1 3 0 3 4 3 2 2) = true :=
  cover_of_split t4857 t4906
theorem t4916 : cover 69 (IBox.mk 1 3 0 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 (b s174 s174))) (by decide +kernel)
theorem t4917 : cover 70 (IBox.mk 1 3 0 3 2 2 2 2) = true :=
  cover_of_split t4907 t4916
theorem t4918 : cover 68 (IBox.mk 1 3 1 3 4 3 4 3) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t4937 : cover 67 (IBox.mk 2 4 1 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s18 s15) s19)) (b s11 (b (b s87 s22) (b s124 s86)))) (b (b s13 (b l (b s15 l))) (b s1 (b l (b s22 l)))))) (by decide +kernel)
theorem t4968 : cover 67 (IBox.mk 3 4 1 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 s218) (b s16 (b (b s124 s86) (b s124 s86)))) (b (b s16 (b (b s18 s15) s19)) (b s4 (b (b s8 s22) (b s219 s22)))))) (by decide +kernel)
theorem t4969 : cover 68 (IBox.mk 1 3 1 3 4 3 5 3) = true :=
  cover_of_split t4937 t4968
theorem t4970 : cover 69 (IBox.mk 1 3 1 3 4 3 2 2) = true :=
  cover_of_split t4918 t4969
theorem t4979 : cover 69 (IBox.mk 1 3 1 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 (b (b s18 s15) s19))) (by decide +kernel)
theorem t4980 : cover 70 (IBox.mk 1 3 1 3 2 2 2 2) = true :=
  cover_of_split t4970 t4979
theorem t4981 : cover 71 (IBox.mk 1 3 0 2 2 2 2 2) = true :=
  cover_of_split t4917 t4980
theorem t4982 : cover 72 (IBox.mk 0 2 0 2 2 2 2 2) = true :=
  cover_of_split t4856 t4981
theorem t4987 : cover 67 (IBox.mk 0 4 0 3 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s22 s16) s2) (b (b s49 s65) s2)) l)) (by decide +kernel)
theorem t4996 : cover 66 (IBox.mk 1 4 0 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b s65 s65) s4) (b (b (b s4 (b s4 s83)) (b s4 (b s4 s83))) s113))) (by decide +kernel)
theorem t5025 : cover 65 (IBox.mk 1 4 1 4 8 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s6 s28) (b s6 s6)) l) (b (b (b s48 s89) (b (b s5 s32) s48)) (b (b (b s49 (b (b s4 s5) (b s10 s14))) s11) (b (b (b (b s3 s28) l) (b s166 (b s31 s12))) (b (b s62 l) (b s163 s78)))))) s30)) (by decide +kernel)
theorem t5060 : cover 65 (IBox.mk 1 4 1 4 9 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s12 s6) (b s11 s17)) l) (b (b (b (b s11 s11) (b s5 s32)) (b s16 (b s16 s65))) (b (b (b (b (b s28 s2) l) (b s105 s87)) (b (b (b (b s6 l) s38) l) (b (b (b s9 l) (b s51 l)) (b s43 (b (b s73 s44) l))))) (b s11 (b (b (b s38 s37) l) (b s220 (b s43 s43))))))) (b s70 s4))) (by decide +kernel)
theorem t5061 : cover 66 (IBox.mk 1 4 1 4 4 3 6 3) = true :=
  cover_of_split t5025 t5060
theorem t5062 : cover 67 (IBox.mk 1 4 0 3 4 3 6 3) = true :=
  cover_of_split t4996 t5061
theorem t5063 : cover 68 (IBox.mk 0 3 0 3 4 3 6 3) = true :=
  cover_of_split t4987 t5062
theorem t5064 : cover 68 (IBox.mk 0 3 0 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t5065 : cover 69 (IBox.mk 0 3 0 3 4 3 3 2) = true :=
  cover_of_split t5063 t5064
theorem t5074 : cover 67 (IBox.mk 0 4 0 3 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s49 (b s4 s153)) (b l (b s1 s20))) (b (b s73 (b s4 (b s23 s2))) (b l (b s1 s62)))) l)) (by decide +kernel)
theorem t5099 : cover 66 (IBox.mk 1 4 0 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s4 (b s47 (b s25 s23))) (b s4 (b s47 s69))) (b (b s1 s162) (b s1 s162))) (b (b (b s4 (b s69 (b l s51))) (b s4 (b (b s1 (b s2 s3)) s5))) (b (b s2 s163) (b s1 (b (b s23 l) (b (b s2 s3) l))))))) (by decide +kernel)
theorem t5142 : cover 64 (IBox.mk 1 4 1 4 10 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b s11 (b s22 s16)) (b s11 (b s49 (b s4 s96)))) l) (b (b (b s16 (b (b s4 s11) s56)) (b s16 (b (b s4 (b s4 s5)) (b s4 (b s4 s5))))) (b (b s11 (b (b (b s48 s48) l) (b (b s216 s57) (b s43 (b s11 s30))))) (b s11 (b (b (b (b s1 (b s10 s96)) s12) l) (b (b (b s1 (b s96 s4)) s17) (b (b s1 s11) s12)))))))) (by decide +kernel)
theorem t5147 : cover 64 (IBox.mk 1 4 1 4 10 4 13 4) = true :=
  coverC_sound (c := (b (b (b s22 s37) l) (b s200 s78))) (by decide +kernel)
theorem t5148 : cover 65 (IBox.mk 1 4 1 4 10 4 6 3) = true :=
  cover_of_split t5142 t5147
theorem t5183 : cover 64 (IBox.mk 1 4 1 4 11 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b s11 (b s49 s90)) (b s1 (b s49 (b s4 s89)))) l) (b (b (b s16 (b (b s4 s166) (b s4 s166))) (b s1 (b (b s23 s105) (b s4 (b s201 s2))))) (b (b s11 (b (b (b s12 s12) l) (b s18 (b s12 s12)))) (b s1 (b (b s87 l) (b s124 s87))))))) (by decide +kernel)
theorem t5204 : cover 64 (IBox.mk 1 4 1 4 11 4 13 4) = true :=
  coverC_sound (c := (b (b (b (b (b s22 s157) l) (b (b s49 (b s4 s62)) l)) l) (b (b (b (b s157 s46) l) (b (b (b s4 s163) (b s4 s163)) l)) (b s43 (b (b (b (b s10 s43) l) (b (b s1 s76) s1)) l))))) (by decide +kernel)
theorem t5205 : cover 65 (IBox.mk 1 4 1 4 11 4 6 3) = true :=
  cover_of_split t5183 t5204
theorem t5206 : cover 66 (IBox.mk 1 4 1 4 5 3 6 3) = true :=
  cover_of_split t5148 t5205
theorem t5207 : cover 67 (IBox.mk 1 4 0 3 5 3 6 3) = true :=
  cover_of_split t5099 t5206
theorem t5208 : cover 68 (IBox.mk 0 3 0 3 5 3 6 3) = true :=
  cover_of_split t5074 t5207
theorem t5209 : cover 68 (IBox.mk 0 3 0 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t5210 : cover 69 (IBox.mk 0 3 0 3 5 3 3 2) = true :=
  cover_of_split t5208 t5209
theorem t5211 : cover 70 (IBox.mk 0 3 0 3 2 2 3 2) = true :=
  cover_of_split t5065 t5210
theorem t5262 : cover 70 (IBox.mk 0 3 1 3 2 2 3 2) = true :=
  coverC_sound (c := (b (b (b l (b (b (b (b l (b (b (b s92 s13) (b (b l (b (b s1 s14) l)) s13)) l)) l) (b (b l (b (b (b (b l (b s22 l)) (b l (b (b s1 s70) l))) (b s13 (b l (b (b s70 s70) l)))) l)) s13)) l)) l) (b (b l (b (b (b (b l (b (b (b s13 (b l (b (b s70 s10) l))) (b s13 (b l (b (b s1 s14) l)))) l)) s13) (b (b l (b (b (b s1 (b l (b s15 l))) (b l (b l (b s22 l)))) l)) (b l (b (b l s70) l)))) l)) l))) (by decide +kernel)
theorem t5263 : cover 71 (IBox.mk 0 3 0 2 2 2 3 2) = true :=
  cover_of_split t5211 t5262
theorem t5274 : cover 66 (IBox.mk 2 4 0 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b s176 (b s4 s11)) s46) (b (b (b s4 (b s83 s84)) (b s4 (b s83 s16))) s25))) (by decide +kernel)
theorem t5301 : cover 63 (IBox.mk 4 5 1 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b s48 s25) (b s66 s48)) (b (b (b (b (b s50 s26) (b s91 s159)) (b (b s50 s63) (b (b s1 s11) s80))) s16) (b (b (b s166 s18) (b s166 s18)) (b (b s163 s135) (b s167 s13)))))) (by decide +kernel)
theorem t5330 : cover 63 (IBox.mk 5 5 1 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b s48 s25) (b s66 s9)) (b (b (b (b (b s50 s63) (b s94 s80)) (b (b s63 s63) s101)) s16) (b (b (b s166 s18) (b s166 s18)) (b (b (b s1 s49) s2) s208))))) (by decide +kernel)
theorem t5331 : cover 64 (IBox.mk 2 4 1 4 8 4 12 4) = true :=
  cover_of_split t5301 t5330
theorem t5332 : cover 64 (IBox.mk 2 4 1 4 8 4 13 4) = true :=
  coverC_sound (c := s30) (by decide +kernel)
theorem t5333 : cover 65 (IBox.mk 2 4 1 4 8 4 6 3) = true :=
  cover_of_split t5331 t5332
theorem t5366 : cover 63 (IBox.mk 4 5 1 4 9 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b s11 s11) s66) (b s16 (b s65 s65))) (b (b (b (b s105 s124) (b (b s201 s2) s124)) (b (b (b (b s9 l) (b s68 l)) (b s40 s182)) (b s164 s123))) (b s16 (b (b s220 s123) s146))))) (by decide +kernel)
theorem t5395 : cover 63 (IBox.mk 5 5 1 4 9 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b s11 s11) s66) (b s16 (b s65 s176))) (b (b (b (b s86 s124) (b s86 s124)) (b (b s164 (b s147 s40)) (b s164 s141))) (b s16 (b s146 s146))))) (by decide +kernel)
theorem t5396 : cover 64 (IBox.mk 2 4 1 4 9 4 12 4) = true :=
  cover_of_split t5366 t5395
theorem t5397 : cover 64 (IBox.mk 2 4 1 4 9 4 13 4) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t5398 : cover 65 (IBox.mk 2 4 1 4 9 4 6 3) = true :=
  cover_of_split t5396 t5397
theorem t5399 : cover 66 (IBox.mk 2 4 1 4 4 3 6 3) = true :=
  cover_of_split t5333 t5398
theorem t5400 : cover 67 (IBox.mk 2 4 0 3 4 3 6 3) = true :=
  cover_of_split t5274 t5399
theorem t5411 : cover 66 (IBox.mk 3 4 0 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s4 s11) (b s4 s11)) s4) (b (b (b s4 (b s83 s47)) (b s4 (b s83 s47))) s25))) (by decide +kernel)
theorem t5440 : cover 63 (IBox.mk 6 5 1 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b s48 s25) (b s64 s89)) (b (b (b (b s169 s101) (b s169 s101)) s16) (b (b (b s166 s18) (b s166 s18)) s175)))) (by decide +kernel)
theorem t5469 : cover 63 (IBox.mk 7 5 1 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b s48 s4) (b s64 s25)) (b (b (b (b s169 s101) (b s169 (b s61 s80))) s116) (b (b (b s166 s18) (b s166 s18)) s16)))) (by decide +kernel)
theorem t5470 : cover 64 (IBox.mk 3 4 1 4 8 4 12 4) = true :=
  cover_of_split t5440 t5469
theorem t5471 : cover 64 (IBox.mk 3 4 1 4 8 4 13 4) = true :=
  coverC_sound (c := s4) (by decide +kernel)
theorem t5472 : cover 65 (IBox.mk 3 4 1 4 8 4 6 3) = true :=
  cover_of_split t5470 t5471
theorem t5501 : cover 63 (IBox.mk 6 5 1 4 9 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b s30 s20) s64) (b s16 (b s176 s176))) (b (b (b (b s86 s124) (b s86 s124)) (b (b (b s85 (b s32 l)) s141) (b s200 (b s152 s40)))) (b s16 (b s146 s146))))) (by decide +kernel)
theorem t5528 : cover 63 (IBox.mk 7 5 1 4 9 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b s20 s33) (b s16 (b s2 s20))) (b s16 (b s176 s176))) (b (b (b (b s86 s124) (b s68 s105)) (b (b s205 s142) (b s221 (b s1 s147)))) (b s16 (b s146 s146))))) (by decide +kernel)
theorem t5529 : cover 64 (IBox.mk 3 4 1 4 9 4 12 4) = true :=
  cover_of_split t5501 t5528
theorem t5530 : cover 64 (IBox.mk 3 4 1 4 9 4 13 4) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t5531 : cover 65 (IBox.mk 3 4 1 4 9 4 6 3) = true :=
  cover_of_split t5529 t5530
theorem t5532 : cover 66 (IBox.mk 3 4 1 4 4 3 6 3) = true :=
  cover_of_split t5472 t5531
theorem t5533 : cover 67 (IBox.mk 3 4 0 3 4 3 6 3) = true :=
  cover_of_split t5411 t5532
theorem t5534 : cover 68 (IBox.mk 1 3 0 3 4 3 6 3) = true :=
  cover_of_split t5400 t5533
theorem t5535 : cover 68 (IBox.mk 1 3 0 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t5536 : cover 69 (IBox.mk 1 3 0 3 4 3 3 2) = true :=
  cover_of_split t5534 t5535
theorem t5557 : cover 66 (IBox.mk 2 4 0 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s4 (b s47 s69)) (b s4 (b s47 s69))) (b (b s1 s162) (b s1 s162))) (b (b (b s4 (b (b s1 s89) s26)) (b s4 (b (b s1 s157) s26))) (b (b s1 (b s85 (b s89 l))) (b s1 s164))))) (by decide +kernel)
theorem t5592 : cover 63 (IBox.mk 4 5 1 4 10 4 12 4) = true :=
  coverC_sound (c := (b (b (b s16 (b s56 s56)) (b s16 (b (b s4 (b s4 s5)) (b s4 (b s5 s24))))) (b (b s16 (b (b (b s203 (b s46 s16)) (b s40 (b s116 s73))) (b (b (b s16 s10) s56) (b s40 s83)))) (b s16 (b s174 s174))))) (by decide +kernel)
theorem t5623 : cover 63 (IBox.mk 5 5 1 4 10 4 12 4) = true :=
  coverC_sound (c := (b (b (b s16 (b s56 (b s4 s11))) (b s16 (b (b s4 (b s5 s26)) (b s4 (b s5 s26))))) (b (b s16 (b (b (b s140 s16) s187) (b (b s40 s11) s187))) (b s16 (b (b s102 s178) (b s102 s178)))))) (by decide +kernel)
theorem t5624 : cover 64 (IBox.mk 2 4 1 4 10 4 12 4) = true :=
  cover_of_split t5592 t5623
theorem t5627 : cover 64 (IBox.mk 2 4 1 4 10 4 13 4) = true :=
  coverC_sound (c := (b (b s205 s135) (b s162 s13))) (by decide +kernel)
theorem t5628 : cover 65 (IBox.mk 2 4 1 4 10 4 6 3) = true :=
  cover_of_split t5624 t5627
theorem t5655 : cover 63 (IBox.mk 4 5 1 4 11 4 12 4) = true :=
  coverC_sound (c := (b (b (b s84 (b (b s4 s166) (b s4 s166))) (b s1 (b (b s4 s86) (b s10 s136)))) (b (b s16 s218) (b s1 (b (b (b s201 s2) (b s156 s2)) (b s86 s86)))))) (by decide +kernel)
theorem t5674 : cover 63 (IBox.mk 5 5 1 4 11 4 12 4) = true :=
  coverC_sound (c := (b (b (b s46 (b (b s4 s166) (b s4 s166))) (b s1 (b s62 s62))) (b (b s16 s218) (b s1 (b (b s70 s70) s36))))) (by decide +kernel)
theorem t5675 : cover 64 (IBox.mk 2 4 1 4 11 4 12 4) = true :=
  cover_of_split t5655 t5674
theorem t5692 : cover 64 (IBox.mk 2 4 1 4 11 4 13 4) = true :=
  coverC_sound (c := (b (b (b s40 (b (b (b s4 s221) (b s4 (b s1 s49))) l)) (b s40 (b (b s208 (b s74 s1)) l))) (b (b s40 (b (b (b s4 s74) s157) l)) (b s147 (b s175 l))))) (by decide +kernel)
theorem t5693 : cover 65 (IBox.mk 2 4 1 4 11 4 6 3) = true :=
  cover_of_split t5675 t5692
theorem t5694 : cover 66 (IBox.mk 2 4 1 4 5 3 6 3) = true :=
  cover_of_split t5628 t5693
theorem t5695 : cover 67 (IBox.mk 2 4 0 3 5 3 6 3) = true :=
  cover_of_split t5557 t5694
theorem t5712 : cover 66 (IBox.mk 3 4 0 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s10 (b s47 (b s22 s25))) (b s4 (b (b s25 s23) (b s1 (b s2 s3))))) (b s170 s91)) (b (b (b s23 (b (b s1 s136) s26)) (b s23 (b s50 s26))) (b (b s1 (b s85 s82)) (b s1 s164))))) (by decide +kernel)
theorem t5743 : cover 63 (IBox.mk 6 5 1 4 10 4 12 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s4 (b s22 s4)) (b s4 s213))) (b s16 (b (b s4 (b s5 s26)) (b s4 (b s5 s26))))) (b (b s16 (b (b (b s40 s20) (b s40 s73)) (b (b s161 s4) s53))) (b s16 (b (b s18 s184) (b (b s5 s17) (b s2 s17))))))) (by decide +kernel)
theorem t5772 : cover 63 (IBox.mk 7 5 1 4 10 4 12 4) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s4 s213) s176)) (b s16 (b (b s4 (b s5 s26)) (b s4 (b s2 s201))))) (b (b s16 (b (b s227 s53) (b (b s82 s10) s53))) (b s16 (b (b (b s5 s17) (b s1 s180)) (b (b s2 s228) s127)))))) (by decide +kernel)
theorem t5773 : cover 64 (IBox.mk 3 4 1 4 10 4 12 4) = true :=
  cover_of_split t5743 t5772
theorem t5774 : cover 64 (IBox.mk 3 4 1 4 10 4 13 4) = true :=
  coverC_sound (c := (b s208 s136)) (by decide +kernel)
theorem t5775 : cover 65 (IBox.mk 3 4 1 4 10 4 6 3) = true :=
  cover_of_split t5773 t5774
theorem t5814 : cover 64 (IBox.mk 3 4 1 4 11 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b s4 (b (b s4 s165) (b s4 s165))) (b l (b s62 s62))) (b (b s4 (b (b (b s17 s228) s18) (b s98 (b s17 s180)))) (b l s192))) (b (b (b s4 (b (b s4 s105) (b s4 s105))) (b l (b s20 s4))) (b (b s4 (b (b s98 s98) (b (b s17 s13) s98))) (b l (b s36 s20)))))) (by decide +kernel)
theorem t5821 : cover 64 (IBox.mk 3 4 1 4 11 4 13 4) = true :=
  coverC_sound (c := (b (b (b s40 (b s47 l)) s141) (b (b s147 s40) (b s134 s40)))) (by decide +kernel)
theorem t5822 : cover 65 (IBox.mk 3 4 1 4 11 4 6 3) = true :=
  cover_of_split t5814 t5821
theorem t5823 : cover 66 (IBox.mk 3 4 1 4 5 3 6 3) = true :=
  cover_of_split t5775 t5822
theorem t5824 : cover 67 (IBox.mk 3 4 0 3 5 3 6 3) = true :=
  cover_of_split t5712 t5823
theorem t5825 : cover 68 (IBox.mk 1 3 0 3 5 3 6 3) = true :=
  cover_of_split t5695 t5824
theorem t5826 : cover 68 (IBox.mk 1 3 0 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t5827 : cover 69 (IBox.mk 1 3 0 3 5 3 3 2) = true :=
  cover_of_split t5825 t5826
theorem t5828 : cover 70 (IBox.mk 1 3 0 3 2 2 3 2) = true :=
  cover_of_split t5536 t5827
theorem t5845 : cover 63 (IBox.mk 4 5 2 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b s16 (b (b s10 s12) s7)) s1) (b (b (b (b s6 s17) (b s1 s14)) (b s18 (b s12 s17))) s16)) (b (b s92 l) (b (b l (b (b s1 s14) l)) l)))) (by decide +kernel)
theorem t5872 : cover 63 (IBox.mk 5 5 2 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b (b s178 (b s10 s207)) (b (b s159 s80) s96)) l) (b s218 s30)) (b (b (b s225 s130) l) (b (b s128 s128) l)))) (by decide +kernel)
theorem t5873 : cover 64 (IBox.mk 2 4 2 4 8 4 12 4) = true :=
  cover_of_split t5845 t5872
theorem t5874 : cover 64 (IBox.mk 2 4 2 4 8 4 13 4) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t5875 : cover 65 (IBox.mk 2 4 2 4 8 4 6 3) = true :=
  cover_of_split t5873 t5874
theorem t5894 : cover 63 (IBox.mk 4 5 2 4 9 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b (b s204 s22) s229) (b (b (b s1 s76) s1) s148)) (b s16 (b (b s123 (b s10 s70)) (b s123 (b s10 s76))))) (b (b (b l (b s22 l)) s13) s51))) (by decide +kernel)
theorem t5917 : cover 63 (IBox.mk 5 5 2 4 9 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b s229 s229) (b s148 (b s135 s1))) (b s16 (b (b s123 (b s1 s76)) (b s123 s78)))) (b (b (b (b s89 s22) (b s86 s46)) s30) s64))) (by decide +kernel)
theorem t5918 : cover 64 (IBox.mk 2 4 2 4 9 4 12 4) = true :=
  cover_of_split t5894 t5917
theorem t5919 : cover 64 (IBox.mk 2 4 2 4 9 4 13 4) = true :=
  coverC_sound (c := s73) (by decide +kernel)
theorem t5920 : cover 65 (IBox.mk 2 4 2 4 9 4 6 3) = true :=
  cover_of_split t5918 t5919
theorem t5921 : cover 66 (IBox.mk 2 4 2 4 4 3 6 3) = true :=
  cover_of_split t5875 t5920
theorem t5924 : cover 66 (IBox.mk 2 4 3 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b l (b (b (b s52 l) (b s92 l)) l)) l) (b (b l (b (b (b s74 l) s70) l)) l))) (by decide +kernel)
theorem t5925 : cover 67 (IBox.mk 2 4 1 3 4 3 6 3) = true :=
  cover_of_split t5921 t5924
theorem t5954 : cover 63 (IBox.mk 6 5 2 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b (b s2 s30) s80) s44) (b (b (b s4 s73) s80) s44)) l) (b (b (b s18 s184) (b s18 s184)) s30)) (b (b s190 l) (b (b s128 (b s199 s4)) l)))) (by decide +kernel)
theorem t5979 : cover 63 (IBox.mk 7 5 2 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b s83 s80) s108) (b (b s49 s159) s213)) l) (b (b (b s18 s184) (b s18 s184)) s30)) (b (b s190 l) (b (b s103 s16) l)))) (by decide +kernel)
theorem t5980 : cover 64 (IBox.mk 3 4 2 4 8 4 12 4) = true :=
  cover_of_split t5954 t5979
theorem t5981 : cover 64 (IBox.mk 3 4 2 4 8 4 13 4) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t5982 : cover 65 (IBox.mk 3 4 2 4 8 4 6 3) = true :=
  cover_of_split t5980 t5981
theorem t6025 : cover 64 (IBox.mk 3 4 2 4 9 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b (b s229 s229) s175) (b s16 (b (b (b s147 s40) s78) (b s141 s189)))) (b (b (b (b s86 s4) (b s86 s4)) s10) s64)) (b (b (b (b s229 s229) s16) (b s16 (b (b s141 s13) (b s141 s2)))) (b (b (b (b s86 s4) (b s219 s4)) l) s121)))) (by decide +kernel)
theorem t6026 : cover 64 (IBox.mk 3 4 2 4 9 4 13 4) = true :=
  coverC_sound (c := s1) (by decide +kernel)
theorem t6027 : cover 65 (IBox.mk 3 4 2 4 9 4 6 3) = true :=
  cover_of_split t6025 t6026
theorem t6028 : cover 66 (IBox.mk 3 4 2 4 4 3 6 3) = true :=
  cover_of_split t5982 t6027
theorem t6055 : cover 66 (IBox.mk 3 4 3 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s72 s115) (b s70 s70)) (b (b s72 s181) s205)) l) (b (b (b (b s42 s40) (b (b s74 l) s70)) (b (b s42 s40) s230)) l))) (by decide +kernel)
theorem t6056 : cover 67 (IBox.mk 3 4 1 3 4 3 6 3) = true :=
  cover_of_split t6028 t6055
theorem t6057 : cover 68 (IBox.mk 1 3 1 3 4 3 6 3) = true :=
  cover_of_split t5925 t6056
theorem t6058 : cover 68 (IBox.mk 1 3 1 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t6059 : cover 69 (IBox.mk 1 3 1 3 4 3 3 2) = true :=
  cover_of_split t6057 t6058
theorem t6104 : cover 65 (IBox.mk 2 4 2 4 10 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b (b s187 (b s70 s10)) (b s187 (b s40 s22)))) (b s16 (b (b s154 s4) (b s154 s4)))) (b (b s13 (b l (b (b s70 s10) l))) (b s13 s92))) (b (b (b s16 (b (b s187 s53) s54)) (b s16 (b (b (b s10 s74) s4) s103))) (b (b s16 (b (b (b s73 s10) s1) (b s20 s1))) s88))) s116)) (by decide +kernel)
theorem t6139 : cover 65 (IBox.mk 2 4 2 4 11 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s11 (b (b s18 (b s1 s14)) (b s18 s127))) (b s1 (b (b s86 s22) (b s219 s22)))) (b s170 (b l s74))) (b (b (b s44 (b (b (b s180 s17) s127) (b s184 s91))) (b s1 s192)) (b (b s2 s64) (b l s117)))) s149)) (by decide +kernel)
theorem t6140 : cover 66 (IBox.mk 2 4 2 4 5 3 6 3) = true :=
  cover_of_split t6104 t6139
theorem t6143 : cover 66 (IBox.mk 2 4 3 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b l (b (b s51 s51) l)) l) (b (b l (b (b s170 s14) l)) s1))) (by decide +kernel)
theorem t6144 : cover 67 (IBox.mk 2 4 1 3 5 3 6 3) = true :=
  cover_of_split t6140 t6143
theorem t6187 : cover 65 (IBox.mk 3 4 2 4 10 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b s54 s54)) s88) (b (b s16 (b (b s20 s1) s136)) s88)) (b (b (b s16 (b (b s53 (b s147 s10)) (b s53 s77))) s88) (b (b s16 s210) (b s16 s143)))) s30)) (by decide +kernel)
theorem t6214 : cover 65 (IBox.mk 3 4 2 4 11 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s4 (b (b s184 s23) (b (b s31 s207) s4))) (b l s192)) (b (b s10 s64) (b l (b s30 s4)))) (b (b (b s10 (b (b (b s31 s5) s4) (b s157 s4))) (b l s225)) (b (b s1 s64) s17))) (b s136 s4))) (by decide +kernel)
theorem t6215 : cover 66 (IBox.mk 3 4 2 4 5 3 6 3) = true :=
  cover_of_split t6187 t6214
theorem t6242 : cover 66 (IBox.mk 3 4 3 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s121 s64) (b s70 s70)) (b (b s121 s64) s123)) l) (b (b (b (b (b s1 (b s84 s83)) s17) (b s91 s14)) (b (b (b s1 (b s83 s83)) s17) s178)) s1))) (by decide +kernel)
theorem t6243 : cover 67 (IBox.mk 3 4 1 3 5 3 6 3) = true :=
  cover_of_split t6215 t6242
theorem t6244 : cover 68 (IBox.mk 1 3 1 3 5 3 6 3) = true :=
  cover_of_split t6144 t6243
theorem t6245 : cover 68 (IBox.mk 1 3 1 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t6246 : cover 69 (IBox.mk 1 3 1 3 5 3 3 2) = true :=
  cover_of_split t6244 t6245
theorem t6247 : cover 70 (IBox.mk 1 3 1 3 2 2 3 2) = true :=
  cover_of_split t6059 t6246
theorem t6248 : cover 71 (IBox.mk 1 3 0 2 2 2 3 2) = true :=
  cover_of_split t5828 t6247
theorem t6249 : cover 72 (IBox.mk 0 2 0 2 2 2 3 2) = true :=
  cover_of_split t5263 t6248
theorem t6250 : cover 73 (IBox.mk 0 2 0 2 2 2 1 1) = true :=
  cover_of_split t4982 t6249
theorem t6279 : cover 72 (IBox.mk 0 2 0 2 3 2 2 2) = true :=
  coverC_sound (c := (b (b (b (b s1 (b (b s87 l) (b s124 s87))) s12) (b (b l (b l (b s22 l))) s14)) (b (b (b l (b s231 (b s232 (b s180 l)))) s17) (b (b l (b (b s233 s22) s226)) s31)))) (by decide +kernel)
theorem t6296 : cover 67 (IBox.mk 0 4 0 3 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s10 (b s23 (b s3 s6))) (b l (b s1 s62))) (b (b s49 (b s48 (b s6 s14))) (b s10 (b s30 (b s219 (b s24 s2)))))) l)) (by decide +kernel)
theorem t6335 : cover 66 (IBox.mk 1 4 0 4 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s23 (b s26 s17)) (b (b s2 s3) (b s26 s17))) (b (b s1 (b (b s51 l) (b (b s2 s3) l))) (b s13 (b (b s23 l) (b s9 l))))) (b (b (b s48 (b s17 s228)) (b (b s201 s5) s98)) (b (b s106 (b (b (b s151 s151) s1) (b (b (b s1 s172) (b s1 (b s5 s26))) s4))) (b (b s10 s83) (b (b (b s151 (b s1 (b s2 s3))) l) (b (b (b s2 (b s5 s26)) (b s4 s166)) s4))))))) (by decide +kernel)
theorem t6374 : cover 65 (IBox.mk 1 4 1 4 12 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b s12 s12) l) (b s18 (b s12 s12))) (b (b (b (b (b s49 (b s4 (b s38 s38))) l) (b (b s22 s99) l)) l) (b (b (b (b (b s44 (b (b s32 l) s85)) (b s4 (b s40 s85))) l) (b (b (b s20 (b s49 s49)) (b s30 (b s49 s49))) l)) (b (b (b (b (b s43 s43) l) (b s123 (b s134 s43))) l) (b (b (b (b s43 s43) l) (b s123 (b s43 s43))) l)))))) (by decide +kernel)
theorem t6415 : cover 65 (IBox.mk 1 4 1 4 13 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b s12 s12) l) (b (b s17 s207) (b s12 s3))) (b (b (b (b (b (b (b s2 s3) l) (b (b s4 s201) s11)) l) (b (b (b (b s6 s6) l) (b s18 (b s31 s12))) l)) l) (b (b (b (b (b (b s1 s207) s11) (b s79 s44)) l) (b (b (b s18 s184) (b s18 (b s5 s31))) l)) (b (b (b (b s35 l) s130) l) (b (b (b s7 l) (b s23 s10)) l)))))) (by decide +kernel)
theorem t6416 : cover 66 (IBox.mk 1 4 1 4 6 3 6 3) = true :=
  cover_of_split t6374 t6415
theorem t6417 : cover 67 (IBox.mk 1 4 0 3 6 3 6 3) = true :=
  cover_of_split t6335 t6416
theorem t6418 : cover 68 (IBox.mk 0 3 0 3 6 3 6 3) = true :=
  cover_of_split t6296 t6417
theorem t6419 : cover 68 (IBox.mk 0 3 0 3 6 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t6420 : cover 69 (IBox.mk 0 3 0 3 6 3 3 2) = true :=
  cover_of_split t6418 t6419
theorem t6433 : cover 67 (IBox.mk 0 4 0 3 7 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s10 s36) (b s10 (b s49 (b (b s126 s5) (b s5 s3))))) (b s1 (b l s92))) l)) (by decide +kernel)
theorem t6462 : cover 66 (IBox.mk 1 4 0 4 7 3 6 3) = true :=
  coverC_sound (c := (b (b s192 (b (b s82 (b (b (b (b s1 s166) (b s10 s166)) s16) (b (b (b s1 s105) (b s1 s86)) s16))) (b (b s83 l) (b (b (b (b s4 s166) (b s4 s165)) s16) (b (b (b s1 s70) s33) s16))))) (b s1 (b s92 l)))) (by decide +kernel)
theorem t6493 : cover 66 (IBox.mk 1 4 1 4 7 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s22 l) s44) (b (b (b (b (b (b (b s6 s31) l) (b (b s17 s31) s89)) s1) (b (b s85 s35) s1)) l) (b (b (b (b (b (b s180 s5) s86) (b s204 s22)) s1) (b (b s35 s35) s1)) (b (b (b (b s22 l) s4) l) s43)))) (b s1 (b (b (b (b s11 s1) l) l) (b (b s140 l) (b s43 l)))))) (by decide +kernel)
theorem t6494 : cover 67 (IBox.mk 1 4 0 3 7 3 6 3) = true :=
  cover_of_split t6462 t6493
theorem t6495 : cover 68 (IBox.mk 0 3 0 3 7 3 6 3) = true :=
  cover_of_split t6433 t6494
theorem t6496 : cover 68 (IBox.mk 0 3 0 3 7 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t6497 : cover 69 (IBox.mk 0 3 0 3 7 3 3 2) = true :=
  cover_of_split t6495 t6496
theorem t6498 : cover 70 (IBox.mk 0 3 0 3 3 2 3 2) = true :=
  cover_of_split t6420 t6497
theorem t6521 : cover 70 (IBox.mk 0 3 1 3 3 2 3 2) = true :=
  coverC_sound (c := (b (b (b l (b (b (b (b l (b s15 l)) (b l (b (b s70 (b (b l (b (b s70 s10) l)) l)) l))) (b (b l (b s113 l)) (b l (b (b (b s92 l) s70) l)))) l)) l) (b (b l (b (b (b s13 (b l (b (b s70 s70) l))) (b l s189)) l)) l))) (by decide +kernel)
theorem t6522 : cover 71 (IBox.mk 0 3 0 2 3 2 3 2) = true :=
  cover_of_split t6498 t6521
theorem t6539 : cover 65 (IBox.mk 2 4 0 4 12 4 6 3) = true :=
  coverC_sound (c := (b (b (b s172 (b (b l s32) s17)) (b s172 s18)) (b (b s13 (b s85 (b (b s5 s50) l))) (b s13 (b (b (b s2 s3) l) (b s100 l)))))) (by decide +kernel)
theorem t6566 : cover 65 (IBox.mk 2 4 0 4 13 4 6 3) = true :=
  coverC_sound (c := (b (b (b s86 (b s17 s13)) (b s86 (b s228 s2))) (b (b (b s83 s139) (b (b (b (b s1 s79) (b s2 s79)) l) (b (b (b s4 s166) (b s23 (b s26 s17))) s1))) (b (b s49 s139) (b (b (b (b s2 s23) s32) l) (b (b (b s23 (b s201 s17)) (b s25 (b s5 s207))) l)))))) (by decide +kernel)
theorem t6567 : cover 66 (IBox.mk 2 4 0 4 6 3 6 3) = true :=
  cover_of_split t6539 t6566
theorem t6574 : cover 64 (IBox.mk 2 4 1 4 12 4 12 4) = true :=
  coverC_sound (c := s218) (by decide +kernel)
theorem t6605 : cover 63 (IBox.mk 4 5 1 4 12 4 13 4) = true :=
  coverC_sound (c := (b (b (b (b (b s4 (b s40 s85)) (b s4 (b s85 s82))) l) (b (b (b s44 (b s49 s49)) (b s4 s213)) l)) (b (b (b (b s123 (b s10 s147)) (b s123 s78)) l) (b (b s146 (b s187 s187)) l)))) (by decide +kernel)
theorem t6636 : cover 63 (IBox.mk 5 5 1 4 12 4 13 4) = true :=
  coverC_sound (c := (b (b (b (b (b s4 (b s85 s49)) (b s4 (b s49 s49))) l) (b (b (b s4 s213) (b s4 s213)) l)) (b (b (b (b (b s134 s40) s78) (b s200 s78)) l) (b (b (b (b s40 s73) (b s40 s73)) s54) l)))) (by decide +kernel)
theorem t6637 : cover 64 (IBox.mk 2 4 1 4 12 4 13 4) = true :=
  cover_of_split t6605 t6636
theorem t6638 : cover 65 (IBox.mk 2 4 1 4 12 4 6 3) = true :=
  cover_of_split t6574 t6637
theorem t6673 : cover 65 (IBox.mk 2 4 1 4 13 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b s17 s13) s124) s179) (b (b (b (b (b (b s23 s44) s45) l) (b (b (b s184 (b s13 s5)) (b (b s207 s31) s157)) l)) (b (b s190 l) (b (b (b s23 s10) s116) l))) (b (b s115 (b (b (b s48 s23) (b s172 s23)) l)) (b s115 s182))))) (by decide +kernel)
theorem t6674 : cover 66 (IBox.mk 2 4 1 4 6 3 6 3) = true :=
  cover_of_split t6638 t6673
theorem t6675 : cover 67 (IBox.mk 2 4 0 3 6 3 6 3) = true :=
  cover_of_split t6567 t6674
theorem t6718 : cover 66 (IBox.mk 3 4 0 4 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s3 s5) s18) (b s48 s18)) (b (b s30 (b (b s9 l) (b s100 l))) (b s162 (b (b s48 l) (b (b s50 s32) l))))) (b (b (b s86 (b s201 s2)) (b s86 s219)) (b (b (b (b s23 l) (b s25 s10)) (b s115 (b (b (b (b s2 s3) s48) (b s157 s172)) l))) (b s164 (b s115 (b (b (b s89 s23) (b s25 s23)) l))))))) (by decide +kernel)
theorem t6767 : cover 65 (IBox.mk 3 4 1 4 12 4 6 3) = true :=
  coverC_sound (c := (b s218 (b (b (b (b (b (b s4 (b s49 s49)) (b s4 (b s73 s49))) l) (b (b (b s4 (b s73 s10)) s176) l)) (b (b (b (b s205 s13) (b (b s10 s134) s2)) l) (b (b (b (b s161 s10) (b s147 s10)) (b s213 s224)) l))) (b (b (b (b (b s4 s162) (b s4 s92)) l) (b (b s45 s45) l)) (b (b (b s208 (b s74 s1)) l) (b (b (b (b s73 s1) s44) s130) l)))))) (by decide +kernel)
theorem t6788 : cover 65 (IBox.mk 3 4 1 4 13 4 6 3) = true :=
  coverC_sound (c := (b (b (b s124 (b s180 s2)) (b s37 s37)) (b (b (b s115 (b (b s103 (b s23 s10)) l)) (b s234 (b s225 l))) (b (b s115 (b (b (b s23 s10) s44) l)) (b s234 s40))))) (by decide +kernel)
theorem t6789 : cover 66 (IBox.mk 3 4 1 4 6 3 6 3) = true :=
  cover_of_split t6767 t6788
theorem t6790 : cover 67 (IBox.mk 3 4 0 3 6 3 6 3) = true :=
  cover_of_split t6718 t6789
theorem t6791 : cover 68 (IBox.mk 1 3 0 3 6 3 6 3) = true :=
  cover_of_split t6675 t6790
theorem t6792 : cover 68 (IBox.mk 1 3 0 3 6 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t6793 : cover 69 (IBox.mk 1 3 0 3 6 3 3 2) = true :=
  cover_of_split t6791 t6792
theorem t6840 : cover 67 (IBox.mk 2 4 0 3 7 3 6 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b s139 l) (b (b (b (b s25 s98) (b s25 (b s207 s2))) s30) (b (b s33 s4) s16))) (b (b s47 l) (b (b (b (b s25 s86) (b s25 s136)) s44) s69)))) s2) (b (b s16 (b (b (b (b (b (b s86 s22) (b s68 s22)) s1) s140) s123) (b (b (b (b s35 s35) l) s40) s123))) (b s1 (b (b (b s140 l) (b s76 l)) (b (b s40 l) s152)))))) (by decide +kernel)
theorem t6867 : cover 67 (IBox.mk 3 4 0 3 7 3 6 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b (b (b s25 s23) l) (b (b s192 s4) s69)) (b s49 (b (b (b s108 s4) s1) s47)))) l) (b (b s16 (b (b (b (b s225 l) s40) (b s40 s147)) (b s123 (b s40 s134)))) (b l (b (b (b s49 l) s73) (b s152 s1)))))) (by decide +kernel)
theorem t6868 : cover 68 (IBox.mk 1 3 0 3 7 3 6 3) = true :=
  cover_of_split t6840 t6867
theorem t6869 : cover 68 (IBox.mk 1 3 0 3 7 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t6870 : cover 69 (IBox.mk 1 3 0 3 7 3 3 2) = true :=
  cover_of_split t6868 t6869
theorem t6871 : cover 70 (IBox.mk 1 3 0 3 3 2 3 2) = true :=
  cover_of_split t6793 t6870
theorem t6914 : cover 67 (IBox.mk 2 4 1 3 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s18 s15) s19) (b (b (b s40 (b (b (b (b s152 s134) s1) (b s162 s1)) l)) (b l s70)) (b (b s40 (b s210 l)) s135))) (b (b (b s124 (b s14 l)) (b s124 s204)) (b (b (b (b (b (b s44 s1) s44) l) s40) (b s70 s70)) (b s230 (b s147 s40))))) (b (b (b l (b s15 l)) s13) (b (b l (b s22 l)) (b l s70))))) (by decide +kernel)
theorem t6939 : cover 66 (IBox.mk 3 4 2 4 6 3 6 3) = true :=
  coverC_sound (c := (b (b s218 (b (b (b s76 (b s175 l)) s13) (b s141 s1))) (b (b (b (b s207 l) s37) (b s70 s22)) (b s209 (b s123 (b s76 s76)))))) (by decide +kernel)
theorem t6952 : cover 66 (IBox.mk 3 4 3 4 6 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s18 s15) (b s18 (b s17 s180))) s30) (b s192 (b s136 s4)))) (by decide +kernel)
theorem t6953 : cover 67 (IBox.mk 3 4 1 3 6 3 6 3) = true :=
  cover_of_split t6939 t6952
theorem t6954 : cover 68 (IBox.mk 1 3 1 3 6 3 6 3) = true :=
  cover_of_split t6914 t6953
theorem t6955 : cover 68 (IBox.mk 1 3 1 3 6 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t6956 : cover 69 (IBox.mk 1 3 1 3 6 3 3 2) = true :=
  cover_of_split t6954 t6955
theorem t6981 : cover 69 (IBox.mk 1 3 1 3 7 3 3 2) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b (b (b s40 s76) (b s70 s10)) (b (b s40 s134) (b s134 s10)))) (b l (b s152 s10))) (b s51 l)) (b (b (b s16 (b (b s53 s152) (b s77 s73))) s207) s115)) l)) (by decide +kernel)
theorem t6982 : cover 70 (IBox.mk 1 3 1 3 3 2 3 2) = true :=
  cover_of_split t6956 t6981
theorem t6983 : cover 71 (IBox.mk 1 3 0 2 3 2 3 2) = true :=
  cover_of_split t6871 t6982
theorem t6984 : cover 72 (IBox.mk 0 2 0 2 3 2 3 2) = true :=
  cover_of_split t6522 t6983
theorem t6985 : cover 73 (IBox.mk 0 2 0 2 3 2 1 1) = true :=
  cover_of_split t6279 t6984
theorem t6986 : cover 74 (IBox.mk 0 2 0 2 1 1 1 1) = true :=
  cover_of_split t6250 t6985
theorem t7027 : cover 74 (IBox.mk 0 2 1 2 1 1 1 1) = true :=
  coverC_sound (c := (b (b (b l (b (b (b s13 (b l (b (b (b s13 (b l (b s15 l))) (b s1 (b l (b s22 l)))) l))) (b s13 (b l (b s15 l)))) l)) (b l (b (b (b (b l (b (b s70 (b (b l (b (b s70 s70) l)) l)) l)) l) (b (b l (b (b (b (b l (b (b s70 s70) l)) l) (b s92 l)) l)) l)) l))) (b (b l (b (b (b l (b l (b s22 l))) l) l)) (b l (b (b (b (b l (b (b (b (b l (b s113 l)) l) s70) l)) l) (b (b l (b (b s70 l) l)) l)) l))))) (by decide +kernel)
theorem t7028 : cover 75 (IBox.mk 0 2 0 1 1 1 1 1) = true :=
  cover_of_split t6986 t7027
theorem t7029 : cover 68 (IBox.mk 2 3 0 3 4 3 4 3) = true :=
  coverC_sound (c := s95) (by decide +kernel)
theorem t7052 : cover 67 (IBox.mk 4 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s84 (b (b s4 s48) (b s2 s48))) (b s25 (b s62 s33))) (b (b s16 (b (b s18 s102) (b s18 s102))) (b s16 (b (b s86 s124) (b s86 s124)))))) (by decide +kernel)
theorem t7075 : cover 67 (IBox.mk 5 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s25 (b (b s2 s48) s63)) (b s25 s34)) (b (b s16 (b (b s18 s102) (b s18 s102))) (b s16 (b (b s219 s105) (b s219 s105)))))) (by decide +kernel)
theorem t7076 : cover 68 (IBox.mk 2 3 0 3 4 3 5 3) = true :=
  cover_of_split t7052 t7075
theorem t7077 : cover 69 (IBox.mk 2 3 0 3 4 3 2 2) = true :=
  cover_of_split t7029 t7076
theorem t7086 : cover 69 (IBox.mk 2 3 0 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 (b s174 s19))) (by decide +kernel)
theorem t7087 : cover 70 (IBox.mk 2 3 0 3 2 2 2 2) = true :=
  cover_of_split t7077 t7086
theorem t7088 : cover 68 (IBox.mk 2 3 1 3 4 3 4 3) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t7117 : cover 67 (IBox.mk 4 4 1 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b (b s102 s18) (b s102 s18))) (b s16 (b (b s124 s86) (b s124 s219)))) (b (b s16 s218) (b s4 (b s226 s226))))) (by decide +kernel)
theorem t7146 : cover 67 (IBox.mk 5 4 1 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b s174 s174)) (b s16 (b (b s124 s219) (b s124 s219)))) (b (b s16 s218) (b s20 (b s226 s226))))) (by decide +kernel)
theorem t7147 : cover 68 (IBox.mk 2 3 1 3 4 3 5 3) = true :=
  cover_of_split t7117 t7146
theorem t7148 : cover 69 (IBox.mk 2 3 1 3 4 3 2 2) = true :=
  cover_of_split t7088 t7147
theorem t7157 : cover 69 (IBox.mk 2 3 1 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 s218)) (by decide +kernel)
theorem t7158 : cover 70 (IBox.mk 2 3 1 3 2 2 2 2) = true :=
  cover_of_split t7148 t7157
theorem t7159 : cover 71 (IBox.mk 2 3 0 2 2 2 2 2) = true :=
  cover_of_split t7087 t7158
theorem t7160 : cover 68 (IBox.mk 3 3 0 3 4 3 4 3) = true :=
  coverC_sound (c := (b s62 s62)) (by decide +kernel)
theorem t7181 : cover 67 (IBox.mk 6 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s25 (b s59 s63)) (b s25 (b s33 s20))) (b (b s16 (b (b s18 s102) (b s18 s102))) (b s16 (b (b s219 s105) (b s219 s105)))))) (by decide +kernel)
theorem t7200 : cover 67 (IBox.mk 7 4 0 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s25 s100) (b s25 (b s20 s4))) (b (b s16 (b (b s18 s102) (b s18 s102))) (b s16 (b (b s136 s105) (b s46 s105)))))) (by decide +kernel)
theorem t7201 : cover 68 (IBox.mk 3 3 0 3 4 3 5 3) = true :=
  cover_of_split t7181 t7200
theorem t7202 : cover 69 (IBox.mk 3 3 0 3 4 3 2 2) = true :=
  cover_of_split t7160 t7201
theorem t7211 : cover 69 (IBox.mk 3 3 0 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 s218)) (by decide +kernel)
theorem t7212 : cover 70 (IBox.mk 3 3 0 3 2 2 2 2) = true :=
  cover_of_split t7202 t7211
theorem t7213 : cover 68 (IBox.mk 3 3 1 3 4 3 4 3) = true :=
  coverC_sound (c := s130) (by decide +kernel)
theorem t7246 : cover 67 (IBox.mk 6 4 1 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b s174 s174)) (b s16 (b (b s124 (b s31 s1)) (b s124 (b s31 s1))))) (b (b s16 (b s19 (b s102 s18))) (b s30 (b s226 s226))))) (by decide +kernel)
theorem t7279 : cover 67 (IBox.mk 7 4 1 3 4 3 5 3) = true :=
  coverC_sound (c := (b (b (b s16 (b s174 s174)) (b s16 (b (b s124 (b s31 s1)) (b s124 (b s31 s1))))) (b (b s16 (b (b s102 s18) s174)) (b s30 (b s226 s226))))) (by decide +kernel)
theorem t7280 : cover 68 (IBox.mk 3 3 1 3 4 3 5 3) = true :=
  cover_of_split t7246 t7279
theorem t7281 : cover 69 (IBox.mk 3 3 1 3 4 3 2 2) = true :=
  cover_of_split t7213 t7280
theorem t7290 : cover 69 (IBox.mk 3 3 1 3 5 3 2 2) = true :=
  coverC_sound (c := (b s16 s218)) (by decide +kernel)
theorem t7291 : cover 70 (IBox.mk 3 3 1 3 2 2 2 2) = true :=
  cover_of_split t7281 t7290
theorem t7292 : cover 71 (IBox.mk 3 3 0 2 2 2 2 2) = true :=
  cover_of_split t7212 t7291
theorem t7293 : cover 72 (IBox.mk 1 2 0 2 2 2 2 2) = true :=
  cover_of_split t7159 t7292
theorem t7306 : cover 66 (IBox.mk 4 4 0 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s4 (b s10 s83)) (b s1 (b s10 s83))) s1) (b (b (b s4 (b s83 s47)) (b s2 (b s16 s47))) s84))) (by decide +kernel)
theorem t7335 : cover 63 (IBox.mk 8 5 1 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b s48 s4) (b s64 s25)) (b (b (b (b (b s50 s26) s195) (b (b s20 s26) (b s171 s80))) s4) (b (b (b s166 s18) (b s166 s18)) s16)))) (by decide +kernel)
theorem t7360 : cover 63 (IBox.mk 9 5 1 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b s66 s1) (b s64 s25)) (b (b (b (b (b s4 s26) (b s47 s80)) (b s235 (b (b s25 s10) (b s1 s84)))) s4) (b (b (b s166 s18) (b s166 s18)) s16)))) (by decide +kernel)
theorem t7361 : cover 64 (IBox.mk 4 4 1 4 8 4 12 4) = true :=
  cover_of_split t7335 t7360
theorem t7362 : cover 64 (IBox.mk 4 4 1 4 8 4 13 4) = true :=
  coverC_sound (c := s10) (by decide +kernel)
theorem t7363 : cover 65 (IBox.mk 4 4 1 4 8 4 6 3) = true :=
  cover_of_split t7361 t7362
theorem t7390 : cover 63 (IBox.mk 8 5 1 4 9 4 12 4) = true :=
  coverC_sound (c := (b (b (b s34 (b s157 s91)) (b s16 (b s176 (b s4 s162)))) (b (b (b (b s25 s105) (b s46 s105)) (b (b (b s1 s49) s92) (b s74 s92))) (b s16 (b s146 s146))))) (by decide +kernel)
theorem t7413 : cover 63 (IBox.mk 9 5 1 4 9 4 12 4) = true :=
  coverC_sound (c := (b (b (b s34 s16) (b s16 (b (b s4 s162) (b s4 s162)))) (b (b (b (b s46 s105) (b s46 s105)) (b (b s13 s74) s157)) (b s16 (b (b (b s82 s40) s123) (b s200 (b s82 s40))))))) (by decide +kernel)
theorem t7414 : cover 64 (IBox.mk 4 4 1 4 9 4 12 4) = true :=
  cover_of_split t7390 t7413
theorem t7415 : cover 64 (IBox.mk 4 4 1 4 9 4 13 4) = true :=
  coverC_sound (c := s16) (by decide +kernel)
theorem t7416 : cover 65 (IBox.mk 4 4 1 4 9 4 6 3) = true :=
  cover_of_split t7414 t7415
theorem t7417 : cover 66 (IBox.mk 4 4 1 4 4 3 6 3) = true :=
  cover_of_split t7363 t7416
theorem t7418 : cover 67 (IBox.mk 4 4 0 3 4 3 6 3) = true :=
  cover_of_split t7306 t7417
theorem t7427 : cover 66 (IBox.mk 5 4 0 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s1 (b s10 s83)) s159) l) (b (b (b s2 (b s16 s47)) s80) s4))) (by decide +kernel)
theorem t7450 : cover 63 (IBox.mk 10 5 1 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b s66 l) (b (b s16 s110) s4)) (b (b (b (b (b s10 s13) (b s139 s63)) (b s96 (b s85 s50))) s10) (b (b (b s166 s18) (b (b s201 s26) s18)) s16)))) (by decide +kernel)
theorem t7471 : cover 63 (IBox.mk 11 5 1 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b s66 l) (b (b s110 s110) s10)) (b (b (b (b s44 (b s85 s20)) (b s44 (b s85 s4))) l) (b (b (b (b s5 s26) (b s228 s17)) (b (b s13 s26) (b s201 s17))) s46)))) (by decide +kernel)
theorem t7472 : cover 64 (IBox.mk 5 4 1 4 8 4 12 4) = true :=
  cover_of_split t7450 t7471
theorem t7473 : cover 64 (IBox.mk 5 4 1 4 8 4 13 4) = true :=
  coverC_sound (c := s1) (by decide +kernel)
theorem t7474 : cover 65 (IBox.mk 5 4 1 4 8 4 6 3) = true :=
  cover_of_split t7472 t7473
theorem t7513 : cover 65 (IBox.mk 5 4 1 4 9 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s33 s20) s16) (b s16 (b (b s2 s162) (b s2 s92)))) (b (b (b (b s46 (b s201 s2)) (b s46 s86)) s103) (b s16 (b (b s205 s200) (b s221 s205))))) (b (b (b s95 s16) (b s16 (b s157 s23))) (b (b (b (b s22 s86) (b s22 s86)) s16) (b s16 (b (b (b s1 s49) s221) (b s13 (b s1 s49))))))) s84)) (by decide +kernel)
theorem t7514 : cover 66 (IBox.mk 5 4 1 4 4 3 6 3) = true :=
  cover_of_split t7474 t7513
theorem t7515 : cover 67 (IBox.mk 5 4 0 3 4 3 6 3) = true :=
  cover_of_split t7427 t7514
theorem t7516 : cover 68 (IBox.mk 2 3 0 3 4 3 6 3) = true :=
  cover_of_split t7418 t7515
theorem t7517 : cover 68 (IBox.mk 2 3 0 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t7518 : cover 69 (IBox.mk 2 3 0 3 4 3 3 2) = true :=
  cover_of_split t7516 t7517
theorem t7533 : cover 66 (IBox.mk 4 4 0 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s4 (b s69 s63)) (b s2 (b s59 s50))) s16) (b (b (b s23 (b s151 s26)) (b s23 s169)) (b (b s1 s163) (b s1 s163))))) (by decide +kernel)
theorem t7574 : cover 65 (IBox.mk 4 4 1 4 10 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b s45 s45)) (b s16 (b (b s4 s79) (b s4 s91)))) (b (b s16 (b (b s213 s53) (b s213 (b s161 s10)))) (b s16 (b (b s172 s79) (b s79 s91))))) (b (b (b s16 (b s45 s45)) (b s16 (b s110 s16))) (b (b s16 (b (b s213 s227) (b s44 (b s82 s10)))) (b s16 (b s222 s16))))) (b s136 s4))) (by decide +kernel)
theorem t7617 : cover 65 (IBox.mk 4 4 1 4 11 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s1 (b (b s4 s105) (b s10 (b s201 s2)))) s17) (b (b s10 (b s179 s179)) s17)) (b (b (b s1 (b (b s10 s86) s236)) s17) (b (b s1 (b (b (b s201 s2) (b s156 s2)) (b s86 s86))) s17))) (b (b s200 s200) (b s200 (b s10 s147))))) (by decide +kernel)
theorem t7618 : cover 66 (IBox.mk 4 4 1 4 5 3 6 3) = true :=
  cover_of_split t7574 t7617
theorem t7619 : cover 67 (IBox.mk 4 4 0 3 5 3 6 3) = true :=
  cover_of_split t7533 t7618
theorem t7636 : cover 66 (IBox.mk 5 4 0 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s2 (b s63 s50)) (b s2 (b s4 s50))) s25) (b (b (b s25 (b s26 s17)) (b (b s2 s3) (b s26 s17))) (b (b s2 s221) (b s13 s92))))) (by decide +kernel)
theorem t7673 : cover 65 (IBox.mk 5 4 1 4 10 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b s45 s45)) (b s25 s64)) (b (b s16 (b (b s44 s213) (b s44 s213))) s88)) (b (b (b s16 (b s45 s45)) (b s25 (b s16 s11))) (b (b s16 (b (b s44 s224) s130)) s88))) s16)) (by decide +kernel)
theorem t7696 : cover 65 (IBox.mk 5 4 1 4 11 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s1 s34) s17) (b (b s1 (b (b s219 s86) (b s22 s46))) s17)) (b (b (b s1 s95) s17) (b (b s1 (b s62 s30)) s17))) (b (b (b s10 (b s83 l)) s135) (b s92 s92)))) (by decide +kernel)
theorem t7697 : cover 66 (IBox.mk 5 4 1 4 5 3 6 3) = true :=
  cover_of_split t7673 t7696
theorem t7698 : cover 67 (IBox.mk 5 4 0 3 5 3 6 3) = true :=
  cover_of_split t7636 t7697
theorem t7699 : cover 68 (IBox.mk 2 3 0 3 5 3 6 3) = true :=
  cover_of_split t7619 t7698
theorem t7700 : cover 68 (IBox.mk 2 3 0 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t7701 : cover 69 (IBox.mk 2 3 0 3 5 3 3 2) = true :=
  cover_of_split t7699 t7700
theorem t7702 : cover 70 (IBox.mk 2 3 0 3 2 2 3 2) = true :=
  cover_of_split t7518 t7701
theorem t7729 : cover 63 (IBox.mk 8 5 2 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b (b (b s49 s159) s213) (b (b s76 s159) s213)) l) (b (b (b s18 (b s13 s17)) (b s18 (b s2 s180))) s30)) (b (b (b s130 (b s213 s4)) l) s115))) (by decide +kernel)
theorem t7756 : cover 63 (IBox.mk 9 5 2 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b (b s215 s213) (b (b s40 s20) s77)) l) (b (b (b s18 s127) (b s18 s127)) s73)) (b (b (b (b s213 s4) (b s213 s2)) l) s115))) (by decide +kernel)
theorem t7757 : cover 64 (IBox.mk 4 4 2 4 8 4 12 4) = true :=
  cover_of_split t7729 t7756
theorem t7758 : cover 64 (IBox.mk 4 4 2 4 8 4 13 4) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t7759 : cover 65 (IBox.mk 4 4 2 4 8 4 6 3) = true :=
  cover_of_split t7757 t7758
theorem t7796 : cover 65 (IBox.mk 4 4 2 4 9 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s229 s229) s16) (b s16 (b (b (b s134 s40) s1) (b (b s10 s147) s1)))) (b (b (b (b s219 s4) (b s219 s10)) l) s121)) (b (b (b (b s229 s229) s16) (b s16 (b (b (b s1 s76) s1) s148))) (b (b (b (b s219 s10) (b s46 s10)) l) s121))) l)) (by decide +kernel)
theorem t7797 : cover 66 (IBox.mk 4 4 2 4 4 3 6 3) = true :=
  cover_of_split t7759 t7796
theorem t7824 : cover 66 (IBox.mk 4 4 3 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s40 s181) s142) (b (b s40 s181) (b s1 s76))) l) (b (b (b (b s42 s40) s230) (b (b s42 s40) s123)) l))) (by decide +kernel)
theorem t7825 : cover 67 (IBox.mk 4 4 1 3 4 3 6 3) = true :=
  cover_of_split t7797 t7824
theorem t7852 : cover 63 (IBox.mk 10 5 2 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b s54 s54) l) (b (b (b (b s180 s17) s127) (b s184 s127)) s1)) (b (b (b (b s213 s13) (b s77 s13)) l) s115))) (by decide +kernel)
theorem t7877 : cover 63 (IBox.mk 11 5 2 4 8 4 12 4) = true :=
  coverC_sound (c := (b (b (b (b s54 s54) l) (b (b (b s184 s23) (b s184 s4)) l)) (b (b (b (b s77 s13) (b s77 s13)) l) s115))) (by decide +kernel)
theorem t7878 : cover 64 (IBox.mk 5 4 2 4 8 4 12 4) = true :=
  cover_of_split t7852 t7877
theorem t7879 : cover 64 (IBox.mk 5 4 2 4 8 4 13 4) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t7880 : cover 65 (IBox.mk 5 4 2 4 8 4 6 3) = true :=
  cover_of_split t7878 t7879
theorem t7907 : cover 65 (IBox.mk 5 4 2 4 9 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s229 s229) s116) (b s16 s149)) (b s234 s121)) (b (b (b (b s229 s229) s30) (b s16 s175)) (b s234 (b s16 s73)))) l)) (by decide +kernel)
theorem t7908 : cover 66 (IBox.mk 5 4 2 4 4 3 6 3) = true :=
  cover_of_split t7880 t7907
theorem t7933 : cover 66 (IBox.mk 5 4 3 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s40 (b (b s83 s83) l)) s78) (b (b s147 s72) s78)) l) (b (b (b (b s42 s40) s123) (b (b s42 s40) s123)) l))) (by decide +kernel)
theorem t7934 : cover 67 (IBox.mk 5 4 1 3 4 3 6 3) = true :=
  cover_of_split t7908 t7933
theorem t7935 : cover 68 (IBox.mk 2 3 1 3 4 3 6 3) = true :=
  cover_of_split t7825 t7934
theorem t7936 : cover 68 (IBox.mk 2 3 1 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t7937 : cover 69 (IBox.mk 2 3 1 3 4 3 3 2) = true :=
  cover_of_split t7935 t7936
theorem t7972 : cover 65 (IBox.mk 4 4 2 4 10 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b (b s53 s77) (b s53 s213))) s88) (b (b s16 s175) s112)) (b (b (b s16 (b (b s77 s213) (b s213 s44))) s88) (b s64 s112))) s30)) (by decide +kernel)
theorem t7989 : cover 65 (IBox.mk 4 4 2 4 11 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s1 (b s103 s103)) s17) (b (b s1 s64) s17)) (b (b (b s1 (b s103 s103)) s17) (b (b s1 s121) s17))) s16)) (by decide +kernel)
theorem t7990 : cover 66 (IBox.mk 4 4 2 4 5 3 6 3) = true :=
  cover_of_split t7972 t7989
theorem t8015 : cover 66 (IBox.mk 4 4 3 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s140 s193) s123) (b s122 (b s40 s147))) l) (b (b (b (b (b s1 s55) s17) s178) (b s102 (b (b s1 s73) s17))) l))) (by decide +kernel)
theorem t8016 : cover 67 (IBox.mk 4 4 1 3 5 3 6 3) = true :=
  cover_of_split t7990 t8015
theorem t8043 : cover 65 (IBox.mk 5 4 2 4 10 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s16 (b (b s213 s4) (b s224 s2))) s88) (b s64 (b s16 (b s83 s83)))) (b (b (b s16 (b (b s224 s2) (b s224 s2))) s88) (b s64 (b s16 (b s83 s46))))) s30)) (by decide +kernel)
theorem t8060 : cover 65 (IBox.mk 5 4 2 4 11 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s1 (b s116 s30)) s17) (b (b s1 s41) s17)) (b (b (b s1 s41) s17) (b (b s1 s41) s17))) s16)) (by decide +kernel)
theorem t8061 : cover 66 (IBox.mk 5 4 2 4 5 3 6 3) = true :=
  cover_of_split t8043 t8060
theorem t8084 : cover 66 (IBox.mk 5 4 3 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s122 (b s40 s134)) (b (b s40 (b s116 s30)) s187)) l) (b (b (b s102 (b s2 s31)) (b s18 s127)) l))) (by decide +kernel)
theorem t8085 : cover 67 (IBox.mk 5 4 1 3 5 3 6 3) = true :=
  cover_of_split t8061 t8084
theorem t8086 : cover 68 (IBox.mk 2 3 1 3 5 3 6 3) = true :=
  cover_of_split t8016 t8085
theorem t8087 : cover 68 (IBox.mk 2 3 1 3 5 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t8088 : cover 69 (IBox.mk 2 3 1 3 5 3 3 2) = true :=
  cover_of_split t8086 t8087
theorem t8089 : cover 70 (IBox.mk 2 3 1 3 2 2 3 2) = true :=
  cover_of_split t7937 t8088
theorem t8090 : cover 71 (IBox.mk 2 3 0 2 2 2 3 2) = true :=
  cover_of_split t7702 t8089
theorem t8097 : cover 66 (IBox.mk 6 4 0 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b (b s159 s159) l) (b (b (b s10 s16) s80) s10))) (by decide +kernel)
theorem t8132 : cover 65 (IBox.mk 6 4 1 4 8 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s66 l) (b (b s110 s110) s1)) (b (b (b (b s44 s227) (b s44 s227)) l) (b (b (b (b s2 s201) (b s5 s17)) (b s79 (b s13 s228))) s4))) (b (b (b s66 l) s115) (b (b (b (b s44 s227) (b s44 s227)) l) (b (b (b s23 (b s2 s201)) (b s23 s79)) s10)))) l)) (by decide +kernel)
theorem t8159 : cover 65 (IBox.mk 6 4 1 4 9 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s95 s46) s64) (b (b (b (b s22 s86) (b s22 s86)) s16) (b s16 (b (b s13 s74) s91)))) (b (b (b s95 s4) s64) (b (b (b (b s22 s86) (b s22 s219)) s84) (b s16 s103)))) s4)) (by decide +kernel)
theorem t8160 : cover 66 (IBox.mk 6 4 1 4 4 3 6 3) = true :=
  cover_of_split t8132 t8159
theorem t8161 : cover 67 (IBox.mk 6 4 0 3 4 3 6 3) = true :=
  cover_of_split t8097 t8160
theorem t8164 : cover 66 (IBox.mk 7 4 0 4 4 3 6 3) = true :=
  coverC_sound (c := (b (b s100 l) (b (b (b s1 s20) (b s1 s20)) s1))) (by decide +kernel)
theorem t8191 : cover 65 (IBox.mk 7 4 1 4 8 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s32 s50) l) (b (b s16 s50) l)) (b (b (b (b s44 s227) (b s44 s227)) l) (b (b (b s4 s91) s110) s1))) (b (b (b s222 l) (b s100 l)) (b (b (b (b s44 s227) (b s44 (b s82 s10))) l) s115))) l)) (by decide +kernel)
theorem t8214 : cover 65 (IBox.mk 7 4 1 4 9 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s20 s4) s1) s143) (b (b (b (b s22 s219) (b s22 s136)) s46) s64)) (b (b s140 (b s84 s46)) (b (b (b (b s22 s46) s106) s4) s64))) s4)) (by decide +kernel)
theorem t8215 : cover 66 (IBox.mk 7 4 1 4 4 3 6 3) = true :=
  cover_of_split t8191 t8214
theorem t8216 : cover 67 (IBox.mk 7 4 0 3 4 3 6 3) = true :=
  cover_of_split t8164 t8215
theorem t8217 : cover 68 (IBox.mk 3 3 0 3 4 3 6 3) = true :=
  cover_of_split t8161 t8216
theorem t8218 : cover 68 (IBox.mk 3 3 0 3 4 3 7 3) = true :=
  coverC_sound (c := l) (by decide +kernel)
theorem t8219 : cover 69 (IBox.mk 3 3 0 3 4 3 3 2) = true :=
  cover_of_split t8217 t8218
theorem t8234 : cover 66 (IBox.mk 6 4 0 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s2 s100) (b s2 s100)) s25) (b (b (b s172 (b s26 s17)) (b s172 (b s26 s17))) (b (b s13 s74) s157)))) (by decide +kernel)
theorem t8261 : cover 65 (IBox.mk 6 4 1 4 10 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b s88 (b s25 (b s11 s11))) (b (b s16 s190) s88)) (b (b (b s25 (b s32 s25)) (b s25 s100)) (b (b s16 s190) s88))) s16)) (by decide +kernel)
theorem t8276 : cover 65 (IBox.mk 6 4 1 4 11 4 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b s1 s95) s17) (b (b s1 s41) s17)) (b (b (b s1 (b s20 s4)) s17) (b (b s1 s41) s17))) (b (b s74 s74) s51))) (by decide +kernel)
theorem t8277 : cover 66 (IBox.mk 6 4 1 4 5 3 6 3) = true :=
  cover_of_split t8261 t8276
theorem t8278 : cover 67 (IBox.mk 6 4 0 3 5 3 6 3) = true :=
  cover_of_split t8234 t8277
theorem t8293 : cover 66 (IBox.mk 7 4 0 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b s2 (b s50 s63)) (b s2 (b s50 s63))) s46) (b (b (b s172 (b s26 s17)) (b s172 (b (b l s32) s17))) s16))) (by decide +kernel)
theorem t8328 : cover 66 (IBox.mk 7 4 1 4 5 3 6 3) = true :=
  coverC_sound (c := (b (b (b (b (b (b s25 (b s25 s23)) (b s4 s100)) (b (b s16 (b s237 s32)) s88)) (b (b s57 (b s4 s100)) (b (b s16 (b s25 s23)) (b s25 s64)))) s16) (b (b (b s102 (b (b s1 (b s30 s20)) s17)) s19) s16))) (by decide +kernel)
end Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
