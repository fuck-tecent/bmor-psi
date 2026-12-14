import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineSwitchedBinSharedTypes.BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks_SwQuadSieveCore

/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) Visio-Vanitas (Buchstab Switching).
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_01, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_02, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_03, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_04, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_05, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_06, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_07, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_08, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_09, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_10, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_11, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_12, BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwQuadSieve_13 (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs.BitmaskSieve


private theorem qseg_225_0 : evalQuadMassHi28Seg 16 601302 38781 = 44338028518998916655075255 := by decide +kernel
theorem certQuadMassHi28_225 : certQuadMassHi28 225 = 44338028518998916655075255 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 601302) (L1 := 640083) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 38781) (by decide +kernel) (by decide +kernel) qseg_225_0 ?_
  change runQuadMassHi28 16 131072 1 640083 640083 44338028518998916655075255 = 44338028518998916655075255
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_226_0 : evalQuadMassHi28Seg 16 640083 41282 = 44172014215316394084117770 := by decide +kernel
theorem certQuadMassHi28_226 : certQuadMassHi28 226 = 44172014215316394084117770 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 640083) (L1 := 681365) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 41282) (by decide +kernel) (by decide +kernel) qseg_226_0 ?_
  change runQuadMassHi28 16 131072 1 681365 681365 44172014215316394084117770 = 44172014215316394084117770
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_227_0 : evalQuadMassHi28Seg 16 681365 43944 = 44232160051668530583227323 := by decide +kernel
theorem certQuadMassHi28_227 : certQuadMassHi28 227 = 44232160051668530583227323 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 681365) (L1 := 725309) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 43944) (by decide +kernel) (by decide +kernel) qseg_227_0 ?_
  change runQuadMassHi28 16 131072 1 725309 725309 44232160051668530583227323 = 44232160051668530583227323
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_228_0 : evalQuadMassHi28Seg 16 725309 46778 = 43930913798298638302379809 := by decide +kernel
theorem certQuadMassHi28_228 : certQuadMassHi28 228 = 43930913798298638302379809 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 725309) (L1 := 772087) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 46778) (by decide +kernel) (by decide +kernel) qseg_228_0 ?_
  change runQuadMassHi28 16 131072 1 772087 772087 43930913798298638302379809 = 43930913798298638302379809
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_229_0 : evalQuadMassHi28Seg 16 772087 49796 = 43605722136876208438632962 := by decide +kernel
theorem certQuadMassHi28_229 : certQuadMassHi28 229 = 43605722136876208438632962 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 772087) (L1 := 821883) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 49796) (by decide +kernel) (by decide +kernel) qseg_229_0 ?_
  change runQuadMassHi28 16 131072 1 821883 821883 43605722136876208438632962 = 43605722136876208438632962
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_230_0 : evalQuadMassHi28Seg 16 821883 53006 = 43604971978738988448489571 := by decide +kernel
theorem certQuadMassHi28_230 : certQuadMassHi28 230 = 43604971978738988448489571 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 821883) (L1 := 874889) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 53006) (by decide +kernel) (by decide +kernel) qseg_230_0 ?_
  change runQuadMassHi28 16 131072 1 874889 874889 43604971978738988448489571 = 43604971978738988448489571
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_231_0 : evalQuadMassHi28Seg 16 874889 56426 = 43393911977360432045458822 := by decide +kernel
theorem certQuadMassHi28_231 : certQuadMassHi28 231 = 43393911977360432045458822 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 874889) (L1 := 931315) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 56426) (by decide +kernel) (by decide +kernel) qseg_231_0 ?_
  change runQuadMassHi28 16 131072 1 931315 931315 43393911977360432045458822 = 43393911977360432045458822
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_232_0 : evalQuadMassHi28Seg 16 931315 60065 = 43179184424601119042798637 := by decide +kernel
theorem certQuadMassHi28_232 : certQuadMassHi28 232 = 43179184424601119042798637 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 931315) (L1 := 991380) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 60065) (by decide +kernel) (by decide +kernel) qseg_232_0 ?_
  change runQuadMassHi28 16 131072 1 991380 991380 43179184424601119042798637 = 43179184424601119042798637
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_233_0 : evalQuadMassHi28Seg 16 991380 63938 = 43117539401178819957144014 := by decide +kernel
theorem certQuadMassHi28_233 : certQuadMassHi28 233 = 43117539401178819957144014 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 991380) (L1 := 1055318) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 63938) (by decide +kernel) (by decide +kernel) qseg_233_0 ?_
  change runQuadMassHi28 16 131072 1 1055318 1055318 43117539401178819957144014 = 43117539401178819957144014
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_234_0 : evalQuadMassHi28Seg 16 1055318 68062 = 42748700987515250388659648 := by decide +kernel
theorem certQuadMassHi28_234 : certQuadMassHi28 234 = 42748700987515250388659648 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1055318) (L1 := 1123380) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 68062) (by decide +kernel) (by decide +kernel) qseg_234_0 ?_
  change runQuadMassHi28 16 131072 1 1123380 1123380 42748700987515250388659648 = 42748700987515250388659648
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_235_0 : evalQuadMassHi28Seg 16 1123380 72452 = 42598961863823176088209130 := by decide +kernel
theorem certQuadMassHi28_235 : certQuadMassHi28 235 = 42598961863823176088209130 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1123380) (L1 := 1195832) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 72452) (by decide +kernel) (by decide +kernel) qseg_235_0 ?_
  change runQuadMassHi28 16 131072 1 1195832 1195832 42598961863823176088209130 = 42598961863823176088209130
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_236_0 : evalQuadMassHi28Seg 16 1195832 77125 = 42357138766068869809506807 := by decide +kernel
theorem certQuadMassHi28_236 : certQuadMassHi28 236 = 42357138766068869809506807 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1195832) (L1 := 1272957) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 77125) (by decide +kernel) (by decide +kernel) qseg_236_0 ?_
  change runQuadMassHi28 16 131072 1 1272957 1272957 42357138766068869809506807 = 42357138766068869809506807
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_237_0 : evalQuadMassHi28Seg 16 1272957 82098 = 42414821113357214750964690 := by decide +kernel
theorem certQuadMassHi28_237 : certQuadMassHi28 237 = 42414821113357214750964690 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1272957) (L1 := 1355055) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 82098) (by decide +kernel) (by decide +kernel) qseg_237_0 ?_
  change runQuadMassHi28 16 131072 1 1355055 1355055 42414821113357214750964690 = 42414821113357214750964690
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_238_0 : evalQuadMassHi28Seg 16 1355055 87394 = 42090081303070720741540490 := by decide +kernel
theorem certQuadMassHi28_238 : certQuadMassHi28 238 = 42090081303070720741540490 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1355055) (L1 := 1442449) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 87394) (by decide +kernel) (by decide +kernel) qseg_238_0 ?_
  change runQuadMassHi28 16 131072 1 1442449 1442449 42090081303070720741540490 = 42090081303070720741540490
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_239_0 : evalQuadMassHi28Seg 16 1442449 93030 = 41729441693977181508242910 := by decide +kernel
theorem certQuadMassHi28_239 : certQuadMassHi28 239 = 41729441693977181508242910 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1442449) (L1 := 1535479) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 93030) (by decide +kernel) (by decide +kernel) qseg_239_0 ?_
  change runQuadMassHi28 16 131072 1 1535479 1535479 41729441693977181508242910 = 41729441693977181508242910
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_240_0 : evalQuadMassHi28Seg 16 1535479 99030 = 42065538075402652003937006 := by decide +kernel
theorem certQuadMassHi28_240 : certQuadMassHi28 240 = 42065538075402652003937006 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1535479) (L1 := 1634509) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 99030) (by decide +kernel) (by decide +kernel) qseg_240_0 ?_
  change runQuadMassHi28 16 131072 1 1634509 1634509 42065538075402652003937006 = 42065538075402652003937006
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_241_0 : evalQuadMassHi28Seg 16 1634509 105416 = 41441107659343748874077498 := by decide +kernel
theorem certQuadMassHi28_241 : certQuadMassHi28 241 = 41441107659343748874077498 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1634509) (L1 := 1739925) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 105416) (by decide +kernel) (by decide +kernel) qseg_241_0 ?_
  change runQuadMassHi28 16 131072 1 1739925 1739925 41441107659343748874077498 = 41441107659343748874077498
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_242_0 : evalQuadMassHi28Seg 16 1739925 112216 = 41353963079540555505413689 := by decide +kernel
theorem certQuadMassHi28_242 : certQuadMassHi28 242 = 41353963079540555505413689 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1739925) (L1 := 1852141) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 112216) (by decide +kernel) (by decide +kernel) qseg_242_0 ?_
  change runQuadMassHi28 16 131072 1 1852141 1852141 41353963079540555505413689 = 41353963079540555505413689
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_243_0 : evalQuadMassHi28Seg 16 1852141 119453 = 41265745927164049476178694 := by decide +kernel
theorem certQuadMassHi28_243 : certQuadMassHi28 243 = 41265745927164049476178694 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1852141) (L1 := 1971594) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 119453) (by decide +kernel) (by decide +kernel) qseg_243_0 ?_
  change runQuadMassHi28 16 131072 1 1971594 1971594 41265745927164049476178694 = 41265745927164049476178694
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_244_0 : evalQuadMassHi28Seg 16 1971594 127157 = 41033034409137004211969598 := by decide +kernel
theorem certQuadMassHi28_244 : certQuadMassHi28 244 = 41033034409137004211969598 := by
  refine certQuadMassHi28_eq (ch := 16) (segW := 131072) (fuel := 2) (L0 := 1971594) (L1 := 2098751) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 127157) (by decide +kernel) (by decide +kernel) qseg_244_0 ?_
  change runQuadMassHi28 16 131072 1 2098751 2098751 41033034409137004211969598 = 41033034409137004211969598
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_245_0 : evalQuadMassHi28Seg 64 2098751 135357 = 40871776033623432956170238 := by decide +kernel
theorem certQuadMassHi28_245 : certQuadMassHi28 245 = 40871776033623432956170238 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2098751) (L1 := 2234108) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 135357) (by decide +kernel) (by decide +kernel) qseg_245_0 ?_
  change runQuadMassHi28 64 262144 1 2234108 2234108 40871776033623432956170238 = 40871776033623432956170238
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_246_0 : evalQuadMassHi28Seg 64 2234108 144088 = 40685676111047881636181323 := by decide +kernel
theorem certQuadMassHi28_246 : certQuadMassHi28 246 = 40685676111047881636181323 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2234108) (L1 := 2378196) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 144088) (by decide +kernel) (by decide +kernel) qseg_246_0 ?_
  change runQuadMassHi28 64 262144 1 2378196 2378196 40685676111047881636181323 = 40685676111047881636181323
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_247_0 : evalQuadMassHi28Seg 64 2378196 153381 = 40681566188701433752059164 := by decide +kernel
theorem certQuadMassHi28_247 : certQuadMassHi28 247 = 40681566188701433752059164 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2378196) (L1 := 2531577) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 153381) (by decide +kernel) (by decide +kernel) qseg_247_0 ?_
  change runQuadMassHi28 64 262144 1 2531577 2531577 40681566188701433752059164 = 40681566188701433752059164
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_248_0 : evalQuadMassHi28Seg 64 2531577 163272 = 40418368211340352401514595 := by decide +kernel
theorem certQuadMassHi28_248 : certQuadMassHi28 248 = 40418368211340352401514595 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2531577) (L1 := 2694849) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 163272) (by decide +kernel) (by decide +kernel) qseg_248_0 ?_
  change runQuadMassHi28 64 262144 1 2694849 2694849 40418368211340352401514595 = 40418368211340352401514595
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_249_0 : evalQuadMassHi28Seg 64 2694849 173803 = 40072471908634764651932985 := by decide +kernel
theorem certQuadMassHi28_249 : certQuadMassHi28 249 = 40072471908634764651932985 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2694849) (L1 := 2868652) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 173803) (by decide +kernel) (by decide +kernel) qseg_249_0 ?_
  change runQuadMassHi28 64 262144 1 2868652 2868652 40072471908634764651932985 = 40072471908634764651932985
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_250_0 : evalQuadMassHi28Seg 64 2868652 185012 = 40075784756546116042323125 := by decide +kernel
theorem certQuadMassHi28_250 : certQuadMassHi28 250 = 40075784756546116042323125 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 2868652) (L1 := 3053664) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 185012) (by decide +kernel) (by decide +kernel) qseg_250_0 ?_
  change runQuadMassHi28 64 262144 1 3053664 3053664 40075784756546116042323125 = 40075784756546116042323125
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_251_0 : evalQuadMassHi28Seg 64 3053664 196945 = 39865932125860165820740266 := by decide +kernel
theorem certQuadMassHi28_251 : certQuadMassHi28 251 = 39865932125860165820740266 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 3053664) (L1 := 3250609) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 196945) (by decide +kernel) (by decide +kernel) qseg_251_0 ?_
  change runQuadMassHi28 64 262144 1 3250609 3250609 39865932125860165820740266 = 39865932125860165820740266
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_252_0 : evalQuadMassHi28Seg 64 3250609 209646 = 39876121652224186866751594 := by decide +kernel
theorem certQuadMassHi28_252 : certQuadMassHi28 252 = 39876121652224186866751594 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 3250609) (L1 := 3460255) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 209646) (by decide +kernel) (by decide +kernel) qseg_252_0 ?_
  change runQuadMassHi28 64 262144 1 3460255 3460255 39876121652224186866751594 = 39876121652224186866751594
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_253_0 : evalQuadMassHi28Seg 64 3460255 223167 = 39603754234996538993920473 := by decide +kernel
theorem certQuadMassHi28_253 : certQuadMassHi28 253 = 39603754234996538993920473 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 3460255) (L1 := 3683422) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 223167) (by decide +kernel) (by decide +kernel) qseg_253_0 ?_
  change runQuadMassHi28 64 262144 1 3683422 3683422 39603754234996538993920473 = 39603754234996538993920473
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_254_0 : evalQuadMassHi28Seg 64 3683422 237561 = 39377531066569722766874649 := by decide +kernel
theorem certQuadMassHi28_254 : certQuadMassHi28 254 = 39377531066569722766874649 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 3683422) (L1 := 3920983) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 237561) (by decide +kernel) (by decide +kernel) qseg_254_0 ?_
  change runQuadMassHi28 64 262144 1 3920983 3920983 39377531066569722766874649 = 39377531066569722766874649
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_255_0 : evalQuadMassHi28Seg 64 3920983 252881 = 39305380936669854441204609 := by decide +kernel
theorem certQuadMassHi28_255 : certQuadMassHi28 255 = 39305380936669854441204609 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 2) (L0 := 3920983) (L1 := 4173864) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 252881) (by decide +kernel) (by decide +kernel) qseg_255_0 ?_
  change runQuadMassHi28 64 262144 1 4173864 4173864 39305380936669854441204609 = 39305380936669854441204609
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_256_0 : evalQuadMassHi28Seg 64 4173864 262144 = 38157326110297426565137307 := by decide +kernel
private theorem qseg_256_1 : evalQuadMassHi28Seg 64 4436008 7047 = 995617984096109545180359 := by decide +kernel
theorem certQuadMassHi28_256 : certQuadMassHi28 256 = 39152944094393536110317666 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 4173864) (L1 := 4443055) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_256_0 ?_
  change runQuadMassHi28 64 262144 2 4436008 4443055 38157326110297426565137307 = 39152944094393536110317666
  refine runQuadMassHi28_step (W := 7047) (by decide +kernel) (by decide +kernel) qseg_256_1 ?_
  change runQuadMassHi28 64 262144 1 4443055 4443055 39152944094393536110317666 = 39152944094393536110317666
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_257_0 : evalQuadMassHi28Seg 64 4443055 262144 = 35743971694438847155079694 := by decide +kernel
private theorem qseg_257_1 : evalQuadMassHi28Seg 64 4705199 24409 = 3190379688908785941337859 := by decide +kernel
theorem certQuadMassHi28_257 : certQuadMassHi28 257 = 38934351383347633096417553 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 4443055) (L1 := 4729608) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_257_0 ?_
  change runQuadMassHi28 64 262144 2 4705199 4729608 35743971694438847155079694 = 38934351383347633096417553
  refine runQuadMassHi28_step (W := 24409) (by decide +kernel) (by decide +kernel) qseg_257_1 ?_
  change runQuadMassHi28 64 262144 1 4729608 4729608 38934351383347633096417553 = 38934351383347633096417553
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_258_0 : evalQuadMassHi28Seg 64 4729608 262144 = 33476536933617884164431130 := by decide +kernel
private theorem qseg_258_1 : evalQuadMassHi28Seg 64 4991752 42889 = 5315936334940041459399192 := by decide +kernel
theorem certQuadMassHi28_258 : certQuadMassHi28 258 = 38792473268557925623830322 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 4729608) (L1 := 5034641) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_258_0 ?_
  change runQuadMassHi28 64 262144 2 4991752 5034641 33476536933617884164431130 = 38792473268557925623830322
  refine runQuadMassHi28_step (W := 42889) (by decide +kernel) (by decide +kernel) qseg_258_1 ?_
  change runQuadMassHi28 64 262144 1 5034641 5034641 38792473268557925623830322 = 38792473268557925623830322
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_259_0 : evalQuadMassHi28Seg 64 5034641 262144 = 31454988788747597408835173 := by decide +kernel
private theorem qseg_259_1 : evalQuadMassHi28Seg 64 5296785 62563 = 7326098244477833072518601 := by decide +kernel
theorem certQuadMassHi28_259 : certQuadMassHi28 259 = 38781087033225430481353774 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 5034641) (L1 := 5359348) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_259_0 ?_
  change runQuadMassHi28 64 262144 2 5296785 5359348 31454988788747597408835173 = 38781087033225430481353774
  refine runQuadMassHi28_step (W := 62563) (by decide +kernel) (by decide +kernel) qseg_259_1 ?_
  change runQuadMassHi28 64 262144 1 5359348 5359348 38781087033225430481353774 = 38781087033225430481353774
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_260_0 : evalQuadMassHi28Seg 64 5359348 262144 = 29417860047835944613554174 := by decide +kernel
private theorem qseg_260_1 : evalQuadMassHi28Seg 64 5621492 83504 = 9044498852292908007466167 := by decide +kernel
theorem certQuadMassHi28_260 : certQuadMassHi28 260 = 38462358900128852621020341 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 5359348) (L1 := 5704996) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_260_0 ?_
  change runQuadMassHi28 64 262144 2 5621492 5704996 29417860047835944613554174 = 38462358900128852621020341
  refine runQuadMassHi28_step (W := 83504) (by decide +kernel) (by decide +kernel) qseg_260_1 ?_
  change runQuadMassHi28 64 262144 1 5704996 5704996 38462358900128852621020341 = 38462358900128852621020341
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_261_0 : evalQuadMassHi28Seg 64 5704996 262144 = 27655743503849301041370899 := by decide +kernel
private theorem qseg_261_1 : evalQuadMassHi28Seg 64 5967140 105797 = 10783416433312480503171640 := by decide +kernel
theorem certQuadMassHi28_261 : certQuadMassHi28 261 = 38439159937161781544542539 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 5704996) (L1 := 6072937) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_261_0 ?_
  change runQuadMassHi28 64 262144 2 5967140 6072937 27655743503849301041370899 = 38439159937161781544542539
  refine runQuadMassHi28_step (W := 105797) (by decide +kernel) (by decide +kernel) qseg_261_1 ?_
  change runQuadMassHi28 64 262144 1 6072937 6072937 38439159937161781544542539 = 38439159937161781544542539
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_262_0 : evalQuadMassHi28Seg 64 6072937 262144 = 25866669048547862685602364 := by decide +kernel
private theorem qseg_262_1 : evalQuadMassHi28Seg 64 6335081 129526 = 12389630061379957267556860 := by decide +kernel
theorem certQuadMassHi28_262 : certQuadMassHi28 262 = 38256299109927819953159224 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 6072937) (L1 := 6464607) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_262_0 ?_
  change runQuadMassHi28 64 262144 2 6335081 6464607 25866669048547862685602364 = 38256299109927819953159224
  refine runQuadMassHi28_step (W := 129526) (by decide +kernel) (by decide +kernel) qseg_262_1 ?_
  change runQuadMassHi28 64 262144 1 6464607 6464607 38256299109927819953159224 = 38256299109927819953159224
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_263_0 : evalQuadMassHi28Seg 64 6464607 262144 = 24158276782752698423653164 := by decide +kernel
private theorem qseg_263_1 : evalQuadMassHi28Seg 64 6726751 154788 = 13856746258253168583169207 := by decide +kernel
theorem certQuadMassHi28_263 : certQuadMassHi28 263 = 38015023041005867006822371 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 6464607) (L1 := 6881539) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_263_0 ?_
  change runQuadMassHi28 64 262144 2 6726751 6881539 24158276782752698423653164 = 38015023041005867006822371
  refine runQuadMassHi28_step (W := 154788) (by decide +kernel) (by decide +kernel) qseg_263_1 ?_
  change runQuadMassHi28 64 262144 1 6881539 6881539 38015023041005867006822371 = 38015023041005867006822371
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_264_0 : evalQuadMassHi28Seg 64 6881539 262144 = 22719331153182686178744736 := by decide +kernel
private theorem qseg_264_1 : evalQuadMassHi28Seg 64 7143683 181677 = 15222329310553202183440075 := by decide +kernel
theorem certQuadMassHi28_264 : certQuadMassHi28 264 = 37941660463735888362184811 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 6881539) (L1 := 7325360) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_264_0 ?_
  change runQuadMassHi28 64 262144 2 7143683 7325360 22719331153182686178744736 = 37941660463735888362184811
  refine runQuadMassHi28_step (W := 181677) (by decide +kernel) (by decide +kernel) qseg_264_1 ?_
  change runQuadMassHi28 64 262144 1 7325360 7325360 37941660463735888362184811 = 37941660463735888362184811
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_265_0 : evalQuadMassHi28Seg 64 7325360 262144 = 21291171251845994426756894 := by decide +kernel
private theorem qseg_265_1 : evalQuadMassHi28Seg 64 7587504 210301 = 16523324728260555964538449 := by decide +kernel
theorem certQuadMassHi28_265 : certQuadMassHi28 265 = 37814495980106550391295343 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 7325360) (L1 := 7797805) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_265_0 ?_
  change runQuadMassHi28 64 262144 2 7587504 7797805 21291171251845994426756894 = 37814495980106550391295343
  refine runQuadMassHi28_step (W := 210301) (by decide +kernel) (by decide +kernel) qseg_265_1 ?_
  change runQuadMassHi28 64 262144 1 7797805 7797805 37814495980106550391295343 = 37814495980106550391295343
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_266_0 : evalQuadMassHi28Seg 64 7797805 262144 = 19924767845123810965303319 := by decide +kernel
private theorem qseg_266_1 : evalQuadMassHi28Seg 64 8059949 240771 = 17702294152655997273042422 := by decide +kernel
theorem certQuadMassHi28_266 : certQuadMassHi28 266 = 37627061997779808238345741 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 3) (L0 := 7797805) (L1 := 8300720) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_266_0 ?_
  change runQuadMassHi28 64 262144 2 8059949 8300720 19924767845123810965303319 = 37627061997779808238345741
  refine runQuadMassHi28_step (W := 240771) (by decide +kernel) (by decide +kernel) qseg_266_1 ?_
  change runQuadMassHi28 64 262144 1 8300720 8300720 37627061997779808238345741 = 37627061997779808238345741
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_267_0 : evalQuadMassHi28Seg 64 8300720 262144 = 18749594874223123627078630 := by decide +kernel
private theorem qseg_267_1 : evalQuadMassHi28Seg 64 8562864 262144 = 18117492465982746664011556 := by decide +kernel
private theorem qseg_267_2 : evalQuadMassHi28Seg 64 8825008 11062 = 733251956185264317910599 := by decide +kernel
theorem certQuadMassHi28_267 : certQuadMassHi28 267 = 37600339296391134609000785 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 4) (L0 := 8300720) (L1 := 8836070) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_267_0 ?_
  change runQuadMassHi28 64 262144 3 8562864 8836070 18749594874223123627078630 = 37600339296391134609000785
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_267_1 ?_
  change runQuadMassHi28 64 262144 2 8825008 8836070 36867087340205870291090186 = 37600339296391134609000785
  refine runQuadMassHi28_step (W := 11062) (by decide +kernel) (by decide +kernel) qseg_267_2 ?_
  change runQuadMassHi28 64 262144 1 8836070 8836070 37600339296391134609000785 = 37600339296391134609000785
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_268_0 : evalQuadMassHi28Seg 64 8836070 262144 = 17462687009191908972337866 := by decide +kernel
private theorem qseg_268_1 : evalQuadMassHi28Seg 64 9098214 262144 = 16986226575015323714596130 := by decide +kernel
private theorem qseg_268_2 : evalQuadMassHi28Seg 64 9360358 45590 = 2907409746172074203523009 := by decide +kernel
theorem certQuadMassHi28_268 : certQuadMassHi28 268 = 37356323330379306890457005 := by
  refine certQuadMassHi28_eq (ch := 64) (segW := 262144) (fuel := 4) (L0 := 8836070) (L1 := 9405948) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_268_0 ?_
  change runQuadMassHi28 64 262144 3 9098214 9405948 17462687009191908972337866 = 37356323330379306890457005
  refine runQuadMassHi28_step (W := 262144) (by decide +kernel) (by decide +kernel) qseg_268_1 ?_
  change runQuadMassHi28 64 262144 2 9360358 9405948 34448913584207232686933996 = 37356323330379306890457005
  refine runQuadMassHi28_step (W := 45590) (by decide +kernel) (by decide +kernel) qseg_268_2 ?_
  change runQuadMassHi28 64 262144 1 9405948 9405948 37356323330379306890457005 = 37356323330379306890457005
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_269_0 : evalQuadMassHi28Seg 256 9405948 524288 = 32321569412573085142398281 := by decide +kernel
private theorem qseg_269_1 : evalQuadMassHi28Seg 256 9930236 82344 = 4920089947100319195757691 := by decide +kernel
theorem certQuadMassHi28_269 : certQuadMassHi28 269 = 37241659359673404338155972 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 9405948) (L1 := 10012580) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_269_0 ?_
  change runQuadMassHi28 256 524288 2 9930236 10012580 32321569412573085142398281 = 37241659359673404338155972
  refine runQuadMassHi28_step (W := 82344) (by decide +kernel) (by decide +kernel) qseg_269_1 ?_
  change runQuadMassHi28 256 524288 1 10012580 10012580 37241659359673404338155972 = 37241659359673404338155972
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_270_0 : evalQuadMassHi28Seg 256 10012580 524288 = 30303158253640365007280535 := by decide +kernel
private theorem qseg_270_1 : evalQuadMassHi28Seg 256 10536868 121467 = 6782561106938214390288109 := by decide +kernel
theorem certQuadMassHi28_270 : certQuadMassHi28 270 = 37085719360578579397568644 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 10012580) (L1 := 10658335) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_270_0 ?_
  change runQuadMassHi28 256 524288 2 10536868 10658335 30303158253640365007280535 = 37085719360578579397568644
  refine runQuadMassHi28_step (W := 121467) (by decide +kernel) (by decide +kernel) qseg_270_1 ?_
  change runQuadMassHi28 256 524288 1 10658335 10658335 37085719360578579397568644 = 37085719360578579397568644
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_271_0 : evalQuadMassHi28Seg 256 10658335 524288 = 28383254454484276899113881 := by decide +kernel
private theorem qseg_271_1 : evalQuadMassHi28Seg 256 11182623 163116 = 8562608311845116064999246 := by decide +kernel
theorem certQuadMassHi28_271 : certQuadMassHi28 271 = 36945862766329392964113127 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 10658335) (L1 := 11345739) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_271_0 ?_
  change runQuadMassHi28 256 524288 2 11182623 11345739 28383254454484276899113881 = 36945862766329392964113127
  refine runQuadMassHi28_step (W := 163116) (by decide +kernel) (by decide +kernel) qseg_271_1 ?_
  change runQuadMassHi28 256 524288 1 11345739 11345739 36945862766329392964113127 = 36945862766329392964113127
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_272_0 : evalQuadMassHi28Seg 256 11345739 524288 = 26634257211509614406886602 := by decide +kernel
private theorem qseg_272_1 : evalQuadMassHi28Seg 256 11870027 207449 = 10193800166395577753076315 := by decide +kernel
theorem certQuadMassHi28_272 : certQuadMassHi28 272 = 36828057377905192159962917 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 11345739) (L1 := 12077476) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_272_0 ?_
  change runQuadMassHi28 256 524288 2 11870027 12077476 26634257211509614406886602 = 36828057377905192159962917
  refine runQuadMassHi28_step (W := 207449) (by decide +kernel) (by decide +kernel) qseg_272_1 ?_
  change runQuadMassHi28 256 524288 1 12077476 12077476 36828057377905192159962917 = 36828057377905192159962917
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_273_0 : evalQuadMassHi28Seg 256 12077476 524288 = 24972444917655624001833300 := by decide +kernel
private theorem qseg_273_1 : evalQuadMassHi28Seg 256 12601764 254643 = 11703693619203894401823107 := by decide +kernel
theorem certQuadMassHi28_273 : certQuadMassHi28 273 = 36676138536859518403656407 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 12077476) (L1 := 12856407) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_273_0 ?_
  change runQuadMassHi28 256 524288 2 12601764 12856407 24972444917655624001833300 = 36676138536859518403656407
  refine runQuadMassHi28_step (W := 254643) (by decide +kernel) (by decide +kernel) qseg_273_1 ?_
  change runQuadMassHi28 256 524288 1 12856407 12856407 36676138536859518403656407 = 36676138536859518403656407
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_274_0 : evalQuadMassHi28Seg 256 12856407 524288 = 23410322037353476247088262 := by decide +kernel
private theorem qseg_274_1 : evalQuadMassHi28Seg 256 13380695 304879 = 13166775542361918129556391 := by decide +kernel
theorem certQuadMassHi28_274 : certQuadMassHi28 274 = 36577097579715394376644653 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 12856407) (L1 := 13685574) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_274_0 ?_
  change runQuadMassHi28 256 524288 2 13380695 13685574 23410322037353476247088262 = 36577097579715394376644653
  refine runQuadMassHi28_step (W := 304879) (by decide +kernel) (by decide +kernel) qseg_274_1 ?_
  change runQuadMassHi28 256 524288 1 13685574 13685574 36577097579715394376644653 = 36577097579715394376644653
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_275_0 : evalQuadMassHi28Seg 256 13685574 524288 = 21937258755065559522492913 := by decide +kernel
private theorem qseg_275_1 : evalQuadMassHi28Seg 256 14209862 358355 = 14494774961777187567552822 := by decide +kernel
theorem certQuadMassHi28_275 : certQuadMassHi28 275 = 36432033716842747090045735 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 13685574) (L1 := 14568217) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_275_0 ?_
  change runQuadMassHi28 256 524288 2 14209862 14568217 21937258755065559522492913 = 36432033716842747090045735
  refine runQuadMassHi28_step (W := 358355) (by decide +kernel) (by decide +kernel) qseg_275_1 ?_
  change runQuadMassHi28 256 524288 1 14568217 14568217 36432033716842747090045735 = 36432033716842747090045735
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_276_0 : evalQuadMassHi28Seg 256 14568217 524288 = 20588483389794624551860361 := by decide +kernel
private theorem qseg_276_1 : evalQuadMassHi28Seg 256 15092505 415282 = 15767094557401518890847746 := by decide +kernel
theorem certQuadMassHi28_276 : certQuadMassHi28 276 = 36355577947196143442708107 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 14568217) (L1 := 15507787) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_276_0 ?_
  change runQuadMassHi28 256 524288 2 15092505 15507787 20588483389794624551860361 = 36355577947196143442708107
  refine runQuadMassHi28_step (W := 415282) (by decide +kernel) (by decide +kernel) qseg_276_1 ?_
  change runQuadMassHi28 256 524288 1 15507787 15507787 36355577947196143442708107 = 36355577947196143442708107
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_277_0 : evalQuadMassHi28Seg 256 15507787 524288 = 19215256234295170025410827 := by decide +kernel
private theorem qseg_277_1 : evalQuadMassHi28Seg 256 16032075 475878 = 16928794935071233845990903 := by decide +kernel
theorem certQuadMassHi28_277 : certQuadMassHi28 277 = 36144051169366403871401730 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 3) (L0 := 15507787) (L1 := 16507953) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_277_0 ?_
  change runQuadMassHi28 256 524288 2 16032075 16507953 19215256234295170025410827 = 36144051169366403871401730
  refine runQuadMassHi28_step (W := 475878) (by decide +kernel) (by decide +kernel) qseg_277_1 ?_
  change runQuadMassHi28 256 524288 1 16507953 16507953 36144051169366403871401730 = 36144051169366403871401730
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_278_0 : evalQuadMassHi28Seg 256 16507953 524288 = 18032488177069096261112762 := by decide +kernel
private theorem qseg_278_1 : evalQuadMassHi28Seg 256 17032241 524288 = 17405518654800068794196678 := by decide +kernel
private theorem qseg_278_2 : evalQuadMassHi28Seg 256 17556529 16095 = 518656220597746445602729 := by decide +kernel
theorem certQuadMassHi28_278 : certQuadMassHi28 278 = 35956663052466911500912169 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 16507953) (L1 := 17572624) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_278_0 ?_
  change runQuadMassHi28 256 524288 3 17032241 17572624 18032488177069096261112762 = 35956663052466911500912169
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_278_1 ?_
  change runQuadMassHi28 256 524288 2 17556529 17572624 35438006831869165055309440 = 35956663052466911500912169
  refine runQuadMassHi28_step (W := 16095) (by decide +kernel) (by decide +kernel) qseg_278_2 ?_
  change runQuadMassHi28 256 524288 1 17572624 17572624 35956663052466911500912169 = 35956663052466911500912169
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_279_0 : evalQuadMassHi28Seg 256 17572624 524288 = 16906766510456338218719800 := by decide +kernel
private theorem qseg_279_1 : evalQuadMassHi28Seg 256 18096912 524288 = 16401666721112959519576845 := by decide +kernel
private theorem qseg_279_2 : evalQuadMassHi28Seg 256 18621200 84761 = 2607460000323288764356444 := by decide +kernel
theorem certQuadMassHi28_279 : certQuadMassHi28 279 = 35915893231892586502653089 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 17572624) (L1 := 18705961) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_279_0 ?_
  change runQuadMassHi28 256 524288 3 18096912 18705961 16906766510456338218719800 = 35915893231892586502653089
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_279_1 ?_
  change runQuadMassHi28 256 524288 2 18621200 18705961 33308433231569297738296645 = 35915893231892586502653089
  refine runQuadMassHi28_step (W := 84761) (by decide +kernel) (by decide +kernel) qseg_279_2 ?_
  change runQuadMassHi28 256 524288 1 18705961 18705961 35915893231892586502653089 = 35915893231892586502653089
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_280_0 : evalQuadMassHi28Seg 256 18705961 524288 = 15854802379506393101897642 := by decide +kernel
private theorem qseg_280_1 : evalQuadMassHi28Seg 256 19230249 524288 = 15431428314073742096864764 := by decide +kernel
private theorem qseg_280_2 : evalQuadMassHi28Seg 256 19754537 157855 = 4553507268190877980432088 := by decide +kernel
theorem certQuadMassHi28_280 : certQuadMassHi28 280 = 35839737961771013179194494 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 18705961) (L1 := 19912392) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_280_0 ?_
  change runQuadMassHi28 256 524288 3 19230249 19912392 15854802379506393101897642 = 35839737961771013179194494
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_280_1 ?_
  change runQuadMassHi28 256 524288 2 19754537 19912392 31286230693580135198762406 = 35839737961771013179194494
  refine runQuadMassHi28_step (W := 157855) (by decide +kernel) (by decide +kernel) qseg_280_2 ?_
  change runQuadMassHi28 256 524288 1 19912392 19912392 35839737961771013179194494 = 35839737961771013179194494
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_281_0 : evalQuadMassHi28Seg 256 19912392 524288 = 14852213414454958934131476 := by decide +kernel
private theorem qseg_281_1 : evalQuadMassHi28Seg 256 20436680 524288 = 14402895586471309760784892 := by decide +kernel
private theorem qseg_281_2 : evalQuadMassHi28Seg 256 20960968 235663 = 6372949225495704318488358 := by decide +kernel
theorem certQuadMassHi28_281 : certQuadMassHi28 281 = 35628058226421973013404726 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 19912392) (L1 := 21196631) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_281_0 ?_
  change runQuadMassHi28 256 524288 3 20436680 21196631 14852213414454958934131476 = 35628058226421973013404726
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_281_1 ?_
  change runQuadMassHi28 256 524288 2 20960968 21196631 29255109000926268694916368 = 35628058226421973013404726
  refine runQuadMassHi28_step (W := 235663) (by decide +kernel) (by decide +kernel) qseg_281_2 ?_
  change runQuadMassHi28 256 524288 1 21196631 21196631 35628058226421973013404726 = 35628058226421973013404726
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_282_0 : evalQuadMassHi28Seg 256 21196631 524288 = 13878441386840771455667640 := by decide +kernel
private theorem qseg_282_1 : evalQuadMassHi28Seg 256 21720919 524288 = 13542015103035045369609484 := by decide +kernel
private theorem qseg_282_2 : evalQuadMassHi28Seg 256 22245207 318489 = 8086951972224523744159222 := by decide +kernel
theorem certQuadMassHi28_282 : certQuadMassHi28 282 = 35507408462100340569436346 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 21196631) (L1 := 22563696) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_282_0 ?_
  change runQuadMassHi28 256 524288 3 21720919 22563696 13878441386840771455667640 = 35507408462100340569436346
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_282_1 ?_
  change runQuadMassHi28 256 524288 2 22245207 22563696 27420456489875816825277124 = 35507408462100340569436346
  refine runQuadMassHi28_step (W := 318489) (by decide +kernel) (by decide +kernel) qseg_282_2 ?_
  change runQuadMassHi28 256 524288 1 22563696 22563696 35507408462100340569436346 = 35507408462100340569436346
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_283_0 : evalQuadMassHi28Seg 256 22563696 524288 = 13048338965071193297787838 := by decide +kernel
private theorem qseg_283_1 : evalQuadMassHi28Seg 256 23087984 524288 = 12714167091192119213274994 := by decide +kernel
private theorem qseg_283_2 : evalQuadMassHi28Seg 256 23612272 406658 = 9639752919144571585746412 := by decide +kernel
theorem certQuadMassHi28_283 : certQuadMassHi28 283 = 35402258975407884096809244 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 22563696) (L1 := 24018930) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_283_0 ?_
  change runQuadMassHi28 256 524288 3 23087984 24018930 13048338965071193297787838 = 35402258975407884096809244
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_283_1 ?_
  change runQuadMassHi28 256 524288 2 23612272 24018930 25762506056263312511062832 = 35402258975407884096809244
  refine runQuadMassHi28_step (W := 406658) (by decide +kernel) (by decide +kernel) qseg_283_2 ?_
  change runQuadMassHi28 256 524288 1 24018930 24018930 35402258975407884096809244 = 35402258975407884096809244
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_284_0 : evalQuadMassHi28Seg 256 24018930 524288 = 12176345746996278057017483 := by decide +kernel
private theorem qseg_284_1 : evalQuadMassHi28Seg 256 24543218 524288 = 11961234453236441439265833 := by decide +kernel
private theorem qseg_284_2 : evalQuadMassHi28Seg 256 25067506 500512 = 11136017710077732590672498 := by decide +kernel
theorem certQuadMassHi28_284 : certQuadMassHi28 284 = 35273597910310452086955814 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 4) (L0 := 24018930) (L1 := 25568018) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_284_0 ?_
  change runQuadMassHi28 256 524288 3 24543218 25568018 12176345746996278057017483 = 35273597910310452086955814
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_284_1 ?_
  change runQuadMassHi28 256 524288 2 25067506 25568018 24137580200232719496283316 = 35273597910310452086955814
  refine runQuadMassHi28_step (W := 500512) (by decide +kernel) (by decide +kernel) qseg_284_2 ?_
  change runQuadMassHi28 256 524288 1 25568018 25568018 35273597910310452086955814 = 35273597910310452086955814
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_285_0 : evalQuadMassHi28Seg 256 25568018 524288 = 11438169080653789998512968 := by decide +kernel
private theorem qseg_285_1 : evalQuadMassHi28Seg 256 26092306 524288 = 11183980170366955137677729 := by decide +kernel
private theorem qseg_285_2 : evalQuadMassHi28Seg 256 26616594 524288 = 10933574336351938266085823 := by decide +kernel
private theorem qseg_285_3 : evalQuadMassHi28Seg 256 27140882 76131 = 1566659191010965629596411 := by decide +kernel
theorem certQuadMassHi28_285 : certQuadMassHi28 285 = 35122382778383649031872931 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 5) (L0 := 25568018) (L1 := 27217013) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_285_0 ?_
  change runQuadMassHi28 256 524288 4 26092306 27217013 11438169080653789998512968 = 35122382778383649031872931
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_285_1 ?_
  change runQuadMassHi28 256 524288 3 26616594 27217013 22622149251020745136190697 = 35122382778383649031872931
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_285_2 ?_
  change runQuadMassHi28 256 524288 2 27140882 27217013 33555723587372683402276520 = 35122382778383649031872931
  refine runQuadMassHi28_step (W := 76131) (by decide +kernel) (by decide +kernel) qseg_285_3 ?_
  change runQuadMassHi28 256 524288 1 27217013 27217013 35122382778383649031872931 = 35122382778383649031872931
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_286_0 : evalQuadMassHi28Seg 256 27217013 524288 = 10706611734862146426625927 := by decide +kernel
private theorem qseg_286_1 : evalQuadMassHi28Seg 256 27741301 524288 = 10491634434814765769156042 := by decide +kernel
private theorem qseg_286_2 : evalQuadMassHi28Seg 256 28265589 524288 = 10321100424082292009031896 := by decide +kernel
private theorem qseg_286_3 : evalQuadMassHi28Seg 256 28789877 182483 = 3522018632357744981731473 := by decide +kernel
theorem certQuadMassHi28_286 : certQuadMassHi28 286 = 35041365226116949186545338 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 5) (L0 := 27217013) (L1 := 28972360) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_286_0 ?_
  change runQuadMassHi28 256 524288 4 27741301 28972360 10706611734862146426625927 = 35041365226116949186545338
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_286_1 ?_
  change runQuadMassHi28 256 524288 3 28265589 28972360 21198246169676912195781969 = 35041365226116949186545338
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_286_2 ?_
  change runQuadMassHi28 256 524288 2 28789877 28972360 31519346593759204204813865 = 35041365226116949186545338
  refine runQuadMassHi28_step (W := 182483) (by decide +kernel) (by decide +kernel) qseg_286_3 ?_
  change runQuadMassHi28 256 524288 1 28972360 28972360 35041365226116949186545338 = 35041365226116949186545338
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_287_0 : evalQuadMassHi28Seg 256 28972360 524288 = 10032904170370196819217219 := by decide +kernel
private theorem qseg_287_1 : evalQuadMassHi28Seg 256 29496648 524288 = 9825716045246272287115608 := by decide +kernel
private theorem qseg_287_2 : evalQuadMassHi28Seg 256 30020936 524288 = 9682195775319614150589202 := by decide +kernel
private theorem qseg_287_3 : evalQuadMassHi28Seg 256 30545224 295692 = 5344518854647720660152493 := by decide +kernel
theorem certQuadMassHi28_287 : certQuadMassHi28 287 = 34885334845583803917074522 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 5) (L0 := 28972360) (L1 := 30840916) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_287_0 ?_
  change runQuadMassHi28 256 524288 4 29496648 30840916 10032904170370196819217219 = 34885334845583803917074522
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_287_1 ?_
  change runQuadMassHi28 256 524288 3 30020936 30840916 19858620215616469106332827 = 34885334845583803917074522
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_287_2 ?_
  change runQuadMassHi28 256 524288 2 30545224 30840916 29540815990936083256922029 = 34885334845583803917074522
  refine runQuadMassHi28_step (W := 295692) (by decide +kernel) (by decide +kernel) qseg_287_3 ?_
  change runQuadMassHi28 256 524288 1 30840916 30840916 34885334845583803917074522 = 34885334845583803917074522
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_288_0 : evalQuadMassHi28Seg 256 30840916 524288 = 9389851263691490133514524 := by decide +kernel
private theorem qseg_288_1 : evalQuadMassHi28Seg 256 31365204 524288 = 9234471790857584146159001 := by decide +kernel
private theorem qseg_288_2 : evalQuadMassHi28Seg 256 31889492 524288 = 9062639331406669313795412 := by decide +kernel
private theorem qseg_288_3 : evalQuadMassHi28Seg 256 32413780 416205 = 7083554434069123624490751 := by decide +kernel
theorem certQuadMassHi28_288 : certQuadMassHi28 288 = 34770516820024867217959688 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 5) (L0 := 30840916) (L1 := 32829985) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_288_0 ?_
  change runQuadMassHi28 256 524288 4 31365204 32829985 9389851263691490133514524 = 34770516820024867217959688
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_288_1 ?_
  change runQuadMassHi28 256 524288 3 31889492 32829985 18624323054549074279673525 = 34770516820024867217959688
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_288_2 ?_
  change runQuadMassHi28 256 524288 2 32413780 32829985 27686962385955743593468937 = 34770516820024867217959688
  refine runQuadMassHi28_step (W := 416205) (by decide +kernel) (by decide +kernel) qseg_288_3 ?_
  change runQuadMassHi28 256 524288 1 32829985 32829985 34770516820024867217959688 = 34770516820024867217959688
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_289_0 : evalQuadMassHi28Seg 256 32829985 524288 = 8832625942188408992520918 := by decide +kernel
private theorem qseg_289_1 : evalQuadMassHi28Seg 256 33354273 524288 = 8660864170058114353072358 := by decide +kernel
private theorem qseg_289_2 : evalQuadMassHi28Seg 256 33878561 524288 = 8499005203850966723540686 := by decide +kernel
private theorem qseg_289_3 : evalQuadMassHi28Seg 256 34402849 524288 = 8391537312763656736270247 := by decide +kernel
private theorem qseg_289_4 : evalQuadMassHi28Seg 256 34927137 20200 = 314134312000238922160453 := by decide +kernel
theorem certQuadMassHi28_289 : certQuadMassHi28 289 = 34698166940861385727564662 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 6) (L0 := 32829985) (L1 := 34947337) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_289_0 ?_
  change runQuadMassHi28 256 524288 5 33354273 34947337 8832625942188408992520918 = 34698166940861385727564662
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_289_1 ?_
  change runQuadMassHi28 256 524288 4 33878561 34947337 17493490112246523345593276 = 34698166940861385727564662
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_289_2 ?_
  change runQuadMassHi28 256 524288 3 34402849 34947337 25992495316097490069133962 = 34698166940861385727564662
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_289_3 ?_
  change runQuadMassHi28 256 524288 2 34927137 34947337 34384032628861146805404209 = 34698166940861385727564662
  refine runQuadMassHi28_step (W := 20200) (by decide +kernel) (by decide +kernel) qseg_289_4 ?_
  change runQuadMassHi28 256 524288 1 34947337 34947337 34698166940861385727564662 = 34698166940861385727564662
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_290_0 : evalQuadMassHi28Seg 256 34947337 524288 = 8231333101930715627959265 := by decide +kernel
private theorem qseg_290_1 : evalQuadMassHi28Seg 256 35471625 524288 = 8111449295191574591897918 := by decide +kernel
private theorem qseg_290_2 : evalQuadMassHi28Seg 256 35995913 524288 = 8014147978912230410379729 := by decide +kernel
private theorem qseg_290_3 : evalQuadMassHi28Seg 256 36520201 524288 = 7848365155404773221499192 := by decide +kernel
private theorem qseg_290_4 : evalQuadMassHi28Seg 256 37044489 156757 = 2332795773903179617446122 := by decide +kernel
theorem certQuadMassHi28_290 : certQuadMassHi28 290 = 34538091305342473469182226 := by
  refine certQuadMassHi28_eq (ch := 256) (segW := 524288) (fuel := 6) (L0 := 34947337) (L1 := 37201246) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_290_0 ?_
  change runQuadMassHi28 256 524288 5 35471625 37201246 8231333101930715627959265 = 34538091305342473469182226
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_290_1 ?_
  change runQuadMassHi28 256 524288 4 35995913 37201246 16342782397122290219857183 = 34538091305342473469182226
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_290_2 ?_
  change runQuadMassHi28 256 524288 3 36520201 37201246 24356930376034520630236912 = 34538091305342473469182226
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_290_3 ?_
  change runQuadMassHi28 256 524288 2 37044489 37201246 32205295531439293851736104 = 34538091305342473469182226
  refine runQuadMassHi28_step (W := 156757) (by decide +kernel) (by decide +kernel) qseg_290_4 ?_
  change runQuadMassHi28 256 524288 1 37201246 37201246 34538091305342473469182226 = 34538091305342473469182226
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_291_0 : evalQuadMassHi28Seg 512 37201246 524288 = 7725979931150200531037541 := by decide +kernel
private theorem qseg_291_1 : evalQuadMassHi28Seg 512 37725534 524288 = 7600827080298723552951402 := by decide +kernel
private theorem qseg_291_2 : evalQuadMassHi28Seg 512 38249822 524288 = 7490627101079617389439526 := by decide +kernel
private theorem qseg_291_3 : evalQuadMassHi28Seg 512 38774110 524288 = 7381572352110910071367378 := by decide +kernel
private theorem qseg_291_4 : evalQuadMassHi28Seg 512 39298398 302122 = 4207286495713248361123926 := by decide +kernel
theorem certQuadMassHi28_291 : certQuadMassHi28 291 = 34406292960352699905919773 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 6) (L0 := 37201246) (L1 := 39600520) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_291_0 ?_
  change runQuadMassHi28 512 524288 5 37725534 39600520 7725979931150200531037541 = 34406292960352699905919773
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_291_1 ?_
  change runQuadMassHi28 512 524288 4 38249822 39600520 15326807011448924083988943 = 34406292960352699905919773
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_291_2 ?_
  change runQuadMassHi28 512 524288 3 38774110 39600520 22817434112528541473428469 = 34406292960352699905919773
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_291_3 ?_
  change runQuadMassHi28 512 524288 2 39298398 39600520 30199006464639451544795847 = 34406292960352699905919773
  refine runQuadMassHi28_step (W := 302122) (by decide +kernel) (by decide +kernel) qseg_291_4 ?_
  change runQuadMassHi28 512 524288 1 39600520 39600520 34406292960352699905919773 = 34406292960352699905919773
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_292_0 : evalQuadMassHi28Seg 512 39600520 524288 = 7218274278808647258506456 := by decide +kernel
private theorem qseg_292_1 : evalQuadMassHi28Seg 512 40124808 524288 = 7156738591979414970814881 := by decide +kernel
private theorem qseg_292_2 : evalQuadMassHi28Seg 512 40649096 524288 = 7028407960488818505681457 := by decide +kernel
private theorem qseg_292_3 : evalQuadMassHi28Seg 512 41173384 524288 = 6934675622313437214929794 := by decide +kernel
private theorem qseg_292_4 : evalQuadMassHi28Seg 512 41697672 456863 = 5973105897483454670585388 := by decide +kernel
theorem certQuadMassHi28_292 : certQuadMassHi28 292 = 34311202351073772620517976 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 6) (L0 := 39600520) (L1 := 42154535) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_292_0 ?_
  change runQuadMassHi28 512 524288 5 40124808 42154535 7218274278808647258506456 = 34311202351073772620517976
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_292_1 ?_
  change runQuadMassHi28 512 524288 4 40649096 42154535 14375012870788062229321337 = 34311202351073772620517976
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_292_2 ?_
  change runQuadMassHi28 512 524288 3 41173384 42154535 21403420831276880735002794 = 34311202351073772620517976
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_292_3 ?_
  change runQuadMassHi28 512 524288 2 41697672 42154535 28338096453590317949932588 = 34311202351073772620517976
  refine runQuadMassHi28_step (W := 456863) (by decide +kernel) (by decide +kernel) qseg_292_4 ?_
  change runQuadMassHi28 512 524288 1 42154535 42154535 34311202351073772620517976 = 34311202351073772620517976
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_293_0 : evalQuadMassHi28Seg 512 42154535 524288 = 6759805033588326725594443 := by decide +kernel
private theorem qseg_293_1 : evalQuadMassHi28Seg 512 42678823 524288 = 6683127549181141554787180 := by decide +kernel
private theorem qseg_293_2 : evalQuadMassHi28Seg 512 43203111 524288 = 6593463966849099915820636 := by decide +kernel
private theorem qseg_293_3 : evalQuadMassHi28Seg 512 43727399 524288 = 6527195373252301793005949 := by decide +kernel
private theorem qseg_293_4 : evalQuadMassHi28Seg 512 44251687 524288 = 6425172288582745547646197 := by decide +kernel
private theorem qseg_293_5 : evalQuadMassHi28Seg 512 44775975 97294 = 1175698830079805123116406 := by decide +kernel
theorem certQuadMassHi28_293 : certQuadMassHi28 293 = 34164463041533420659970811 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 7) (L0 := 42154535) (L1 := 44873269) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_293_0 ?_
  change runQuadMassHi28 512 524288 6 42678823 44873269 6759805033588326725594443 = 34164463041533420659970811
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_293_1 ?_
  change runQuadMassHi28 512 524288 5 43203111 44873269 13442932582769468280381623 = 34164463041533420659970811
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_293_2 ?_
  change runQuadMassHi28 512 524288 4 43727399 44873269 20036396549618568196202259 = 34164463041533420659970811
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_293_3 ?_
  change runQuadMassHi28 512 524288 3 44251687 44873269 26563591922870869989208208 = 34164463041533420659970811
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_293_4 ?_
  change runQuadMassHi28 512 524288 2 44775975 44873269 32988764211453615536854405 = 34164463041533420659970811
  refine runQuadMassHi28_step (W := 97294) (by decide +kernel) (by decide +kernel) qseg_293_5 ?_
  change runQuadMassHi28 512 524288 1 44873269 44873269 34164463041533420659970811 = 34164463041533420659970811
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_294_0 : evalQuadMassHi28Seg 512 44873269 524288 = 6348742726462490457697907 := by decide +kernel
private theorem qseg_294_1 : evalQuadMassHi28Seg 512 45397557 524288 = 6265592867711812005452665 := by decide +kernel
private theorem qseg_294_2 : evalQuadMassHi28Seg 512 45921845 524288 = 6190836700849552250462239 := by decide +kernel
private theorem qseg_294_3 : evalQuadMassHi28Seg 512 46446133 524288 = 6107385595352188001630381 := by decide +kernel
private theorem qseg_294_4 : evalQuadMassHi28Seg 512 46970421 524288 = 6060433042234535408189881 := by decide +kernel
private theorem qseg_294_5 : evalQuadMassHi28Seg 512 47494709 272637 = 3118850600704985325656971 := by decide +kernel
theorem certQuadMassHi28_294 : certQuadMassHi28 294 = 34091841533315563449090044 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 7) (L0 := 44873269) (L1 := 47767346) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_294_0 ?_
  change runQuadMassHi28 512 524288 6 45397557 47767346 6348742726462490457697907 = 34091841533315563449090044
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_294_1 ?_
  change runQuadMassHi28 512 524288 5 45921845 47767346 12614335594174302463150572 = 34091841533315563449090044
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_294_2 ?_
  change runQuadMassHi28 512 524288 4 46446133 47767346 18805172295023854713612811 = 34091841533315563449090044
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_294_3 ?_
  change runQuadMassHi28 512 524288 3 46970421 47767346 24912557890376042715243192 = 34091841533315563449090044
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_294_4 ?_
  change runQuadMassHi28 512 524288 2 47494709 47767346 30972990932610578123433073 = 34091841533315563449090044
  refine runQuadMassHi28_step (W := 272637) (by decide +kernel) (by decide +kernel) qseg_294_5 ?_
  change runQuadMassHi28 512 524288 1 47767346 47767346 34091841533315563449090044 = 34091841533315563449090044
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_295_0 : evalQuadMassHi28Seg 512 47767346 524288 = 5926510420840020690110904 := by decide +kernel
private theorem qseg_295_1 : evalQuadMassHi28Seg 512 48291634 524288 = 5885986313646093320439571 := by decide +kernel
private theorem qseg_295_2 : evalQuadMassHi28Seg 512 48815922 524288 = 5804254721163170656203784 := by decide +kernel
private theorem qseg_295_3 : evalQuadMassHi28Seg 512 49340210 524288 = 5726512347337840695235348 := by decide +kernel
private theorem qseg_295_4 : evalQuadMassHi28Seg 512 49864498 524288 = 5667125587439385073922518 := by decide +kernel
private theorem qseg_295_5 : evalQuadMassHi28Seg 512 50388786 459289 = 4929283634988496497880117 := by decide +kernel
theorem certQuadMassHi28_295 : certQuadMassHi28 295 = 33939673025415006933792242 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 7) (L0 := 47767346) (L1 := 50848075) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_295_0 ?_
  change runQuadMassHi28 512 524288 6 48291634 50848075 5926510420840020690110904 = 33939673025415006933792242
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_295_1 ?_
  change runQuadMassHi28 512 524288 5 48815922 50848075 11812496734486114010550475 = 33939673025415006933792242
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_295_2 ?_
  change runQuadMassHi28 512 524288 4 49340210 50848075 17616751455649284666754259 = 33939673025415006933792242
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_295_3 ?_
  change runQuadMassHi28 512 524288 3 49864498 50848075 23343263802987125361989607 = 33939673025415006933792242
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_295_4 ?_
  change runQuadMassHi28 512 524288 2 50388786 50848075 29010389390426510435912125 = 33939673025415006933792242
  refine runQuadMassHi28_step (W := 459289) (by decide +kernel) (by decide +kernel) qseg_295_5 ?_
  change runQuadMassHi28 512 524288 1 50848075 50848075 33939673025415006933792242 = 33939673025415006933792242
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_296_0 : evalQuadMassHi28Seg 512 50848075 524288 = 5577212575668655388528621 := by decide +kernel
private theorem qseg_296_1 : evalQuadMassHi28Seg 512 51372363 524288 = 5497528363746322058636920 := by decide +kernel
private theorem qseg_296_2 : evalQuadMassHi28Seg 512 51896651 524288 = 5455719323700032896620719 := by decide +kernel
private theorem qseg_296_3 : evalQuadMassHi28Seg 512 52420939 524288 = 5380991665516682347670381 := by decide +kernel
private theorem qseg_296_4 : evalQuadMassHi28Seg 512 52945227 524288 = 5321879607888229703140370 := by decide +kernel
private theorem qseg_296_5 : evalQuadMassHi28Seg 512 53469515 524288 = 5285636313951749360173777 := by decide +kernel
private theorem qseg_296_6 : evalQuadMassHi28Seg 512 53993803 133691 = 1340804386901409621446647 := by decide +kernel
theorem certQuadMassHi28_296 : certQuadMassHi28 296 = 33859772237373081376217435 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 8) (L0 := 50848075) (L1 := 54127494) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_0 ?_
  change runQuadMassHi28 512 524288 7 51372363 54127494 5577212575668655388528621 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_1 ?_
  change runQuadMassHi28 512 524288 6 51896651 54127494 11074740939414977447165541 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_2 ?_
  change runQuadMassHi28 512 524288 5 52420939 54127494 16530460263115010343786260 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_3 ?_
  change runQuadMassHi28 512 524288 4 52945227 54127494 21911451928631692691456641 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_4 ?_
  change runQuadMassHi28 512 524288 3 53469515 54127494 27233331536519922394597011 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_296_5 ?_
  change runQuadMassHi28 512 524288 2 53993803 54127494 32518967850471671754770788 = 33859772237373081376217435
  refine runQuadMassHi28_step (W := 133691) (by decide +kernel) (by decide +kernel) qseg_296_6 ?_
  change runQuadMassHi28 512 524288 1 54127494 54127494 33859772237373081376217435 = 33859772237373081376217435
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_297_0 : evalQuadMassHi28Seg 512 54127494 524288 = 5222680353820654928137670 := by decide +kernel
private theorem qseg_297_1 : evalQuadMassHi28Seg 512 54651782 524288 = 5154618996639028139286898 := by decide +kernel
private theorem qseg_297_2 : evalQuadMassHi28Seg 512 55176070 524288 = 5105449817867067774507447 := by decide +kernel
private theorem qseg_297_3 : evalQuadMassHi28Seg 512 55700358 524288 = 5052399654578350370747300 := by decide +kernel
private theorem qseg_297_4 : evalQuadMassHi28Seg 512 56224646 524288 = 5007663247408787330953524 := by decide +kernel
private theorem qseg_297_5 : evalQuadMassHi28Seg 512 56748934 524288 = 4936876540598558897371657 := by decide +kernel
private theorem qseg_297_6 : evalQuadMassHi28Seg 512 57273222 345195 = 3239841163366745239557848 := by decide +kernel
theorem certQuadMassHi28_297 : certQuadMassHi28 297 = 33719529774279192680562344 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 8) (L0 := 54127494) (L1 := 57618417) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_0 ?_
  change runQuadMassHi28 512 524288 7 54651782 57618417 5222680353820654928137670 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_1 ?_
  change runQuadMassHi28 512 524288 6 55176070 57618417 10377299350459683067424568 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_2 ?_
  change runQuadMassHi28 512 524288 5 55700358 57618417 15482749168326750841932015 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_3 ?_
  change runQuadMassHi28 512 524288 4 56224646 57618417 20535148822905101212679315 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_4 ?_
  change runQuadMassHi28 512 524288 3 56748934 57618417 25542812070313888543632839 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_297_5 ?_
  change runQuadMassHi28 512 524288 2 57273222 57618417 30479688610912447441004496 = 33719529774279192680562344
  refine runQuadMassHi28_step (W := 345195) (by decide +kernel) (by decide +kernel) qseg_297_6 ?_
  change runQuadMassHi28 512 524288 1 57618417 57618417 33719529774279192680562344 = 33719529774279192680562344
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_298_0 : evalQuadMassHi28Seg 512 57618417 524288 = 4883239868622417306890163 := by decide +kernel
private theorem qseg_298_1 : evalQuadMassHi28Seg 512 58142705 524288 = 4831820205432364112905038 := by decide +kernel
private theorem qseg_298_2 : evalQuadMassHi28Seg 512 58666993 524288 = 4782462013712818920267476 := by decide +kernel
private theorem qseg_298_3 : evalQuadMassHi28Seg 512 59191281 524288 = 4728536423009852226762887 := by decide +kernel
private theorem qseg_298_4 : evalQuadMassHi28Seg 512 59715569 524288 = 4703456306594919625666411 := by decide +kernel
private theorem qseg_298_5 : evalQuadMassHi28Seg 512 60239857 524288 = 4650428238400210907204691 := by decide +kernel
private theorem qseg_298_6 : evalQuadMassHi28Seg 512 60764145 524288 = 4600134651784707124589402 := by decide +kernel
private theorem qseg_298_7 : evalQuadMassHi28Seg 512 61288433 46053 = 409141368685731139277430 := by decide +kernel
theorem certQuadMassHi28_298 : certQuadMassHi28 298 = 33589219076243021363563498 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 9) (L0 := 57618417) (L1 := 61334486) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_0 ?_
  change runQuadMassHi28 512 524288 8 58142705 61334486 4883239868622417306890163 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_1 ?_
  change runQuadMassHi28 512 524288 7 58666993 61334486 9715060074054781419795201 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_2 ?_
  change runQuadMassHi28 512 524288 6 59191281 61334486 14497522087767600340062677 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_3 ?_
  change runQuadMassHi28 512 524288 5 59715569 61334486 19226058510777452566825564 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_4 ?_
  change runQuadMassHi28 512 524288 4 60239857 61334486 23929514817372372192491975 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_5 ?_
  change runQuadMassHi28 512 524288 3 60764145 61334486 28579943055772583099696666 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_298_6 ?_
  change runQuadMassHi28 512 524288 2 61288433 61334486 33180077707557290224286068 = 33589219076243021363563498
  refine runQuadMassHi28_step (W := 46053) (by decide +kernel) (by decide +kernel) qseg_298_7 ?_
  change runQuadMassHi28 512 524288 1 61334486 61334486 33589219076243021363563498 = 33589219076243021363563498
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_299_0 : evalQuadMassHi28Seg 512 61334486 524288 = 4575362324127693970579480 := by decide +kernel
private theorem qseg_299_1 : evalQuadMassHi28Seg 512 61858774 524288 = 4537721964161113226295449 := by decide +kernel
private theorem qseg_299_2 : evalQuadMassHi28Seg 512 62383062 524288 = 4489096577885558356727571 := by decide +kernel
private theorem qseg_299_3 : evalQuadMassHi28Seg 512 62907350 524288 = 4452274090141926792743220 := by decide +kernel
private theorem qseg_299_4 : evalQuadMassHi28Seg 512 63431638 524288 = 4406987539678207344807671 := by decide +kernel
private theorem qseg_299_5 : evalQuadMassHi28Seg 512 63955926 524288 = 4385776272406898829571434 := by decide +kernel
private theorem qseg_299_6 : evalQuadMassHi28Seg 512 64480214 524288 = 4332988705866079003546980 := by decide +kernel
private theorem qseg_299_7 : evalQuadMassHi28Seg 512 65004502 285718 = 2338311484426998037532784 := by decide +kernel
theorem certQuadMassHi28_299 : certQuadMassHi28 299 = 33518518958694475561804589 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 9) (L0 := 61334486) (L1 := 65290220) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_0 ?_
  change runQuadMassHi28 512 524288 8 61858774 65290220 4575362324127693970579480 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_1 ?_
  change runQuadMassHi28 512 524288 7 62383062 65290220 9113084288288807196874929 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_2 ?_
  change runQuadMassHi28 512 524288 6 62907350 65290220 13602180866174365553602500 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_3 ?_
  change runQuadMassHi28 512 524288 5 63431638 65290220 18054454956316292346345720 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_4 ?_
  change runQuadMassHi28 512 524288 4 63955926 65290220 22461442495994499691153391 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_5 ?_
  change runQuadMassHi28 512 524288 3 64480214 65290220 26847218768401398520724825 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_299_6 ?_
  change runQuadMassHi28 512 524288 2 65004502 65290220 31180207474267477524271805 = 33518518958694475561804589
  refine runQuadMassHi28_step (W := 285718) (by decide +kernel) (by decide +kernel) qseg_299_7 ?_
  change runQuadMassHi28 512 524288 1 65290220 65290220 33518518958694475561804589 = 33518518958694475561804589
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_300_0 : evalQuadMassHi28Seg 512 65290220 524288 = 4286396573772877433569290 := by decide +kernel
private theorem qseg_300_1 : evalQuadMassHi28Seg 512 65814508 524288 = 4237926429584029819485513 := by decide +kernel
private theorem qseg_300_2 : evalQuadMassHi28Seg 512 66338796 524288 = 4203137091507963955115242 := by decide +kernel
private theorem qseg_300_3 : evalQuadMassHi28Seg 512 66863084 524288 = 4175856682742823294159908 := by decide +kernel
private theorem qseg_300_4 : evalQuadMassHi28Seg 512 67387372 524288 = 4132316502114680634087181 := by decide +kernel
private theorem qseg_300_5 : evalQuadMassHi28Seg 512 67911660 524288 = 4112372327864541645751481 := by decide +kernel
private theorem qseg_300_6 : evalQuadMassHi28Seg 512 68435948 524288 = 4071534204964240699512607 := by decide +kernel
private theorem qseg_300_7 : evalQuadMassHi28Seg 512 68960236 524288 = 4032495763597536474550069 := by decide +kernel
private theorem qseg_300_8 : evalQuadMassHi28Seg 512 69484524 16554 = 129941614931695013178366 := by decide +kernel
theorem certQuadMassHi28_300 : certQuadMassHi28 300 = 33381977191080388969409657 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 10) (L0 := 65290220) (L1 := 69501078) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_0 ?_
  change runQuadMassHi28 512 524288 9 65814508 69501078 4286396573772877433569290 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_1 ?_
  change runQuadMassHi28 512 524288 8 66338796 69501078 8524323003356907253054803 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_2 ?_
  change runQuadMassHi28 512 524288 7 66863084 69501078 12727460094864871208170045 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_3 ?_
  change runQuadMassHi28 512 524288 6 67387372 69501078 16903316777607694502329953 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_4 ?_
  change runQuadMassHi28 512 524288 5 67911660 69501078 21035633279722375136417134 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_5 ?_
  change runQuadMassHi28 512 524288 4 68435948 69501078 25148005607586916782168615 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_6 ?_
  change runQuadMassHi28 512 524288 3 68960236 69501078 29219539812551157481681222 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_300_7 ?_
  change runQuadMassHi28 512 524288 2 69484524 69501078 33252035576148693956231291 = 33381977191080388969409657
  refine runQuadMassHi28_step (W := 16554) (by decide +kernel) (by decide +kernel) qseg_300_8 ?_
  change runQuadMassHi28 512 524288 1 69501078 69501078 33381977191080388969409657 = 33381977191080388969409657
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_301_0 : evalQuadMassHi28Seg 512 69501078 524288 = 4012273281202933037929704 := by decide +kernel
private theorem qseg_301_1 : evalQuadMassHi28Seg 512 70025366 524288 = 3958692254246923734685620 := by decide +kernel
private theorem qseg_301_2 : evalQuadMassHi28Seg 512 70549654 524288 = 3950414574380945902325861 := by decide +kernel
private theorem qseg_301_3 : evalQuadMassHi28Seg 512 71073942 524288 = 3923931735449361230582392 := by decide +kernel
private theorem qseg_301_4 : evalQuadMassHi28Seg 512 71598230 524288 = 3897097131804680330699338 := by decide +kernel
private theorem qseg_301_5 : evalQuadMassHi28Seg 512 72122518 524288 = 3843664684062521102032423 := by decide +kernel
private theorem qseg_301_6 : evalQuadMassHi28Seg 512 72646806 524288 = 3831775441455501724555685 := by decide +kernel
private theorem qseg_301_7 : evalQuadMassHi28Seg 512 73171094 524288 = 3799385758200997729796377 := by decide +kernel
private theorem qseg_301_8 : evalQuadMassHi28Seg 512 73695382 288130 = 2074773394786617591864366 := by decide +kernel
theorem certQuadMassHi28_301 : certQuadMassHi28 301 = 33292008255590482384471766 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 10) (L0 := 69501078) (L1 := 73983512) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_0 ?_
  change runQuadMassHi28 512 524288 9 70025366 73983512 4012273281202933037929704 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_1 ?_
  change runQuadMassHi28 512 524288 8 70549654 73983512 7970965535449856772615324 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_2 ?_
  change runQuadMassHi28 512 524288 7 71073942 73983512 11921380109830802674941185 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_3 ?_
  change runQuadMassHi28 512 524288 6 71598230 73983512 15845311845280163905523577 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_4 ?_
  change runQuadMassHi28 512 524288 5 72122518 73983512 19742408977084844236222915 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_5 ?_
  change runQuadMassHi28 512 524288 4 72646806 73983512 23586073661147365338255338 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_6 ?_
  change runQuadMassHi28 512 524288 3 73171094 73983512 27417849102602867062811023 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_301_7 ?_
  change runQuadMassHi28 512 524288 2 73695382 73983512 31217234860803864792607400 = 33292008255590482384471766
  refine runQuadMassHi28_step (W := 288130) (by decide +kernel) (by decide +kernel) qseg_301_8 ?_
  change runQuadMassHi28 512 524288 1 73983512 73983512 33292008255590482384471766 = 33292008255590482384471766
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_302_0 : evalQuadMassHi28Seg 512 73983512 524288 = 3751950460676552126648871 := by decide +kernel
private theorem qseg_302_1 : evalQuadMassHi28Seg 512 74507800 524288 = 3720351754630232741929599 := by decide +kernel
private theorem qseg_302_2 : evalQuadMassHi28Seg 512 75032088 524288 = 3686372558310139792763904 := by decide +kernel
private theorem qseg_302_3 : evalQuadMassHi28Seg 512 75556376 524288 = 3668333932433325099038724 := by decide +kernel
private theorem qseg_302_4 : evalQuadMassHi28Seg 512 76080664 524288 = 3644608266299641807437352 := by decide +kernel
private theorem qseg_302_5 : evalQuadMassHi28Seg 512 76604952 524288 = 3617045356055309589274044 := by decide +kernel
private theorem qseg_302_6 : evalQuadMassHi28Seg 512 77129240 524288 = 3595315457232454975066161 := by decide +kernel
private theorem qseg_302_7 : evalQuadMassHi28Seg 512 77653528 524288 = 3573989601549727364478190 := by decide +kernel
private theorem qseg_302_8 : evalQuadMassHi28Seg 512 78177816 524288 = 3538193022525375044370129 := by decide +kernel
private theorem qseg_302_9 : evalQuadMassHi28Seg 512 78702104 52935 = 358065180446555722033765 := by decide +kernel
theorem certQuadMassHi28_302 : certQuadMassHi28 302 = 33154225590159314263040739 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 11) (L0 := 73983512) (L1 := 78755039) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_0 ?_
  change runQuadMassHi28 512 524288 10 74507800 78755039 3751950460676552126648871 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_1 ?_
  change runQuadMassHi28 512 524288 9 75032088 78755039 7472302215306784868578470 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_2 ?_
  change runQuadMassHi28 512 524288 8 75556376 78755039 11158674773616924661342374 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_3 ?_
  change runQuadMassHi28 512 524288 7 76080664 78755039 14827008706050249760381098 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_4 ?_
  change runQuadMassHi28 512 524288 6 76604952 78755039 18471616972349891567818450 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_5 ?_
  change runQuadMassHi28 512 524288 5 77129240 78755039 22088662328405201157092494 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_6 ?_
  change runQuadMassHi28 512 524288 4 77653528 78755039 25683977785637656132158655 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_7 ?_
  change runQuadMassHi28 512 524288 3 78177816 78755039 29257967387187383496636845 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_302_8 ?_
  change runQuadMassHi28 512 524288 2 78702104 78755039 32796160409712758541006974 = 33154225590159314263040739
  refine runQuadMassHi28_step (W := 52935) (by decide +kernel) (by decide +kernel) qseg_302_9 ?_
  change runQuadMassHi28 512 524288 1 78755039 78755039 33154225590159314263040739 = 33154225590159314263040739
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_303_0 : evalQuadMassHi28Seg 512 78755039 524288 = 3509884588984400419190318 := by decide +kernel
private theorem qseg_303_1 : evalQuadMassHi28Seg 512 79279327 524288 = 3485284157392044361765286 := by decide +kernel
private theorem qseg_303_2 : evalQuadMassHi28Seg 512 79803615 524288 = 3474401081329630951372249 := by decide +kernel
private theorem qseg_303_3 : evalQuadMassHi28Seg 512 80327903 524288 = 3436187571506544737165469 := by decide +kernel
private theorem qseg_303_4 : evalQuadMassHi28Seg 512 80852191 524288 = 3415621442487312877766896 := by decide +kernel
private theorem qseg_303_5 : evalQuadMassHi28Seg 512 81376479 524288 = 3405932623859629832188642 := by decide +kernel
private theorem qseg_303_6 : evalQuadMassHi28Seg 512 81900767 524288 = 3371185991710891563829625 := by decide +kernel
private theorem qseg_303_7 : evalQuadMassHi28Seg 512 82425055 524288 = 3340128101353864894272465 := by decide +kernel
private theorem qseg_303_8 : evalQuadMassHi28Seg 512 82949343 524288 = 3333209838151413907958596 := by decide +kernel
private theorem qseg_303_9 : evalQuadMassHi28Seg 512 83473631 360672 = 2280649883239258720255567 := by decide +kernel
theorem certQuadMassHi28_303 : certQuadMassHi28 303 = 33052485280014992265765113 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 11) (L0 := 78755039) (L1 := 83834303) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_0 ?_
  change runQuadMassHi28 512 524288 10 79279327 83834303 3509884588984400419190318 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_1 ?_
  change runQuadMassHi28 512 524288 9 79803615 83834303 6995168746376444780955604 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_2 ?_
  change runQuadMassHi28 512 524288 8 80327903 83834303 10469569827706075732327853 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_3 ?_
  change runQuadMassHi28 512 524288 7 80852191 83834303 13905757399212620469493322 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_4 ?_
  change runQuadMassHi28 512 524288 6 81376479 83834303 17321378841699933347260218 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_5 ?_
  change runQuadMassHi28 512 524288 5 81900767 83834303 20727311465559563179448860 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_6 ?_
  change runQuadMassHi28 512 524288 4 82425055 83834303 24098497457270454743278485 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_7 ?_
  change runQuadMassHi28 512 524288 3 82949343 83834303 27438625558624319637550950 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_303_8 ?_
  change runQuadMassHi28 512 524288 2 83473631 83834303 30771835396775733545509546 = 33052485280014992265765113
  refine runQuadMassHi28_step (W := 360672) (by decide +kernel) (by decide +kernel) qseg_303_9 ?_
  change runQuadMassHi28 512 524288 1 83834303 83834303 33052485280014992265765113 = 33052485280014992265765113
  exact runQuadMassHi28_done (by decide +kernel)

private theorem qseg_304_0 : evalQuadMassHi28Seg 512 83834303 524288 = 3293899812308783679927307 := by decide +kernel
private theorem qseg_304_1 : evalQuadMassHi28Seg 512 84358591 524288 = 3275620084386380822510919 := by decide +kernel
private theorem qseg_304_2 : evalQuadMassHi28Seg 512 84882879 524288 = 3244900017171507888051510 := by decide +kernel
private theorem qseg_304_3 : evalQuadMassHi28Seg 512 85407167 524288 = 3239218631527437359903190 := by decide +kernel
private theorem qseg_304_4 : evalQuadMassHi28Seg 512 85931455 524288 = 3203207543004603675512948 := by decide +kernel
private theorem qseg_304_5 : evalQuadMassHi28Seg 512 86455743 524288 = 3189328490515563630638533 := by decide +kernel
private theorem qseg_304_6 : evalQuadMassHi28Seg 512 86980031 524288 = 3162308957999927852580735 := by decide +kernel
private theorem qseg_304_7 : evalQuadMassHi28Seg 512 87504319 524288 = 3154637573447739309229895 := by decide +kernel
private theorem qseg_304_8 : evalQuadMassHi28Seg 512 88028607 524288 = 3130558779794164053185380 := by decide +kernel
private theorem qseg_304_9 : evalQuadMassHi28Seg 512 88552895 524288 = 3115170637257157166888881 := by decide +kernel
private theorem qseg_304_10 : evalQuadMassHi28Seg 512 89077183 163967 = 960754684499725106430442 := by decide +kernel
theorem certQuadMassHi28_304 : certQuadMassHi28 304 = 32969605211912990544859740 := by
  refine certQuadMassHi28_eq (ch := 512) (segW := 524288) (fuel := 12) (L0 := 83834303) (L1 := 89241150) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_0 ?_
  change runQuadMassHi28 512 524288 11 84358591 89241150 3293899812308783679927307 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_1 ?_
  change runQuadMassHi28 512 524288 10 84882879 89241150 6569519896695164502438226 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_2 ?_
  change runQuadMassHi28 512 524288 9 85407167 89241150 9814419913866672390489736 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_3 ?_
  change runQuadMassHi28 512 524288 8 85931455 89241150 13053638545394109750392926 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_4 ?_
  change runQuadMassHi28 512 524288 7 86455743 89241150 16256846088398713425905874 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_5 ?_
  change runQuadMassHi28 512 524288 6 86980031 89241150 19446174578914277056544407 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_6 ?_
  change runQuadMassHi28 512 524288 5 87504319 89241150 22608483536914204909125142 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_7 ?_
  change runQuadMassHi28 512 524288 4 88028607 89241150 25763121110361944218355037 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_8 ?_
  change runQuadMassHi28 512 524288 3 88552895 89241150 28893679890156108271540417 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 524288) (by decide +kernel) (by decide +kernel) qseg_304_9 ?_
  change runQuadMassHi28 512 524288 2 89077183 89241150 32008850527413265438429298 = 32969605211912990544859740
  refine runQuadMassHi28_step (W := 163967) (by decide +kernel) (by decide +kernel) qseg_304_10 ?_
  change runQuadMassHi28 512 524288 1 89241150 89241150 32969605211912990544859740 = 32969605211912990544859740
  exact runQuadMassHi28_done (by decide +kernel)


end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
