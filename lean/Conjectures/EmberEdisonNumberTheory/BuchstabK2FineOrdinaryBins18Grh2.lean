import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh2.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhBoundaryStates
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins039To050
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins051To062
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins063To074
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins075To086
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins087To098
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins099To110
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins111To122
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins123To134
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins135To146
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins147To158
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins159To170

/-
GRH range certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L137
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

open Stride2

theorem check_bins18_grh_2 :
    checkGrh18Range 2 39 E2_HI36 OM2_HI36 EM2_2_HI36 EM2_2_LO36 170 1 initSci36 initSci36 = true := by
  refine check_append (j := 1) (front := 10) (back := 160)
    (check_prefix (j := 1) (jStart := 39) (rem := 10) (by decide +kernel)) ?_
  rewrite [ev_001_010, em_001_010]
  refine check_append (j := 11) (front := 10) (back := 150)
    (check_prefix (j := 11) (jStart := 39) (rem := 10) (by decide +kernel)) ?_
  rewrite [ev_011_020, em_011_020]
  refine check_append (j := 21) (front := 9) (back := 141)
    (check_prefix (j := 21) (jStart := 39) (rem := 9) (by decide +kernel)) ?_
  rewrite [ev_021_029, em_021_029]
  refine check_append (j := 30) (front := 9) (back := 132)
    (check_prefix (j := 30) (jStart := 39) (rem := 9) (by decide +kernel)) ?_
  rewrite [ev_030_038, em_030_038]
  refine check_append (j := 39) (front := 12) (back := 120)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins039To050 ?_
  rewrite [ev_039_050, em_039_050]
  refine check_append (j := 51) (front := 12) (back := 108)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins051To062 ?_
  rewrite [ev_051_062, em_051_062]
  refine check_append (j := 63) (front := 12) (back := 96)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins063To074 ?_
  rewrite [ev_063_074, em_063_074]
  refine check_append (j := 75) (front := 12) (back := 84)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins075To086 ?_
  rewrite [ev_075_086, em_075_086]
  refine check_append (j := 87) (front := 12) (back := 72)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins087To098 ?_
  rewrite [ev_087_098, em_087_098]
  refine check_append (j := 99) (front := 12) (back := 60)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins099To110 ?_
  rewrite [ev_099_110, em_099_110]
  refine check_append (j := 111) (front := 12) (back := 48)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins111To122 ?_
  rewrite [ev_111_122, em_111_122]
  refine check_append (j := 123) (front := 12) (back := 36)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins123To134 ?_
  rewrite [ev_123_134, em_123_134]
  refine check_append (j := 135) (front := 12) (back := 24)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins135To146 ?_
  rewrite [ev_135_146, em_135_146]
  refine check_append (j := 147) (front := 12) (back := 12)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins147To158 ?_
  rewrite [ev_147_158, em_147_158]
  exact Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh2Bins159To170

end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

open BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh2 :
    checkGrh18Range 2 39 E2_HI36 OM2_HI36 EM2_2_HI36 EM2_2_LO36 170 1 initSci36 initSci36 = true :=
  check_bins18_grh_2
