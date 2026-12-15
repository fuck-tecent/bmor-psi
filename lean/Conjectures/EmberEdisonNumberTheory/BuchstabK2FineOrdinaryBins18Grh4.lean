import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh4.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhBoundaryStates
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh4Bins077To088
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh4Bins089To099
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh4Bins100To110
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh4Bins111To121
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh4Bins122To132

/-
GRH range certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L133
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

open Stride4

theorem check_bins18_grh_4 :
    checkGrh18Range 4 77 E4_HI36 OM4_HI36 EM2_4_HI36 EM2_4_LO36 132 1 initSci36 initSci36 = true := by
  refine check_append (j := 1) (front := 11) (back := 121)
    (check_prefix (j := 1) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_001_011, em_001_011]
  refine check_append (j := 12) (front := 11) (back := 110)
    (check_prefix (j := 12) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_012_022, em_012_022]
  refine check_append (j := 23) (front := 11) (back := 99)
    (check_prefix (j := 23) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_023_033, em_023_033]
  refine check_append (j := 34) (front := 11) (back := 88)
    (check_prefix (j := 34) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_034_044, em_034_044]
  refine check_append (j := 45) (front := 11) (back := 77)
    (check_prefix (j := 45) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_045_055, em_045_055]
  refine check_append (j := 56) (front := 11) (back := 66)
    (check_prefix (j := 56) (jStart := 77) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_056_066, em_056_066]
  refine check_append (j := 67) (front := 10) (back := 56)
    (check_prefix (j := 67) (jStart := 77) (rem := 10) (by decide +kernel)) ?_
  rewrite [ev_067_076, em_067_076]
  refine check_append (j := 77) (front := 12) (back := 44)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh4Bins077To088 ?_
  rewrite [ev_077_088, em_077_088]
  refine check_append (j := 89) (front := 11) (back := 33)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh4Bins089To099 ?_
  rewrite [ev_089_099, em_089_099]
  refine check_append (j := 100) (front := 11) (back := 22)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh4Bins100To110 ?_
  rewrite [ev_100_110, em_100_110]
  refine check_append (j := 111) (front := 11) (back := 11)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh4Bins111To121 ?_
  rewrite [ev_111_121, em_111_121]
  exact Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh4Bins122To132

end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

open BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh4 :
    checkGrh18Range 4 77 E4_HI36 OM4_HI36 EM2_4_HI36 EM2_4_LO36 132 1 initSci36 initSci36 = true :=
  check_bins18_grh_4
