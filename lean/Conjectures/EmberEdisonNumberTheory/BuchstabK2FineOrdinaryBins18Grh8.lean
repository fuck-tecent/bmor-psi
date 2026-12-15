import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh8.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhBoundaryStates
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh8Bins153To163
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh8Bins164To174

/-
GRH range certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L129
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

open Stride8

theorem check_bins18_grh_8 :
    checkGrh18Range 8 153 E8_HI36 OM8_HI36 EM2_8_HI36 EM2_8_LO36 174 1 initSci36 initSci36 = true := by
  refine check_append (j := 1) (front := 12) (back := 162)
    (check_prefix (j := 1) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_001_012, em_001_012]
  refine check_append (j := 13) (front := 12) (back := 150)
    (check_prefix (j := 13) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_013_024, em_013_024]
  refine check_append (j := 25) (front := 12) (back := 138)
    (check_prefix (j := 25) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_025_036, em_025_036]
  refine check_append (j := 37) (front := 12) (back := 126)
    (check_prefix (j := 37) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_037_048, em_037_048]
  refine check_append (j := 49) (front := 12) (back := 114)
    (check_prefix (j := 49) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_049_060, em_049_060]
  refine check_append (j := 61) (front := 12) (back := 102)
    (check_prefix (j := 61) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_061_072, em_061_072]
  refine check_append (j := 73) (front := 12) (back := 90)
    (check_prefix (j := 73) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_073_084, em_073_084]
  refine check_append (j := 85) (front := 12) (back := 78)
    (check_prefix (j := 85) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_085_096, em_085_096]
  refine check_append (j := 97) (front := 12) (back := 66)
    (check_prefix (j := 97) (jStart := 153) (rem := 12) (by decide +kernel)) ?_
  rewrite [ev_097_108, em_097_108]
  refine check_append (j := 109) (front := 11) (back := 55)
    (check_prefix (j := 109) (jStart := 153) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_109_119, em_109_119]
  refine check_append (j := 120) (front := 11) (back := 44)
    (check_prefix (j := 120) (jStart := 153) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_120_130, em_120_130]
  refine check_append (j := 131) (front := 11) (back := 33)
    (check_prefix (j := 131) (jStart := 153) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_131_141, em_131_141]
  refine check_append (j := 142) (front := 11) (back := 22)
    (check_prefix (j := 142) (jStart := 153) (rem := 11) (by decide +kernel)) ?_
  rewrite [ev_142_152, em_142_152]
  refine check_append (j := 153) (front := 11) (back := 11)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh8Bins153To163 ?_
  rewrite [ev_153_163, em_153_163]
  exact Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh8Bins164To174

end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

open BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh8 :
    checkGrh18Range 8 153 E8_HI36 OM8_HI36 EM2_8_HI36 EM2_8_LO36 174 1 initSci36 initSci36 = true :=
  check_bins18_grh_8
