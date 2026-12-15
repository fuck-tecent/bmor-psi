import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18GrhChecker.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhCheckCore
import Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh1.BuchstabSwitchingK2.FiniteSlabs.Bins18GrhBoundaryStates
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins020To031
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins032To043
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins044To055
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins056To067
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins068To079
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins080To091
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins092To103
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins104To115
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins116To127
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins128To139
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins140To151
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins152To163
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins164To175
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins176To187
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins188To199
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins200To211
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins212To223
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins224To235
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins236To247
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins248To259
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins260To271
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins272To282
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins283To293
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins294To304
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins305To315
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins316To326
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins327To337
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins338To348

/-
GRH range certificate from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/FiniteSlabs/OrdMetaShards/Bins18GrhCheck.lean#L141
-/

namespace BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

open Stride1

theorem check_bins18_grh_1 :
    checkGrh18Range 1 20 E1_HI36 OM1_HI36 EM2_1_HI36 EM2_1_LO36 348 1 initSci36 initSci36 = true := by
  refine check_append (j := 1) (front := 10) (back := 338)
    (check_prefix (j := 1) (jStart := 20) (rem := 10) (by decide +kernel)) ?_
  rewrite [ev_001_010, em_001_010]
  refine check_append (j := 11) (front := 9) (back := 329)
    (check_prefix (j := 11) (jStart := 20) (rem := 9) (by decide +kernel)) ?_
  rewrite [ev_011_019, em_011_019]
  refine check_append (j := 20) (front := 12) (back := 317)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins020To031 ?_
  rewrite [ev_020_031, em_020_031]
  refine check_append (j := 32) (front := 12) (back := 305)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins032To043 ?_
  rewrite [ev_032_043, em_032_043]
  refine check_append (j := 44) (front := 12) (back := 293)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins044To055 ?_
  rewrite [ev_044_055, em_044_055]
  refine check_append (j := 56) (front := 12) (back := 281)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins056To067 ?_
  rewrite [ev_056_067, em_056_067]
  refine check_append (j := 68) (front := 12) (back := 269)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins068To079 ?_
  rewrite [ev_068_079, em_068_079]
  refine check_append (j := 80) (front := 12) (back := 257)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins080To091 ?_
  rewrite [ev_080_091, em_080_091]
  refine check_append (j := 92) (front := 12) (back := 245)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins092To103 ?_
  rewrite [ev_092_103, em_092_103]
  refine check_append (j := 104) (front := 12) (back := 233)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins104To115 ?_
  rewrite [ev_104_115, em_104_115]
  refine check_append (j := 116) (front := 12) (back := 221)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins116To127 ?_
  rewrite [ev_116_127, em_116_127]
  refine check_append (j := 128) (front := 12) (back := 209)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins128To139 ?_
  rewrite [ev_128_139, em_128_139]
  refine check_append (j := 140) (front := 12) (back := 197)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins140To151 ?_
  rewrite [ev_140_151, em_140_151]
  refine check_append (j := 152) (front := 12) (back := 185)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins152To163 ?_
  rewrite [ev_152_163, em_152_163]
  refine check_append (j := 164) (front := 12) (back := 173)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins164To175 ?_
  rewrite [ev_164_175, em_164_175]
  refine check_append (j := 176) (front := 12) (back := 161)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins176To187 ?_
  rewrite [ev_176_187, em_176_187]
  refine check_append (j := 188) (front := 12) (back := 149)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins188To199 ?_
  rewrite [ev_188_199, em_188_199]
  refine check_append (j := 200) (front := 12) (back := 137)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins200To211 ?_
  rewrite [ev_200_211, em_200_211]
  refine check_append (j := 212) (front := 12) (back := 125)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins212To223 ?_
  rewrite [ev_212_223, em_212_223]
  refine check_append (j := 224) (front := 12) (back := 113)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins224To235 ?_
  rewrite [ev_224_235, em_224_235]
  refine check_append (j := 236) (front := 12) (back := 101)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins236To247 ?_
  rewrite [ev_236_247, em_236_247]
  refine check_append (j := 248) (front := 12) (back := 89)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins248To259 ?_
  rewrite [ev_248_259, em_248_259]
  refine check_append (j := 260) (front := 12) (back := 77)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins260To271 ?_
  rewrite [ev_260_271, em_260_271]
  refine check_append (j := 272) (front := 11) (back := 66)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins272To282 ?_
  rewrite [ev_272_282, em_272_282]
  refine check_append (j := 283) (front := 11) (back := 55)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins283To293 ?_
  rewrite [ev_283_293, em_283_293]
  refine check_append (j := 294) (front := 11) (back := 44)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins294To304 ?_
  rewrite [ev_294_304, em_294_304]
  refine check_append (j := 305) (front := 11) (back := 33)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins305To315 ?_
  rewrite [ev_305_315, em_305_315]
  refine check_append (j := 316) (front := 11) (back := 22)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins316To326 ?_
  rewrite [ev_316_326, em_316_326]
  refine check_append (j := 327) (front := 11) (back := 11)
    Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins327To337 ?_
  rewrite [ev_327_337, em_327_337]
  exact Conjectures.EmberEdisonNumberTheory.BuchstabK2Bins18Grh1Bins338To348

end BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

open BuchstabSwitchingK2.FiniteSlabs.Bins18Grh

theorem Conjectures.EmberEdisonNumberTheory.BuchstabK2FineOrdinaryBins18Grh1 :
    checkGrh18Range 1 20 E1_HI36 OM1_HI36 EM2_1_HI36 EM2_1_LO36 348 1 initSci36 initSci36 = true :=
  check_bins18_grh_1
