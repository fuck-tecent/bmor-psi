import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.SideChecks0
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.SideChecks1
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.SideChecks2
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.SideChecks3
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.SideChecks4
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.SideChecks5
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.SideChecks6
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.SideChecks7
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.SideChecks8
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.SideChecks9
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.HeadChecks29
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineHighRankVariation.NodeEndpoints29

namespace WideSpline29

open AquilaSpline AquilaSpline.KernelCert

theorem sidePack29_0_2 : validRange sidePairTest29 192 242 := validRange_join sideGroup29_0 sideGroup29_1
theorem sidePack29_2_4 : validRange sidePairTest29 242 292 := validRange_join sideGroup29_2 sideGroup29_3
theorem sidePack29_4_6 : validRange sidePairTest29 292 342 := validRange_join sideGroup29_4 sideGroup29_5
theorem sidePack29_6_8 : validRange sidePairTest29 342 392 := validRange_join sideGroup29_6 sideGroup29_7
theorem sidePack29_8_10 : validRange sidePairTest29 392 440 := validRange_join sideGroup29_8 sideGroup29_9
theorem sidePack29_0_4 : validRange sidePairTest29 192 292 := validRange_join sidePack29_0_2 sidePack29_2_4
theorem sidePack29_4_8 : validRange sidePairTest29 292 392 := validRange_join sidePack29_4_6 sidePack29_6_8
theorem sidePack29_0_8 : validRange sidePairTest29 192 392 := validRange_join sidePack29_0_4 sidePack29_4_8
theorem sidePack29_0_10 : validRange sidePairTest29 192 440 := validRange_join sidePack29_0_8 sidePack29_8_10

theorem actual_left_bounds29 (k : ℕ) (hl : 192 ≤ k) (hk : k < 440) :
    calcLeft29 k ≤ leftTick29 k := (sidePair29_true hk (sidePack29_0_10 k hl hk)).1

theorem actual_right_bounds29 (k : ℕ) (hl : 192 ≤ k) (hk : k < 440) :
    calcRight29 k ≤ rightTick29 k := (sidePair29_true hk (sidePack29_0_10 k hl hk)).2

theorem checkedEndpoints29 : EndpointBounds29 :=
  endpointBounds29_of_ticks (allEndpointTicks29 actual_left_bounds29 actual_right_bounds29)

end WideSpline29
