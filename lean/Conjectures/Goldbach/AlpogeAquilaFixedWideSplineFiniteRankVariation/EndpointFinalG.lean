import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.NodeCertG
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG0
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG1
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG2
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG3
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG4
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG5
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG6
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG7
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG8
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG9
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG10
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.SideChecksG11
import Conjectures.Goldbach.AlpogeAquilaFixedWideSplineFiniteRankVariation.HeadChecksG
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RetainedMass

section

namespace AquilaSpline
namespace FiniteWideG

open KernelCert

theorem sidePackG0_2 : validRange sidePairTestG 192 236 := validRange_join sideGroupG0 sideGroupG1
theorem sidePackG2_4 : validRange sidePairTestG 236 280 := validRange_join sideGroupG2 sideGroupG3
theorem sidePackG4_6 : validRange sidePairTestG 280 324 := validRange_join sideGroupG4 sideGroupG5
theorem sidePackG6_8 : validRange sidePairTestG 324 368 := validRange_join sideGroupG6 sideGroupG7
theorem sidePackG8_10 : validRange sidePairTestG 368 412 := validRange_join sideGroupG8 sideGroupG9
theorem sidePackG10_12 : validRange sidePairTestG 412 456 := validRange_join sideGroupG10 sideGroupG11
theorem sidePackG0_4 : validRange sidePairTestG 192 280 := validRange_join sidePackG0_2 sidePackG2_4
theorem sidePackG4_8 : validRange sidePairTestG 280 368 := validRange_join sidePackG4_6 sidePackG6_8
theorem sidePackG8_12 : validRange sidePairTestG 368 456 := validRange_join sidePackG8_10 sidePackG10_12
theorem sidePackG0_8 : validRange sidePairTestG 192 368 := validRange_join sidePackG0_4 sidePackG4_8
theorem sidePackG0_12 : validRange sidePairTestG 192 456 := validRange_join sidePackG0_8 sidePackG8_12

theorem actual_left_bounds_G (k : ℕ) (hl : 192 ≤ k) (hk : k < 456) :
    calcLeftG k ≤ leftTickG k := (sidePairG_true hk (sidePackG0_12 k hl hk)).1

theorem actual_right_bounds_G (k : ℕ) (hl : 192 ≤ k) (hk : k < 456) :
    calcRightG k ≤ rightTickG k := (sidePairG_true hk (sidePackG0_12 k hl hk)).2

theorem checkedEndpointsG : EndpointBoundsG :=
  endpointBoundsG_of_ticks (allEndpointTicksG actual_left_bounds_G actual_right_bounds_G)
    KernelCert.retained_error

end FiniteWideG
end AquilaSpline

end
