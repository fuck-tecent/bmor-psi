import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks0
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks1
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks2
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks3
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks4
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks5
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks6
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks7
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks8
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks9
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks10
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.SideChecks11
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.HeadChecks
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.NodeEndpoints
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.RetainedMass

section

namespace AquilaSpline
namespace KernelCert

theorem sidePack0_2 : validRange sidePairTest 192 236 :=
  validRange_join sideGroup0 sideGroup1

theorem sidePack2_4 : validRange sidePairTest 236 280 :=
  validRange_join sideGroup2 sideGroup3

theorem sidePack4_6 : validRange sidePairTest 280 324 :=
  validRange_join sideGroup4 sideGroup5

theorem sidePack6_8 : validRange sidePairTest 324 368 :=
  validRange_join sideGroup6 sideGroup7

theorem sidePack8_10 : validRange sidePairTest 368 412 :=
  validRange_join sideGroup8 sideGroup9

theorem sidePack10_12 : validRange sidePairTest 412 456 :=
  validRange_join sideGroup10 sideGroup11

theorem sidePack0_4 : validRange sidePairTest 192 280 :=
  validRange_join sidePack0_2 sidePack2_4

theorem sidePack4_8 : validRange sidePairTest 280 368 :=
  validRange_join sidePack4_6 sidePack6_8

theorem sidePack8_12 : validRange sidePairTest 368 456 :=
  validRange_join sidePack8_10 sidePack10_12

theorem sidePack0_8 : validRange sidePairTest 192 368 :=
  validRange_join sidePack0_4 sidePack4_8

theorem sidePack0_12 : validRange sidePairTest 192 456 :=
  validRange_join sidePack0_8 sidePack8_12

theorem actual_left_bounds (k : ℕ) (hl : 192 ≤ k) (hk : k < 456) :
    NodeCert.calcLeft k ≤ Mesh.leftTick k := (sidePair_true hk (sidePack0_12 k hl hk)).1

theorem actual_right_bounds (k : ℕ) (hl : 192 ≤ k) (hk : k < 456) :
    NodeCert.calcRight k ≤ Mesh.rightTick k := (sidePair_true hk (sidePack0_12 k hl hk)).2

end KernelCert
end AquilaSpline

end

section

namespace AquilaSpline
namespace NodeCert

theorem checkedEndpoints : Mesh.EndpointBounds :=
  endpointBounds_of_ticks (allEndpointTicks KernelCert.actual_left_bounds KernelCert.actual_right_bounds)
    KernelCert.retained_error

end NodeCert
end AquilaSpline

end
