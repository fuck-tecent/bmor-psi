import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.WeightProfile
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDualDef
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjDualLine
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjSharedPart
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.ProjBandRows
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.OriginMass

/- ProjFinish -/
section SourceProjFinish

namespace WangSieve

theorem rational_sieve : RationalSieve := by
  apply rational_of_wideN
  intro β hβ hβ' hd
  exact wideN_of_estimates poisson_comparison hβ hβ' hd
    (origin_estimate hβ hβ' hd)
    (dual_side_estimate aggregate (band_sum band_scale) hβ hβ' hd)

end WangSieve

end SourceProjFinish
