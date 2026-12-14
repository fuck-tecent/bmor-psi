import Conjectures.Goldbach.AlpogeResearchMixedPowerRarity.MinorPrimitiveClear

/- IncidenceCountDefs -/
section

/-! The first normalized cube, viewed as a rational function on the chart. -/

namespace MixPow

def rho {K : Type*} [Field K] (x : Index → K) : K :=
  x (some (.inr 0)) ^ 3 / x none

end MixPow

end
