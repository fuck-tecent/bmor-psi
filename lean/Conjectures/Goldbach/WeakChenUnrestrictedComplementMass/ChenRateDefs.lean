import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCommon
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density
import Conjectures.Goldbach.RoughFifthMass

/- The zero-tolerance rate from Goldbach-Proofs,
PortWangSieveS7ThirdBandSingleMarkUpper/Rate.lean (Apache-2.0),
now with a variable roughness threshold. -/
namespace ChenMass
open MathlibNt.SieveTheory

noncomputable def rate0 (z x y t : ℝ) : ℝ :=
  WangSieve.densityLimit z * suzukiContinuousUpperFactor t * Real.log (y/x)

end ChenMass
