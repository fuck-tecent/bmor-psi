import Conjectures.Goldbach.Ogp12FactorWeighted.FwEndpoint

/- First-coordinate deweighting as in Ogp12FiPrimes.TypeII.
   On fwPrimitivePairs the first coordinate already passes the primality test. -/
namespace Conjectures.Goldbach.Ogp12FactorPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Conjectures.Goldbach.Ogp12FactorWeighted_aux
open Finset Filter
noncomputable section

def fpSecondSum (X α β : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ fwPrimitivePairs X q c, typeII (fwSmallCut X β) (fwLargeCut X α) (normSq z)

def FpTypeII (θ σ α β : ℝ) : Prop := ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ,
  ∑ q ∈ fwUnits X θ σ c, |fpSecondSum X α β q c| ≤ X / Real.log X ^ j

end
end Conjectures.Goldbach.Ogp12FactorPrimes_aux
