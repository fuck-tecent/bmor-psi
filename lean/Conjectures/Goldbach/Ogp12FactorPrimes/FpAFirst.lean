import Conjectures.Goldbach.Ogp12FactorWeighted.FwBase

namespace Conjectures.Goldbach.Ogp12FactorPrimes_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Conjectures.Goldbach.Ogp12FactorWeighted_aux

noncomputable def fpFirstSum (X α β : ℝ) (q c : ℕ) : ℝ :=
  ∑ z ∈ fwPrimitivePairs X q c, typeI (fwSmallCut X β) (fwLargeCut X α) (normSq z)

end Conjectures.Goldbach.Ogp12FactorPrimes_aux
