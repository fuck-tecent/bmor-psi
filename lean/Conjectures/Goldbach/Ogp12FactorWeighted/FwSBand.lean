import Conjectures.Goldbach.Ogp12FactorWeighted.FwBase
import Conjectures.Goldbach.Ogp12FiWeighted.Annuli

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
noncomputable section

def fwBand (X α A : ℝ) := mobiusBand true (fwLargeCut X α) ⌊A^2⌋₊

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
