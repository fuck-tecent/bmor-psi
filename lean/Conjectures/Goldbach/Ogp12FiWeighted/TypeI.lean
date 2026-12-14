import Conjectures.Goldbach.Ogp12FiWeighted.DivisorSum
import Conjectures.Goldbach.Ogp12FiWeighted.Endpoint
import Conjectures.Goldbach.Ogp12FiWeighted.TypeIAxis
import Conjectures.Goldbach.Ogp12FiWeighted.TypeICoefficients
import Conjectures.Goldbach.Ogp12FiWeighted.TypeIRange

namespace Conjectures.Goldbach.Ogp12FiWeighted_aux

theorem typeI_estimate {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    UnitEstimate θ fun X q c => firstSum X θ q c - mainTerm X q c :=
  first_estimate hθ hθ' (typeI_high_saving hθ hθ') (typeI_coefficient_saving hθ hθ')
    (typeI_axis_saving hθ hθ')

end Conjectures.Goldbach.Ogp12FiWeighted_aux
