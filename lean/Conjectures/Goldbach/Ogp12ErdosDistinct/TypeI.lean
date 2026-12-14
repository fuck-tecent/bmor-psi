import Conjectures.Goldbach.Ogp12ErdosDistinct.DivisorSum
import Conjectures.Goldbach.Ogp12ErdosDistinct.Endpoint
import Conjectures.Goldbach.Ogp12ErdosDistinct.TypeIAxis
import Conjectures.Goldbach.Ogp12ErdosDistinct.TypeICoefficients
import Conjectures.Goldbach.Ogp12ErdosDistinct.TypeIRange

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

theorem typeI_estimate {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    UnitEstimate θ fun X q c => firstSum X θ q c - mainTerm X q c :=
  first_estimate hθ hθ' (typeI_high_saving hθ hθ') (typeI_coefficient_saving hθ hθ')
    (typeI_axis_saving hθ hθ')

end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
