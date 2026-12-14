import Conjectures.Goldbach.Ogp12ErdosTotal.DivisorSum
import Conjectures.Goldbach.Ogp12ErdosTotal.Endpoint
import Conjectures.Goldbach.Ogp12ErdosTotal.TypeIAxis
import Conjectures.Goldbach.Ogp12ErdosTotal.TypeICoefficients
import Conjectures.Goldbach.Ogp12ErdosTotal.TypeIRange

namespace Conjectures.Goldbach.Ogp12ErdosTotal_fi

theorem typeI_estimate {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    UnitEstimate θ fun X q c => firstSum X θ q c - mainTerm X q c :=
  first_estimate hθ hθ' (typeI_high_saving hθ hθ') (typeI_coefficient_saving hθ hθ')
    (typeI_axis_saving hθ hθ')

end Conjectures.Goldbach.Ogp12ErdosTotal_fi
