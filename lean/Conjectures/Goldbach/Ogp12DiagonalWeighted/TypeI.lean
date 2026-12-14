import Conjectures.Goldbach.Ogp12DiagonalWeighted.DivisorSum
import Conjectures.Goldbach.Ogp12DiagonalWeighted.Endpoint
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIAxis
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeICoefficients
import Conjectures.Goldbach.Ogp12DiagonalWeighted.TypeIRange

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter
noncomputable section

theorem typeI_estimate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8) :
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ c : ℕ → ℕ,
      ∑ q ∈ unitModuli X θ c, |firstSum a b X θ q (c q) - mainTerm a b X q (c q)| ≤
        X / Real.log X ^ j :=
  first_estimate ha hb hθ hθ' (typeI_high_saving ha hb hab hθ hθ')
    (typeI_coefficient_saving ha hb hab hθ hθ') (typeI_axis_saving ha hb hab hθ hθ')

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
