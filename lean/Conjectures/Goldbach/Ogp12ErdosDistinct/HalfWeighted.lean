import Conjectures.Goldbach.Ogp12ErdosDistinct.HalfInterface
import Conjectures.Goldbach.Ogp12ErdosDistinct.TypeI
import Conjectures.Goldbach.Ogp12ErdosDistinct.EnergySaving

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

theorem half_weighted : HalfWeightedBound := by
  intro θ J C _ _ hθ hθ'
  have he (ξ : ℝ) (hξ : 0 < ξ) (hξ' : ξ < 1 / 8) : Endpoint ξ :=
    endpoint_of_sums hξ.le hξ' (typeI_estimate hξ.le hξ')
      (second_estimate hξ.le hξ' (energy_saving hξ.le hξ'))
  have hm (y : ℝ) (q c : ℕ) : mass y q c = ∑ z ∈ (pairs y q c).filter (fun z => z.1.Prime),
      ArithmeticFunction.vonMangoldt (normSq z) := by
    simp only [Finset.sum_filter, mass, weight]
  have h := weighted_of_endpoint he hθ hθ' J C
  simp only [Weighted, err, hm] at h
  exact h

end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
