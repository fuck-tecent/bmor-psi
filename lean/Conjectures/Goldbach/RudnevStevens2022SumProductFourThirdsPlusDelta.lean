import Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta.SectionThreeEnergy
import Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta.SlopeCollisions
import Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta.TripleCollision
import Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta.RatioBridge

theorem Conjectures.Goldbach.RudnevStevens2022SumProductFourThirdsPlusDelta : (letI := Classical.propDecidable;
∀ ε : ℝ, ε > 0 → ∃ c : ℝ, c > 0 ∧ ∀ A : Finset ℝ, A.card ≥ 2 → (∀ a ∈ A, a > 0) →
  max (((Finset.image (fun p : ℝ × ℝ => p.1 + p.2) (A ×ˢ A)).card : ℝ))
      (((Finset.image (fun p : ℝ × ℝ => p.1 * p.2) (A ×ˢ A)).card : ℝ))
    ≥ c * (A.card : ℝ) ^ ((4 : ℝ) / 3 + (2 : ℝ) / 1167 - ε)) := by
  obtain ⟨C,hC,hen⟩ := RudnevStevens.energy_of_represented_differences
  exact RudnevStevens.target_of_popular_slopes_and_ratio_representation
    (RudnevStevens.popular_slope_estimate_of_incidence hC hen)
    (RudnevStevens.ratio_estimate_of_regularized_products RudnevStevens.regularized_product_theorem)
