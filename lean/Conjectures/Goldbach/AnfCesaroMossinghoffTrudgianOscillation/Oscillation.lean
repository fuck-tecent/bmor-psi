import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Positive
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.Spectral

/-!
The two signs of oscillation for the summatory Goldbach error.

For either sign, a supposed eventual upper bound forces both RH and
positivity of the critical-line Fourier coefficients. The first sign then
contradicts the total mass identity at the origin. For the second sign it
suffices to exhibit one finite sample at one phase.
-/

open Filter
namespace CesOsc

theorem positive_excursion (X₀ : ℕ) :
    ∃ X : ℕ, X₀ ≤ X ∧ err X > (2 : ℝ) / 25 * (X : ℝ)^((3 : ℝ) / 2) := by
  by_contra! h
  have hs : hyp 1 := by
    refine ⟨Or.inl rfl, eventually_atTop.2 ⟨X₀, fun n hn => ?_⟩⟩
    rw [one_mul]
    exact h n hn
  exact false_of_positive_one (rh_of_lowerD hs.1 (lowerD_of_hyp hs)) (positive_of_hyp hs)

theorem negative_excursion
    (hcert : RiemannHypothesis → Positive (A (-1)) → False) (X₀ : ℕ) :
    ∃ X : ℕ, X₀ ≤ X ∧ err X < -((2 : ℝ) / 25) * (X : ℝ)^((3 : ℝ) / 2) := by
  by_contra! h
  have hs : hyp (-1) := by
    refine ⟨Or.inr rfl, eventually_atTop.2 ⟨X₀, fun n hn => ?_⟩⟩
    linarith [h n hn]
  exact hcert (rh_of_lowerD hs.1 (lowerD_of_hyp hs)) (positive_of_hyp hs)

end CesOsc
