import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.PrimeCubic
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauCubicCRT
import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauZero

/-! Assemble the local bounds. At unramified frequencies the two rank-three
sums form the Birch family. At the zero frequency use the exact group
convolution, including the separate term for exponent one. -/

noncomputable section
namespace Dwork.Tau

theorem prime_estimate_of_local
    (hB : ∀ (p : ℕ) [Fact p.Prime], ∀ a b : (ZMod p)ˣ,
      ‖Birch.B ZMod.stdAddChar a b‖ ≤ (10^8:ℝ) * (p:ℝ)^(5/2:ℝ))
    (hK : ∀ {p f : ℕ} [Fact p.Prime], 2 ≤ f → ∀ (t : ZMod (p^f)), IsUnit t →
      ‖K3 t‖ ≤ 300 * ((p^f : ℕ) : ℝ))
    (hS : ∀ {p f : ℕ} [Fact p.Prime], 2 ≤ f → ∀ (k t₁ t₂ : ZMod (p^f)),
      k ≠ 0 → IsUnit t₁ → IsUnit t₂ →
      ‖S k t₁ t₂‖ ≤ 300 * ((p^f : ℕ) : ℝ) ^ (5/2:ℝ) * (k.val.gcd (p^f) : ℝ) *
        ((t₁ - t₂).val.gcd (p^f) : ℝ)) :
    PrimeCubicEstimate := by
  refine ⟨10^8, by norm_num, ?_⟩
  intro p f inst hf
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : f = 1
    · subst f
      let : Fact (p^1).Prime := ⟨by simpa only [pow_one] using inst.out⟩
      intro t ht
      exact (point_prime t ht).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    · intro t ht
      exact (hK (p := p) (f := f) (by omega) t ht).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  · intro t₁ t₂ h₁ h₂
    refine (S_zero_bound p f hf t₁ t₂ h₁ h₂).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  · by_cases h : f = 1
    · subst f
      let : Fact (p^1).Prime := ⟨by simpa only [pow_one] using inst.out⟩
      exact nonzero_prime (hB (p^1))
    · intro k t₁ t₂ hk h₁ h₂
      refine (hS (p := p) (f := f) (by omega) k t₁ t₂ hk h₁ h₂).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity))
        (by positivity)

end Dwork.Tau
