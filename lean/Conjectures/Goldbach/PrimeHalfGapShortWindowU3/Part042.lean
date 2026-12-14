import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part040
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part041

/- MRTDyadic.  -/
section
namespace MrtTt2018

open GreenTao
open scoped ArithmeticFunction.vonMangoldt

theorem cutSmall3_lambda_dyadic :
    ∀ η : ℝ, 0 < η →
      ∃ w₀ : ℕ, 2 ≤ w₀ ∧ ∀ w ≥ w₀, ∀ M : ℕ, 5 ≤ M →
        ∃ H₀ : ℕ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (P : ℕ) [NeZero P], P.Prime →
          2*M*H < P → P ≤ 4*M*H → ∀ b : ℕ, b < gtW w → Nat.Coprime b (gtW w) →
          CutSmall 3 P (fun x => if H < x.val ∧ x.val ≤ 2*H then
            (Nat.totient (gtW w) : ℝ) / (gtW w : ℝ) * Λ (gtW w * x.val + b) - 1
            else 0) η :=
  cutSmall3_lambda_dyadic_of_prefix cutSmall3_all_large_w_uniform

theorem cutSmall3_prime_dyadic_uniform :
    ∀ η : ℝ, 0 < η →
      ∃ w₀ : ℕ, 2 ≤ w₀ ∧ ∀ w ≥ w₀, ∀ M : ℕ, 5 ≤ M →
        ∃ H₀ : ℕ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (P : ℕ) [NeZero P], P.Prime →
          2*M*H < P → P ≤ 4*M*H → ∀ b : ℕ, b < gtW w → Nat.Coprime b (gtW w) →
          CutSmall 3 P (fun x => if H < x.val ∧ x.val ≤ 2*H then
            (Nat.totient (gtW w) : ℝ) / (gtW w : ℝ) * PrimeHalfGap.weight (gtW w*x.val+b) - 1
            else 0) η :=
  cutSmall3_prime_dyadic_of_prefix cutSmall3_all_large_w_uniform

theorem cutSmall3_prime_dyadic :
    ∀ η : ℝ, 0 < η →
      ∃ w₀ : ℕ, 2 ≤ w₀ ∧ ∀ w ≥ w₀,
        ∃ H₀ : ℕ, 1 ≤ H₀ ∧ ∀ H ≥ H₀, ∀ (P : ℕ) [NeZero P], P.Prime →
          10*H < P → P ≤ 20*H → ∀ b : ℕ, b < gtW w → Nat.Coprime b (gtW w) →
          CutSmall 3 P (fun x => if H < x.val ∧ x.val ≤ 2*H then
            (Nat.totient (gtW w) : ℝ) / (gtW w : ℝ) * PrimeHalfGap.weight (gtW w*x.val+b) - 1
            else 0) η := by
  intro η hη
  obtain ⟨w₀, hw₀, hu⟩ := cutSmall3_prime_dyadic_uniform η hη
  exact ⟨w₀, hw₀, fun w hw => hu w hw 5 le_rfl⟩

end MrtTt2018
end
