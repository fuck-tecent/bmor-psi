import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open scoped BigOperators
open Complex

theorem Conjectures.Goldbach.ExploreKloostermanFractionBilinearCauchyDoubling : (letI := Classical.propDecidable;
∀ (M N : Finset ℕ) (α β : ℕ → ℂ) (K : ℕ → ℕ → ℂ),
  ‖∑ m ∈ M, ∑ n ∈ N, α m * β n * K m n‖ ^ 2 ≤
    (∑ m ∈ M, ‖α m‖ ^ 2) *
      ∑ n₁ ∈ N, ∑ n₂ ∈ N,
        ‖β n₁‖ * ‖β n₂‖ * ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖) := by
  classical
  intro M N α β K
  let F : ℕ → ℂ := fun m => ∑ n ∈ N, β n * K m n
  have hrewrite : (∑ m ∈ M, ∑ n ∈ N, α m * β n * K m n) =
      ∑ m ∈ M, α m * F m := by
    apply Finset.sum_congr rfl
    intro m hm
    simp only [F, Finset.mul_sum, mul_assoc]
  rw [hrewrite]
  have hcs : ‖∑ m ∈ M, α m * F m‖ ^ 2 ≤
      (∑ m ∈ M, ‖α m‖ ^ 2) * ∑ m ∈ M, ‖F m‖ ^ 2 := by
    calc
      ‖∑ m ∈ M, α m * F m‖ ^ 2 ≤
          (∑ m ∈ M, ‖α m‖ * ‖F m‖) ^ 2 := by
        apply pow_le_pow_left₀ (norm_nonneg _)
        simpa only [norm_mul] using norm_sum_le M (fun m => α m * F m)
      _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq M (fun m => ‖α m‖) (fun m => ‖F m‖)
  have hexpand : (∑ m ∈ M, ‖F m‖ ^ 2) ≤
      ∑ n₁ ∈ N, ∑ n₂ ∈ N,
        ‖β n₁‖ * ‖β n₂‖ * ‖∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ := by
    have hsq (z : ℂ) : ‖z‖ ^ 2 = (z * starRingEnd ℂ z).re := by
      simp only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hprod : (∑ m ∈ M, F m * starRingEnd ℂ (F m)) =
        ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          (β n₁ * starRingEnd ℂ (β n₂)) *
            ∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂) := by
      simp only [F, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n₁ hn₁
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n₂ hn₂
      apply Finset.sum_congr rfl
      intro m hm
      ring
    calc
      (∑ m ∈ M, ‖F m‖ ^ 2) = (∑ m ∈ M, F m * starRingEnd ℂ (F m)).re := by
        simp only [Complex.re_sum, hsq]
      _ = (∑ n₁ ∈ N, ∑ n₂ ∈ N,
          (β n₁ * starRingEnd ℂ (β n₂)) *
            ∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)).re := by rw [hprod]
      _ ≤ ‖∑ n₁ ∈ N, ∑ n₂ ∈ N,
          (β n₁ * starRingEnd ℂ (β n₂)) *
            ∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ := Complex.re_le_norm _
      _ ≤ ∑ n₁ ∈ N, ∑ n₂ ∈ N,
          ‖(β n₁ * starRingEnd ℂ (β n₂)) *
            ∑ m ∈ M, K m n₁ * starRingEnd ℂ (K m n₂)‖ := by
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => norm_sum_le _ _)
      _ = _ := by simp only [norm_mul, Complex.norm_conj]
  exact hcs.trans (mul_le_mul_of_nonneg_left hexpand
    (Finset.sum_nonneg fun m hm => sq_nonneg _))
