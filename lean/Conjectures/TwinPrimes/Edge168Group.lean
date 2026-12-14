import Mathlib.Analysis.Complex.Basic

theorem Conjectures.TwinPrimes.Edge168Group : (by
  classical
  exact
    ∀ (S D : Finset ℕ) (m : ℕ → ℕ) (c e : ℕ → ℂ) (B : ℕ → ℝ), (∀ i ∈ S, m i ∈ D) → (∀ d ∈ D, (∑ i ∈ S.filter (fun j => m j = d), ‖c i‖) ≤ B d) → ‖∑ i ∈ S, c i * e (m i)‖ ≤ ∑ d ∈ D, B d * ‖e d‖) := by
  classical
  intro S D m c e B hm hB
  refine (norm_sum_le _ _).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hm (fun i => ‖c i * e (m i)‖)]
  refine Finset.sum_le_sum fun d hd => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hB d hd) (norm_nonneg (e d)))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [norm_mul, (Finset.mem_filter.mp hi).2]
