import Mathlib

open Finset

namespace KcShiftTuple

/-- On a dyadic cofactor interval, its square mean controls every initial-segment mean. -/
theorem dyadic_square_mean {Q : ℝ} (hQ : 0 < Q) (S : Finset ℕ)
    (hS : ∀ q ∈ S, Q < (q : ℝ)) (c : ℕ → ℂ) (hc : ∀ q ∉ S, c q = 0)
    {T : ℝ} (hT : 0 ≤ T) :
    ∑ q ∈ Icc 1 ⌊T⌋₊, ‖c q‖ ^ 2 ≤
      Real.sqrt ((∑ q ∈ S, ‖c q‖ ^ 2) / Q) ^ 2 * T := by
  classical
  have htotal : 0 ≤ ∑ q ∈ S, ‖c q‖ ^ 2 := by positivity
  rw [Real.sq_sqrt (div_nonneg htotal hQ.le)]
  by_cases hQT : Q ≤ T
  · have hle : ∑ q ∈ Icc 1 ⌊T⌋₊, ‖c q‖ ^ 2 ≤ ∑ q ∈ S, ‖c q‖ ^ 2 := by
      calc
        _ = ∑ q ∈ (Icc 1 ⌊T⌋₊ ∩ S), ‖c q‖ ^ 2 := by
          symm
          apply sum_subset inter_subset_left
          intro q hq hn
          have hnS : q ∉ S := fun h => hn (mem_inter.mpr ⟨hq, h⟩)
          simp [hc q hnS]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right (by intros; positivity)
    have hmul := mul_le_mul_of_nonneg_left hQT (div_nonneg htotal hQ.le)
    rw [div_mul_cancel₀ _ hQ.ne'] at hmul
    exact hle.trans hmul
  · have hzero : ∑ q ∈ Icc 1 ⌊T⌋₊, ‖c q‖ ^ 2 = 0 := by
      apply sum_eq_zero
      intro q hq
      have hqT : (q : ℝ) ≤ T :=
        (Nat.le_floor_iff hT).mp (mem_Icc.mp hq).2
      have hn : q ∉ S := fun h => (not_le.mp hQT).not_ge ((hS q h).le.trans hqT)
      simp [hc q hn]
    rw [hzero]
    positivity

end KcShiftTuple
