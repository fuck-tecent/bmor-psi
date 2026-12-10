import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.Reduction
import Mathlib.NumberTheory.Harmonic.Bounds

namespace RivatSargos2001

noncomputable section
open Finset Filter Real Asymptotics
open scoped Asymptotics

private theorem sum_log_div_succ_le (X : ℕ) :
    (∑ k ∈ range X, Real.log k / ((k : ℝ) + 1)) ≤ Real.log X * (1 + Real.log X) := by
  have hsum : ∑ k ∈ range X, (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 + Real.log X := by
    simpa [harmonic, Rat.cast_sum, Rat.cast_inv, one_div] using harmonic_le_one_add_log X
  calc
    _ ≤ ∑ k ∈ range X, Real.log X * (1 / ((k : ℝ) + 1)) := by
      apply sum_le_sum
      intro k hk
      rw [← div_eq_mul_one_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      rcases Nat.eq_zero_or_pos k with rfl | h
      · simpa using Real.log_natCast_nonneg X
      · apply Real.log_le_log (by exact_mod_cast h)
        exact_mod_cast (mem_range.mp hk).le
    _ = _ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.log_natCast_nonneg _)

private theorem logarithmic_error_small {g : ℝ} (hg : 0 < g) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ n ≥ K, Real.log n * (1 + Real.log n) ≤ ε * (n : ℝ)^g := by
  have hs : (fun x : ℝ => (Real.log x)^2) =o[atTop] fun x => x^g := by
    simpa only [Real.rpow_two] using isLittleO_log_rpow_rpow_atTop 2 hg
  have h := ((isLittleO_log_rpow_atTop hg).add hs).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h.bound hε)
  refine ⟨K, fun n hn => ?_⟩
  have h' := hK n hn
  change ‖Real.log n + (Real.log n)^2‖ ≤ ε * ‖(n : ℝ)^g‖ at h'
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (Real.log_natCast_nonneg _) (sq_nonneg _)),
      Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h'
  linarith only [h']

/-- A sublinear summatory function for the compensated weights yields the right unscaled PS
    discrepancy when the pointwise error in undoing the compensation is logarithmic. -/
theorem discrepancy_of_compensated_prefix (c : ℝ) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (a : ℕ → ℝ)
    (ha : ∀ η : ℝ, 0 < η → ∃ K : ℕ, ∀ n ≥ K, |∑ k ∈ range n, a k| ≤ η*(n : ℝ))
    (herr : ∀ k : ℕ,
      |primeLog k * (sampledFlag c k - powerIncrement g k) - a k * powerIncrement g k| ≤
        Real.log k / ((k : ℝ) + 1)) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K, |primeDiscrepancy c g n| ≤ ε*(n : ℝ)^g := by
  have hdens (η : ℝ) (hη : 0 < η) : ∃ K : ℕ, ∀ n ≥ K,
      |(∑ k ∈ range n, (a k + 1)) - n| ≤ η * n := by
    simpa [sum_add_distrib] using ha η hη
  intro ε hε
  obtain ⟨N,hN⟩ := smooth_main_of_prefix_density (fun k => a k + 1) hg hg1 hdens (ε/2) (half_pos hε)
  obtain ⟨K,hK⟩ := logarithmic_error_small hg (ε/2) (half_pos hε)
  refine ⟨max N K, ?_⟩
  intro n hn
  have hmain := hN n ((le_max_left ..).trans hn)
  simp only [add_mul, one_mul, sum_add_distrib, sum_powerIncrement hg, add_sub_cancel_right] at hmain
  have hsmall := (sum_log_div_succ_le n).trans (hK n ((le_max_right ..).trans hn))
  have hdiff : |primeDiscrepancy c g n - ∑ k ∈ range n, a k * powerIncrement g k| ≤
      (ε/2) * (n : ℝ)^g := by
    rw [primeDiscrepancy, ← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun k _ => herr k)).trans hsmall)
  obtain ⟨h₁,h₂⟩ := abs_le.mp hdiff
  obtain ⟨h₃,h₄⟩ := abs_le.mp hmain
  exact abs_le.mpr ⟨by linarith only [h₁,h₃], by linarith only [h₂,h₄]⟩

end
end RivatSargos2001
