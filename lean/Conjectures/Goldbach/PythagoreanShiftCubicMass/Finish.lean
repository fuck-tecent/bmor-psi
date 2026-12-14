import Conjectures.Goldbach.PythagoreanShiftCubicMass.Defs

noncomputable section

open Filter Finset
open scoped BigOperators

namespace ShiftCube

theorem finish
    (hpt : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ k ∈ shifts N,
      ((left N k).card : ℝ) + ((right N k).card : ℝ) ≤
        C * B N * ∏ p ∈ bad N k, (1 + 10 / (p : ℝ)))
    (havg : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ shifts N, (∏ p ∈ bad N k, (1 + 10 / (p : ℝ))) ^ 3) ≤
        C * ((shifts N).card : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (∑ k ∈ shifts N, (((left N k).card : ℝ) + ((right N k).card : ℝ)) ^ 3) ≤
        C * ((shifts N).card : ℝ) * (B N) ^ 3 := by
  obtain ⟨Cpt, hCpt, hpoint⟩ := hpt
  obtain ⟨Cavg, hCavg, hmean⟩ := havg
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (((eventually_ge_atTop (4 : ℕ)).and hpoint).and hmean)
  refine ⟨Cpt ^ 3 * Cavg, by positivity, N₀, (hN₀ N₀ le_rfl).1.1, ?_⟩
  intro N hN _
  obtain ⟨⟨hN4, hx⟩, hy⟩ := hN₀ N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hB : 0 ≤ B N :=
    div_nonneg (Nat.cast_nonneg N) (pow_nonneg (Real.log_nonneg hN1) 3)
  calc
    _ ≤ ∑ k ∈ shifts N, (Cpt * B N * ∏ p ∈ bad N k, (1 + 10 / (p : ℝ))) ^ 3 := by
      apply sum_le_sum
      intro k hk
      exact pow_le_pow_left₀ (by positivity) (hx k hk) 3
    _ = (Cpt * B N) ^ 3 * (∑ k ∈ shifts N, (∏ p ∈ bad N k, (1 + 10 / (p : ℝ))) ^ 3) := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => mul_pow _ _ _
    _ ≤ (Cpt * B N) ^ 3 * (Cavg * ((shifts N).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hy (pow_nonneg (mul_nonneg hCpt.le hB) 3)
    _ = _ := by ring

end ShiftCube
