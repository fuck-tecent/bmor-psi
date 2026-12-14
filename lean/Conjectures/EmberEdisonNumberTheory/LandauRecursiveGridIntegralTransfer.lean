import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Goldbach entry for the mathematics of CGandGameEngineLearner.
https://github.com/CGandGameEngineLearner/landau-fourth-problem-1.323/blob/42cd8945093d9c82379dc9193b2e5fb6c8758c78/lean/Landau/HarmanProofAdverseGeometry.lean
-/

theorem Conjectures.EmberEdisonNumberTheory.LandauRecursiveGridIntegralTransfer : (by
  exact ∀ (N : ℕ) (a h : ℝ) (H : ℝ → ℝ) (saving : ℕ → ℕ),
    0 < h →
    IntervalIntegrable (fun α : ℝ => max 0 (4 * α - H α))
      MeasureTheory.volume a (a + (N : ℝ) * h) →
    (∀ i : ℕ, i < N → ∀ α ∈ Set.Icc (a + (i : ℝ) * h) (a + ((i : ℝ) + 1) * h),
      (saving i : ℝ) / 10^12 ≤ max 0 (4 * α - H α)) →
    h * ((∑ i ∈ Finset.range N, (saving i : ℝ)) / 10^12) ≤
      ∫ α in a..(a + (N : ℝ) * h), max 0 (4 * α - H α)) := by
  intro N a h H saving hh hf hlo
  let g := fun α : ℝ => max 0 (4 * α - H α)
  let t := fun i : ℕ => a + (i : ℝ) * h
  have hzero : t 0 = a := by simp [t]
  have hmono : Monotone t := by
    intro i j hij
    have hcast : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hcast hh.le)
  have hint : IntervalIntegrable g MeasureTheory.volume (t 0) (t N) := by
    rw [hzero]
    exact hf
  have hcell (i : ℕ) (hi : i < N) : IntervalIntegrable g MeasureTheory.volume (t i) (t (i + 1)) := by
    apply hint.mono_set
    rw [Set.uIcc_of_le (hmono (by omega : i ≤ i + 1)),
      Set.uIcc_of_le (hmono (Nat.zero_le N))]
    exact Set.Icc_subset_Icc (hmono (Nat.zero_le i)) (hmono (by omega : i + 1 ≤ N))
  have hbound (i : ℕ) (hi : i < N) :
      h * ((saving i : ℝ) / 10^12) ≤ ∫ x in t i..(t (i + 1)), g x := by
    have hwidth : t (i + 1) - t i = h := by
      simp only [t, Nat.cast_succ]
      ring
    have hle := intervalIntegral.integral_mono_on (hmono (by omega : i ≤ i + 1))
      (continuous_const.intervalIntegrable _ _) (hcell i hi) (fun x hx =>
        hlo i hi x (by simpa only [t, Nat.cast_succ] using hx))
    simpa only [intervalIntegral.integral_const, smul_eq_mul, hwidth] using hle
  calc
    _ = ∑ i ∈ Finset.range N, h * ((saving i : ℝ) / 10^12) := by
      rw [Finset.sum_div, Finset.mul_sum]
    _ ≤ ∑ i ∈ Finset.range N, ∫ x in t i..(t (i + 1)), g x :=
      Finset.sum_le_sum (fun i hi => hbound i (Finset.mem_range.mp hi))
    _ = _ := by
      rw [intervalIntegral.sum_integral_adjacent_intervals hcell, hzero]
