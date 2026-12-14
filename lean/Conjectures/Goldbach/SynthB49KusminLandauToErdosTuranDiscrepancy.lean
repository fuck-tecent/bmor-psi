import Mathlib

theorem Conjectures.Goldbach.SynthB49KusminLandauToErdosTuranDiscrepancy : (letI := Classical.propDecidable;
∀ (H N : ℕ) (S_abs : ℕ → ℝ) (D_N C_ET lam0 : ℝ),
  1 ≤ H → 1 ≤ N → 0 < C_ET → 0 < lam0 →
  (∀ h ∈ Finset.Icc 1 H, 0 ≤ S_abs h ∧ S_abs h ≤ 2 / lam0) →
  (D_N ≤ C_ET * ((1 : ℝ) / (H : ℝ) + ((1 : ℝ) / (N : ℝ)) * Finset.sum (Finset.Icc 1 H) (fun h => ((1 : ℝ) / (h : ℝ)) * S_abs h))) →
  (D_N ≤ C_ET * ((1 : ℝ) / (H : ℝ) + 2 * (1 + Real.log (H : ℝ)) / (lam0 * (N : ℝ)))) ∧
  ((1 ≤ lam0 * (N : ℝ) ∧ Real.sqrt (lam0 * (N : ℝ)) ≤ (H : ℝ)) →
    (1 : ℝ) / (H : ℝ) ≤ 1 / Real.sqrt (lam0 * (N : ℝ)))) := by
  intro H N S D C l hH hN hC hl hS hd
  have hsum : (∑ h ∈ Finset.Icc 1 H, (1:ℝ)/h*S h) ≤ (1+Real.log H)*(2/l) := by
    calc
      _ ≤ ∑ h ∈ Finset.Icc 1 H, ((1:ℝ)/h)*(2/l) := by
        apply Finset.sum_le_sum
        intro h hh
        exact mul_le_mul_of_nonneg_left (hS h hh).2 (by positivity)
      _ = (∑ h ∈ Finset.Icc 1 H, (1:ℝ)/h)*(2/l) := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log H) (by positivity)
  constructor
  · apply hd.trans
    refine mul_le_mul_of_nonneg_left ?_ hC.le
    apply add_le_add_right
    calc
      _ ≤ ((1:ℝ)/N)*((1+Real.log H)*(2/l)) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  · rintro ⟨h, hle⟩
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith)) hle
