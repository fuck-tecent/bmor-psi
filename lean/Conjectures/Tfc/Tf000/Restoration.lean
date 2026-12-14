import Mathlib

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Scalar spatial Pohozaev restoration

This file formalizes the scalar identities in shell-boundary-law.md S1 and
original-w-feasibility/design.md W2--W4. The variables `C` and `D` are positive
real numbers. The integral scaling identities and their original function-space
consumer are separate analytic obligations, separate provable statements.

In the original tuple `(N, alpha, p, q) = (3, 1, 3/2, 4)`, `C` means the
conventional cost `A/2 + B/4` before rescaling.
-/

noncomputable section

namespace TfcTf000.Restoration

def scalarEnergy (p C D : ℝ) : ℝ := C - D / (2 * p)

def scalarPohozaev (N alpha p C D : ℝ) : ℝ :=
  N * C - (N + alpha) * D / (2 * p)

def restoringRatio (N alpha p C D : ℝ) : ℝ :=
  2 * p * N * C / ((N + alpha) * D)

def restoringScale (N alpha p C D : ℝ) : ℝ :=
  (restoringRatio N alpha p C D) ^ alpha⁻¹

def restoredEnergy (N alpha p C D : ℝ) : ℝ :=
  alpha / (N + alpha) * C *
    (restoringRatio N alpha p C D) ^ (N / alpha)

theorem restoringRatio_pos {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    0 < restoringRatio N alpha p C D := by
  unfold restoringRatio
  positivity

theorem restoringScale_pos {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    0 < restoringScale N alpha p C D :=
  Real.rpow_pos_of_pos (restoringRatio_pos hN ha hp hC hD) _

theorem restoringScale_rpow {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    (restoringScale N alpha p C D) ^ alpha = restoringRatio N alpha p C D := by
  unfold restoringScale
  exact Real.rpow_inv_rpow (le_of_lt (restoringRatio_pos hN ha hp hC hD))
    (ne_of_gt ha)

/-- The exact scalar factorization after the two scaling laws are supplied. -/
theorem scalarPohozaev_scaled_factor {t : ℝ} (ht : 0 < t)
    (N alpha p C D : ℝ) :
    scalarPohozaev N alpha p (t ^ N * C) (t ^ (N + alpha) * D) =
      t ^ N * (N * C - (N + alpha) * t ^ alpha * D / (2 * p)) := by
  unfold scalarPohozaev
  rw [Real.rpow_add ht N alpha]
  ring

theorem scalarPohozaev_scaled_zero_iff {N alpha p C D t : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hD : 0 < D) (ht : 0 < t) :
    scalarPohozaev N alpha p (t ^ N * C) (t ^ (N + alpha) * D) = 0 ↔
      t ^ alpha = restoringRatio N alpha p C D := by
  rw [scalarPohozaev_scaled_factor ht]
  have htN : t ^ N ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos ht N)
  have hsum : N + alpha ≠ 0 := ne_of_gt (add_pos hN ha)
  rw [mul_eq_zero, or_iff_right htN]
  unfold restoringRatio
  constructor
  · intro h
    apply (eq_div_iff (mul_ne_zero hsum (ne_of_gt hD))).2
    field_simp [ne_of_gt hp] at h
    nlinarith only [h]
  · intro h
    have heq := (eq_div_iff (mul_ne_zero hsum (ne_of_gt hD))).1 h
    field_simp [ne_of_gt hp]
    nlinarith only [heq]

theorem restoringScale_pohozaev_zero {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    scalarPohozaev N alpha p
      ((restoringScale N alpha p C D) ^ N * C)
      ((restoringScale N alpha p C D) ^ (N + alpha) * D) = 0 := by
  apply (scalarPohozaev_scaled_zero_iff hN ha hp hD
    (restoringScale_pos hN ha hp hC hD)).2
  exact restoringScale_rpow hN ha hp hC hD

theorem restoringScale_unique {N alpha p C D t : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) (ht : 0 < t)
    (hP : scalarPohozaev N alpha p (t ^ N * C) (t ^ (N + alpha) * D) = 0) :
    t = restoringScale N alpha p C D := by
  apply (Real.rpow_left_inj (le_of_lt ht)
    (le_of_lt (restoringScale_pos hN ha hp hC hD)) (ne_of_gt ha)).1
  rw [(scalarPohozaev_scaled_zero_iff hN ha hp hD ht).1 hP,
    restoringScale_rpow hN ha hp hC hD]

/-- At any positive constraint scale the interaction term eliminates exactly. -/
theorem scalarEnergy_at_constraint_scale {N alpha p C D t : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p) (_ht : 0 < t)
    (hP : scalarPohozaev N alpha p (t ^ N * C) (t ^ (N + alpha) * D) = 0) :
    scalarEnergy p (t ^ N * C) (t ^ (N + alpha) * D) =
      alpha / (N + alpha) * t ^ N * C := by
  have hsum : N + alpha ≠ 0 := ne_of_gt (add_pos hN ha)
  unfold scalarPohozaev at hP
  unfold scalarEnergy
  field_simp [hsum, ne_of_gt hp] at hP ⊢
  nlinarith only [hP]

theorem restoringScale_rpow_dimension {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    (restoringScale N alpha p C D) ^ N =
      (restoringRatio N alpha p C D) ^ (N / alpha) := by
  unfold restoringScale
  rw [← Real.rpow_mul (le_of_lt (restoringRatio_pos hN ha hp hC hD))]
  congr 1
  ring

theorem restoringScale_energy {N alpha p C D : ℝ}
    (hN : 0 < N) (ha : 0 < alpha) (hp : 0 < p)
    (hC : 0 < C) (hD : 0 < D) :
    scalarEnergy p ((restoringScale N alpha p C D) ^ N * C)
      ((restoringScale N alpha p C D) ^ (N + alpha) * D) =
      restoredEnergy N alpha p C D := by
  rw [scalarEnergy_at_constraint_scale hN ha hp
    (restoringScale_pos hN ha hp hC hD)
    (restoringScale_pohozaev_zero hN ha hp hC hD),
    restoringScale_rpow_dimension hN ha hp hC hD]
  unfold restoredEnergy
  ring

def originalEnergy (C D : ℝ) : ℝ := C - D / 3

def originalPohozaev (C D : ℝ) : ℝ := 3 * C - 4 * D / 3

def originalScale (C D : ℝ) : ℝ := 9 * C / (4 * D)

def originalRestoredEnergy (C D : ℝ) : ℝ := (729 / 256 : ℝ) * C ^ 4 / D ^ 3

def originalGapRatio (C D : ℝ) : ℝ := D / (3 * C)

def originalGapCoefficient (C D : ℝ) : ℝ :=
  (16 * (originalGapRatio C D) ^ 2 + 8 * originalGapRatio C D + 3) /
    (256 * C * (originalGapRatio C D) ^ 3)

theorem originalEnergy_eq_scalarEnergy (C D : ℝ) :
    originalEnergy C D = scalarEnergy (3 / 2) C D := by
  unfold originalEnergy scalarEnergy
  norm_num

theorem originalPohozaev_eq_scalarPohozaev (C D : ℝ) :
    originalPohozaev C D = scalarPohozaev 3 1 (3 / 2) C D := by
  unfold originalPohozaev scalarPohozaev
  norm_num

theorem originalScale_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    0 < originalScale C D := by
  unfold originalScale
  positivity

theorem originalRestoredEnergy_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    0 < originalRestoredEnergy C D := by
  unfold originalRestoredEnergy
  positivity

theorem originalPohozaev_scaled_factor (C D t : ℝ) :
    originalPohozaev (t ^ 3 * C) (t ^ 4 * D) =
      t ^ 3 * (3 * C - 4 * t * D / 3) := by
  unfold originalPohozaev
  ring

theorem originalPohozaev_scaled_zero_iff {C D t : ℝ}
    (hD : 0 < D) (ht : 0 < t) :
    originalPohozaev (t ^ 3 * C) (t ^ 4 * D) = 0 ↔ t = originalScale C D := by
  rw [originalPohozaev_scaled_factor]
  have ht3 : t ^ 3 ≠ 0 := pow_ne_zero _ (ne_of_gt ht)
  rw [mul_eq_zero, or_iff_right ht3]
  unfold originalScale
  constructor
  · intro h
    apply (eq_div_iff (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hD))).2
    linarith
  · intro h
    have heq := (eq_div_iff
      (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hD))).1 h
    linarith

theorem originalScale_pohozaev_zero {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    originalPohozaev ((originalScale C D) ^ 3 * C)
      ((originalScale C D) ^ 4 * D) = 0 :=
  (originalPohozaev_scaled_zero_iff hD (originalScale_pos hC hD)).2 rfl

theorem originalScale_energy {C D : ℝ} (hD : 0 < D) :
    originalEnergy ((originalScale C D) ^ 3 * C)
      ((originalScale C D) ^ 4 * D) = originalRestoredEnergy C D := by
  unfold originalEnergy originalScale originalRestoredEnergy
  field_simp [ne_of_gt hD]
  ring

theorem originalRestoredEnergy_eq_scaled_cost {C D : ℝ} (hD : 0 < D) :
    originalRestoredEnergy C D = C * (originalScale C D) ^ 3 / 4 := by
  unfold originalRestoredEnergy originalScale
  field_simp [ne_of_gt hD]
  ring

theorem originalGapRatio_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    0 < originalGapRatio C D := by
  unfold originalGapRatio
  positivity

theorem originalGapCoefficient_pos {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    0 < originalGapCoefficient C D := by
  have hy : 0 < originalGapRatio C D := originalGapRatio_pos hC hD
  unfold originalGapCoefficient
  positivity

/-- The source-normalized, exact positive-square correction, with no stationarity premise. -/
theorem original_energy_gap {C D : ℝ} (hC : 0 < C) (hD : 0 < D) :
    originalRestoredEnergy C D - originalEnergy C D =
      (originalPohozaev C D) ^ 2 * originalGapCoefficient C D := by
  unfold originalRestoredEnergy originalEnergy originalPohozaev
    originalGapCoefficient originalGapRatio
  field_simp [ne_of_gt hC, ne_of_gt hD]
  ring

theorem originalEnergy_le_restoredEnergy {C D : ℝ}
    (hC : 0 < C) (hD : 0 < D) :
    originalEnergy C D ≤ originalRestoredEnergy C D := by
  have hgap := original_energy_gap hC hD
  have hnonneg : 0 ≤ (originalPohozaev C D) ^ 2 * originalGapCoefficient C D :=
    mul_nonneg (sq_nonneg _) (le_of_lt (originalGapCoefficient_pos hC hD))
  linarith

theorem originalRestoredEnergy_eq_energy_iff {C D : ℝ}
    (hC : 0 < C) (hD : 0 < D) :
    originalRestoredEnergy C D = originalEnergy C D ↔ originalPohozaev C D = 0 := by
  have hgap := original_energy_gap hC hD
  constructor
  · intro h
    rw [h, sub_self] at hgap
    have hsquare : (originalPohozaev C D) ^ 2 = 0 :=
      (mul_eq_zero.mp hgap.symm).resolve_right (ne_of_gt (originalGapCoefficient_pos hC hD))
    nlinarith only [hsquare]
  · intro h
    rw [h, zero_pow (by decide), zero_mul] at hgap
    linarith

theorem originalRestoredEnergy_spatial_invariant {C D s : ℝ}
    (hD : 0 < D) (hs : 0 < s) :
    originalRestoredEnergy (s ^ 3 * C) (s ^ 4 * D) = originalRestoredEnergy C D := by
  unfold originalRestoredEnergy
  field_simp [ne_of_gt hD, ne_of_gt hs]

theorem originalScale_spatial_covariance {C D s : ℝ}
    (hD : 0 < D) (hs : 0 < s) :
    originalScale (s ^ 3 * C) (s ^ 4 * D) = originalScale C D / s := by
  unfold originalScale
  field_simp [ne_of_gt hD, ne_of_gt hs]

theorem originalScale_eq_one_iff {C D : ℝ} (hD : 0 < D) :
    originalScale C D = 1 ↔ originalPohozaev C D = 0 := by
  unfold originalScale originalPohozaev
  rw [div_eq_iff
    (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (ne_of_gt hD))]
  constructor <;> intro h <;> linarith

theorem originalGapCoefficient_at_constraint {C D : ℝ}
    (hC : 0 < C) (hP : originalPohozaev C D = 0) :
    originalGapCoefficient C D = 1 / (6 * C) := by
  have hD : D = 9 * C / 4 := by unfold originalPohozaev at hP; linarith
  rw [hD]
  unfold originalGapCoefficient originalGapRatio
  field_simp [ne_of_gt hC]
  ring

end TfcTf000.Restoration
