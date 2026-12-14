import Conjectures.Tfc.Tf000.Definitions
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

-- Adapted from the TFC 4.32.1 reference source published by Goldbach Proofs.
-- Changes adapt the module paths and proofs to the 4.36.0 checker.
-- See the repository license and commit attribution.

/-!
# Exact spatial covariance of the original TfcTf000 integrals

These identities use the actual Gamma-Riesz kernel and Euclidean Lebesgue
integrals from Definitions. They do not assert HLS finiteness, competitor
admissibility or ground-state uniqueness. The totalized integral convention
is the same as in Mathlib's change-of-variables theorem.
-/

noncomputable section
open MeasureTheory MeasureTheory.Measure

namespace TfcTf000

def dilate {N : ℕ} (t : ℝ) (u : Profile N) : Profile N :=
  fun x => u (t⁻¹ • x)

theorem rieszKernel_smul {N : ℕ} (alpha : ℝ) {t : ℝ} (ht : 0 < t)
    (x : Space N) :
    rieszKernel N alpha (t • x) = t ^ (alpha - (N : ℝ)) * rieszKernel N alpha x := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [rieszKernel_eq_of_ne_zero N alpha (smul_ne_zero ht.ne' hx),
      rieszKernel_eq_of_ne_zero N alpha hx, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht, Real.mul_rpow ht.le (norm_nonneg x)]
    ring

theorem massL2_dilate {N : ℕ} (u : Profile N) {t : ℝ} (ht : 0 < t) :
    massL2 (dilate t u) = t ^ N * massL2 u := by
  simpa [massL2, dilate, lebesgue, smul_eq_mul, abs_sq] using
    (integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
      (fun x => (u x) ^ (2 : ℕ)) ht.le)

theorem localLq_dilate {N : ℕ} (q : ℝ) (u : Profile N) {t : ℝ} (ht : 0 < t) :
    localLq q (dilate t u) = t ^ N * localLq q u := by
  simpa [localLq, absPow, dilate, lebesgue, smul_eq_mul] using
    (integral_comp_inv_smul_of_nonneg (volume : Measure (Space N))
      (fun x => |u x| ^ q) ht.le)

theorem localEnergy_dilate (params : Parameters) (u : Profile params.N)
    {t : ℝ} (ht : 0 < t) :
    localEnergy params (dilate t u) = t ^ params.N * localEnergy params u := by
  unfold localEnergy
  rw [massL2_dilate u ht, localLq_dilate params.q u ht]
  ring

private theorem rpow_sub_nat_mul_pow {t : ℝ} (ht : 0 < t) (alpha : ℝ) (N : ℕ) :
    t ^ (alpha - (N : ℝ)) * t ^ N = t ^ alpha := by
  rw [← Real.rpow_natCast, ← Real.rpow_add ht]
  congr 1
  ring

theorem potential_dilate_smul (params : Parameters) (u : Profile params.N)
    {t : ℝ} (ht : 0 < t) (x : Space params.N) :
    potential params (dilate t u) (t • x) = t ^ params.alpha * potential params u x := by
  have hscale (y : Space params.N) :
      t • x - y = t • (x - t⁻¹ • y) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  calc
    potential params (dilate t u) (t • x) =
        ∫ y, t ^ (params.alpha - (params.N : ℝ)) *
          (rieszKernel params.N params.alpha (x - t⁻¹ • y) *
            absPow params.p u (t⁻¹ • y)) ∂lebesgue params.N := by
      unfold potential
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hscale, rieszKernel_smul params.alpha ht]
      simp [absPow, dilate, mul_assoc]
    _ = t ^ (params.alpha - (params.N : ℝ)) *
        ∫ y, (fun z => rieszKernel params.N params.alpha (x - z) *
          absPow params.p u z) (t⁻¹ • y) ∂lebesgue params.N := by
      rw [integral_const_mul]
    _ = t ^ (params.alpha - (params.N : ℝ)) *
        (t ^ params.N * potential params u x) := by
      congr 1
      simpa [potential, lebesgue, smul_eq_mul] using
        (integral_comp_inv_smul_of_nonneg (volume : Measure (Space params.N))
          (fun z => rieszKernel params.N params.alpha (x - z) * absPow params.p u z) ht.le)
    _ = t ^ params.alpha * potential params u x := by
      rw [← mul_assoc, rpow_sub_nat_mul_pow ht]

theorem potential_dilate (params : Parameters) (u : Profile params.N)
    {t : ℝ} (ht : 0 < t) (x : Space params.N) :
    potential params (dilate t u) x = t ^ params.alpha * potential params u (t⁻¹ • x) := by
  have h := potential_dilate_smul params u ht (t⁻¹ • x)
  simpa [smul_smul, mul_inv_cancel₀ ht.ne'] using h

theorem interaction_dilate (params : Parameters) (u : Profile params.N)
    {t : ℝ} (ht : 0 < t) :
    interaction params (dilate t u) = t ^ ((params.N : ℝ) + params.alpha) * interaction params u := by
  calc
    interaction params (dilate t u) =
        ∫ x, t ^ params.alpha *
          (potential params u (t⁻¹ • x) * absPow params.p u (t⁻¹ • x))
          ∂lebesgue params.N := by
      unfold interaction
      apply integral_congr_ae
      filter_upwards [] with x
      rw [potential_dilate params u ht]
      simp [absPow, dilate, mul_assoc]
    _ = t ^ params.alpha * (t ^ params.N * interaction params u) := by
      rw [integral_const_mul]
      congr 1
      simpa [interaction, lebesgue, smul_eq_mul] using
        (integral_comp_inv_smul_of_nonneg (volume : Measure (Space params.N))
          (fun x => potential params u x * absPow params.p u x) ht.le)
    _ = t ^ ((params.N : ℝ) + params.alpha) * interaction params u := by
      rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add ht]
      congr 2
      ring

end TfcTf000
