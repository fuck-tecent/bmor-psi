import Mathlib

noncomputable section
namespace DeltaRankin
open Complex
open scoped Real

def G (s : ℂ) := Gammaℝ (s+1) * Gammaℝ (s+11) * Gammaℝ (s+12)
def xi (s : ℂ) := 1 + s*(s-1)*completedRiemannZeta₀ s

lemma xiEq {s : ℂ} (hs : 1 < s.re) :
    xi s = s*(s-1)*Gammaℝ s*riemannZeta s := by
  have h0 : s ≠ 0 := by intro h; norm_num [h] at hs
  have h1 : 1 - s ≠ 0 := sub_ne_zero.mpr (by intro h; simp [← h] at hs)
  have hg := Gammaℝ_ne_zero_of_re_pos (s := s) (by linarith)
  rw [xi, riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq]
  field_simp
  ring

lemma twopi (s : ℂ) : Gammaℂ s = 2 * (2:ℂ)^(-s) * (π:ℂ)^(-s) * Gamma s := by
  have h := mul_cpow_ofReal_nonneg (by norm_num : (0:ℝ) ≤ 2) Real.pi_pos.le (-s)
  push_cast at h
  rw [Gammaℂ_def, h]
  ring

lemma twos (s : ℂ) : (2:ℂ)^13 * ((4:ℂ)^(s+11))⁻¹ =
    4 * (2:ℂ)^(-s) * (2:ℂ)^(-(s+11)) := by
  have h := natCast_mul_natCast_cpow 2 2 (s+11)
  norm_num at h
  rw [h, mul_inv, cpow_neg,cpow_neg]
  have he : (2:ℂ)^(s+11) = (2:ℂ)^s * 2^11 := by
    rw [cpow_add _ _ (by norm_num)]
    norm_cast
  rw [he, mul_inv]
  ring

lemma gammas (s : ℂ) : Gammaℝ s * G s =
    (2:ℂ)^13 * ((4:ℂ)^(s+11))⁻¹ * (π:ℂ)^(-s) * Gamma s *
      (π:ℂ)^(-(s+11)) * Gamma (s+11) := by
  have he : s+12 = s+11+1 := by ring
  rw [G, he, mul_assoc (Gammaℝ (s+1)), ← mul_assoc (Gammaℝ s),
    Gammaℝ_mul_Gammaℝ_add_one, Gammaℝ_mul_Gammaℝ_add_one, twopi, twopi,twos]
  ring

lemma finishFactors {s : ℂ} (hs : 1 < s.re) (b : ℂ) :
    (2:ℂ)^13*(s*(s-1)*(π:ℂ)^(-s)*Gamma s * riemannZeta (2*s) *
      ((π:ℂ)^(-(s+11)) * Gamma (s+11) * ((4:ℂ)^(s+11))⁻¹ * b)) =
    xi s * G s * (b * riemannZeta (2*s) / riemannZeta s) := by
  rw [xiEq hs, mul_right_comm _ (riemannZeta s) (G s), mul_assoc _ (Gammaℝ s) (G s), gammas]
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  rw [mul_assoc _ (riemannZeta s),mul_div_cancel₀ _ hz]
  ring
