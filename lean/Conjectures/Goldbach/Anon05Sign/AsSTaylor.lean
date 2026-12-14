import Conjectures.Goldbach.Anon05Sign.AsSGeom
import Conjectures.EmberEdisonNumberTheory.LixiangBombieriVinogradovZeroDensity.AnalyticNumberTheory.ExponentialSums.VinogradovLogTaylor

open Finset Real
open LixiangAnalyticNumberTheory.ExponentialSums
namespace Conjectures.Goldbach.Anon05Sign_aux

theorem as_taylor_log_sum (ξ w : ℂ) (h : ℝ) (r : ℕ) :
    (ξ * Complex.logTaylor (r+1) ((h:ℂ)/w)).re/(2*Real.pi) =
      ∑ j, asCoeff r ξ w j * h^(j.val+1) := by
  rw [Complex.logTaylor, Finset.sum_range_succ', Nat.cast_zero, div_zero, add_zero,
    ←Fin.sum_univ_eq_sum_range, mul_sum, Complex.re_sum, Finset.sum_div]
  apply sum_congr rfl
  intro j _
  have h1 : (ξ * ((-1 : ℂ) ^ (j.val+1+1) * ((h:ℂ) / w) ^ (j.val+1) /
      ((j.val+1:ℕ):ℂ))) =
      -(asTaylor ξ w (j.val+1)) * (((h^(j.val+1) / ((j.val+1:ℕ):ℝ)):ℝ):ℂ) := by
    rw [show (h:ℂ)/w = (1/w) * h by ring, mul_pow, asTaylor,
      show -(1/w) = (-1:ℂ)*(1/w) by ring, mul_pow, pow_succ (-1:ℂ) (j.val+1)]
    push_cast
    ring
  rw [h1,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.neg_re,asCoeff,Nat.cast_add,Nat.cast_one]
  ring

theorem as_phase_error (ξ : ℂ) (r : ℕ) {z : ℂ} (hs : ‖z‖ ≤ 1/2) :
    ‖Complex.exp (Complex.I * ((ξ * Complex.log (1+z)).re:ℂ)) -
      e ((ξ * Complex.logTaylor (r+1) z).re/(2*Real.pi))‖ ≤
        2 * ‖ξ‖ * ‖z‖^(r+1) := by
  have hp : 0 < 2*Real.pi := by positivity
  have ee (y : ℝ) : Complex.exp (Complex.I * (y:ℂ)) = e (y/(2*Real.pi)) := by
    unfold e
    push_cast
    congr 1
    field_simp
  rw [ee]
  apply (norm_e_sub_e_le ..).trans
  rw [←sub_div, abs_div, abs_of_pos hp, mul_div_cancel₀ _ hp.ne',
      ←Complex.sub_re, ←mul_sub]
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_mul]
  have hb := Complex.norm_log_sub_logTaylor_le r (show ‖z‖ < 1 by linarith)
  have hr : (1:ℝ) ≤ r+1 := by simp
  have hi : (1-‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div,div_le_iff₀ (show 0<1-‖z‖ by linarith)]
    linarith
  have hb' : ‖Complex.log (1 + z) - Complex.logTaylor (r + 1) z‖ ≤ ‖z‖^(r+1) * 2 := by
    apply hb.trans
    rw [div_le_iff₀ (by positivity : (0:ℝ)<r+1)]
    apply (mul_le_mul_of_nonneg_left hi (by positivity : 0≤‖z‖^(r+1))).trans
    exact le_mul_of_one_le_right (by positivity) hr
  apply (mul_le_mul_of_nonneg_left hb' (norm_nonneg ξ)).trans_eq
  ring

theorem as_character_error (ξ w : ℂ) (r : ℕ) {x y : ℤ} {B : ℝ}
    (hxy : ‖(x:ℂ)*y/w‖ ≤ B) (hs : B ≤ 1/2) :
    ‖Complex.exp (Complex.I * ((ξ * Complex.log (1+(x:ℂ)*y/w)).re:ℂ)) -
      diagonalBilinearChar (asCoeff r ξ w) (vinogradovCurve r y) (vinogradovCurve r x)‖ ≤
      2 * ‖ξ‖ * B^(r+1) := by
  rw [diagonalBilinearChar_curve, ←as_taylor_log_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast,Complex.ofReal_intCast,mul_comm (y:ℂ)]
  apply (as_phase_error ξ r (hxy.trans hs)).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxy _) (by positivity)

end Conjectures.Goldbach.Anon05Sign_aux
