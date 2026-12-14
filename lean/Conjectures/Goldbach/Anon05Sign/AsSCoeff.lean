import Conjectures.Goldbach.Anon05Sign.AsSGeom
import Mathlib.Analysis.Real.Pi.Bounds

open Finset Real
namespace Conjectures.Goldbach.Anon05Sign_aux

theorem as_coeff_window {r : ℕ} (j : Fin r) {ξ w : ℂ} {N : ℝ}
    (hN : 0<N) (hn : N ≤ ‖w‖) (hu : ‖w‖ ≤ 2*N) (ht : 0<‖ξ‖)
    (hp : ‖asTaylor ξ w (j.val+1)‖ / 8 ≤ |(asTaylor ξ w (j.val+1)).re|) :
    let m := ((j.val+1:ℕ):ℝ)
    let D := Real.log (1/|asCoeff r ξ w j|)
    0 < |asCoeff r ξ w j| ∧
      m*Real.log N - Real.log ‖ξ‖ ≤ D ∧ D ≤ 14+2*m+m*Real.log N - Real.log ‖ξ‖ := by
  let k := j.val+1
  let z := asTaylor ξ w k
  have hw := hN.trans_le hn
  have hk : 0 < (k:ℝ) := by unfold k; positivity
  have hk' : 1 ≤ (k:ℝ) := by unfold k; simp
  have hnz : ‖z‖ = ‖ξ‖ * (1/‖w‖)^k := by simp [z,asTaylor,norm_pow]
  have hz : 0 < ‖z‖ := by rw [hnz]; positivity
  have hz' : 0 < |z.re| := (by linarith : 0 < ‖z‖/8).trans_le hp
  have hcoeff : |asCoeff r ξ w j| = |z.re| / (2*Real.pi) / k := by
    simp only [asCoeff,abs_div,abs_neg,abs_of_pos (show 0 < 2*Real.pi by positivity)]
    rw [abs_of_pos (by positivity : 0 < (j.val:ℝ)+1)]
    simp [z,k]
  have he : Real.log ‖z‖ = Real.log ‖ξ‖ - k*Real.log ‖w‖ := by
    rw [hnz,Real.log_mul ht.ne' (by positivity), Real.log_pow,
      Real.log_div one_ne_zero hw.ne',Real.log_one]
    ring
  have h1 := Real.log_le_log hz' (Complex.abs_re_le_norm z)
  have h2 := Real.log_le_log (div_pos hz (by norm_num : (0:ℝ)<8)) hp
  rw [Real.log_div hz.ne' (by norm_num)] at h2
  have hup := Real.log_le_log hw hu
  rw [Real.log_mul (by norm_num) hN.ne'] at hup
  intro m D
  have hh : D = Real.log (2*Real.pi) + Real.log (k:ℝ) - Real.log |z.re| := by
    unfold D
    rw [hcoeff,Real.log_div one_ne_zero (by positivity),Real.log_one,
      Real.log_div (by positivity) hk.ne', Real.log_div hz'.ne' (by positivity)]
    ring
  refine ⟨by rw [hcoeff]; positivity, ?_, ?_⟩
  · have hp1 : 1 ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    unfold m
    change k*Real.log N - Real.log ‖ξ‖ ≤ D
    linarith only [hh, Real.log_nonneg hk', Real.log_nonneg hp1,h1,he,
      mul_le_mul_of_nonneg_left (Real.log_le_log hN hn) hk.le]
  · change D ≤ 14 + 2*(k:ℝ) + k*Real.log N - Real.log ‖ξ‖
    change Real.log ‖z‖ - Real.log 8 ≤ Real.log |z.re| at h2
    linarith only [hh,h2,he, Real.log_le_sub_one_of_pos hk,
      Real.log_le_sub_one_of_pos (show 0 < 2 * Real.pi by positivity),Real.pi_lt_four,
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),
      mul_le_mul_of_nonneg_left hup hk.le,
      mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) hk.le]

end Conjectures.Goldbach.Anon05Sign_aux
