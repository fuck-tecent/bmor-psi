import Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.Transforms
import Mathlib.NumberTheory.ModularForms.Discriminant

namespace GoldbachJacobiFourSquares

open Complex EisensteinSeries Filter ModularForm ModularGroup
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Topology Real

noncomputable abbrev quarter := dilate (1 / 4) (by norm_num)

private theorem theta_T (z : ℍ) : jacobiTheta ↑(T • z) = 2 * jacobiTheta (4 * z) - jacobiTheta z := by
  classical
  let a (n : ℤ) : ℂ := cexp (π * I * (n : ℂ) ^ 2 * z)
  let b (n : ℤ) : ℂ := if Even n then 2 * a n else 0
  let d (n : ℤ) : ℂ := cexp (π * I * (n : ℂ) ^ 2 * ↑(T • z))
  have ha : HasSum a (jacobiTheta z) := by
    have h := hasSum_jacobiTheta₂_term 0 z.im_pos
    rw [← jacobiTheta_eq_jacobiTheta₂] at h
    exact h.congr_fun (fun n => by simp [a, jacobiTheta₂_term])
  have hd : HasSum d (jacobiTheta ↑(T • z)) := by
    have h := hasSum_jacobiTheta₂_term 0 (T • z).im_pos
    rw [← jacobiTheta_eq_jacobiTheta₂] at h
    exact h.congr_fun (fun n => by simp [d, jacobiTheta₂_term])
  have hb := (hd.add ha).congr_fun (g := b) fun n => by
    have hshift : ↑(T • z) = (z : ℂ) + 1 := by
      rw [modular_T_smul, coe_vadd]
      push_cast
      ring
    have hphase : d n = a n * (-1 : ℂ) ^ (n ^ 2 : ℤ) := by
      unfold d a
      rw [hshift, mul_add, Complex.exp_add, ← Complex.exp_pi_mul_I, ← Complex.exp_int_mul]
      push_cast
      congr 2
      ring
    change (if Even n then 2 * a n else 0) = d n + a n
    rw [hphase]
    by_cases he : Even n
    · rw [ite_eq_left he, (he.pow_of_ne_zero (by decide : (2 : ℕ) ≠ 0)).neg_one_zpow]
      ring
    · have ho : Odd n := Int.not_even_iff_odd.mp he
      rw [ite_eq_right he, (ho.pow : Odd (n ^ 2)).neg_one_zpow]
      ring
  let e : ℤ → ℤ := fun n => 2 * n
  have he : Function.Injective e := fun m n h => by dsimp [e] at h; omega
  have hbe := (he.hasSum_iff (f := b) (fun n hn => ?_)).mpr hb
  · let w := dilate 4 (by norm_num) z
    have hw := hasSum_jacobiTheta₂_term 0 w.im_pos
    rw [← jacobiTheta_eq_jacobiTheta₂] at hw
    have hc := (hw.mul_left 2).congr_fun (g := b ∘ e) fun n => by
      have hEven : Even (e n) := ⟨n, by simp [e, two_mul]⟩
      simp only [Function.comp_def, b, hEven, ite_true, a, e, jacobiTheta₂_term, mul_zero,
        zero_add, Int.cast_mul, Int.cast_ofNat]
      congr 2
      change (π * I * (2 * (n : ℂ)) ^ 2 * z : ℂ) = π * I * (n : ℂ) ^ 2 * (4 * z)
      ring
    change HasSum (b ∘ e) (2 * jacobiTheta (4 * z)) at hc
    have ee := hbe.unique hc
    linear_combination ee
  · have hn' : ¬ Even n := by
      rintro ⟨k, rfl⟩
      exact hn ⟨k, by simp [e, two_mul]⟩
    simp [b, hn']

private theorem quarter_S (z : ℍ) : dilate 4 (by norm_num) (S • z) = S • quarter z := by
  apply UpperHalfPlane.ext
  simp only [quarter, modular_S_smul, dilate]
  push_cast
  simp only [inv_neg, mul_inv]
  norm_num

private theorem theta_quarter_slash (z : ℍ) :
    jacobiTheta ↑(T • (S • z)) =
      (-I * z) ^ (1 / 2 : ℂ) * (jacobiTheta (quarter z) - jacobiTheta z) := by
  rw [theta_T, show (4 * ↑(S • z) : ℂ) = ↑(S • quarter z) from
    congrArg UpperHalfPlane.coe (quarter_S z), jacobiTheta_S_smul, jacobiTheta_S_smul]
  have hq : (quarter z : ℂ) = (1 / 4 : ℂ) * z := by norm_num [quarter, dilate]
  rw [hq, show (-I * ((1 / 4 : ℂ) * z)) = (1 / 4 : ℂ) * (-I * z) by ring]
  have hp : ((1 / 4 : ℂ) ^ (1 / 2 : ℂ)) = 1 / 2 := by
    rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num, show (1 / 2 : ℂ) =
      ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num)]
    norm_cast
    rw [← Real.sqrt_eq_rpow]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Complex.mul_cpow ?_, hp]
  · ring
  · have hm := Complex.arg_mem_Ioc (-I * (z : ℂ))
    have ha : Complex.arg (1 / 4 : ℂ) = 0 := by
      rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
        Complex.arg_ofReal_of_nonneg (by norm_num)]
    simpa only [ha, zero_add] using hm

private def cuspMatrix : SL(2, ℤ) :=
  Matrix.SpecialLinearGroup.mk !![1, -1; 2, -1] (by norm_num [Matrix.det_fin_two_of])

private theorem half_T_S (z : ℍ) : half (T • (S • z)) = cuspMatrix • half (T • z) := by
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [modular_T_smul, modular_S_smul, coe_vadd, half, dilate,
    Matrix.SpecialLinearGroup.coe_mk, cuspMatrix]
  norm_num [num, denom]
  field_simp [UpperHalfPlane.ne_zero z]
  ring

private theorem twice_T (z : ℍ) : twice (T • z) = (2 : ℝ) +ᵥ twice z := by
  apply UpperHalfPlane.ext
  rw [modular_T_smul]
  simp [dilate, coe_vadd]
  ring

private theorem twice_S_for_cusp (z : ℍ) : twice (S • z) = S • half z := by
  apply UpperHalfPlane.ext
  simp only [twice, half, modular_S_smul, dilate]
  push_cast
  simp only [inv_neg, mul_inv]
  norm_num

private theorem E2_transform_value (A : SL(2, ℤ)) (z : ℍ) :
    E2 (A • z) = (denom A z) ^ 2 * (E2 z - (1 / (2 * riemannZeta 2)) * D2 A z) := by
  have h := congrFun (E2_slash_action A) z
  rw [SL_slash_apply] at h
  have h' : E2 (A • z) * (denom A z ^ (2 : ℕ))⁻¹ =
      E2 z - (1 / (2 * riemannZeta 2)) * D2 A z := by
    simpa [zpow_neg, zpow_ofNat, Pi.smul_apply, smul_eq_mul] using h
  rw [← h']
  field_simp [denom_ne_zero A z]

private theorem eisensteinCombination_TS (z : ℍ) :
    eisensteinCombination (T • (S • z)) * (z : ℂ) ^ (-2 : ℤ) =
      (E2 (half z) - E2 (half (T • z))) / 3 := by
  have ht (x : ℍ) : E2 ((2 : ℝ) +ᵥ x) = E2 x := by
    have h : (2 : ℝ) +ᵥ x = T • (T • x) := by
      simp only [modular_T_smul, ← add_vadd]
      norm_num
    rw [h, E2_T_smul, E2_T_smul]
  rw [eisensteinCombination, twice_T, ht, twice_S_for_cusp, half_T_S,
    E2_transform_value S, E2_transform_value cuspMatrix, D2_S]
  have hhalf : (half z : ℂ) = (1 / 2 : ℂ) * z := by norm_num [half, dilate]
  have hS : denom S (half z) = (half z : ℂ) := by simp [denom]
  have hc : denom cuspMatrix (half (T • z)) = (z : ℂ) := by
    have hT : ↑(T • z) = (z : ℂ) + 1 := by
      rw [modular_T_smul, coe_vadd]
      push_cast
      ring
    have hhalfT : (half (T • z) : ℂ) = (1 / 2 : ℂ) * ((z : ℂ) + 1) := by
      have htemp : (half (T • z) : ℂ) = (1 / 2 : ℂ) * ↑(T • z) := by norm_num [half, dilate]
      exact htemp.trans (congrArg (fun w : ℂ => (1 / 2 : ℂ) * w) hT)
    simp [denom, cuspMatrix]
    change 2 * (half (T • z) : ℂ) + (-1) = z
    rw [hhalfT]
    ring
  have hD : D2 cuspMatrix (half (T • z)) = 4 * π * I / z := by
    rw [D2, hc]
    change 2 * π * I * 2 / z = _
    ring
  rw [hS, hD, hc, hhalf]
  rw [zpow_neg]
  generalize 1 / (2 * riemannZeta 2) = c
  field_simp [UpperHalfPlane.ne_zero z]
  ring

theorem jacobiDifference_TS (z : ℍ) :
    ((jacobiDifference ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S) z =
      -(jacobiTheta (quarter z) - jacobiTheta z) ^ 4 -
        (E2 (half z) - E2 (half (T • z))) / 3 := by
  have hT (z : ℍ) : denom T z = 1 := by simp [denom]
  have hS : denom S z = (z : ℂ) := by simp [denom]
  have hPow : ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ (4 : ℕ) = -(z : ℂ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    simp [one_div, mul_pow, I_sq]
  simp only [SL_slash_apply, hS, hT, one_zpow, mul_one, jacobiDifference,
    sub_mul, eisensteinCombination_TS, theta_quarter_slash, mul_pow, hPow]
  field_simp [UpperHalfPlane.ne_zero z]

end GoldbachJacobiFourSquares
