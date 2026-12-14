import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.MDifferentiable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.E2.Transform
import Mathlib.NumberTheory.ModularForms.Identities
import Mathlib.NumberTheory.ModularForms.JacobiTheta.Manifold

namespace GoldbachJacobiFourSquares

open Complex EisensteinSeries ModularForm ModularGroup
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups

def dilate (r : ℝ) (hr : 0 < r) (z : ℍ) : ℍ :=
  ⟨(r : ℂ) * z, by simpa using mul_pos hr z.im_pos⟩

abbrev twice := dilate 2 (by norm_num)
noncomputable abbrev half := dilate (1 / 2) (by norm_num)

theorem holo_dilate (r : ℝ) (hr : 0 < r) : MDiff (dilate r hr) := by
  let f : ℍ → ℂ := fun z => (r : ℂ) * z
  have hf : MDiff f := mdifferentiable_const.mul UpperHalfPlane.mdifferentiable_coe
  have he : ofComplex ∘ f = dilate r hr := by
    funext z
    exact ofComplex_apply (dilate r hr z)
  rw [← he]
  exact fun z => (mdifferentiableAt_ofComplex (dilate r hr z).im_pos).comp z (hf z)

noncomputable def eisensteinCombination (z : ℍ) : ℂ :=
  (4 * E2 (twice z) - E2 (half z)) / 3

noncomputable def jacobiDifference (z : ℍ) : ℂ :=
  jacobiTheta z ^ 4 - eisensteinCombination z

theorem holo_jacobiDifference : MDiff jacobiDifference := by
  change MDiff ((fun z : ℍ => jacobiTheta z) ^ 4 -
    ((4 : ℍ → ℂ) * (E2 ∘ twice) - (E2 ∘ half)) * fun _ : ℍ => (3 : ℂ)⁻¹)
  exact (mdifferentiable_jacobiTheta.pow _).sub
    (((mdifferentiable_const.mul (E2_mdifferentiable.comp (holo_dilate _ _))).sub
      (E2_mdifferentiable.comp (holo_dilate _ _))).mul mdifferentiable_const)

private theorem twice_S (z : ℍ) : twice (S • z) = S • half z := by
  apply UpperHalfPlane.ext
  simp only [twice, half, modular_S_smul, dilate]
  push_cast
  simp only [inv_neg, mul_inv]
  norm_num
  <;> ring

private theorem half_S (z : ℍ) : half (S • z) = S • twice z := by
  apply UpperHalfPlane.ext
  simp only [twice, half, modular_S_smul, dilate]
  push_cast
  simp only [inv_neg, mul_inv]
  norm_num
  <;> ring

private theorem E2_S_value (z : ℍ) : E2 (S • z) =
    (z : ℂ) ^ 2 * (E2 z - (1 / (2 * riemannZeta 2)) * (2 * Real.pi * I / z)) := by
  have h := congrFun (E2_slash_action S) z
  rw [SL_slash_apply] at h
  have hd : denom S z = (z : ℂ) := by simp [denom]
  rw [hd] at h
  have h' : E2 (S • z) * ((z : ℂ) ^ 2)⁻¹ =
      E2 z - (1 / (2 * riemannZeta 2)) * (2 * Real.pi * I / z) := by
    simpa [D2_S, zpow_neg, zpow_ofNat, Pi.smul_apply, smul_eq_mul] using h
  rw [← h']
  field_simp [UpperHalfPlane.ne_zero z]

private theorem eisensteinCombination_S (z : ℍ) :
    eisensteinCombination (S • z) = -(z : ℂ) ^ 2 * eisensteinCombination z := by
  unfold eisensteinCombination
  rw [twice_S, half_S, E2_S_value, E2_S_value]
  have hhalf : (half z : ℂ) = (1 / 2 : ℂ) * z := by norm_num [half, dilate]
  have htwice : (twice z : ℂ) = 2 * z := by norm_num [twice, dilate]
  rw [hhalf, htwice]
  generalize 1 / (2 * riemannZeta 2) = c
  field_simp [UpperHalfPlane.ne_zero z]
  ring

theorem jacobiDifference_S : jacobiDifference ∣[(2 : ℤ)] S = -jacobiDifference := by
  ext z
  rw [SL_slash_apply]
  have hd : denom S z = (z : ℂ) := by simp [denom]
  rw [hd]
  have hh : ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ (2 : ℕ) = -I * z := by
    simp [one_div]
  have hfour : ((-I * (z : ℂ)) ^ (1 / 2 : ℂ)) ^ (4 : ℕ) = -(z : ℂ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hh, mul_pow, neg_sq, I_sq, neg_one_mul]
  simp only [jacobiDifference, Pi.neg_apply, jacobiTheta_S_smul, eisensteinCombination_S,
    mul_pow, hfour, zpow_neg, zpow_ofNat]
  field_simp [UpperHalfPlane.ne_zero z]
  ring

private theorem E2_add_nat (z : ℍ) (n : ℕ) : E2 ((n : ℝ) +ᵥ z) = E2 z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, add_comm, add_vadd, ← modular_T_smul, E2_T_smul, ih]

theorem jacobiDifference_T_squared :
    (jacobiDifference ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] T = jacobiDifference := by
  have hT (z : ℍ) : denom T z = 1 := by simp [denom]
  have hTT (z : ℍ) : T • (T • z) = (T ^ (2 : ℕ)) • z := by rw [pow_two, mul_smul]
  have hz (z : ℍ) : (T ^ (2 : ℕ)) • z = (2 : ℝ) +ᵥ z := by
    exact modular_T_zpow_smul z 2
  have htw (z : ℍ) : twice ((2 : ℝ) +ᵥ z) = ((4 : ℕ) : ℝ) +ᵥ twice z := by
    apply UpperHalfPlane.ext
    simp [twice, dilate, coe_vadd]
    ring
  have hha (z : ℍ) : half ((2 : ℝ) +ᵥ z) = ((1 : ℕ) : ℝ) +ᵥ half z := by
    apply UpperHalfPlane.ext
    simp [half, dilate, coe_vadd]
    ring
  ext z
  simp only [SL_slash_apply, hT, one_zpow, mul_one, hTT, jacobiDifference,
    eisensteinCombination, hz, htw, hha, E2_add_nat]
  rw [coe_vadd, Complex.ofReal_ofNat, jacobiTheta_two_add]

end GoldbachJacobiFourSquares
