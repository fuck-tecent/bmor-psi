import Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.OtherCusp
import Conjectures.Goldbach.Jacobi1829FourSquaresRepresentationFormula.WeightTwoVanishing

namespace GoldbachJacobiFourSquares

open Asymptotics Complex EisensteinSeries Filter ModularForm ModularGroup
open UpperHalfPlane hiding I
open scoped Manifold MatrixGroups Real Topology

private theorem tendsto_dilate (r : ℝ) (hr : 0 < r) :
    Tendsto (dilate r hr) atImInfty atImInfty := by
  change Tendsto (dilate r hr) atImInfty (comap UpperHalfPlane.im atTop)
  rw [tendsto_comap_iff]
  simpa [Function.comp_def, dilate, atImInfty] using
    (tendsto_const_mul_atTop_of_pos hr).mpr
      (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop)

private theorem im_T (z : ℍ) : (T • z).im = z.im := by
  rw [modular_T_smul]
  simp

private theorem tendsto_T : Tendsto (fun z : ℍ => T • z) atImInfty atImInfty := by
  change Tendsto (fun z : ℍ => T • z) atImInfty (comap UpperHalfPlane.im atTop)
  rw [tendsto_comap_iff]
  simpa only [Function.comp_def, im_T, atImInfty] using
    (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop)

private noncomputable def decay (z : ℍ) : ℝ := Real.exp (-π * z.im)
private noncomputable def twiceDecay (z : ℍ) : ℝ := Real.exp (-2 * π * z.im)

private theorem tendsto_decay (c : ℝ) (hc : c < 0) :
    Tendsto (fun z : ℍ => Real.exp (c * z.im)) atImInfty (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg hc (tendsto_comap : Tendsto UpperHalfPlane.im atImInfty atTop))

private theorem theta_sub_one_bigO :
    (fun z : ℍ => jacobiTheta z - 1) =O[atImInfty] decay :=
  isBigO_at_im_infty_jacobiTheta_sub_one.comp_tendsto tendsto_coe_atImInfty

private theorem theta_tendsto : Tendsto (fun z : ℍ => jacobiTheta z) atImInfty (𝓝 1) := by
  have h := theta_sub_one_bigO.trans_tendsto (tendsto_decay (-π) (by linarith [Real.pi_pos]))
  simpa using h.add_const (1 : ℂ)

set_option maxHeartbeats 600000 in
private theorem E2_sub_one_bigO :
    (fun z : ℍ => E2 z - 1) =O[atImInfty] twiceDecay := by
  have hzero : IsZeroAtImInfty (fun z : ℍ => E2 z - 1) := by
    change Tendsto (fun z : ℍ => E2 z - 1) atImInfty (𝓝 0)
    simpa only [sub_self] using tendsto_E2_atImInfty.sub_const (1 : ℂ)
  have hper : Function.Periodic ((fun z : ℍ => E2 z - 1) ∘ ofComplex) 1 :=
    fun z => congrArg (fun t : ℂ => t - 1) (E2_periodic z)
  have hhol : MDiff (fun z : ℍ => E2 z - 1) := E2_mdifferentiable.sub mdifferentiable_const
  change (fun z : ℍ => E2 z - 1) =O[atImInfty] (fun z : ℍ => Real.exp (-2 * π * z.im))
  simpa only [div_one] using hzero.exp_decay_atImInfty one_pos hper hhol (hzero.isBigO_one ℝ)

private theorem jacobiDifference_bigO : jacobiDifference =O[atImInfty] decay := by
  let t : ℍ → ℂ := fun z => jacobiTheta z
  have ht : Tendsto t atImInfty (𝓝 1) := theta_tendsto
  have th : (fun z : ℍ => t z ^ 3 + t z ^ 2 + t z + 1) =O[atImInfty] (fun _ => (1 : ℝ)) :=
    ((((ht.pow 3).add (ht.pow 2)).add ht).add_const 1).isBigO_one ℝ
  have th4 : (fun z : ℍ => t z ^ 4 - 1) =O[atImInfty] decay := by
    simpa only [mul_one] using
      (theta_sub_one_bigO.mul th).congr_left (fun z => by dsimp [t]; ring)
  have h2 : (fun z : ℍ => E2 (twice z) - 1) =O[atImInfty] decay := by
    refine (E2_sub_one_bigO.comp_tendsto (tendsto_dilate 2 (by norm_num))).trans ?_
    refine IsBigO.of_bound 1 (Eventually.of_forall fun z => ?_)
    change ‖Real.exp (-2 * π * (twice z).im)‖ ≤ 1 * ‖Real.exp (-π * z.im)‖
    simp only [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
    apply Real.exp_le_exp.mpr
    change -2 * π * (((2 : ℝ) : ℂ) * z).im ≤ -π * z.im
    norm_num [mul_im]
    nlinarith [mul_pos Real.pi_pos z.im_pos]
  have h1 : (fun z : ℍ => E2 (half z) - 1) =O[atImInfty] decay := by
    refine (E2_sub_one_bigO.comp_tendsto (tendsto_dilate (1 / 2) (by norm_num))).congr_right ?_
    intro z
    change Real.exp (-2 * π * (half z).im) = Real.exp (-π * z.im)
    congr 1
    change -2 * π * ((((1 / 2 : ℝ) : ℂ) * z).im) = -π * z.im
    simp [mul_im]
    ring
  have he : (fun z : ℍ => eisensteinCombination z - 1) =O[atImInfty] decay := by
    refine (((h2.const_mul_left (4 : ℂ)).sub h1).const_mul_left ((3 : ℂ)⁻¹)).congr_left ?_
    intro z
    simp only [eisensteinCombination]
    ring
  refine (th4.sub he).congr_left fun z => ?_
  simp [jacobiDifference, t]

private theorem slash_T_bigO :
    (jacobiDifference ∣[(2 : ℤ)] T) =O[atImInfty] decay := by
  have h := jacobiDifference_bigO.comp_tendsto tendsto_T
  refine (h.congr_right ?_).congr_left ?_
  · intro z
    change Real.exp (-π * (T • z).im) = Real.exp (-π * z.im)
    rw [im_T]
  · intro z
    have hz : denom T z = 1 := by simp [denom]
    simp [SL_slash_apply, hz]

private theorem slash_TS_tendsto :
    Tendsto ((jacobiDifference ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S) atImInfty (𝓝 0) := by
  have htheta := ((theta_tendsto.comp (tendsto_dilate (1 / 4) (by norm_num))).sub theta_tendsto).pow 4
  have hE := (tendsto_E2_atImInfty.comp (tendsto_dilate (1 / 2) (by norm_num))).sub
    (tendsto_E2_atImInfty.comp ((tendsto_dilate (1 / 2) (by norm_num)).comp tendsto_T))
  have h := (htheta.neg).sub (hE.div_const (3 : ℂ))
  rw [show (-((1 : ℂ) - 1) ^ 4 - ((1 : ℂ) - 1) / 3) = 0 by norm_num] at h
  exact h.congr (fun z => (jacobiDifference_TS z).symm)

theorem jacobiTheta_fourth (z : ℍ) : jacobiTheta z ^ 4 = eisensteinCombination z := by
  have hP : (fun w : ℍ => (jacobiDifference w * (jacobiDifference ∣[(2 : ℤ)] T) w *
      ((jacobiDifference ∣[(2 : ℤ)] T) ∣[(2 : ℤ)] S) w) ^ 2) =O[atImInfty]
      (fun w : ℍ => Real.exp (-4 * π * w.im)) := by
    refine (((jacobiDifference_bigO.mul slash_T_bigO).mul
      (slash_TS_tendsto.isBigO_one ℝ)).pow 2).congr_right ?_
    intro w
    change (Real.exp (-π * w.im) * Real.exp (-π * w.im) * 1) ^ 2 = _
    simp only [mul_one, ← Real.exp_add, pow_two]
    congr 1
    ring
  have hsmall : (fun w : ℍ => Real.exp (-4 * π * w.im)) =o[atImInfty] twiceDecay := by
    apply (isLittleO_iff_tendsto (fun w h => (Real.exp_pos _).ne' h |>.elim)).mpr
    refine (tendsto_decay (-2 * π) (by linarith [Real.pi_pos])).congr fun w => ?_
    change Real.exp (-2 * π * w.im) = Real.exp (-4 * π * w.im) / Real.exp (-2 * π * w.im)
    rw [← Real.exp_sub]
    congr 1
    ring
  have hΔ : twiceDecay =O[atImInfty] ModularForm.discriminant :=
    ModularForm.exp_isBigO_discriminant
  have hlim := (hP.trans_isLittleO (hsmall.trans_isBigO hΔ)).tendsto_div_nhds_zero
  have hvan := weight_two_vanishes _ holo_jacobiDifference jacobiDifference_S
    jacobiDifference_T_squared hlim
  exact sub_eq_zero.mp (congrFun hvan z)

end GoldbachJacobiFourSquares
