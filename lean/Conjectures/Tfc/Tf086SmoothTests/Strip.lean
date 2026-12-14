import Mathlib
/-
SPDX-License-Identifier: Apache-2.0
TF086 contribution by mili-ux. This revision uses a local copy of the
seven public helper modules by kamyururi (KamyuRuri), with adjusted
module paths and a separate namespace. See the Upstream sources.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/lean/Conjectures/Tfc/Tf086Part03SmoothTests.lean
See the complete license at the root of this same repository, LICENSE.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/
open MeasureTheory Set Filter Topology Real Metric
noncomputable section
namespace Tf086Main
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem strip (u : ℝ) (g : ℝ → ℝ)
    (hi : Integrable (fun v : Plane => g (Real.sqrt (u^2+‖v‖^2))) volume) :
    IntegrableOn (fun s => s * g s) (Ioi |u|) volume ∧
    (∫ v : Plane, g (Real.sqrt (u^2+‖v‖^2))) =
      2*Real.pi * (∫ s in Ioi |u|, s * g s) := by
  let f := fun v : ℝ => Real.sqrt (u^2+v^2)
  let d := fun v : ℝ => v / f v
  have hp : ∀ v ∈ Ioi (0:ℝ), 0 < f v := by
    intro v hv
    have : 0 < v := hv
    unfold f
    positivity
  have hd : ∀ v ∈ Ioi (0:ℝ), HasDerivWithinAt f (d v) (Ioi 0) v := by
    intro v hv
    have hx : 0 < v := hv
    apply HasDerivAt.hasDerivWithinAt
    apply ((((hasDerivAt_id' v).pow 2).const_add (u^2)).sqrt (by change u^2+v^2 ≠ 0; positivity)).congr_deriv
    unfold d f
    norm_num
    ring
  have hf : InjOn f (Ioi (0:ℝ)) := by
    intro a ha b hb hab
    have hw := congrArg (fun r : ℝ => r^2) hab
    simp only [f, Real.sq_sqrt (by positivity : 0 ≤ u^2+a^2),
      Real.sq_sqrt (by positivity : 0 ≤ u^2+b^2)] at hw
    nlinarith [mem_Ioi.mp ha,mem_Ioi.mp hb]
  have he : f '' (Ioi (0:ℝ)) = Ioi |u| := by
    ext s
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact (Real.lt_sqrt (abs_nonneg _)).mpr
        (by nlinarith [sq_abs u,mem_Ioi.mp hv])
    · intro hs
      have hh := mem_Ioi.mp hs
      have hn : 0 < s^2-u^2 := by nlinarith [sq_abs u,abs_nonneg u]
      refine ⟨Real.sqrt (s^2-u^2),Real.sqrt_pos.mpr hn, ?_⟩
      unfold f
      rw [Real.sq_sqrt hn.le, add_sub_cancel,Real.sqrt_sq (by linarith [abs_nonneg u])]
  have heq : (fun v => |d v| • (f v * g (f v))) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun v => v * g (f v)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv' : 0 < v := hv
    have hf' := hp v hv
    simp only [d,abs_of_pos (div_pos hv' hf'),smul_eq_mul]
    field_simp
  have hm := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hd hf (fun s => s*g s)
  have ha := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hf (fun s => s*g s)
  rw [he] at hm ha
  have hv : volume.real (ball (0 : Plane) 1) = Real.pi := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_two,
       ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal Real.pi_pos.le]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have hr := integral_fun_norm_addHaar (volume : Measure Plane) (fun v => g (f v))
  change Integrable (fun v : Plane => g (f ‖v‖)) volume at hi
  rw [integrable_fun_norm_addHaar volume (f := fun v => g (f v)),hdim] at hi
  rw [hdim,hv] at hr
  simp only [show (2:ℕ)-1=1 by decide,pow_one,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat] at hi hr
  refine ⟨hm.mpr ((integrable_congr heq).mpr hi),?_⟩
  rw [ha,integral_congr_ae heq]
  rw [mul_assoc]
  exact hr
end Tf086Main



