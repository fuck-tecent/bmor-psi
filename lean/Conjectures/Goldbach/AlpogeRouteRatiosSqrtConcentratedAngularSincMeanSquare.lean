import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel

open Set Filter MeasureTheory Complex
open scoped ComplexConjugate

/-!
# A finite-band mean square with triangular weight

We use the elementary Fejér integral from the Goldbach project's
`AlpogeRouteRatiosSqrtConcentratedMellinKernel.lean` (b564aee400f1).
The first lemma adapts its private `triangle_sinc` calculation. The rest
uses Fubini on the product of the angular and two spatial measures.
-/

namespace AngularMeanSquare
open ConcentratedKernel84
noncomputable section

private def weight (θ : ℝ) : ℂ := ((1 - |θ| : ℝ) : ℂ)
private def phase (θ x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * θ * x : ℝ) : ℂ) * I)

private lemma triangle_sinc (r : ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1,
      weight θ * Complex.exp (2 * (r : ℂ) * I * (θ : ℂ))) =
      (Real.sinc r : ℂ) ^ 2 := by
  unfold weight
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  by_cases hr : r = 0
  · subst r
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      Real.sinc_zero, Complex.ofReal_one, one_pow]
    rw [intervalIntegral.integral_ofReal, triangle_integral, Complex.ofReal_one]
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [fejer_integral _ (by exact mul_ne_zero (mul_ne_zero two_ne_zero hr') I_ne_zero)]
  rw [← neg_mul, ← Complex.two_cos, Complex.cos_two_mul_eq_one_sub,
      Real.sinc_of_ne_zero hr, Complex.ofReal_div, Complex.ofReal_sin]
  rw [mul_pow (2 * (r : ℂ)) I, Complex.I_sq]
  field_simp
  ring

private lemma mean_phase (x : ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1, weight θ * phase θ x) =
      ((Real.sinc (Real.pi * x) ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← triangle_sinc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  unfold phase
  push_cast
  ring_nf

private def joint (f : ℝ → ℂ) (θ : ℝ) (p : ℝ × ℝ) : ℂ :=
  weight θ * (f p.1 * conj (f p.2)) * phase θ (p.1 - p.2)

private lemma joint_integrable {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (Function.uncurry (joint f))
      ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume : Measure (ℝ × ℝ))) := by
  have hw : IntegrableOn weight (Icc (-1 : ℝ) 1) :=
    (show Continuous weight by unfold weight; fun_prop).integrableOn_Icc
  have hc : Integrable (fun x => conj (f x)) := by
    apply hf.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)
    exact Eventually.of_forall fun x => by simp
  have hb := hw.mul_prod (hf.mul_prod hc)
  have hm : Measurable (fun p : ℝ × ℝ × ℝ => phase p.1 (p.2.1 - p.2.2)) := by
    unfold phase
    fun_prop
  rw [Measure.volume_eq_prod ℝ ℝ]
  apply hb.norm.mono' (hb.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  exact Eventually.of_forall fun p => by
    change ‖weight p.1 * (f p.2.1 * conj (f p.2.2)) * phase p.1 (p.2.1 - p.2.2)‖ ≤
      ‖weight p.1 * (f p.2.1 * conj (f p.2.2))‖
    rw [norm_mul, phase, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma inner_space (f : ℝ → ℂ) (θ : ℝ) :
    (∫ p : ℝ × ℝ, joint f θ p) =
      (((1 - |θ|) * ‖∫ x, f x * phase θ x‖ ^ 2 : ℝ) : ℂ) := by
  let g := fun x => f x * phase θ x
  have h (p : ℝ × ℝ) : joint f θ p = weight θ * (g p.1 * conj (g p.2)) := by
    have hp : phase θ (p.1 - p.2) = phase θ p.1 * conj (phase θ p.2) := by
      unfold phase
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring_nf
    unfold joint g
    rw [hp, map_mul]
    ring
  simp_rw [h]
  rw [integral_const_mul, Measure.volume_eq_prod ℝ ℝ,
    integral_prod_mul g (fun x => conj (g x)), integral_conj, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rfl

private lemma inner_angle (f : ℝ → ℂ) (p : ℝ × ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1, joint f θ p) =
      f p.1 * star (f p.2) * ((Real.sinc (Real.pi * (p.1 - p.2)) ^ 2 : ℝ) : ℂ) := by
  rw [← mean_phase, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  simp only [joint, Complex.star_def]
  ring
end
end AngularMeanSquare

open AngularMeanSquare

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedAngularSincMeanSquare : (by
  classical
  exact
    let transform := fun (f : ℝ → ℂ) (θ : ℝ) =>
      ∫ x : ℝ, f x*Complex.exp (((2*Real.pi*θ*x : ℝ) : ℂ)*Complex.I)
    ∀ (f : ℝ → ℂ), MeasureTheory.Integrable f →
      (∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1-|θ|)*‖transform f θ‖^2) =
        (∫ p : ℝ × ℝ, f p.1*star (f p.2)*
          ((Real.sinc (Real.pi*(p.1-p.2))^2 : ℝ) : ℂ)).re) := by
  intro transform f hf
  have h := integral_integral_swap (f := joint f) (joint_integrable hf)
  simp_rw [inner_space, inner_angle] at h
  rw [integral_complex_ofReal] at h
  exact congrArg Complex.re h
