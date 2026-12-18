import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.QuadraticSquareCompose
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDampedFresnel.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory
open scoped SchwartzMap FourierTransform

noncomputable def quadraticGaussianDamping (ε x : ℝ) : ℂ :=
  Complex.exp (-((Real.pi * ε : ℝ) : ℂ) * (x : ℂ) ^ 2)

 theorem quadraticGaussianDamping_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (quadraticGaussianDamping ε) :=
  integrable_cexp_neg_mul_sq (by simpa using mul_pos Real.pi_pos hε)

 theorem quadratic_gaussian_phase_identity (ε a t x : ℝ) :
    quadraticGaussianDamping ε x * realAdditivePhase (-(t * (a * x ^ 2))) =
      Complex.exp (-((Real.pi : ℂ) * ((ε : ℂ) + 2 * Complex.I * (a * t : ℝ))) *
        (x : ℂ) ^ 2) := by
  unfold quadraticGaussianDamping realAdditivePhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

 theorem quadratic_damped_fresnel_integrable (ρ : 𝓢(ℝ, ℂ))
    {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ => quadraticGaussianDamping ε p.1 *
      realAdditivePhase (-(p.2 * (a * p.1 ^ 2))) * ρ p.2) := by
  have hi : Integrable (fun p : ℝ × ℝ => ‖quadraticGaussianDamping ε p.1‖ * ‖ρ p.2‖)
      (volume.prod volume) :=
    (quadraticGaussianDamping_integrable hε).norm.mul_prod ρ.integrable.norm
  apply hi.mono'
  · apply Continuous.aestronglyMeasurable
    unfold quadraticGaussianDamping realAdditivePhase
    fun_prop
  · filter_upwards with p
    simp only [norm_mul, norm_realAdditivePhase, mul_one]
    rfl

 theorem quadratic_damped_fresnel (ρ : 𝓢(ℝ, ℂ)) {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    (∫ x : ℝ, quadraticGaussianDamping ε x * 𝓕 ρ (a * x ^ 2)) =
      ∫ t : ℝ, ((1 : ℂ) / ((ε : ℂ) + 2 * Complex.I * (a * t : ℝ))) ^ (1 / 2 : ℂ) * ρ t := by
  have hprod := quadratic_damped_fresnel_integrable ρ hε a
  calc
    _ = ∫ x : ℝ, ∫ t : ℝ, quadraticGaussianDamping ε x *
        realAdditivePhase (-(t * (a * x ^ 2))) * ρ t := by
      apply integral_congr_ae
      filter_upwards with x
      rw [quadratic_fourier_phase_integral, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      ring
    _ = ∫ t : ℝ, ∫ x : ℝ, quadraticGaussianDamping ε x *
        realAdditivePhase (-(t * (a * x ^ 2))) * ρ t := integral_integral_swap hprod
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with t
      simp_rw [quadratic_gaussian_phase_identity]
      rw [integral_mul_const]
      have hp : 0 < (((Real.pi : ℂ) * ((ε : ℂ) + 2 * Complex.I * (a * t : ℝ)))).re := by
        simpa using mul_pos Real.pi_pos hε
      rw [integral_gaussian_complex hp]
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      have he : (Real.pi : ℂ) /
          ((Real.pi : ℂ) * ((ε : ℂ) + 2 * Complex.I * (a * t : ℝ))) =
          1 / ((ε : ℂ) + 2 * Complex.I * (a * t : ℝ)) := by
        rw [div_mul_eq_div_div, div_self hpi]
      rw [he]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticDampingLimit.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Filter
open scoped SchwartzMap FourierTransform Topology

 theorem quadraticGaussianDamping_norm_le {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    ‖quadraticGaussianDamping ε x‖ ≤ 1 := by
  rw [quadraticGaussianDamping, Complex.norm_exp]
  have he : -((Real.pi * ε : ℝ) : ℂ) * (x : ℂ) ^ 2 =
      ((-(Real.pi * ε * x ^ 2) : ℝ) : ℂ) := by push_cast; ring
  rw [he, Complex.ofReal_re, Real.exp_le_one_iff]
  exact neg_nonpos.mpr (by positivity)

 theorem quadraticGaussianDamping_limit (x : ℝ) :
    Tendsto (fun n : ℕ => quadraticGaussianDamping (1 / ((n : ℝ) + 1)) x)
      atTop (𝓝 1) := by
  have hreal : Continuous (fun ε : ℝ => Real.pi * ε) :=
    continuous_const.mul continuous_id
  have hcast : Continuous (fun ε : ℝ => ((Real.pi * ε : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp hreal
  have harg : Continuous (fun ε : ℝ => -((Real.pi * ε : ℝ) : ℂ) * (x : ℂ) ^ 2) :=
    (hcast.neg).mul continuous_const
  have hc : Continuous (fun ε : ℝ => quadraticGaussianDamping ε x) := by
    change Continuous (fun ε : ℝ =>
      Complex.exp (-((Real.pi * ε : ℝ) : ℂ) * (x : ℂ) ^ 2))
    exact Complex.continuous_exp.comp harg
  have ht := hc.continuousAt.tendsto.comp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hzero : quadraticGaussianDamping 0 x = (1 : ℂ) := by
    unfold quadraticGaussianDamping
    rw [mul_zero, Complex.ofReal_zero, neg_zero, zero_mul, Complex.exp_zero]
  rw [hzero] at ht
  exact ht

 theorem quadratic_damped_fourier_integral_limit (ρ : 𝓢(ℝ, ℂ))
    (a : ℝ) (ha : 1 ≤ |a|) :
    Tendsto (fun n : ℕ => ∫ x : ℝ,
      quadraticGaussianDamping (1 / ((n : ℝ) + 1)) x * 𝓕 ρ (a * x ^ 2))
      atTop (𝓝 (∫ x : ℝ, 𝓕 ρ (a * x ^ 2))) := by
  apply tendsto_integral_of_dominated_convergence (fun x : ℝ => ‖𝓕 ρ (a * x ^ 2)‖)
  · intro n
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · unfold quadraticGaussianDamping
      fun_prop
    · exact (𝓕 ρ : 𝓢(ℝ, ℂ)).continuous.comp (by fun_prop)
  · exact (quadraticFourierSquare ρ a ha).integrable.norm
  · intro n
    filter_upwards with x
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (quadraticGaussianDamping_norm_le (by positivity) x) (norm_nonneg _)).trans_eq (one_mul _)
  · filter_upwards with x
    simpa only [one_mul] using (quadraticGaussianDamping_limit x).mul_const (𝓕 ρ (a * x ^ 2))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFresnelCoefficient.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open MeasureTheory Filter
open scoped Topology

noncomputable def quadraticFresnelCoefficient (ε a t : ℝ) : ℂ :=
  ((1 : ℂ) / ((ε : ℂ) + 2 * Complex.I * (a * t : ℝ))) ^ (1 / 2 : ℂ)

 theorem quadraticFresnelCoefficient_norm_le (ε : ℝ) {a t : ℝ}
    (ha : 1 ≤ |a|) (ht : 1 / 2 ≤ t) : ‖quadraticFresnelCoefficient ε a t‖ ≤ 1 := by
  let z : ℂ := (ε : ℂ) + 2 * Complex.I * (a * t : ℝ)
  have ht₀ : 0 ≤ t := by linarith
  have him : z.im = 2 * a * t := by simp [z]; ring
  have hn : 1 ≤ ‖z‖ := by
    have hh := Complex.abs_im_le_norm z
    rw [him, abs_mul, abs_mul, abs_of_nonneg ht₀] at hh
    norm_num at hh
    nlinarith
  have hi : ‖(1 : ℂ) / z‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact (div_le_one (by linarith : 0 < ‖z‖)).mpr hn
  change ‖((1 : ℂ) / z) ^ (1 / 2 : ℂ)‖ ≤ 1
  have he : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [he, Complex.norm_cpow_real]
  exact Real.rpow_le_one (norm_nonneg _) hi (by norm_num)

 theorem quadraticFresnelCoefficient_continuousAt_zero {a t : ℝ} (hat : a * t ≠ 0) :
    ContinuousAt (fun ε : ℝ => quadraticFresnelCoefficient ε a t) 0 := by
  let z : ℂ := 2 * Complex.I * (a * t : ℝ)
  have hz : z ≠ 0 := by
    dsimp [z]
    exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hat)
  have him : z.im = 2 * a * t := by simp [z]; ring
  have hi : z⁻¹ ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    right
    rw [Complex.inv_im]
    apply div_ne_zero
    · rw [him]
      exact neg_ne_zero.mpr (by
        simpa only [mul_assoc] using (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hat))
    · exact (Complex.normSq_pos.mpr hz).ne'
  have hc : ContinuousAt (fun ε : ℝ => (ε : ℂ) + z) 0 := by fun_prop
  have hc' : ContinuousAt (fun ε : ℝ => ((ε : ℂ) + z)⁻¹) 0 :=
    hc.inv₀ (by simpa using hz)
  have ht : Tendsto (fun ε : ℝ => ((ε : ℂ) + z)⁻¹) (𝓝 0) (𝓝 z⁻¹) := by
    simpa using hc'.tendsto
  have hp := (continuousAt_cpow_const (b := (1 / 2 : ℂ)) hi).tendsto.comp ht
  simpa only [ContinuousAt, Function.comp_def, quadraticFresnelCoefficient, one_div, z, Complex.ofReal_zero, zero_add] using hp

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Quadratic/QuadraticFresnelPhase.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

 theorem quadratic_half_negative_imaginary {r : ℝ} (hr : 0 < r) :
    (-(r : ℂ) * Complex.I) ^ (1 / 2 : ℂ) =
      (Real.sqrt (r / 2) : ℂ) * (1 - Complex.I) := by
  have hn : ‖-(r : ℂ) * Complex.I‖ = r := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.norm_I, mul_one]
  have hi : (-(r : ℂ) * Complex.I).im < 0 := by simpa using neg_neg_of_pos hr
  rw [one_div (2 : ℂ)]
  apply Complex.ext
  · rw [Complex.cpow_inv_two_re, hn]
    simp
  · rw [Complex.cpow_inv_two_im_eq_neg_sqrt hi, hn]
    simp

 theorem quadratic_half_positive_imaginary {r : ℝ} (hr : 0 < r) :
    ((r : ℂ) * Complex.I) ^ (1 / 2 : ℂ) =
      (Real.sqrt (r / 2) : ℂ) * (1 + Complex.I) := by
  have hn : ‖(r : ℂ) * Complex.I‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
      Complex.norm_I, mul_one]
  have hi : 0 ≤ ((r : ℂ) * Complex.I).im := by simpa using hr.le
  rw [one_div (2 : ℂ)]
  apply Complex.ext
  · rw [Complex.cpow_inv_two_re, hn]
    simp
  · rw [Complex.cpow_inv_two_im_eq_sqrt hi, hn]
    simp

end Ostmann

end OAI

end
