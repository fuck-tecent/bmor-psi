import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel

open Set Filter MeasureTheory Complex
open scoped ComplexConjugate

/-!
# Discrete triangular mean square

The angle calculation adapts `triangle_sinc` and `mean_phase` from
`AlpogeRouteRatiosSqrtConcentratedAngularSincMeanSquare.lean` (ddce13183556),
using the Fejér integral in `AlpogeRouteRatiosSqrtConcentratedMellinKernel.lean`
(b564aee400f1). Absolute summability gives a product majorant on ℕ × ℕ,
so we can integrate the entire double series directly.
-/

namespace DiscreteAngularMean
open ConcentratedKernel84
noncomputable section

private def weight (θ : ℝ) : ℂ := ((1 - |θ| : ℝ) : ℂ)
private def phase (N : ℕ) (θ x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * θ * x / (N : ℝ) : ℝ) : ℂ) * I)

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

private lemma mean_phase (N : ℕ) (x : ℝ) :
    (∫ θ : ℝ in Icc (-1 : ℝ) 1, weight θ * phase N θ x) =
      ((Real.sinc (Real.pi * x / N) ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_pow, ← triangle_sinc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro θ _
  unfold phase
  push_cast
  ring_nf

private def term (N : ℕ) (a : ℕ → ℂ) (p : ℕ × ℕ) (θ : ℝ) : ℂ :=
  a p.1 * conj (a p.2) * (weight θ * phase N θ ((p.1 : ℝ) - p.2))

private lemma exchange (N : ℕ) (a : ℕ → ℂ) (ha : Summable fun n => ‖a n‖) :
    (∑' p : ℕ × ℕ, ∫ θ in Icc (-1 : ℝ) 1, term N a p θ) =
      ∫ θ in Icc (-1 : ℝ) 1, ∑' p : ℕ × ℕ, term N a p θ := by
  apply integral_tsum_of_summable_integral_norm
  · intro p
    exact (show Continuous (term N a p) by unfold term weight phase; fun_prop).integrableOn_Icc
  · refine ((ha.mul_norm ha).mul_right (∫ θ in Icc (-1 : ℝ) 1, ‖weight θ‖)).congr ?_
    intro p
    simp only [term, norm_mul, Complex.norm_conj, phase, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [integral_const_mul]

private lemma series (N : ℕ) (a : ℕ → ℂ) (ha : Summable fun n => ‖a n‖) (θ : ℝ) :
    (∑' p : ℕ × ℕ, term N a p θ) =
      (((1 - |θ|) * ‖∑' n : ℕ, a n * phase N θ n‖ ^ 2 : ℝ) : ℂ) := by
  let g := fun n : ℕ => a n * phase N θ n
  have hg : Summable (fun n => ‖g n‖) :=
    ha.congr fun n => by simp only [g, phase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hc : Summable (fun n => ‖conj (g n)‖) := by
    simpa only [Complex.norm_conj] using hg
  have h (p : ℕ × ℕ) : term N a p θ = weight θ * (g p.1 * conj (g p.2)) := by
    have hp : phase N θ ((p.1 : ℝ) - p.2) =
        phase N θ p.1 * conj (phase N θ p.2) := by
      unfold phase
      rw [← Complex.exp_conj, ← Complex.exp_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring_nf
    unfold term g
    rw [hp, map_mul]
    ring
  simp_rw [h]
  rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm hg hc,
    ← Complex.conj_tsum, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
  rfl

private lemma integrate_term (N : ℕ) (a : ℕ → ℂ) (p : ℕ × ℕ) :
    (∫ θ in Icc (-1 : ℝ) 1, term N a p θ) =
      a p.1 * star (a p.2) *
        ((Real.sinc (Real.pi * ((p.1 : ℝ) - p.2) / N) ^ 2 : ℝ) : ℂ) := by
  unfold term
  rw [integral_const_mul, mean_phase, Complex.star_def]

end
end DiscreteAngularMean

open DiscreteAngularMean

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedDiscreteAngularMeanSquare : (by
  classical
  exact
    let measure := fun (N : ℕ) (a : ℕ → ℂ) (θ : ℝ) =>
      ∑' n : ℕ, a n*Complex.exp (((2*Real.pi*θ*(n : ℝ)/(N : ℝ) : ℝ) : ℂ)*Complex.I)
    ∀ (N : ℕ), 0 < N → ∀ a : ℕ → ℂ, Summable (fun n => ‖a n‖) →
      (∫ θ : ℝ in Set.Icc (-1 : ℝ) 1, (1-|θ|)*‖measure N a θ‖^2) =
        (∑' p : ℕ × ℕ, a p.1*star (a p.2)*
           (((Real.sinc (Real.pi*((p.1 : ℝ)-(p.2 : ℝ))/(N : ℝ)))^2 : ℝ) : ℂ)).re) := by
  intro measure N _ a ha
  have h := (exchange N a ha).symm
  simp_rw [series N a ha, integrate_term] at h
  rw [integral_complex_ofReal] at h
  exact congrArg Complex.re h
