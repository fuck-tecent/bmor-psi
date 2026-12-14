import Conjectures.Tfc.Tf028.CriticalLogSphericalMoments
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Polynomial

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.

section

/-!
# Finite Chebyshev averages of the actual probability surface measure

F045 / TF028, original Section 5, literal log-series equation (5.1).
The true spherical moments give a polynomial integration identity. Native
Chebyshev polynomial identities then give its exact rising-factorial
coefficients. There is no supplied sphere law or series/curvature premise.
The analytic log-series and angular-curvature identification are separate.
-/

noncomputable section
open MeasureTheory Set Filter Polynomial InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.CriticalLog
open NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def angularPolynomialMean (N : ℕ) (e : Space N) (P : ℝ[X]) : ℝ :=
  (AlphaZero.sphereCoefficient N)⁻¹ *
    ∫ theta : UnitSphere N, P.eval (inner ℝ e theta.1) ∂angularMeasure N

theorem angularPolynomialMean_row_integrable {N : ℕ}
    (e : Space N) (P : ℝ[X]) :
    Integrable (fun theta : UnitSphere N => P.eval (inner ℝ e theta.1))
      (angularMeasure N) := by
  have hc : Continuous (fun theta : UnitSphere N => P.eval (inner ℝ e theta.1)) :=
    P.continuous.comp (continuous_const.inner continuous_subtype_val)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem angularPolynomialMean_add {N : ℕ} (e : Space N) (P Q : ℝ[X]) :
    angularPolynomialMean N e (P + Q) =
      angularPolynomialMean N e P + angularPolynomialMean N e Q := by
  unfold angularPolynomialMean
  simp_rw [Polynomial.eval_add]
  rw [integral_add (angularPolynomialMean_row_integrable e P)
    (angularPolynomialMean_row_integrable e Q), mul_add]

private theorem angularPolynomialMean_sub {N : ℕ} (e : Space N) (P Q : ℝ[X]) :
    angularPolynomialMean N e (P - Q) =
      angularPolynomialMean N e P - angularPolynomialMean N e Q := by
  unfold angularPolynomialMean
  simp_rw [Polynomial.eval_sub]
  rw [integral_sub (angularPolynomialMean_row_integrable e P)
    (angularPolynomialMean_row_integrable e Q), mul_sub]

private theorem angularPolynomialMean_C_mul {N : ℕ}
    (e : Space N) (a : ℝ) (P : ℝ[X]) :
    angularPolynomialMean N e (C a * P) = a * angularPolynomialMean N e P := by
  unfold angularPolynomialMean
  simp_rw [Polynomial.eval_C_mul]
  rw [integral_const_mul]
  ring

private theorem angularPolynomialMean_zero {N : ℕ} (e : Space N) :
    angularPolynomialMean N e 0 = 0 := by
  simp only [angularPolynomialMean, Polynomial.eval_zero, integral_zero, mul_zero]

private theorem angularPolynomialMean_one {N : ℕ} (hN : 1 ≤ N) (e : Space N) :
    angularPolynomialMean N e 1 = 1 := by
  simpa only [angularPolynomialMean, angularMoment, Polynomial.eval_one, pow_zero] using
    angularMoment_zero hN e

private theorem angularPolynomialMean_monomial {N : ℕ}
    (e : Space N) (n : ℕ) (a : ℝ) :
    angularPolynomialMean N e (monomial n a) = a * angularMoment N e n := by
  unfold angularPolynomialMean angularMoment
  simp_rw [Polynomial.eval_monomial]
  rw [integral_const_mul]
  ring

private theorem angularMoment_shift {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (n : ℕ) :
    ((n : ℝ) + 1) * angularMoment N e n =
      ((N : ℝ) + (n : ℝ)) * angularMoment N e (n + 2) := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' n
  · subst n
    have hidx : 2 * k + 2 = 2 * (k + 1) := by omega
    rw [hidx]
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using
      (angularMoment_even_recurrence hN he k).symm
  · subst n
    have hidx : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by omega
    rw [hidx]
    simp only [angularMoment_odd_zero, mul_zero]

theorem angularPolynomialMean_sphere_identity {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (P : ℝ[X]) :
    angularPolynomialMean N e ((1 - X ^ 2) * P.derivative) =
      ((N : ℝ) - 1) * angularPolynomialMean N e (X * P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    rw [Polynomial.derivative_add, mul_add, mul_add,
      angularPolynomialMean_add, angularPolynomialMean_add, hP, hQ]
    ring
  | monomial n a =>
    cases n with
    | zero =>
      have hm : angularMoment N e 1 = 0 := by
        simpa only [Nat.mul_zero, Nat.zero_add] using angularMoment_odd_zero e 0
      simp only [Polynomial.derivative_monomial, Nat.cast_zero, mul_zero, map_zero,
        angularPolynomialMean_zero, Polynomial.X_mul_monomial,
        angularPolynomialMean_monomial, hm, mul_zero]
    | succ n =>
      have hpoly : (1 - X ^ 2) * monomial n (a * ((n : ℝ) + 1)) =
          monomial n (a * ((n : ℝ) + 1)) -
            monomial (n + 2) (a * ((n : ℝ) + 1)) := by
        simp only [sub_mul, one_mul, pow_two, mul_assoc, Polynomial.X_mul_monomial]
      rw [Polynomial.derivative_monomial_succ]
      rw [hpoly, angularPolynomialMean_sub, Polynomial.X_mul_monomial,
        angularPolynomialMean_monomial, angularPolynomialMean_monomial,
        angularPolynomialMean_monomial]
      linear_combination a * angularMoment_shift hN he n

private theorem angularPolynomialMean_chebyshev_recurrence {N : ℕ}
    (hN : 1 ≤ N) {e : Space N} (he : ‖e‖ = 1) (n : ℕ) :
    ((N : ℝ) + (n : ℝ)) *
        angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ ((n : ℤ) + 2)) =
      ((n : ℝ) + 2 - (N : ℝ)) *
        angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ (n : ℤ)) := by
  have hd := angularPolynomialMean_sphere_identity hN he
    (Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1))
  rw [Polynomial.Chebyshev.one_sub_X_sq_mul_derivative_T_eq_poly_in_T (R := ℝ)] at hd
  have hco : ((n : ℤ) : ℝ[X]) + 1 = C ((n : ℝ) + 1) := by
    simp only [map_add, Polynomial.C_eq_natCast, Polynomial.C_1, Int.cast_natCast]
  rw [hco, angularPolynomialMean_C_mul, angularPolynomialMean_sub] at hd
  have hr : angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ ((n : ℤ) + 2)) =
      2 * angularPolynomialMean N e (X * Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1)) -
        angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ (n : ℤ)) := by
    rw [Polynomial.Chebyshev.T_add_two]
    have htwo : (2 : ℝ[X]) = C (2 : ℝ) := (Polynomial.C_ofNat 2).symm
    have hpoly : 2 * X * Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1) =
        C (2 : ℝ) * (X * Polynomial.Chebyshev.T ℝ ((n : ℤ) + 1)) := by
      rw [← htwo, mul_assoc]
    rw [hpoly, angularPolynomialMean_sub, angularPolynomialMean_C_mul]
  linear_combination ((N : ℝ) + (n : ℝ)) * hr - 2 * hd

theorem angularPolynomialMean_chebyshev_even {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (k : ℕ) :
    angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ (2 * (k : ℤ))) =
      (ascPochhammer ℝ k).eval (1 - (N : ℝ) / 2) /
        (ascPochhammer ℝ k).eval ((N : ℝ) / 2) := by
  have hNr : 0 < (N : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  induction k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, Polynomial.Chebyshev.T_zero,
      angularPolynomialMean_one hN e, ascPochhammer_zero, Polynomial.eval_one, div_one]
  | succ k ih =>
    have hD : 0 < (ascPochhammer ℝ k).eval ((N : ℝ) / 2) :=
      ascPochhammer_pos k ((N : ℝ) / 2) (by positivity)
    have hden : 0 < (N : ℝ) + 2 * (k : ℝ) := by positivity
    have hfactor : 0 < (N : ℝ) / 2 + (k : ℝ) := by positivity
    have hrec := angularPolynomialMean_chebyshev_recurrence hN he (2 * k)
    have hi0 : ((2 * k : ℕ) : ℤ) = 2 * (k : ℤ) := by
      push_cast
      rfl
    have hi2 : ((2 * k : ℕ) : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [hi2, hi0, ih] at hrec
    simp only [Nat.cast_mul, Nat.cast_ofNat] at hrec
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    apply (mul_left_cancel₀ hden.ne')
    calc
      ((N : ℝ) + 2 * (k : ℝ)) *
          angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ (2 * ((k + 1 : ℕ) : ℤ))) =
          (2 * (k : ℝ) + 2 - (N : ℝ)) *
            ((ascPochhammer ℝ k).eval (1 - (N : ℝ) / 2) /
              (ascPochhammer ℝ k).eval ((N : ℝ) / 2)) := hrec
      _ = ((N : ℝ) + 2 * (k : ℝ)) *
          (((ascPochhammer ℝ k).eval (1 - (N : ℝ) / 2) *
            (1 - (N : ℝ) / 2 + (k : ℝ))) /
            ((ascPochhammer ℝ k).eval ((N : ℝ) / 2) *
              ((N : ℝ) / 2 + (k : ℝ)))) := by
        field_simp [hD.ne', hfactor.ne'] <;> ring

theorem angularPolynomialMean_chebyshev_odd {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) (k : ℕ) :
    angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ (2 * (k : ℤ) + 1)) = 0 := by
  have hNr : 0 < (N : ℝ) := by
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  induction k with
  | zero =>
    rw [show 2 * ((0 : ℕ) : ℤ) + 1 = 1 by norm_num, Polynomial.Chebyshev.T_one]
    have hX : (X : ℝ[X]) = monomial 1 (1 : ℝ) := rfl
    rw [hX, angularPolynomialMean_monomial]
    simpa only [Nat.mul_zero, Nat.zero_add, one_mul] using angularMoment_odd_zero e 0
  | succ k ih =>
    have hden : 0 < (N : ℝ) + (2 * (k : ℝ) + 1) := by positivity
    have hrec := angularPolynomialMean_chebyshev_recurrence hN he (2 * k + 1)
    have hi0 : ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 := by
      push_cast
      rfl
    have hi2 : ((2 * k + 1 : ℕ) : ℤ) + 2 = 2 * ((k + 1 : ℕ) : ℤ) + 1 := by
      push_cast
      ring
    rw [hi2, hi0, ih, mul_zero] at hrec
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hrec
    exact (mul_eq_zero.mp hrec).resolve_left hden.ne'

end TfcTf000.CriticalLog
end
end


section

/-!
# The actual separated-radius angular logarithmic series

F045 / TF028, original Section 5 equation (5.1). Actual surface rows are
identified with the real part of the unit-disk log series. A uniform
geometric bound pays the integral/series interchange. The true finite
Chebyshev averages give the original fixed-N rising-factorial coefficient.
No coordinate-distribution, analytic-extension or angular-series oracle
is used. Singular diagonal/curvature and classification are separate.
-/

noncomputable section
open MeasureTheory Set Filter Polynomial InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace TfcTf000.CriticalLog
open NewtonRepresentation

local instance (N : ℕ) : (lebesgue N).IsAddHaarMeasure := by
  unfold lebesgue
  infer_instance

local instance (N : ℕ) : IsFiniteMeasure (angularMeasure N) := by
  unfold angularMeasure
  infer_instance

def angularLogCoefficient (N : ℕ) (n : ℕ) : ℝ :=
  (ascPochhammer ℝ n).eval (1 - (N : ℝ) / 2) /
    (ascPochhammer ℝ n).eval ((N : ℝ) / 2)

private theorem sphere_inner_bounds {N : ℕ} {e : Space N} (he : ‖e‖ = 1)
    (theta : UnitSphere N) : -1 ≤ inner ℝ e theta.1 ∧ inner ℝ e theta.1 ≤ 1 := by
  have ht : ‖theta.1‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
  have h := norm_inner_le_norm (𝕜 := ℝ) e theta.1
  rw [he, ht, mul_one, Real.norm_eq_abs] at h
  exact abs_le.mp h

private theorem chebyshev_eval_norm_le_one {u : ℝ} (hu : -1 ≤ u) (hu1 : u ≤ 1)
    (n : ℤ) : ‖(Polynomial.Chebyshev.T ℝ n).eval u‖ ≤ 1 := by
  rw [← Real.cos_arccos hu hu1, Polynomial.Chebyshev.T_real_cos, Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private theorem angular_log_row_hasSum {N : ℕ} {e : Space N} (he : ‖e‖ = 1)
    {v : ℝ} (hv : 0 < v) (hv1 : v < 1) (theta : UnitSphere N) :
    HasSum (fun n : ℕ => v ^ n / (n : ℝ) *
      (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (inner ℝ e theta.1))
      (-Real.log ‖e - v • theta.1‖) := by
  let u : ℝ := inner ℝ e theta.1
  let phi : ℝ := Real.arccos u
  let w : ℂ := Complex.exp ((phi : ℂ) * Complex.I)
  have hu : -1 ≤ u ∧ u ≤ 1 := sphere_inner_bounds he theta
  have hphi : Real.cos phi = u := Real.cos_arccos hu.1 hu.2
  have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I phi
  have hwre : w.re = Real.cos phi := Complex.exp_ofReal_mul_I_re phi
  have hwim : w.im = Real.sin phi := Complex.exp_ofReal_mul_I_im phi
  have hspatial : ‖e - v • theta.1‖ ^ 2 = 1 - 2 * v * u + v ^ 2 := by
    have ht : ‖theta.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using theta.2
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hv, he, ht]
    dsimp only [u]
    ring
  have hcomplex : ‖1 - (v : ℂ) * w‖ ^ 2 = 1 - 2 * v * u + v ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, zero_add, hwre, hwim, hphi]
    have htrig := Real.sin_sq_add_cos_sq phi
    rw [hphi] at htrig
    linear_combination v ^ 2 * htrig
  have hnorm : ‖e - v • theta.1‖ = ‖1 - (v : ℂ) * w‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hspatial.trans hcomplex.symm)
  have hpow (n : ℕ) : (w ^ n).re =
      (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval u := by
    change (Complex.exp ((phi : ℂ) * Complex.I) ^ n).re = _
    rw [← Complex.exp_nat_mul]
    have hcast : (n : ℂ) * ((phi : ℂ) * Complex.I) =
        (((n : ℝ) * phi : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hcast, Complex.exp_ofReal_mul_I_re]
    have hT : (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval u =
        Real.cos ((n : ℝ) * phi) := by
      rw [← hphi, Polynomial.Chebyshev.T_real_cos]
      simp only [Int.cast_natCast]
    exact hT.symm
  have hterm (n : ℕ) : ((((v : ℂ) * w) ^ n / (n : ℂ))).re =
      v ^ n / (n : ℝ) * (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval u := by
    rw [mul_pow, Complex.div_natCast]
    change (((v : ℂ) ^ n * w ^ n).re / (n : ℝ)) = _
    rw [← Complex.ofReal_pow, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hpow]
    ring
  have hvw : ‖(v : ℂ) * w‖ < 1 := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv, hw,
      mul_one] using hv1
  have hc := Complex.hasSum_taylorSeries_neg_log hvw
  have hr := Complex.hasSum_re hc
  rw [Complex.neg_re, Complex.log_re, ← hnorm] at hr
  exact hr.congr_fun (fun n => (hterm n).symm)

private def angularLogTaylorTerm {N : ℕ} (e : Space N) (v : ℝ)
    (n : ℕ) (theta : UnitSphere N) : ℝ :=
  v ^ n / (n : ℝ) *
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (inner ℝ e theta.1)

private theorem angular_log_taylor_term_integrable {N : ℕ}
    (e : Space N) (v : ℝ) (n : ℕ) :
    Integrable (angularLogTaylorTerm e v n) (angularMeasure N) := by
  change Integrable (fun theta : UnitSphere N => v ^ n / (n : ℝ) *
    (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (inner ℝ e theta.1)) (angularMeasure N)
  exact (angularPolynomialMean_row_integrable e (Polynomial.Chebyshev.T ℝ (n : ℤ))).const_mul _

private theorem angular_log_taylor_term_norm_le {N : ℕ} {e : Space N}
    (he : ‖e‖ = 1) {v : ℝ} (hv : 0 < v) (n : ℕ) (theta : UnitSphere N) :
    ‖angularLogTaylorTerm e v n theta‖ ≤ v ^ n := by
  by_cases hn : n = 0
  · subst n
    norm_num [angularLogTaylorTerm]
  · have hnr : 1 ≤ (n : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
    have hcoeff : 0 ≤ v ^ n / (n : ℝ) := by positivity
    have ht := sphere_inner_bounds he theta
    have hT := chebyshev_eval_norm_le_one ht.1 ht.2 (n : ℤ)
    change ‖v ^ n / (n : ℝ) *
      (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (inner ℝ e theta.1)‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg hcoeff]
    calc
      v ^ n / (n : ℝ) * ‖(Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (inner ℝ e theta.1)‖ ≤
          v ^ n / (n : ℝ) * 1 := mul_le_mul_of_nonneg_left hT hcoeff
      _ = v ^ n / (n : ℝ) := mul_one _
      _ ≤ v ^ n := div_le_self (pow_nonneg hv.le n) hnr

private theorem angular_log_taylor_norm_summable {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    Summable (fun n : ℕ =>
      ∫ theta : UnitSphere N, ‖angularLogTaylorTerm e v n theta‖ ∂angularMeasure N) := by
  have hgeom : Summable (fun n : ℕ => v ^ n) :=
    summable_geometric_of_lt_one (r := v) hv.le hv1
  have hsumBound : Summable (fun n : ℕ => AlphaZero.sphereCoefficient N * v ^ n) :=
    hgeom.mul_left (AlphaZero.sphereCoefficient N)
  apply Summable.of_nonneg_of_le
    (fun n => integral_nonneg fun theta => norm_nonneg _) _ hsumBound
  intro n
  calc
    (∫ theta : UnitSphere N, ‖angularLogTaylorTerm e v n theta‖ ∂angularMeasure N) ≤
        ∫ _theta : UnitSphere N, v ^ n ∂angularMeasure N :=
      integral_mono (angular_log_taylor_term_integrable e v n).norm
        (integrable_const _) (fun theta => angular_log_taylor_term_norm_le he hv n theta)
    _ = AlphaZero.sphereCoefficient N * v ^ n := by
      rw [integral_const, smul_eq_mul, AlphaZero.angularMeasure_mass_allN hN]

private theorem angular_log_taylor_integral_hasSum {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    HasSum (fun n : ℕ =>
      ∫ theta : UnitSphere N, angularLogTaylorTerm e v n theta ∂angularMeasure N)
      (-(∫ theta : UnitSphere N, Real.log ‖e - v • theta.1‖ ∂angularMeasure N)) := by
  have hsum : HasSum
      (fun n : ℕ => ∫ theta : UnitSphere N, angularLogTaylorTerm e v n theta ∂angularMeasure N)
      (∫ theta : UnitSphere N, (∑' n : ℕ, angularLogTaylorTerm e v n theta) ∂angularMeasure N) :=
    hasSum_integral_of_summable_integral_norm
      (F := angularLogTaylorTerm e v) (μ := angularMeasure N)
      (angular_log_taylor_term_integrable e v) (angular_log_taylor_norm_summable hN he hv hv1)
  have hpoint : (fun theta : UnitSphere N => ∑' n : ℕ, angularLogTaylorTerm e v n theta)
      =ᵐ[angularMeasure N] fun theta : UnitSphere N => -Real.log ‖e - v • theta.1‖ := by
    apply Eventually.of_forall
    intro theta
    change (∑' n : ℕ, v ^ n / (n : ℝ) *
      (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (inner ℝ e theta.1)) = _
    exact (angular_log_row_hasSum he hv hv1 theta).tsum_eq
  have htarget : (∫ theta : UnitSphere N,
      (∑' n : ℕ, angularLogTaylorTerm e v n theta) ∂angularMeasure N) =
      -(∫ theta : UnitSphere N, Real.log ‖e - v • theta.1‖ ∂angularMeasure N) := by
    rw [integral_congr_ae hpoint, integral_neg]
  exact htarget ▸ hsum

private theorem angular_log_taylor_mean {N : ℕ} (e : Space N) (v : ℝ)
    (n : ℕ) :
    (AlphaZero.sphereCoefficient N)⁻¹ *
      (∫ theta : UnitSphere N, angularLogTaylorTerm e v n theta ∂angularMeasure N) =
      v ^ n / (n : ℝ) * angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ (n : ℤ)) := by
  unfold angularLogTaylorTerm angularPolynomialMean
  rw [integral_const_mul]
  exact mul_left_comm _ _ _

theorem angularLogShell_unit_hasSum {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    HasSum (fun n : ℕ => v ^ n / (n : ℝ) *
      angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ (n : ℤ)))
      (-angularLogShell N e 1 v) := by
  have hnormalized : HasSum
      (fun n : ℕ => (AlphaZero.sphereCoefficient N)⁻¹ *
        (∫ theta : UnitSphere N, angularLogTaylorTerm e v n theta ∂angularMeasure N))
      ((AlphaZero.sphereCoefficient N)⁻¹ *
        (-(∫ theta : UnitSphere N, Real.log ‖e - v • theta.1‖ ∂angularMeasure N))) :=
    (angular_log_taylor_integral_hasSum hN he hv hv1).mul_left (AlphaZero.sphereCoefficient N)⁻¹
  have hresult : HasSum (fun n : ℕ => v ^ n / (n : ℝ) *
      angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ (n : ℤ)))
      ((AlphaZero.sphereCoefficient N)⁻¹ *
        (-(∫ theta : UnitSphere N, Real.log ‖e - v • theta.1‖ ∂angularMeasure N))) :=
    hnormalized.congr_fun (fun n => (angular_log_taylor_mean e v n).symm)
  have hvalue : (AlphaZero.sphereCoefficient N)⁻¹ *
      (-(∫ theta : UnitSphere N, Real.log ‖e - v • theta.1‖ ∂angularMeasure N)) =
      -angularLogShell N e 1 v := by
    unfold angularLogShell
    simp only [one_smul, mul_neg]
  exact hvalue ▸ hresult

theorem angularLogShell_unit_even_hasSum {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {v : ℝ} (hv : 0 < v) (hv1 : v < 1) :
    HasSum (fun n : ℕ => angularLogCoefficient N n * (v ^ 2) ^ n / (n : ℝ))
      (-2 * angularLogShell N e 1 v) := by
  let F : ℕ → ℝ := fun n => v ^ n / (n : ℝ) *
    angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ (n : ℤ))
  have hfull : HasSum F (-angularLogShell N e 1 v) :=
    angularLogShell_unit_hasSum hN he hv hv1
  have heven : Summable (fun n : ℕ => F (2 * n)) :=
    hfull.summable.comp_injective (fun a b hab => by omega)
  have hodd : HasSum (fun n : ℕ => F (2 * n + 1)) 0 := by
    have hpoint (n : ℕ) : F (2 * n + 1) = 0 := by
      dsimp only [F]
      have hidx : ((2 * n + 1 : ℕ) : ℤ) = 2 * (n : ℤ) + 1 := by
        push_cast
        rfl
      rw [hidx, angularPolynomialMean_chebyshev_odd hN he, mul_zero]
    exact (hasSum_zero : HasSum (fun _n : ℕ => (0 : ℝ)) 0).congr_fun hpoint
  have hmerged := heven.hasSum.even_add_odd hodd
  have hvalue : (∑' n : ℕ, F (2 * n)) = -angularLogShell N e 1 v := by
    simpa only [add_zero] using hmerged.unique hfull
  have hscaled := heven.hasSum.mul_left (2 : ℝ)
  have hpoint (n : ℕ) : angularLogCoefficient N n * (v ^ 2) ^ n / (n : ℝ) =
      2 * F (2 * n) := by
    have hidx : ((2 * n : ℕ) : ℤ) = 2 * (n : ℤ) := by
      push_cast
      rfl
    have hmean : angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)) =
        angularLogCoefficient N n := by
      change angularPolynomialMean N e (Polynomial.Chebyshev.T ℝ ((2 * n : ℕ) : ℤ)) =
        (ascPochhammer ℝ n).eval (1 - (N : ℝ) / 2) /
          (ascPochhammer ℝ n).eval ((N : ℝ) / 2)
      rw [hidx]
      exact angularPolynomialMean_chebyshev_even hN he n
    dsimp only [F]
    rw [hmean, pow_mul]
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    by_cases hn : n = 0
    · subst n
      simp only [Nat.cast_zero, mul_zero, div_zero, zero_mul]
    · have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      field_simp [hnr] <;> ring
  have hresult := hscaled.congr_fun hpoint
  rw [hvalue] at hresult
  simpa only [mul_neg, neg_mul] using hresult

theorem angularLogCost_series {N : ℕ} (hN : 1 ≤ N)
    {e : Space N} (he : ‖e‖ = 1) {x y : ℝ} (hxy : y < x) :
    angularLogCost N e x y = (x + y) / 2 -
      (-(x - y) / 2 + (1 / 2 : ℝ) *
        ∑' n : ℕ, angularLogCoefficient N n *
          (Real.exp (-2 * (x - y))) ^ n / (n : ℝ)) := by
  let v : ℝ := Real.exp (y - x)
  have hv : 0 < v := Real.exp_pos _
  have hv1 : v < 1 := Real.exp_lt_one_iff.mpr (sub_neg.mpr hxy)
  have hsecond : Real.exp x * v = Real.exp y := by
    dsimp only [v]
    rw [← Real.exp_add]
    congr 1
    ring
  have hscale := angularLogShell_scale hN he (by norm_num : (0 : ℝ) < 1) hv
    (ne_of_gt hv1) (Real.exp_pos x)
  rw [mul_one, hsecond, Real.log_exp] at hscale
  have hvpow : v ^ 2 = Real.exp (-2 * (x - y)) := by
    dsimp only [v]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have hsum := (angularLogShell_unit_even_hasSum hN he hv hv1).tsum_eq
  rw [hvpow] at hsum
  unfold angularLogCost
  rw [hscale]
  linear_combination (1 / 2 : ℝ) * hsum

theorem angularLogShell_two_dimensions {e : Space 2} (he : ‖e‖ = 1)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hrs : r ≠ s) :
    angularLogShell 2 e r s = Real.log (max r s) := by
  have hunit {v : ℝ} (hv : 0 < v) (hv1 : v < 1) : angularLogShell 2 e 1 v = 0 := by
    have hsum := (angularLogShell_unit_even_hasSum (by norm_num : 1 ≤ (2 : ℕ)) he hv hv1).tsum_eq
    have hzero (n : ℕ) : angularLogCoefficient 2 n * (v ^ 2) ^ n / (n : ℝ) = 0 := by
      cases n with
      | zero => simp only [Nat.cast_zero, div_zero]
      | succ n =>
        have hc : angularLogCoefficient 2 (n + 1) = 0 := by
          unfold angularLogCoefficient
          rw [show 1 - ((2 : ℕ) : ℝ) / 2 = 0 by norm_num,
            ascPochhammer_ne_zero_eval_zero ℝ (by omega : n + 1 ≠ 0)]
          exact zero_div _
        rw [hc, zero_mul, zero_div]
    rw [tsum_congr hzero, tsum_zero] at hsum
    linarith only [hsum]
  have hordered (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b < a) :
      angularLogShell 2 e a b = Real.log a := by
    have hv : 0 < b / a := div_pos hb ha
    have hv1 : b / a < 1 := (div_lt_one ha).mpr hba
    have hscale := angularLogShell_scale (by norm_num : 1 ≤ (2 : ℕ)) he
      (by norm_num : (0 : ℝ) < 1) hv (ne_of_gt hv1) ha
    have hsecond : a * (b / a) = b := by field_simp [ha.ne']
    rw [mul_one, hsecond, hunit hv hv1, add_zero] at hscale
    exact hscale
  by_cases hsr : s < r
  · rw [hordered r s hr hs hsr, max_eq_left hsr.le]
  · have hrs' : r < s := by
      rcases lt_or_eq_of_le (le_of_not_gt hsr) with hlt | heq
      · exact hlt
      · exact (hrs heq).elim
    rw [angularLogShell_symm he, hordered s r hs hr hrs', max_eq_right hrs'.le]

end TfcTf000.CriticalLog
end
end
