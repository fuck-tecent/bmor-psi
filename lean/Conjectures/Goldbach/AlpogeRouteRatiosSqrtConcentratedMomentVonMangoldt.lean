import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin.Transform
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel

/-!
Contour shift and Mellin inversion for the full-window concentrated moment.
Reuses the GRH log-derivative bounds from `AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv`,
the vertical contour shift from `AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin.Transform`,
and the Laplace-Gamma transform and strip bound from `AlpogeRouteRatiosSqrtConcentratedMellinKernel`.
-/

namespace ConcentratedMomentVM

open Complex Real Set Filter MeasureTheory Metric ArithmeticFunction
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.GrhLogDeriv
open Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion.KernelEnvelope
  (integrable_exp_neg_mul_abs)
open ShiftedLogMellin (vertical_line_shift)
open scoped BigOperators Topology Classical

noncomputable section

/-! ### Section 1: Rate, analytic Mellin kernel, and evaluation of `K` -/

private def rate (θ : ℝ) : ℂ :=
  (84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * I

private lemma rate_re (θ : ℝ) : (rate θ).re = 84 := by
  simp [rate]

private lemma rate_re_pos (θ : ℝ) : 0 < (rate θ).re := by
  rw [rate_re]
  norm_num

private lemma rate_ne_zero (θ : ℝ) : rate θ ≠ 0 :=
  Complex.ne_zero_of_re_pos (rate_re_pos θ)

private lemma eightyFour_le_norm_rate (θ : ℝ) : (84 : ℝ) ≤ ‖rate θ‖ := by
  have h := Complex.re_le_norm (rate θ)
  rwa [rate_re] at h

private lemma abs_arg_rate_lt (θ : ℝ) : |(rate θ).arg| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (rate_re_pos θ))

private def decayRate (θ : ℝ) : ℝ :=
  (Real.pi / 2 - |(rate θ).arg|) / 2

private lemma decayRate_pos (θ : ℝ) : 0 < decayRate θ := by
  dsimp [decayRate]
  linarith [abs_arg_rate_lt θ]

private def kern (N j : ℕ) (θ : ℝ) (s : ℂ) : ℂ :=
  (N : ℂ) ^ (s - 1 / 2) * (rate θ) ^ (-(s + 1 / 2 + (j : ℂ))) *
    Complex.Gamma (s + 1 / 2 + (j : ℂ))

private def KInt (N j : ℕ) (η θ y : ℝ) : ℂ :=
  ∫ u : ℝ,
    let x := Real.exp u / (N : ℝ)
    ((x ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) * Complex.exp (-rate θ * (x : ℂ)) *
      Complex.exp (((y * u : ℝ) : ℂ) * I)

private lemma scaled_KInt_eq_kern {N : ℕ} (hN : 2 ≤ N) (j : ℕ) {η : ℝ} (hη : 0 < η)
    (θ y : ℝ) :
    (((N : ℝ) ^ η : ℝ) : ℂ) * KInt N j η θ y =
      kern N j θ (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0.ne'
  let p : ℝ := 1 + η + (j : ℝ)
  let s : ℂ := ((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I
  let z : ℂ := s + 1 / 2 + (j : ℂ)
  have hz_eq : z = (p : ℂ) + (y : ℂ) * I := by
    dsimp [z, s, p]
    push_cast
    ring
  have hz_re : 0 < z.re := by
    rw [hz_eq]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
      neg_zero, add_zero, p]
    positivity
  let phi : ℝ → ℝ := fun u => Real.exp u / (N : ℝ)
  have hphi_pos (u : ℝ) : 0 < phi u := div_pos (Real.exp_pos u) hN0
  have hderiv : ∀ u ∈ (univ : Set ℝ), HasDerivWithinAt phi (phi u) univ u := by
    intro u _
    exact ((Real.hasDerivAt_exp u).div_const (N : ℝ)).hasDerivWithinAt
  have hinj : (univ : Set ℝ).InjOn phi := by
    intro u _ v _ huv
    dsimp [phi] at huv
    exact Real.exp_injective ((div_left_inj₀ hN0.ne').mp huv)
  have himg : phi '' univ = Ioi (0 : ℝ) := by
    ext x
    constructor
    · rintro ⟨u, -, rfl⟩
      exact hphi_pos u
    · intro hx
      refine ⟨Real.log ((N : ℝ) * x), mem_univ _, ?_⟩
      dsimp [phi]
      rw [Real.exp_log (mul_pos hN0 hx)]
      field_simp [hN0.ne']
  have hsub : ConcentratedKernel84.transform z (rate θ) =
      ∫ u : ℝ, |phi u| • ConcentratedKernel84.kernel z (rate θ) (phi u) := by
    unfold ConcentratedKernel84.transform
    rw [← himg, integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ hderiv hinj,
      Measure.restrict_univ]
  have hK : KInt N j η θ y = (N : ℂ) ^ ((y : ℂ) * I) * ConcentratedKernel84.transform z (rate θ) := by
    rw [hsub, ← integral_const_mul]
    unfold KInt
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    have hx : 0 < phi u := hphi_pos u
    have hxC : (phi u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    rw [abs_of_pos hx, Complex.real_smul]
    unfold ConcentratedKernel84.kernel
    have hpow1 : (phi u : ℂ) * (phi u : ℂ) ^ (z - 1) = (phi u : ℂ) ^ z := by
      nth_rw 1 [← Complex.cpow_one (phi u : ℂ)]
      rw [← Complex.cpow_add _ _ hxC]
      congr 1
      ring
    have hpow2 : (phi u : ℂ) ^ z = ((phi u ^ p : ℝ) : ℂ) * (phi u : ℂ) ^ ((y : ℂ) * I) := by
      rw [hz_eq, Complex.cpow_add _ _ hxC, Complex.ofReal_cpow hx.le]
    have hlog : Real.log (N : ℝ) + Real.log (phi u) = u := by
      dsimp [phi]
      rw [Real.log_div (Real.exp_pos u).ne' hN0.ne', Real.log_exp]
      ring
    have hexp_mul : (N : ℂ) ^ ((y : ℂ) * I) * (phi u : ℂ) ^ ((y : ℂ) * I) =
        Complex.exp (((y * u : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero hNC, Complex.cpow_def_of_ne_zero hxC, ← Complex.exp_add,
        show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast,
        ← Complex.ofReal_log hN0.le, ← Complex.ofReal_log hx.le]
      congr 1
      have hlogC : (Real.log (N : ℝ) : ℂ) + (Real.log (phi u) : ℂ) = (u : ℂ) := by
        exact_mod_cast hlog
      calc
        (Real.log (N : ℝ) : ℂ) * ((y : ℂ) * I) + (Real.log (phi u) : ℂ) * ((y : ℂ) * I)
            = ((Real.log (N : ℝ) : ℂ) + (Real.log (phi u) : ℂ)) * ((y : ℂ) * I) := by ring
        _ = (u : ℂ) * ((y : ℂ) * I) := by rw [hlogC]
        _ = ((y * u : ℝ) : ℂ) * I := by push_cast; ring
    dsimp only [phi] at hpow1 hpow2 hexp_mul ⊢
    calc
      ((Real.exp u / (N : ℝ)) ^ p : ℝ) * Complex.exp (-rate θ * ((Real.exp u / (N : ℝ) : ℝ) : ℂ)) *
          Complex.exp (((y * u : ℝ) : ℂ) * I)
          = ((Real.exp u / (N : ℝ)) ^ p : ℝ) *
              Complex.exp (-rate θ * ((Real.exp u / (N : ℝ) : ℝ) : ℂ)) *
              ((N : ℂ) ^ ((y : ℂ) * I) * ((Real.exp u / (N : ℝ) : ℝ) : ℂ) ^ ((y : ℂ) * I)) := by
            rw [hexp_mul]
      _ = (N : ℂ) ^ ((y : ℂ) * I) *
            ((((Real.exp u / (N : ℝ)) ^ p : ℝ) *
              ((Real.exp u / (N : ℝ) : ℝ) : ℂ) ^ ((y : ℂ) * I)) *
              Complex.exp (-rate θ * ((Real.exp u / (N : ℝ) : ℝ) : ℂ))) := by ring
      _ = (N : ℂ) ^ ((y : ℂ) * I) *
            (((Real.exp u / (N : ℝ) : ℝ) : ℂ) ^ z *
              Complex.exp (-rate θ * ((Real.exp u / (N : ℝ) : ℝ) : ℂ))) := by rw [← hpow2]
      _ = (N : ℂ) ^ ((y : ℂ) * I) *
            (((Real.exp u / (N : ℝ) : ℝ) : ℂ) *
              (((Real.exp u / (N : ℝ) : ℝ) : ℂ) ^ (z - 1) *
                Complex.exp (-rate θ * ((Real.exp u / (N : ℝ) : ℝ) : ℂ)))) := by
            rw [← hpow1]; ring
  rw [hK, ConcentratedKernel84.transform_eq hz_re (rate_re_pos θ)]
  have hNpow : (((N : ℝ) ^ η : ℝ) : ℂ) * (N : ℂ) ^ ((y : ℂ) * I) = (N : ℂ) ^ (s - 1 / 2) := by
    rw [Complex.ofReal_cpow hN0.le, Complex.ofReal_natCast, ← Complex.cpow_add _ _ hNC]
    congr 1
    dsimp [s]
    push_cast
    ring
  unfold kern
  calc
    (((N : ℝ) ^ η : ℝ) : ℂ) * ((N : ℂ) ^ ((y : ℂ) * I) * ((rate θ) ^ (-z) * Complex.Gamma z))
        = ((((N : ℝ) ^ η : ℝ) : ℂ) * (N : ℂ) ^ ((y : ℂ) * I)) *
            ((rate θ) ^ (-z) * Complex.Gamma z) := by ring
    _ = (N : ℂ) ^ (s - 1 / 2) * (rate θ) ^ (-z) * Complex.Gamma z := by rw [hNpow]; ring

/-! ### Section 2: Strip bounds and regularity of the analytic kernel -/

private lemma gamma_add_nat (w : ℂ) (hw : 0 < w.re) (j : ℕ) :
    Complex.Gamma (w + (j : ℂ)) =
      Complex.Gamma w * ∏ k ∈ Finset.range j, (w + (k : ℂ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hne : w + (j : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hne, ih, Finset.prod_range_succ]
    ring

private lemma norm_gamma_add_nat_strip {w : ℂ} (hw0 : 1 ≤ w.re) (hw1 : w.re ≤ 2) (j : ℕ) :
    ‖Complex.Gamma (w + (j : ℂ))‖ ≤
      3 * (2 + (j : ℝ)) ^ j * (1 + |w.im|) ^ (j + 2) * Real.exp (-(Real.pi / 2) * |w.im|) := by
  have hw_pos : 0 < w.re := by linarith
  rw [gamma_add_nat w hw_pos j, norm_mul, norm_prod]
  have hstrip := ConcentratedKernel84.SqrtKernelEstimate.gamma_strip w hw0 hw1
  have hsq1 : Real.sqrt (1 + |w.im| ^ 2) ≤ 1 + |w.im| := by
    calc
      Real.sqrt (1 + |w.im| ^ 2) ≤ Real.sqrt ((1 + |w.im|) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [abs_nonneg w.im])
      _ = 1 + |w.im| := Real.sqrt_sq (by positivity)
  have hsq2 : Real.sqrt (1 + 2 * Real.pi * |w.im|) ≤ 3 * (1 + |w.im|) := by
    calc
      Real.sqrt (1 + 2 * Real.pi * |w.im|) ≤ Real.sqrt ((3 * (1 + |w.im|)) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [Real.pi_lt_four, abs_nonneg w.im])
      _ = 3 * (1 + |w.im|) := Real.sqrt_sq (by positivity)
  have hg : ‖Complex.Gamma w‖ ≤
      3 * (1 + |w.im|) ^ 2 * Real.exp (-(Real.pi / 2) * |w.im|) := by
    calc
      ‖Complex.Gamma w‖
          ≤ (Real.sqrt (1 + |w.im| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |w.im|)) *
              Real.exp (-(Real.pi * |w.im|) / 2) := hstrip
      _ ≤ ((1 + |w.im|) * (3 * (1 + |w.im|))) * Real.exp (-(Real.pi * |w.im|) / 2) := by
            gcongr
      _ = 3 * (1 + |w.im|) ^ 2 * Real.exp (-(Real.pi / 2) * |w.im|) := by
            have he : -(Real.pi * |w.im|) / 2 = -(Real.pi / 2) * |w.im| := by ring
            rw [he]
            ring
  have hprod : (∏ k ∈ Finset.range j, ‖w + (k : ℂ)‖) ≤
      (2 + (j : ℝ)) ^ j * (1 + |w.im|) ^ j := by
    calc
      (∏ k ∈ Finset.range j, ‖w + (k : ℂ)‖)
          ≤ ∏ _k ∈ Finset.range j, ((2 + (j : ℝ)) * (1 + |w.im|)) := by
            refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => ?_
            have hkj : (k : ℝ) ≤ (j : ℝ) := by
              exact_mod_cast (Finset.mem_range.mp hk).le
            have htri := Complex.norm_le_abs_re_add_abs_im (w + (k : ℂ))
            have hre_nn : 0 ≤ w.re + (k : ℝ) := by positivity
            simp only [Complex.add_re, Complex.add_im, Complex.natCast_re,
              Complex.natCast_im, add_zero, abs_of_nonneg hre_nn] at htri
            nlinarith [abs_nonneg w.im, Nat.cast_nonneg (α := ℝ) j]
      _ = ((2 + (j : ℝ)) * (1 + |w.im|)) ^ j := by simp
      _ = (2 + (j : ℝ)) ^ j * (1 + |w.im|) ^ j := mul_pow _ _ _
  calc
    ‖Complex.Gamma w‖ * (∏ k ∈ Finset.range j, ‖w + (k : ℂ)‖)
        ≤ (3 * (1 + |w.im|) ^ 2 * Real.exp (-(Real.pi / 2) * |w.im|)) *
            ((2 + (j : ℝ)) ^ j * (1 + |w.im|) ^ j) := by gcongr
    _ = 3 * (2 + (j : ℝ)) ^ j * ((1 + |w.im|) ^ j * (1 + |w.im|) ^ 2) *
          Real.exp (-(Real.pi / 2) * |w.im|) := by ring
    _ = 3 * (2 + (j : ℝ)) ^ j * (1 + |w.im|) ^ (j + 2) *
          Real.exp (-(Real.pi / 2) * |w.im|) := by rw [pow_add]

private lemma norm_rate_neg_cpow_le (θ : ℝ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖(rate θ) ^ (-z)‖ ≤ Real.exp (|(rate θ).arg| * |z.im|) := by
  have hne := rate_ne_zero θ
  have hn1 : (1 : ℝ) ≤ ‖rate θ‖ := by linarith [eightyFour_le_norm_rate θ]
  rw [Complex.norm_cpow_of_ne_zero hne, Complex.neg_re, Complex.neg_im, mul_neg, Real.exp_neg,
    div_inv_eq_mul]
  have hp : ‖rate θ‖ ^ (-z.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hz)
  have he : Real.exp ((rate θ).arg * z.im) ≤ Real.exp (|(rate θ).arg| * |z.im|) := by
    apply Real.exp_le_exp.mpr
    calc
      (rate θ).arg * z.im ≤ |(rate θ).arg * z.im| := le_abs_self _
      _ = |(rate θ).arg| * |z.im| := abs_mul _ _
  exact (mul_le_mul hp he (Real.exp_pos _).le (by positivity)).trans_eq (one_mul _)

private lemma poly_absorb_exp {δ : ℝ} (hδ : 0 < δ) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (1 + u) ^ m * Real.exp (-2 * δ * u) ≤
      ((m.factorial : ℝ) * Real.exp δ / δ ^ m) * Real.exp (-δ * u) := by
  have hfac : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hdm : (0 : ℝ) < δ ^ m := pow_pos hδ m
  have ht : 0 ≤ δ * (1 + u) := by positivity
  have hpow := Real.pow_div_factorial_le_exp (δ * (1 + u)) ht m
  rw [mul_pow, div_le_iff₀ hfac, show δ * (1 + u) = δ + δ * u by ring, Real.exp_add] at hpow
  have hle : (1 + u) ^ m ≤ ((m.factorial : ℝ) * Real.exp δ / δ ^ m) * Real.exp (δ * u) := by
    rw [mul_comm (δ ^ m)] at hpow
    calc
      (1 + u) ^ m = ((1 + u) ^ m * δ ^ m) / δ ^ m := by field_simp [hdm.ne']
      _ ≤ (Real.exp δ * Real.exp (δ * u) * (m.factorial : ℝ)) / δ ^ m :=
            div_le_div_of_nonneg_right hpow hdm.le
      _ = ((m.factorial : ℝ) * Real.exp δ / δ ^ m) * Real.exp (δ * u) := by ring
  calc
    (1 + u) ^ m * Real.exp (-2 * δ * u)
        ≤ (((m.factorial : ℝ) * Real.exp δ / δ ^ m) * Real.exp (δ * u)) *
            Real.exp (-2 * δ * u) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = ((m.factorial : ℝ) * Real.exp δ / δ ^ m) * (Real.exp (δ * u) * Real.exp (-2 * δ * u)) := by
          ring
    _ = ((m.factorial : ℝ) * Real.exp δ / δ ^ m) * Real.exp (-δ * u) := by
          rw [← Real.exp_add]
          congr 2
          ring

private lemma norm_rate_gamma_le (j : ℕ) (θ : ℝ) {s : ℂ}
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 3 / 2) :
    ‖(rate θ) ^ (-(s + 1 / 2 + (j : ℂ))) * Complex.Gamma (s + 1 / 2 + (j : ℂ))‖ ≤
      3 * (2 + (j : ℝ)) ^ j * (1 + |s.im|) ^ (j + 2) * Real.exp (-2 * decayRate θ * |s.im|) := by
  have hw0 : 1 ≤ (s + 1 / 2).re := by simp; linarith
  have hw1 : (s + 1 / 2).re ≤ 2 := by simp; linarith
  have hwim : (s + 1 / 2).im = s.im := by simp
  have hzim : (s + 1 / 2 + (j : ℂ)).im = s.im := by simp
  have hzre : 0 ≤ (s + 1 / 2 + (j : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re, one_div, Complex.inv_re, Complex.re_ofNat,
      Complex.normSq_ofNat]
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  rw [norm_mul]
  have h1 := norm_rate_neg_cpow_le θ hzre
  rw [hzim] at h1
  have h2 := norm_gamma_add_nat_strip hw0 hw1 j
  rw [hwim] at h2
  calc
    ‖(rate θ) ^ (-(s + 1 / 2 + (j : ℂ)))‖ * ‖Complex.Gamma (s + 1 / 2 + (j : ℂ))‖
        ≤ Real.exp (|(rate θ).arg| * |s.im|) *
            (3 * (2 + (j : ℝ)) ^ j * (1 + |s.im|) ^ (j + 2) *
              Real.exp (-(Real.pi / 2) * |s.im|)) := by gcongr
    _ = 3 * (2 + (j : ℝ)) ^ j * (1 + |s.im|) ^ (j + 2) *
          (Real.exp (|(rate θ).arg| * |s.im|) * Real.exp (-(Real.pi / 2) * |s.im|)) := by ring
    _ = 3 * (2 + (j : ℝ)) ^ j * (1 + |s.im|) ^ (j + 2) *
          Real.exp (-2 * decayRate θ * |s.im|) := by
          rw [← Real.exp_add]
          congr 2
          dsimp [decayRate]
          ring

private def rateGammaConst (j : ℕ) (θ : ℝ) : ℝ :=
  3 * (2 + (j : ℝ)) ^ j * (((j + 2).factorial : ℝ) * Real.exp (decayRate θ) / (decayRate θ) ^ (j + 2))

private lemma rateGammaConst_nonneg (j : ℕ) (θ : ℝ) : 0 ≤ rateGammaConst j θ := by
  have hδ := decayRate_pos θ
  dsimp [rateGammaConst]
  positivity

private lemma norm_rate_gamma_exp_le (j : ℕ) (θ : ℝ) {s : ℂ}
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 3 / 2) :
    ‖(rate θ) ^ (-(s + 1 / 2 + (j : ℂ))) * Complex.Gamma (s + 1 / 2 + (j : ℂ))‖ ≤
      rateGammaConst j θ * Real.exp (-decayRate θ * |s.im|) := by
  have h1 := norm_rate_gamma_le j θ hs0 hs1
  have h2 := poly_absorb_exp (decayRate_pos θ) (j + 2) (abs_nonneg s.im)
  calc
    ‖(rate θ) ^ (-(s + 1 / 2 + (j : ℂ))) * Complex.Gamma (s + 1 / 2 + (j : ℂ))‖
        ≤ 3 * (2 + (j : ℝ)) ^ j * ((1 + |s.im|) ^ (j + 2) *
            Real.exp (-2 * decayRate θ * |s.im|)) := by
          simpa [mul_assoc] using h1
    _ ≤ 3 * (2 + (j : ℝ)) ^ j *
          ((((j + 2).factorial : ℝ) * Real.exp (decayRate θ) / (decayRate θ) ^ (j + 2)) *
            Real.exp (-decayRate θ * |s.im|)) := by
          gcongr
    _ = rateGammaConst j θ * Real.exp (-decayRate θ * |s.im|) := by
          dsimp [rateGammaConst]
          ring

private lemma norm_kern_exp_le {N : ℕ} (hN : 2 ≤ N) (j : ℕ) (θ : ℝ) {s : ℂ}
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 3 / 2) :
    ‖kern N j θ s‖ ≤ ((N : ℝ) * rateGammaConst j θ) * Real.exp (-decayRate θ * |s.im|) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : ‖(N : ℂ) ^ (s - 1 / 2)‖ ≤ (N : ℝ) := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    have hre : (s - 1 / 2).re ≤ 1 := by simp; linarith
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hre
  have hrg := norm_rate_gamma_exp_le j θ hs0 hs1
  unfold kern
  rw [mul_assoc, norm_mul]
  calc
    ‖(N : ℂ) ^ (s - 1 / 2)‖ *
        ‖(rate θ) ^ (-(s + 1 / 2 + (j : ℂ))) * Complex.Gamma (s + 1 / 2 + (j : ℂ))‖
        ≤ (N : ℝ) * (rateGammaConst j θ * Real.exp (-decayRate θ * |s.im|)) := by gcongr
    _ = ((N : ℝ) * rateGammaConst j θ) * Real.exp (-decayRate θ * |s.im|) := by ring

private def kernLogConst (N j : ℕ) (θ : ℝ) : ℝ :=
  (N : ℝ) * (3 * (2 + (j : ℝ)) ^ j *
    (((j + 3).factorial : ℝ) * Real.exp (decayRate θ) / (decayRate θ) ^ (j + 3)))

private lemma norm_one_add_mul_kern_le {N : ℕ} (hN : 2 ≤ N) (j : ℕ) (θ : ℝ) {s : ℂ}
    (hs0 : 1 / 2 ≤ s.re) (hs1 : s.re ≤ 3 / 2) :
    (1 + |s.im|) * ‖kern N j θ s‖ ≤ kernLogConst N j θ * Real.exp (-decayRate θ * |s.im|) := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : ‖(N : ℂ) ^ (s - 1 / 2)‖ ≤ (N : ℝ) := by
    rw [show (N : ℂ) = ((N : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hN0]
    have hre : (s - 1 / 2).re ≤ 1 := by simp; linarith
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hN1 hre
  have hrg := norm_rate_gamma_le j θ hs0 hs1
  have habs := poly_absorb_exp (decayRate_pos θ) (j + 3) (abs_nonneg s.im)
  unfold kern
  rw [mul_assoc, norm_mul]
  calc
    (1 + |s.im|) *
        (‖(N : ℂ) ^ (s - 1 / 2)‖ *
          ‖(rate θ) ^ (-(s + 1 / 2 + (j : ℂ))) * Complex.Gamma (s + 1 / 2 + (j : ℂ))‖)
        ≤ (1 + |s.im|) *
            ((N : ℝ) * (3 * (2 + (j : ℝ)) ^ j * (1 + |s.im|) ^ (j + 2) *
              Real.exp (-2 * decayRate θ * |s.im|))) := by gcongr
    _ = (N : ℝ) * (3 * (2 + (j : ℝ)) ^ j) *
          (((1 + |s.im|) ^ (j + 2) * (1 + |s.im|)) * Real.exp (-2 * decayRate θ * |s.im|)) := by
          ring
    _ = (N : ℝ) * (3 * (2 + (j : ℝ)) ^ j) *
          ((1 + |s.im|) ^ (j + 3) * Real.exp (-2 * decayRate θ * |s.im|)) := by
          rw [← pow_succ]
    _ ≤ (N : ℝ) * (3 * (2 + (j : ℝ)) ^ j) *
          ((((j + 3).factorial : ℝ) * Real.exp (decayRate θ) / (decayRate θ) ^ (j + 3)) *
            Real.exp (-decayRate θ * |s.im|)) := by gcongr
    _ = kernLogConst N j θ * Real.exp (-decayRate θ * |s.im|) := by
          dsimp [kernLogConst]
          ring

private lemma not_neg_nat_of_re_pos {z : ℂ} (hz : 0 < z.re) : ∀ m : ℕ, z ≠ -(m : ℂ) := by
  intro m hm
  have hre := congrArg Complex.re hm
  simp only [Complex.neg_re, Complex.natCast_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma kern_differentiableOn {N : ℕ} (hN : 2 ≤ N) (j : ℕ) (θ : ℝ) :
    DifferentiableOn ℂ (kern N j θ) {s : ℂ | 0 < s.re} := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0.ne'
  intro s hs
  change 0 < s.re at hs
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (N : ℂ) ^ (z - 1 / 2)) s :=
    (differentiableAt_id.sub_const _).const_cpow (Or.inl hNC)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => (rate θ) ^ (-(z + 1 / 2 + (j : ℂ)))) s :=
    (((differentiableAt_id.add_const _).add_const _).neg).const_cpow (Or.inl (rate_ne_zero θ))
  have hz_pos : 0 < (s + 1 / 2 + (j : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re, one_div, Complex.inv_re, Complex.re_ofNat,
      Complex.normSq_ofNat]
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have h3 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z + 1 / 2 + (j : ℂ))) s :=
    (Complex.differentiableAt_Gamma _ (not_neg_nat_of_re_pos hz_pos)).comp s
      ((differentiableAt_id.add_const _).add_const _)
  exact ((h1.mul h2).mul h3).differentiableWithinAt

private lemma kern_continuous_line {N : ℕ} (hN : 2 ≤ N) (j : ℕ) (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Continuous (fun y : ℝ => kern N j θ ((σ : ℂ) + (y : ℂ) * I)) :=
  (kern_differentiableOn hN j θ).continuousOn.comp_continuous (by fun_prop)
    (fun y => by change 0 < ((σ : ℂ) + (y : ℂ) * I).re; simp [hσ])

/-! ### Section 3: One-dimensional Mellin inversion of the exponential kernel -/

private lemma mellin_exp_neg_rate (θ : ℝ) {z : ℂ} (hz : 0 < z.re) :
    mellin (fun x : ℝ => Complex.exp (-rate θ * (x : ℂ))) z =
      (rate θ) ^ (-z) * Complex.Gamma z := by
  unfold mellin
  simp only [smul_eq_mul]
  exact ConcentratedKernel84.transform_eq hz (rate_re_pos θ)

private lemma mellinInv_rate_gamma {j : ℕ} {θ σ x : ℝ}
    (hσ0 : 1 / 2 ≤ σ) (hσ1 : σ ≤ 3 / 2) (hx : 0 < x) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ,
        (x : ℂ) ^ (-(((σ + 1 / 2 + (j : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) *
          ((rate θ) ^ (-(((σ + 1 / 2 + (j : ℝ) : ℝ) : ℂ) + (y : ℂ) * I)) *
            Complex.Gamma (((σ + 1 / 2 + (j : ℝ) : ℝ) : ℂ) + (y : ℂ) * I))) =
      Complex.exp (-rate θ * (x : ℂ)) := by
  let σ' : ℝ := σ + 1 / 2 + (j : ℝ)
  have hσ'_pos : 0 < σ' := by
    dsimp [σ']
    have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  let g : ℝ → ℂ := fun t => Complex.exp (-rate θ * (t : ℂ))
  have hmconv : MellinConvergent g (σ' : ℂ) := by
    unfold MellinConvergent g
    simp only [smul_eq_mul]
    exact ConcentratedKernel84.kernel_integrable (by simp [hσ'_pos]) (rate_re_pos θ)
  have hvert : VerticalIntegrable (mellin g) σ' := by
    change Integrable (fun y : ℝ => mellin g ((σ' : ℂ) + (y : ℂ) * I))
    have heq : (fun y : ℝ => mellin g ((σ' : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ =>
          (rate θ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) * Complex.Gamma ((σ' : ℂ) + (y : ℂ) * I) :=
      funext fun y => mellin_exp_neg_rate θ (by simp [hσ'_pos])
    rw [heq]
    have hcont : Continuous (fun y : ℝ =>
        (rate θ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) * Complex.Gamma ((σ' : ℂ) + (y : ℂ) * I)) := by
      have h1 : Continuous (fun y : ℝ => (rate θ) ^ (-((σ' : ℂ) + (y : ℂ) * I))) :=
        ((differentiable_id.const_cpow (Or.inl (rate_ne_zero θ))).continuous).comp (by fun_prop)
      have h2 : Continuous (fun y : ℝ => Complex.Gamma ((σ' : ℂ) + (y : ℂ) * I)) :=
        continuous_iff_continuousAt.mpr fun y =>
          (Complex.differentiableAt_Gamma _
            (not_neg_nat_of_re_pos (by simp [hσ'_pos]))).continuousAt.comp (by fun_prop)
      exact h1.mul h2
    refine ((integrable_exp_neg_mul_abs (decayRate_pos θ)).const_mul (rateGammaConst j θ)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards with y
    have hs : ((σ : ℂ) + (y : ℂ) * I) + 1 / 2 + (j : ℂ) = (σ' : ℂ) + (y : ℂ) * I := by
      dsimp [σ']
      push_cast
      ring
    have hb := norm_rate_gamma_exp_le j θ (s := (σ : ℂ) + (y : ℂ) * I)
      (by simp; linarith) (by simp; linarith)
    rw [hs] at hb
    simpa only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_add] using hb
  have hcont_g : ContinuousAt g x := by
    dsimp [g]
    fun_prop
  have hinv := mellinInv_mellin_eq σ' g hx hmconv hvert hcont_g
  unfold mellinInv at hinv
  simp only [Complex.real_smul, smul_eq_mul, g] at hinv
  rw [← hinv]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [mellin_exp_neg_rate θ (by simp [hσ'_pos])]

/-! ### Section 4: Unified Dirichlet-series inversion on `Re s > 1` -/

private lemma shifted_logDeriv_kern_inversion
    {q N j : ℕ} [NeZero q] (hN : 2 ≤ N)
    (χ : DirichletCharacter ℂ q) (θ σD σH : ℝ)
    (hσD : 1 < σD) (hσH0 : 1 / 2 ≤ σH) (hσH1 : σH ≤ 3 / 2) :
    let term : ℕ → ℂ := fun n =>
      if n = 0 then 0 else
        let x := (n : ℝ) / (N : ℝ)
        χ (n : ZMod q) *
          ((((vonMangoldt n) / Real.sqrt (n : ℝ)) * (n : ℝ) ^ (σH - σD) * x ^ (j + 1) : ℝ) : ℂ) *
          Complex.exp (-rate θ * (x : ℂ))
    Integrable (fun y : ℝ =>
      (deriv χ.LFunction ((σD : ℂ) + (y : ℂ) * I) / χ.LFunction ((σD : ℂ) + (y : ℂ) * I)) *
        kern N j θ ((σH : ℂ) + (y : ℂ) * I)) ∧
    Summable term ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ,
        (deriv χ.LFunction ((σD : ℂ) + (y : ℂ) * I) / χ.LFunction ((σD : ℂ) + (y : ℂ) * I)) *
          kern N j θ ((σH : ℂ) + (y : ℂ) * I)) =
      -(∑' n : ℕ, term n) := by
  intro term
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNC : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN0.ne'
  have hσH_pos : 0 < σH := by linarith
  let c : ℕ → ℂ := fun n => χ (n : ZMod q) * (vonMangoldt n : ℂ)
  have hc : LSeriesSummable c (σD : ℂ) :=
    nonprincipal_twist_vonMangoldt_summable χ (by simp [hσD])
  let G : ℕ → ℝ → ℂ := fun n y =>
    LSeries.term c ((σD : ℂ) + (y : ℂ) * I) n * kern N j θ ((σH : ℂ) + (y : ℂ) * I)
  have hGc (n : ℕ) : Continuous (G n) := by
    by_cases hn : n = 0
    · simp only [G, hn, LSeries.term_zero, zero_mul]
      exact continuous_const
    · have h1 : Continuous (fun y : ℝ => LSeries.term c ((σD : ℂ) + (y : ℂ) * I) n) := by
        simp only [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
        exact continuous_const.mul
          (((differentiable_id.const_cpow (Or.inl (by exact_mod_cast hn))).continuous).comp
            (by fun_prop))
      exact h1.mul (kern_continuous_line hN j θ hσH_pos)
  have hexp_int : Integrable (fun y : ℝ => Real.exp (-decayRate θ * |y|)) :=
    integrable_exp_neg_mul_abs (decayRate_pos θ)
  have hGn (n : ℕ) (y : ℝ) :
      ‖G n y‖ ≤
        (((N : ℝ) * rateGammaConst j θ) * ‖LSeries.term c (σD : ℂ) n‖) *
          Real.exp (-decayRate θ * |y|) := by
    dsimp [G]
    rw [norm_mul]
    have ht : ‖LSeries.term c ((σD : ℂ) + (y : ℂ) * I) n‖ = ‖LSeries.term c (σD : ℂ) n‖ := by
      rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
      simp
    have hk := norm_kern_exp_le hN j θ (s := (σH : ℂ) + (y : ℂ) * I)
      (by simp; linarith) (by simp; linarith)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
      zero_add] at hk
    rw [ht]
    calc
      ‖LSeries.term c (σD : ℂ) n‖ * ‖kern N j θ ((σH : ℂ) + (y : ℂ) * I)‖
          ≤ ‖LSeries.term c (σD : ℂ) n‖ *
              (((N : ℝ) * rateGammaConst j θ) * Real.exp (-decayRate θ * |y|)) :=
            mul_le_mul_of_nonneg_left hk (norm_nonneg _)
      _ = (((N : ℝ) * rateGammaConst j θ) * ‖LSeries.term c (σD : ℂ) n‖) *
            Real.exp (-decayRate θ * |y|) := by ring
  have hGi (n : ℕ) : Integrable (G n) :=
    (hexp_int.const_mul _).mono' (hGc n).aestronglyMeasurable (Eventually.of_forall (hGn n))
  have hsum_int : Summable (fun n : ℕ => ∫ y : ℝ, ‖G n y‖) := by
    set J0 : ℝ := ∫ y : ℝ, Real.exp (-decayRate θ * |y|)
    have hmaj : Summable (fun n : ℕ =>
        (((N : ℝ) * rateGammaConst j θ) * J0) * ‖LSeries.term c (σD : ℂ) n‖) :=
      hc.norm.mul_left _
    refine hmaj.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    have hle := integral_mono (hGi n).norm (hexp_int.const_mul _) (hGn n)
    rw [integral_const_mul] at hle
    dsimp only [J0]
    linarith
  have hterm_eq (n : ℕ) : ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ y : ℝ, G n y) = term n := by
    by_cases hn : n = 0
    · have hG0 : ∀ y, G n y = 0 := fun y => by simp [G, hn]
      simp_rw [hG0]
      simp [term, hn]
    · have hnR : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnR.ne'
      let x : ℝ := (n : ℝ) / (N : ℝ)
      have hx : 0 < x := div_pos hnR hN0
      let σ' : ℝ := σH + 1 / 2 + (j : ℝ)
      let pref : ℂ :=
        c n * ((n : ℝ) : ℂ) ^ ((σH - σD : ℝ) : ℂ) *
          (((1 / Real.sqrt (n : ℝ)) * x ^ (j + 1) : ℝ) : ℂ)
      have hGrew (y : ℝ) :
          G n y = pref *
            ((x : ℂ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) *
              ((rate θ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) *
                Complex.Gamma ((σ' : ℂ) + (y : ℂ) * I))) := by
        dsimp [G, kern, pref]
        rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]
        have harg : ((σH : ℂ) + (y : ℂ) * I) + 1 / 2 + (j : ℂ) = (σ' : ℂ) + (y : ℂ) * I := by
          dsimp [σ']
          push_cast
          ring
        rw [harg]
        have hxpow : (x : ℂ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) =
            (n : ℂ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) * (N : ℂ) ^ ((σ' : ℂ) + (y : ℂ) * I) := by
          dsimp [x]
          rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg hnR.le hN0.le,
            Complex.ofReal_natCast, Complex.ofReal_natCast, div_eq_mul_inv, ← Complex.cpow_neg,
            neg_neg]
        have hsqrt_pow : ((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) = (n : ℂ) ^ (-(1 / 2 : ℂ)) := by
          rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg hnR.le, Complex.ofReal_cpow hnR.le,
            Complex.ofReal_natCast]
          congr 1
          push_cast
          ring
        have hxj_pow : ((x ^ (j + 1) : ℝ) : ℂ) =
            (n : ℂ) ^ ((j + 1 : ℕ) : ℂ) * (N : ℂ) ^ (-((j + 1 : ℕ) : ℂ)) := by
          dsimp [x]
          rw [div_pow, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_pow,
            Complex.ofReal_natCast, Complex.ofReal_natCast, div_eq_mul_inv,
            ← Complex.cpow_natCast (n : ℂ), ← Complex.cpow_natCast (N : ℂ), ← Complex.cpow_neg]
        have hcombine :
            ((n : ℝ) : ℂ) ^ ((σH - σD : ℝ) : ℂ) *
              (((1 / Real.sqrt (n : ℝ)) * x ^ (j + 1) : ℝ) : ℂ) *
              (x : ℂ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) =
            (n : ℂ) ^ (-((σD : ℂ) + (y : ℂ) * I)) *
              (N : ℂ) ^ (((σH : ℂ) + (y : ℂ) * I) - 1 / 2) := by
          rw [Complex.ofReal_mul, hsqrt_pow, hxj_pow, hxpow, Complex.ofReal_natCast]
          have hn_comb :
              (n : ℂ) ^ ((σH - σD : ℝ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ)) *
                (n : ℂ) ^ ((j + 1 : ℕ) : ℂ) * (n : ℂ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) =
              (n : ℂ) ^ (-((σD : ℂ) + (y : ℂ) * I)) := by
            rw [← Complex.cpow_add _ _ hnC, ← Complex.cpow_add _ _ hnC,
              ← Complex.cpow_add _ _ hnC]
            congr 1
            dsimp [σ']
            push_cast
            ring
          have hN_comb :
              (N : ℂ) ^ (-((j + 1 : ℕ) : ℂ)) * (N : ℂ) ^ ((σ' : ℂ) + (y : ℂ) * I) =
              (N : ℂ) ^ (((σH : ℂ) + (y : ℂ) * I) - 1 / 2) := by
            rw [← Complex.cpow_add _ _ hNC]
            congr 1
            dsimp [σ']
            push_cast
            ring
          calc
            (n : ℂ) ^ ((σH - σD : ℝ) : ℂ) *
                ((n : ℂ) ^ (-(1 / 2 : ℂ)) *
                  ((n : ℂ) ^ ((j + 1 : ℕ) : ℂ) * (N : ℂ) ^ (-((j + 1 : ℕ) : ℂ)))) *
                ((n : ℂ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) * (N : ℂ) ^ ((σ' : ℂ) + (y : ℂ) * I))
                = ((n : ℂ) ^ ((σH - σD : ℝ) : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ)) *
                    (n : ℂ) ^ ((j + 1 : ℕ) : ℂ) * (n : ℂ) ^ (-((σ' : ℂ) + (y : ℂ) * I))) *
                  ((N : ℂ) ^ (-((j + 1 : ℕ) : ℂ)) * (N : ℂ) ^ ((σ' : ℂ) + (y : ℂ) * I)) := by
                  ring
            _ = (n : ℂ) ^ (-((σD : ℂ) + (y : ℂ) * I)) *
                  (N : ℂ) ^ (((σH : ℂ) + (y : ℂ) * I) - 1 / 2) := by rw [hn_comb, hN_comb]
        calc
          c n * (n : ℂ) ^ (-((σD : ℂ) + (y : ℂ) * I)) *
              ((N : ℂ) ^ (((σH : ℂ) + (y : ℂ) * I) - 1 / 2) *
                (rate θ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) *
                Complex.Gamma ((σ' : ℂ) + (y : ℂ) * I))
              = c n *
                  ((n : ℂ) ^ (-((σD : ℂ) + (y : ℂ) * I)) *
                    (N : ℂ) ^ (((σH : ℂ) + (y : ℂ) * I) - 1 / 2)) *
                  ((rate θ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) *
                    Complex.Gamma ((σ' : ℂ) + (y : ℂ) * I)) := by ring
          _ = c n *
                (((n : ℝ) : ℂ) ^ ((σH - σD : ℝ) : ℂ) *
                  (((1 / Real.sqrt (n : ℝ)) * x ^ (j + 1) : ℝ) : ℂ) *
                  (x : ℂ) ^ (-((σ' : ℂ) + (y : ℂ) * I))) *
                ((rate θ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) *
                  Complex.Gamma ((σ' : ℂ) + (y : ℂ) * I)) := by rw [← hcombine]
          _ = c n * ((n : ℝ) : ℂ) ^ ((σH - σD : ℝ) : ℂ) *
                (((1 / Real.sqrt (n : ℝ)) * x ^ (j + 1) : ℝ) : ℂ) *
                ((x : ℂ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) *
                  ((rate θ) ^ (-((σ' : ℂ) + (y : ℂ) * I)) *
                    Complex.Gamma ((σ' : ℂ) + (y : ℂ) * I))) := by ring
      simp_rw [hGrew]
      rw [integral_const_mul, ← mul_assoc, mul_comm (((1 / (2 * Real.pi) : ℝ) : ℂ)), mul_assoc,
        mellinInv_rate_gamma hσH0 hσH1 hx]
      simp only [term, ite_eq_right hn, pref, c, x]
      rw [← Complex.ofReal_cpow hnR.le]
      push_cast
      ring
  have hterm_summ : Summable term := by
    refine Summable.of_norm_bounded (hsum_int.mul_left (1 / (2 * Real.pi))) fun n => ?_
    rw [← hterm_eq n, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
    exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity)
  have hpointwise (y : ℝ) :
      ∑' n : ℕ, G n y =
        -((deriv χ.LFunction ((σD : ℂ) + (y : ℂ) * I) /
            χ.LFunction ((σD : ℂ) + (y : ℂ) * I)) *
          kern N j θ ((σH : ℂ) + (y : ℂ) * I)) := by
    have hre : 1 < ((σD : ℂ) + (y : ℂ) * I).re := by simp [hσD]
    have hL := nonprincipal_logDeriv_eq_neg_LSeries χ hre
    have hfact : (∑' n : ℕ, G n y) =
        LSeries c ((σD : ℂ) + (y : ℂ) * I) * kern N j θ ((σH : ℂ) + (y : ℂ) * I) := by
      unfold LSeries
      rw [← tsum_mul_right]
    rw [hfact]
    dsimp only [c]
    rw [hL]
    ring
  have hInt_neg : Integrable (fun y : ℝ => ∑' n : ℕ, G n y) := by
    have hsumm_y (y : ℝ) : Summable (fun n : ℕ => ‖G n y‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hGn n y) ?_
      have h1 : Summable (fun n : ℕ =>
          (((N : ℝ) * rateGammaConst j θ) * Real.exp (-decayRate θ * |y|)) *
            ‖LSeries.term c (σD : ℂ) n‖) := hc.norm.mul_left _
      refine h1.congr fun n => ?_
      ring
    have hsum_cont : ∀ k : ℕ, Continuous (fun y : ℝ => ∑ n ∈ Finset.range k, G n y) := by
      intro k
      induction k with
      | zero => simpa using continuous_const
      | succ k ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hGc k)
    have hmeas : AEStronglyMeasurable (fun y : ℝ => ∑' n : ℕ, G n y) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun k => (hsum_cont k).aestronglyMeasurable)
        (Eventually.of_forall fun y => (hsumm_y y).of_norm.hasSum.tendsto_sum_nat)
    refine (hexp_int.const_mul
      (((N : ℝ) * rateGammaConst j θ) * ∑' n : ℕ, ‖LSeries.term c (σD : ℂ) n‖)).mono' hmeas ?_
    filter_upwards with y
    calc
      ‖∑' n : ℕ, G n y‖ ≤ ∑' n : ℕ, ‖G n y‖ := norm_tsum_le_tsum_norm (hsumm_y y)
      _ ≤ ∑' n : ℕ,
            (((N : ℝ) * rateGammaConst j θ) * Real.exp (-decayRate θ * |y|)) *
              ‖LSeries.term c (σD : ℂ) n‖ :=
          (hsumm_y y).tsum_le_tsum (fun n => by linarith [hGn n y]) (hc.norm.mul_left _)
      _ = (((N : ℝ) * rateGammaConst j θ) * Real.exp (-decayRate θ * |y|)) *
            ∑' n : ℕ, ‖LSeries.term c (σD : ℂ) n‖ := tsum_mul_left
      _ = (((N : ℝ) * rateGammaConst j θ) * ∑' n : ℕ, ‖LSeries.term c (σD : ℂ) n‖) *
            Real.exp (-decayRate θ * |y|) := by ring
  have hInt : Integrable (fun y : ℝ =>
      (deriv χ.LFunction ((σD : ℂ) + (y : ℂ) * I) / χ.LFunction ((σD : ℂ) + (y : ℂ) * I)) *
        kern N j θ ((σH : ℂ) + (y : ℂ) * I)) := by
    have hneg_eq : (fun y : ℝ =>
        (deriv χ.LFunction ((σD : ℂ) + (y : ℂ) * I) / χ.LFunction ((σD : ℂ) + (y : ℂ) * I)) *
          kern N j θ ((σH : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ => -(∑' n : ℕ, G n y) := by
      funext y
      rw [hpointwise y, neg_neg]
    rw [hneg_eq]
    exact hInt_neg.neg
  have hswap : (∫ y : ℝ,
      (deriv χ.LFunction ((σD : ℂ) + (y : ℂ) * I) / χ.LFunction ((σD : ℂ) + (y : ℂ) * I)) *
        kern N j θ ((σH : ℂ) + (y : ℂ) * I)) = -(∑' n : ℕ, ∫ y : ℝ, G n y) := by
    have h1 := integral_tsum_of_summable_integral_norm hGi hsum_int
    simp_rw [hpointwise] at h1
    rw [integral_neg] at h1
    exact neg_inj.mp (by simpa using h1.symm)
  refine ⟨hInt, hterm_summ, ?_⟩
  rw [hswap, mul_neg, ← tsum_mul_left]
  congr 1
  exact tsum_congr hterm_eq

/-! ### Section 5: Contour shift from `1/2 + η` to `3/2` -/

private lemma contour_shift_kern
    (hGRH : GRH) {q N j : ℕ} [NeZero q] (hq : 3 ≤ q) (hN : 2 ≤ N)
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16) (θ : ℝ) :
    let σ₀ : ℝ := 1 / 2 + η
    let σ₁ : ℝ := 3 / 2
    Integrable (fun y : ℝ =>
      (deriv χ.LFunction ((σ₀ : ℂ) + (y : ℂ) * I) / χ.LFunction ((σ₀ : ℂ) + (y : ℂ) * I)) *
        kern N j θ ((σ₀ : ℂ) + (y : ℂ) * I)) ∧
    (∫ y : ℝ,
      (deriv χ.LFunction ((σ₀ : ℂ) + (y : ℂ) * I) / χ.LFunction ((σ₀ : ℂ) + (y : ℂ) * I)) *
        kern N j θ ((σ₀ : ℂ) + (y : ℂ) * I)) =
    ∫ y : ℝ,
      (deriv χ.LFunction ((σ₁ : ℂ) + (y : ℂ) * I) / χ.LFunction ((σ₁ : ℂ) + (y : ℂ) * I)) *
        kern N j θ ((σ₁ : ℂ) + (y : ℂ) * I) := by
  intro σ₀ σ₁
  have hσ₀_le : σ₀ ≤ σ₁ := by dsimp [σ₀, σ₁]; linarith
  have hmin : min σ₀ σ₁ = σ₀ := min_eq_left hσ₀_le
  have hmax : max σ₀ σ₁ = σ₁ := max_eq_right hσ₀_le
  let U : Set ℂ := {z : ℂ | 1 / 2 < z.re}
  let F : ℂ → ℂ := fun s => (deriv χ.LFunction s / χ.LFunction s) * kern N j θ s
  have hsubU : ∀ w : ℂ, min σ₀ σ₁ ≤ w.re → w.re ≤ max σ₀ σ₁ → w ∈ U := by
    intro w hlo _
    rw [hmin] at hlo
    change 1 / 2 < w.re
    dsimp [σ₀] at hlo
    linarith
  have hld := nonprincipal_logDeriv_differentiableOn hGRH χ hχ
  have hkern_diff : DifferentiableOn ℂ (kern N j θ) U :=
    (kern_differentiableOn hN j θ).mono fun z hz => by
      change 1 / 2 < z.re at hz
      change 0 < z.re
      linarith
  have hdiff : DifferentiableOn ℂ F U := fun s hs => (hld s hs).mul (hkern_diff s hs)
  let C : ℝ := grhLogDerivConst η * (2 * (q : ℝ)) * kernLogConst N j θ
  have hbound : ∀ σ y : ℝ, min σ₀ σ₁ ≤ σ → σ ≤ max σ₀ σ₁ →
      ‖F ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C * Real.exp (-decayRate θ * |y|) := by
    intro σ y hlo hhi
    rw [hmin] at hlo
    rw [hmax] at hhi
    let s : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hs_re : s.re = σ := by
      simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
        neg_zero, add_zero]
    have hs_im : s.im = y := by
      simp only [s, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_add]
    have hlogD := nonprincipal_grh_logDeriv_le hGRH hq χ hχ hη0
      (z := s) (by rw [hs_re]; exact hlo)
      (by rw [hs_re]; change σ ≤ 3 / 2 at hhi; linarith)
    rw [hs_im] at hlogD
    have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hlog_le : Real.log ((q : ℝ) * (2 + |y|)) ≤ 2 * (q : ℝ) * (1 + |y|) := by
      have hpos : 0 < (q : ℝ) * (2 + |y|) := mul_pos hq0 (by positivity)
      have h1 : Real.log ((q : ℝ) * (2 + |y|)) ≤ (q : ℝ) * (2 + |y|) := by
        linarith [Real.log_le_sub_one_of_pos hpos]
      nlinarith [abs_nonneg y]
    have hD_le : ‖deriv χ.LFunction s / χ.LFunction s‖ ≤
        (grhLogDerivConst η * (2 * (q : ℝ))) * (1 + |y|) := by
      have hC_nn := (grhLogDerivConst_pos hη0).le
      calc
        ‖deriv χ.LFunction s / χ.LFunction s‖
            ≤ grhLogDerivConst η * Real.log ((q : ℝ) * (2 + |y|)) := hlogD
        _ ≤ grhLogDerivConst η * (2 * (q : ℝ) * (1 + |y|)) :=
              mul_le_mul_of_nonneg_left hlog_le hC_nn
        _ = (grhLogDerivConst η * (2 * (q : ℝ))) * (1 + |y|) := by ring
    have hk := norm_one_add_mul_kern_le hN j θ (s := s)
      (by rw [hs_re]; change 1 / 2 + η ≤ σ at hlo; linarith)
      (by rw [hs_re]; exact hhi)
    rw [hs_im] at hk
    have hC_nn : 0 ≤ grhLogDerivConst η * (2 * (q : ℝ)) := by
      have := (grhLogDerivConst_pos hη0).le
      positivity
    change ‖(deriv χ.LFunction s / χ.LFunction s) * kern N j θ s‖ ≤
      C * Real.exp (-decayRate θ * |y|)
    rw [norm_mul]
    calc
      ‖deriv χ.LFunction s / χ.LFunction s‖ * ‖kern N j θ s‖
          ≤ ((grhLogDerivConst η * (2 * (q : ℝ))) * (1 + |y|)) * ‖kern N j θ s‖ :=
            mul_le_mul_of_nonneg_right hD_le (norm_nonneg _)
      _ = (grhLogDerivConst η * (2 * (q : ℝ))) * ((1 + |y|) * ‖kern N j θ s‖) := by ring
      _ ≤ (grhLogDerivConst η * (2 * (q : ℝ))) *
            (kernLogConst N j θ * Real.exp (-decayRate θ * |y|)) :=
          mul_le_mul_of_nonneg_left hk hC_nn
      _ = C * Real.exp (-decayRate θ * |y|) := by dsimp only [C]; ring
  have hcont0 : Continuous (fun y : ℝ => F ((σ₀ : ℂ) + (y : ℂ) * I)) :=
    hdiff.continuousOn.comp_continuous (by fun_prop) fun y => by
      have hre : ((σ₀ : ℂ) + (y : ℂ) * I).re = σ₀ := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im,
          neg_zero, add_zero]
      exact hsubU _ (by rw [hre, hmin]) (by rw [hre, hmax]; exact hσ₀_le)
  have hInt0 : Integrable (fun y : ℝ => F ((σ₀ : ℂ) + (y : ℂ) * I)) :=
    ((integrable_exp_neg_mul_abs (decayRate_pos θ)).const_mul C).mono'
      hcont0.aestronglyMeasurable
      (Eventually.of_forall fun y => hbound σ₀ y (min_le_left _ _) (le_max_left _ _))
  have hEq : (∫ y : ℝ, F ((σ₀ : ℂ) + (y : ℂ) * I)) = ∫ y : ℝ, F ((σ₁ : ℂ) + (y : ℂ) * I) :=
    vertical_line_shift (U := U) (f := F) (σ₀ := σ₀) (σ₁ := σ₁) (C := C) (α := decayRate θ)
      (decayRate_pos θ) hsubU hdiff hbound
  exact ⟨hInt0, hEq⟩

/-! ### Section 6: Assembly of the main identity -/

lemma main_proof :
    GRH → ∀ (q N j : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (η θ : ℝ), 0 < η → η ≤ 1 / 16 →
        let point := fun (u y : ℝ) => ((1 / 2 + u : ℝ) : ℂ) + (y : ℂ) * I
        let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
          deriv χ.LFunction z / χ.LFunction z
        let actual := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
          D q χ (point η y) - D q χ (point (5 / 2) y)
        let coeff := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
            (η θ : ℝ) (n : ℕ) =>
          if n = 0 then 0 else
            let x := (n : ℝ) / (N : ℝ)
            χ (n : ZMod q) *
              ((((vonMangoldt n) / Real.sqrt (n : ℝ)) *
                  (1 - (n : ℝ) ^ (η - 5 / 2)) * x ^ (j + 1) : ℝ) : ℂ) *
              Complex.exp (-rate θ * (x : ℂ))
        Summable (coeff q N j χ η θ) ∧
        ((((N : ℝ) ^ η : ℝ) : ℂ) / (2 * (Real.pi : ℂ))) *
          (∫ y : ℝ, actual q χ η y * KInt N j η θ y) =
        -(∑' n : ℕ, coeff q N j χ η θ n) := by
  intro hGRH q N j _ hq hN χ hprim η θ hη0 hη1 point D actual coeff
  have hχne : χ ≠ 1 := primitive_ne_one hq hprim
  have hshift := contour_shift_kern (j := j) hGRH hq hN hχne hη0 hη1 θ
  have hinv1 := shifted_logDeriv_kern_inversion (j := j) hN χ θ (3 / 2) (3 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hinv2 := shifted_logDeriv_kern_inversion (j := j) hN χ θ 3 (1 / 2 + η)
    (by norm_num) (by linarith) (by linarith)
  dsimp only at hshift hinv1 hinv2
  let term₁ : ℕ → ℂ := fun n =>
    if n = 0 then 0 else
      let x := (n : ℝ) / (N : ℝ)
      χ (n : ZMod q) *
        ((((vonMangoldt n) / Real.sqrt (n : ℝ)) * (n : ℝ) ^ ((3 / 2 : ℝ) - 3 / 2) *
            x ^ (j + 1) : ℝ) : ℂ) *
        Complex.exp (-rate θ * (x : ℂ))
  let term₂ : ℕ → ℂ := fun n =>
    if n = 0 then 0 else
      let x := (n : ℝ) / (N : ℝ)
      χ (n : ZMod q) *
        ((((vonMangoldt n) / Real.sqrt (n : ℝ)) * (n : ℝ) ^ (1 / 2 + η - 3) *
            x ^ (j + 1) : ℝ) : ℂ) *
        Complex.exp (-rate θ * (x : ℂ))
  have hdiff_fn : coeff q N j χ η θ = fun n => term₁ n - term₂ n := by
    funext n
    by_cases hn : n = 0
    · simp [coeff, term₁, term₂, hn]
    · simp only [coeff, term₁, term₂, ite_eq_right hn, sub_self, Real.rpow_zero, mul_one]
      have hexp : (1 / 2 + η - 3 : ℝ) = η - 5 / 2 := by ring
      rw [hexp]
      push_cast
      ring
  have hSumm : Summable (coeff q N j χ η θ) := by
    rw [hdiff_fn]
    exact hinv1.2.1.sub hinv2.2.1
  refine ⟨hSumm, ?_⟩
  have hpt3 (y : ℝ) : point (5 / 2) y = ((3 : ℝ) : ℂ) + (y : ℂ) * I := by
    dsimp [point]
    norm_num
  have hpt1 (y : ℝ) : point η y = ((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I := rfl
  have hintegrand (y : ℝ) :
      (((N : ℝ) ^ η : ℝ) : ℂ) * (actual q χ η y * KInt N j η θ y) =
        (D q χ (point η y) * kern N j θ (point η y)) -
        (D q χ (((3 : ℝ) : ℂ) + (y : ℂ) * I) * kern N j θ (point η y)) := by
    dsimp only [actual]
    rw [hpt3 y, sub_mul, mul_sub]
    have hK := scaled_KInt_eq_kern hN j hη0 θ y
    rw [← hpt1 y] at hK
    calc
      (((N : ℝ) ^ η : ℝ) : ℂ) * (D q χ (point η y) * KInt N j η θ y) -
          (((N : ℝ) ^ η : ℝ) : ℂ) * (D q χ (((3 : ℝ) : ℂ) + (y : ℂ) * I) * KInt N j η θ y)
          = D q χ (point η y) * ((((N : ℝ) ^ η : ℝ) : ℂ) * KInt N j η θ y) -
            D q χ (((3 : ℝ) : ℂ) + (y : ℂ) * I) * ((((N : ℝ) ^ η : ℝ) : ℂ) * KInt N j η θ y) := by
              ring
      _ = D q χ (point η y) * kern N j θ (point η y) -
            D q χ (((3 : ℝ) : ℂ) + (y : ℂ) * I) * kern N j θ (point η y) := by rw [hK]
  have hpref : (((N : ℝ) ^ η : ℝ) : ℂ) / (2 * (Real.pi : ℂ)) =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) * (((N : ℝ) ^ η : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hpref, mul_assoc, ← integral_const_mul]
  simp_rw [hintegrand]
  rw [integral_sub hshift.1 hinv2.1, mul_sub]
  have hcast32 : (((3 / 2 : ℝ) : ℂ)) = (3 / 2 : ℂ) := by push_cast; ring
  have h1 : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, D q χ (point η y) * kern N j θ (point η y)) = -(∑' n : ℕ, term₁ n) := by
    change ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ,
        (deriv χ.LFunction (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I) /
          χ.LFunction (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I)) *
        kern N j θ (((1 / 2 + η : ℝ) : ℂ) + (y : ℂ) * I)) = _
    rw [hshift.2]
    exact hinv1.2.2
  have h2 : ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      (∫ y : ℝ, D q χ (((3 : ℝ) : ℂ) + (y : ℂ) * I) * kern N j θ (point η y)) =
      -(∑' n : ℕ, term₂ n) :=
    hinv2.2.2
  rw [h1, h2, hdiff_fn, hinv1.2.1.tsum_sub hinv2.2.1]
  ring

end

end ConcentratedMomentVM

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMomentVonMangoldt : (by
  classical
  exact
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let m := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R γ : ℝ) =>
      if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R then M q χ γ else 0
    let Z := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R u : ℝ) =>
      ∑' γ : ℝ, (m q χ R γ : ℂ)*Complex.exp (((γ*u : ℝ) : ℂ)*Complex.I)
    let B := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η u : ℝ) =>
      let a : ℝ := (P q χ).re
      let e := Real.exp (-η*u)-Real.exp (-(5/2)*u)
      let b := (Real.exp (-(1/2+a+η)*u)-Real.exp (-(3+a)*u))/(1-Real.exp (-2*u))
      (e : ℂ)*Z q χ R u+(b : ℂ)
    let T := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (R η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ R
          then K q χ η y γ else 0
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((x^64*Real.exp (84*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
        Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let J := fun (q N : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (j : ℕ) (R η θ : ℝ) =>
      ∫ u : ℝ in Set.Ioi (0 : ℝ),
        let x := Real.exp u/(N : ℝ)
        B q χ R η u *
          ((x^(1+η+(j : ℝ)) : ℝ) : ℂ) *
          Complex.exp ((-84+2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I)*(x : ℂ))
    let K := fun (N j : ℕ) (η θ y : ℝ) =>
      ∫ u : ℝ,
        let x := Real.exp u/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        ((x^(1+η+(j : ℝ)) : ℝ) : ℂ)*Complex.exp (-rate*(x : ℂ))*
          Complex.exp (((y*u : ℝ) : ℂ)*Complex.I)
    let actual := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
      D q χ (point η y)-D q χ (point (5/2) y)
    let coeff := fun (q N j : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
        (η θ : ℝ) (n : ℕ) =>
      if n = 0 then 0 else
        let x := (n : ℝ)/(N : ℝ)
        let rate := (84 : ℂ)-2*(Real.pi : ℂ)*(θ : ℂ)*Complex.I
        χ (n : ZMod q)*
          ((((ArithmeticFunction.vonMangoldt n)/(Real.sqrt (n : ℝ)))*
              (1-(n : ℝ)^(η-5/2))*x^(j+1) : ℝ) : ℂ)*
          Complex.exp (-rate*(x : ℂ))
    GRH → ∀ (q N j : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (η θ : ℝ), 0 < η → η ≤ 1/16 →
        Summable (coeff q N j χ η θ) ∧
        ((((N : ℝ)^η : ℝ) : ℂ)/(2*(Real.pi : ℂ)))*
          (∫ y : ℝ, actual q χ η y*K N j η θ y) =
        -(∑' n : ℕ, coeff q N j χ η θ n)) := by
  exact ConcentratedMomentVM.main_proof
