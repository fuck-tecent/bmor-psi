import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedMellinKernel

/-!
# One-variable zero inversion for the concentrated finite-zero spectral moment

Expresses the finite-zero spectral moment `J` as a one-variable Mellin contour integral
of the finite-zero Laplace transform `T` against the full-line profile transform `K`,
with weighted `L¹` integrability of `(1 + |y|) * ‖K y‖`.

Reuses `AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity` (built on Levent Alpoge and
Claude's public Dirichlet GRH formalization `grh-lean`, commit `e8e5b889`,
`DirichletCountIdentity.mem_dirZeros_iff` and `GammaSolution.digamma_eq_gaussSum`)
and `AlpogeRouteRatiosSqrtConcentratedMellinKernel` (`ConcentratedKernel84.transform_eq`
and `ConcentratedKernel84.SqrtKernelEstimate.gamma_strip`).
-/

namespace ConcOneVarZeroInv

open Complex Real Set Filter MeasureTheory FourierTransform
open scoped Topology FourierTransform

noncomputable section

private def rate (θ : ℝ) : ℂ :=
  (84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I

private lemma rate_re (θ : ℝ) : (rate θ).re = 84 := by
  simp [rate, Complex.mul_re]

private lemma rate_re_pos (θ : ℝ) : 0 < (rate θ).re := by
  rw [rate_re]
  norm_num

private lemma rate_ne_zero (θ : ℝ) : rate θ ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  rw [rate_re, Complex.zero_re] at hre
  norm_num at hre

private lemma abs_rate_arg_lt (θ : ℝ) : |(rate θ).arg| < Real.pi / 2 :=
  Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (rate_re_pos θ))

private def X (n u : ℝ) : ℝ := Real.exp u / n

private lemma X_pos {n : ℝ} (hn : 0 < n) (u : ℝ) : 0 < X n u :=
  div_pos (Real.exp_pos u) hn

private lemma X_image {n : ℝ} (hn : 0 < n) : X n '' Set.univ = Set.Ioi (0 : ℝ) := by
  ext y
  constructor
  · rintro ⟨u, -, rfl⟩
    exact X_pos hn u
  · intro hy
    refine ⟨Real.log (n * y), trivial, ?_⟩
    dsimp only [X]
    rw [Real.exp_log (mul_pos hn hy)]
    field_simp

private lemma X_deriv (n u : ℝ) : HasDerivWithinAt (X n) (X n u) Set.univ u :=
  ((Real.hasDerivAt_exp u).div_const n).hasDerivWithinAt

private lemma X_inj {n : ℝ} (hn : 0 < n) : Set.univ.InjOn (X n) :=
  fun _ _ _ _ he => Real.exp_injective ((div_left_inj₀ hn.ne').mp he)

private def profile (n p θ u : ℝ) : ℂ :=
  let x := X n u
  ((x ^ p : ℝ) : ℂ) * Complex.exp (-rate θ * (x : ℂ))

private def kern (n p θ y : ℝ) : ℂ :=
  ∫ u : ℝ, profile n p θ u * Complex.exp (((y * u : ℝ) : ℂ) * Complex.I)

private lemma profile_continuous {n : ℝ} (hn : 0 < n) (p θ : ℝ) :
    Continuous (profile n p θ) := by
  unfold profile X
  refine (Complex.continuous_ofReal.comp ?_).mul (by fun_prop)
  exact (Real.continuous_exp.div_const n).rpow_const fun u =>
    Or.inl (div_pos (Real.exp_pos u) hn).ne'

private lemma smul_kernel_eq {n : ℝ} (hn : 0 < n) (p θ y u : ℝ) :
    |X n u| • ((n : ℂ) ^ ((y : ℂ) * Complex.I) *
        ConcentratedKernel84.kernel ((p : ℂ) + (y : ℂ) * Complex.I) (rate θ) (X n u)) =
      profile n p θ u * Complex.exp (((y * u : ℝ) : ℂ) * Complex.I) := by
  set x := X n u
  have hx : 0 < x := X_pos hn u
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hnC : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hlog : Real.log n + Real.log x = u := by
    dsimp only [x, X]
    rw [Real.log_div (Real.exp_pos u).ne' hn.ne', Real.log_exp]
    ring
  have hpow :
      (x : ℂ) * ((n : ℂ) ^ ((y : ℂ) * Complex.I) *
          (x : ℂ) ^ ((p : ℂ) + (y : ℂ) * Complex.I - 1)) =
        ((x ^ p : ℝ) : ℂ) * Complex.exp (((y * u : ℝ) : ℂ) * Complex.I) := by
    rw [Complex.cpow_sub _ _ hxC, Complex.cpow_one, Complex.cpow_add _ _ hxC,
      Complex.ofReal_cpow hx.le, Complex.cpow_def_of_ne_zero hnC,
      Complex.cpow_def_of_ne_zero hxC ((y : ℂ) * Complex.I),
      ← Complex.ofReal_log hn.le, ← Complex.ofReal_log hx.le]
    have hexp :
        Complex.exp ((Real.log n : ℂ) * ((y : ℂ) * Complex.I)) *
            Complex.exp ((Real.log x : ℂ) * ((y : ℂ) * Complex.I)) =
          Complex.exp (((y * u : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      have hlogC : (Real.log n : ℂ) + (Real.log x : ℂ) = (u : ℂ) := by
        exact_mod_cast hlog
      calc
        (Real.log n : ℂ) * ((y : ℂ) * Complex.I) +
            (Real.log x : ℂ) * ((y : ℂ) * Complex.I)
            = ((Real.log n : ℂ) + (Real.log x : ℂ)) * ((y : ℂ) * Complex.I) := by ring
        _ = (u : ℂ) * ((y : ℂ) * Complex.I) := by rw [hlogC]
        _ = ((y * u : ℝ) : ℂ) * Complex.I := by push_cast; ring
    calc
      (x : ℂ) * (Complex.exp ((Real.log n : ℂ) * ((y : ℂ) * Complex.I)) *
          ((x : ℂ) ^ (p : ℂ) * Complex.exp ((Real.log x : ℂ) * ((y : ℂ) * Complex.I)) / (x : ℂ)))
          = (x : ℂ) ^ (p : ℂ) *
              (Complex.exp ((Real.log n : ℂ) * ((y : ℂ) * Complex.I)) *
                Complex.exp ((Real.log x : ℂ) * ((y : ℂ) * Complex.I))) := by
        field_simp [hxC]
      _ = (x : ℂ) ^ (p : ℂ) * Complex.exp (((y * u : ℝ) : ℂ) * Complex.I) := by
        rw [hexp]
  rw [abs_of_pos hx, Complex.real_smul]
  dsimp only [ConcentratedKernel84.kernel, profile]
  calc
    (x : ℂ) * ((n : ℂ) ^ ((y : ℂ) * Complex.I) *
        ((x : ℂ) ^ ((p : ℂ) + (y : ℂ) * Complex.I - 1) * Complex.exp (-rate θ * (x : ℂ))))
        = ((x : ℂ) * ((n : ℂ) ^ ((y : ℂ) * Complex.I) *
            (x : ℂ) ^ ((p : ℂ) + (y : ℂ) * Complex.I - 1))) *
          Complex.exp (-rate θ * (x : ℂ)) := by ring
    _ = (((x ^ p : ℝ) : ℂ) * Complex.exp (((y * u : ℝ) : ℂ) * Complex.I)) *
          Complex.exp (-rate θ * (x : ℂ)) := by rw [hpow]
    _ = ((x ^ p : ℝ) : ℂ) * Complex.exp (-rate θ * (x : ℂ)) *
          Complex.exp (((y * u : ℝ) : ℂ) * Complex.I) := by ring

private lemma profile_integrable {n p : ℝ} (hn : 0 < n) (hp : 0 < p) (θ : ℝ) :
    Integrable (profile n p θ) := by
  have hk : IntegrableOn (ConcentratedKernel84.kernel (p : ℂ) (rate θ)) (Set.Ioi (0 : ℝ)) :=
    ConcentratedKernel84.kernel_integrable (by simpa using hp) (rate_re_pos θ)
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
    MeasurableSet.univ (fun u _ => X_deriv n u) (X_inj hn)
    (ConcentratedKernel84.kernel (p : ℂ) (rate θ))
  rw [X_image hn, integrableOn_univ] at hiff
  have heq :
      (fun u : ℝ => |X n u| • ConcentratedKernel84.kernel (p : ℂ) (rate θ) (X n u)) =
        profile n p θ := by
    funext u
    have h0 := smul_kernel_eq hn p θ 0 u
    simpa using h0
  rw [heq] at hiff
  exact hiff.mp hk

private lemma kern_eq {n p : ℝ} (hn : 0 < n) (hp : 0 < p) (θ y : ℝ) :
    kern n p θ y =
      (n : ℂ) ^ ((y : ℂ) * Complex.I) *
        ((rate θ) ^ (-((p : ℂ) + (y : ℂ) * Complex.I)) *
          Complex.Gamma ((p : ℂ) + (y : ℂ) * Complex.I)) := by
  set s : ℂ := (p : ℂ) + (y : ℂ) * Complex.I
  have hs : 0 < s.re := by simp [s, hp]
  have hsub := integral_image_eq_integral_abs_deriv_smul
    MeasurableSet.univ (fun u _ => X_deriv n u) (X_inj hn)
    (fun x : ℝ => (n : ℂ) ^ ((y : ℂ) * Complex.I) *
      ConcentratedKernel84.kernel s (rate θ) x)
  rw [X_image hn, Measure.restrict_univ] at hsub
  have heq :
      (∫ u : ℝ, |X n u| • ((n : ℂ) ^ ((y : ℂ) * Complex.I) *
          ConcentratedKernel84.kernel s (rate θ) (X n u))) = kern n p θ y := by
    unfold kern
    congr 1
    funext u
    exact smul_kernel_eq hn p θ y u
  rw [← heq, ← hsub, MeasureTheory.integral_const_mul]
  change (n : ℂ) ^ ((y : ℂ) * Complex.I) * ConcentratedKernel84.transform s (rate θ) = _
  rw [ConcentratedKernel84.transform_eq hs (rate_re_pos θ)]

private lemma fourier_profile_eq (n p θ ξ : ℝ) :
    𝓕 (profile n p θ) ξ = kern n p θ (-2 * Real.pi * ξ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold kern
  congr 1
  funext u
  rw [smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

private lemma kern_eq_fourier_profile (n p θ y : ℝ) :
    kern n p θ y = 𝓕 (profile n p θ) (-y / (2 * Real.pi)) := by
  rw [fourier_profile_eq]
  congr 1
  field_simp [Real.pi_ne_zero]

private lemma kern_continuous {n p : ℝ} (hn : 0 < n) (hp : 0 < p) (θ : ℝ) :
    Continuous (kern n p θ) := by
  have hF : Continuous (𝓕 (profile n p θ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (profile_integrable hn hp θ)
  have heq : kern n p θ = fun y : ℝ => 𝓕 (profile n p θ) (-y / (2 * Real.pi)) := by
    funext y
    exact kern_eq_fourier_profile n p θ y
  rw [heq]
  exact hF.comp (continuous_neg.div_const (2 * Real.pi))

private lemma gamma_shift (z : ℂ) (hz : 0 < z.re) (j : ℕ) :
    Complex.Gamma (z + (j : ℂ)) =
      Complex.Gamma z * ∏ k ∈ Finset.range j, (z + (k : ℂ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hnz : z + (j : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) j]
    rw [Nat.cast_succ, ← add_assoc, Complex.Gamma_add_one _ hnz, ih, Finset.prod_range_succ]
    ring

private lemma poly_exp_le {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ m * Real.exp (-δ * t) ≤ C * Real.exp (-(δ / 2) * t) := by
  set a : ℝ := δ / (2 * (m : ℝ))
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : 0 < a := div_pos hδ (by positivity)
  set M : ℝ := max 1 a⁻¹
  have hM1 : 1 ≤ M := le_max_left 1 a⁻¹
  have hMa : a⁻¹ ≤ M := le_max_right 1 a⁻¹
  have hM0 : 0 ≤ M := by linarith
  refine ⟨M ^ m, pow_nonneg hM0 m, fun t ht => ?_⟩
  have h1 : 1 + t ≤ M * (1 + a * t) := by
    have hMa' : 1 ≤ M * a := (inv_le_iff_one_le_mul₀ ha).mp hMa
    nlinarith [mul_nonneg (sub_nonneg.mpr hMa') ht]
  have h2 : 1 + t ≤ M * Real.exp (a * t) :=
    h1.trans (mul_le_mul_of_nonneg_left (by simpa [add_comm] using Real.add_one_le_exp (a * t)) hM0)
  have h3 : (1 + t) ^ m ≤ M ^ m * Real.exp ((δ / 2) * t) := by
    calc
      (1 + t) ^ m ≤ (M * Real.exp (a * t)) ^ m :=
        pow_le_pow_left₀ (by linarith) h2 m
      _ = M ^ m * (Real.exp (a * t)) ^ m := mul_pow M (Real.exp (a * t)) m
      _ = M ^ m * Real.exp ((m : ℝ) * (a * t)) := by rw [← Real.exp_nat_mul]
      _ = M ^ m * Real.exp ((δ / 2) * t) := by
        congr 2
        dsimp only [a]
        field_simp [hmR.ne']
  calc
    (1 + t) ^ m * Real.exp (-δ * t)
        ≤ (M ^ m * Real.exp ((δ / 2) * t)) * Real.exp (-δ * t) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = M ^ m * (Real.exp ((δ / 2) * t) * Real.exp (-δ * t)) := by ring
    _ = M ^ m * Real.exp (-(δ / 2) * t) := by
      rw [← Real.exp_add]
      congr 2
      ring

private lemma integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ => Real.exp (-c * |y|)) := by
  have hpos : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Set.Ioi (0 : ℝ)) := by
    have h := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) (0 : ℝ)
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    rw [abs_of_pos (show 0 < y from hy)]
  have hneg : IntegrableOn (fun y : ℝ => Real.exp (-c * |y|)) (Set.Iic (0 : ℝ)) := by
    have h := integrableOn_exp_mul_Iic hc (0 : ℝ)
    refine h.congr_fun (fun y hy => ?_) measurableSet_Iic
    rw [abs_of_nonpos (show y ≤ 0 from hy), show -c * -y = c * y by ring]
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact hneg.union hpos

private lemma kern_weighted_integrable {n η : ℝ} (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (j : ℕ) (θ : ℝ) :
    Integrable (fun y : ℝ => (1 + |y|) * ‖kern n (1 + η + (j : ℝ)) θ y‖) := by
  set p : ℝ := 1 + η + (j : ℝ)
  have hp : 0 < p := by dsimp only [p]; positivity
  set δ : ℝ := Real.pi / 2 - |(rate θ).arg|
  have hδ : 0 < δ := sub_pos.mpr (abs_rate_arg_lt θ)
  obtain ⟨C1, hC1, hpoly⟩ := poly_exp_le hδ (j + 3) (Nat.succ_pos _)
  set C0 : ℝ := ‖rate θ‖ ^ (-p) * (1 + 2 * Real.pi) * (2 + (j : ℝ)) ^ j
  have hC0 : 0 ≤ C0 := by positivity
  have hcont : Continuous (fun y : ℝ => (1 + |y|) * ‖kern n p θ y‖) :=
    (continuous_const.add continuous_abs).mul (kern_continuous hn hp θ).norm
  have hdom : Integrable (fun y : ℝ => (C0 * C1) * Real.exp (-(δ / 2) * |y|)) :=
    (integrable_exp_neg_abs (half_pos hδ)).const_mul (C0 * C1)
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun y => ?_)
  have hnn : 0 ≤ (1 + |y|) * ‖kern n p θ y‖ := by positivity
  rw [Real.norm_of_nonneg hnn]
  set s : ℂ := (p : ℂ) + (y : ℂ) * Complex.I
  set z0 : ℂ := ((1 + η : ℝ) : ℂ) + (y : ℂ) * Complex.I
  have hs_eq : s = z0 + (j : ℂ) := by
    dsimp only [s, z0, p]
    push_cast
    ring
  have hz0_re : z0.re = 1 + η := by simp [z0]
  have hz0_im : z0.im = y := by simp [z0]
  have hny : ‖(n : ℂ) ^ ((y : ℂ) * Complex.I)‖ = 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hn]
    simp
  have hrate :
      ‖(rate θ) ^ (-s)‖ ≤ ‖rate θ‖ ^ (-p) * Real.exp (|(rate θ).arg| * |y|) := by
    rw [Complex.norm_cpow_of_ne_zero (rate_ne_zero θ)]
    have hsre : (-s).re = -p := by simp [s]
    have hsim : (-s).im = -y := by simp [s]
    rw [hsre, hsim, mul_neg, Real.exp_neg, div_inv_eq_mul]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    calc
      (rate θ).arg * y ≤ |(rate θ).arg * y| := le_abs_self _
      _ = |(rate θ).arg| * |y| := abs_mul _ _
  have hgam0 :
      ‖Complex.Gamma z0‖ ≤
        (1 + 2 * Real.pi) * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2) := by
    have hstrip := ConcentratedKernel84.SqrtKernelEstimate.gamma_strip z0
      (by rw [hz0_re]; linarith) (by rw [hz0_re]; linarith)
    rw [hz0_im] at hstrip
    have hs1 : Real.sqrt (1 + |y| ^ 2) ≤ 1 + |y| :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [abs_nonneg y]⟩
    have hs2 : Real.sqrt (1 + 2 * Real.pi * |y|) ≤ (1 + 2 * Real.pi) * (1 + |y|) := by
      have ha1 : 1 + 2 * Real.pi * |y| ≤ (1 + 2 * Real.pi) * (1 + |y|) := by
        nlinarith [Real.pi_pos, abs_nonneg y]
      have ha2 : 1 ≤ (1 + 2 * Real.pi) * (1 + |y|) := by
        nlinarith [Real.pi_pos, abs_nonneg y]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    calc
      ‖Complex.Gamma z0‖
          ≤ (Real.sqrt (1 + |y| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |y|)) *
              Real.exp (-(Real.pi * |y|) / 2) := hstrip
      _ ≤ ((1 + |y|) * ((1 + 2 * Real.pi) * (1 + |y|))) *
            Real.exp (-(Real.pi * |y|) / 2) := by
          gcongr
      _ = (1 + 2 * Real.pi) * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2) := by ring
  have hprod :
      ‖∏ k ∈ Finset.range j, (z0 + (k : ℂ))‖ ≤ (2 + (j : ℝ)) ^ j * (1 + |y|) ^ j := by
    rw [norm_prod]
    calc
      ∏ k ∈ Finset.range j, ‖z0 + (k : ℂ)‖
          ≤ ∏ _k ∈ Finset.range j, ((2 + (j : ℝ)) * (1 + |y|)) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun k hk => ?_
        have hkj : (k : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
        have hre : (z0 + (k : ℂ)).re = 1 + η + (k : ℝ) := by simp [z0]
        have him : (z0 + (k : ℂ)).im = y := by simp [z0]
        have htri := Complex.norm_le_abs_re_add_abs_im (z0 + (k : ℂ))
        rw [hre, him, abs_of_pos (by positivity : 0 < 1 + η + (k : ℝ))] at htri
        nlinarith [abs_nonneg y]
      _ = ((2 + (j : ℝ)) * (1 + |y|)) ^ j := by
        rw [Finset.prod_const, Finset.card_range]
      _ = (2 + (j : ℝ)) ^ j * (1 + |y|) ^ j := mul_pow _ _ j
  have hgam :
      ‖Complex.Gamma s‖ ≤
        (1 + 2 * Real.pi) * (2 + (j : ℝ)) ^ j * (1 + |y|) ^ (j + 2) *
          Real.exp (-(Real.pi * |y|) / 2) := by
    rw [hs_eq, gamma_shift z0 (by rw [hz0_re]; linarith) j, norm_mul]
    calc
      ‖Complex.Gamma z0‖ * ‖∏ k ∈ Finset.range j, (z0 + (k : ℂ))‖
          ≤ ((1 + 2 * Real.pi) * (1 + |y|) ^ 2 * Real.exp (-(Real.pi * |y|) / 2)) *
              ((2 + (j : ℝ)) ^ j * (1 + |y|) ^ j) := by
        exact mul_le_mul hgam0 hprod (norm_nonneg _) (by positivity)
      _ = (1 + 2 * Real.pi) * (2 + (j : ℝ)) ^ j * ((1 + |y|) ^ j * (1 + |y|) ^ 2) *
            Real.exp (-(Real.pi * |y|) / 2) := by ring
      _ = (1 + 2 * Real.pi) * (2 + (j : ℝ)) ^ j * (1 + |y|) ^ (j + 2) *
            Real.exp (-(Real.pi * |y|) / 2) := by rw [← pow_add]
  have hkern :
      ‖kern n p θ y‖ ≤ C0 * (1 + |y|) ^ (j + 2) * Real.exp (-δ * |y|) := by
    rw [kern_eq hn hp θ y, norm_mul, norm_mul, hny, one_mul]
    calc
      ‖(rate θ) ^ (-s)‖ * ‖Complex.Gamma s‖
          ≤ (‖rate θ‖ ^ (-p) * Real.exp (|(rate θ).arg| * |y|)) *
              ((1 + 2 * Real.pi) * (2 + (j : ℝ)) ^ j * (1 + |y|) ^ (j + 2) *
                Real.exp (-(Real.pi * |y|) / 2)) :=
        mul_le_mul hrate hgam (norm_nonneg _) (by positivity)
      _ = C0 * (1 + |y|) ^ (j + 2) *
            (Real.exp (|(rate θ).arg| * |y|) * Real.exp (-(Real.pi * |y|) / 2)) := by
        dsimp only [C0]
        ring
      _ = C0 * (1 + |y|) ^ (j + 2) * Real.exp (-δ * |y|) := by
        rw [← Real.exp_add]
        congr 2
        dsimp only [δ]
        ring
  calc
    (1 + |y|) * ‖kern n p θ y‖
        ≤ (1 + |y|) * (C0 * (1 + |y|) ^ (j + 2) * Real.exp (-δ * |y|)) :=
      mul_le_mul_of_nonneg_left hkern (by positivity)
    _ = C0 * ((1 + |y|) ^ (j + 3) * Real.exp (-δ * |y|)) := by
      rw [pow_succ']
      ring
    _ ≤ C0 * (C1 * Real.exp (-(δ / 2) * |y|)) :=
      mul_le_mul_of_nonneg_left (hpoly |y| (abs_nonneg y)) hC0
    _ = (C0 * C1) * Real.exp (-(δ / 2) * |y|) := by ring

private lemma kern_integrable {n η : ℝ} (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (j : ℕ) (θ : ℝ) :
    Integrable (kern n (1 + η + (j : ℝ)) θ) := by
  have hp : 0 < 1 + η + (j : ℝ) := by positivity
  refine (kern_weighted_integrable hn hη hη' j θ).mono'
    (kern_continuous hn hp θ).aestronglyMeasurable (.of_forall fun y => ?_)
  have h1 : (1 : ℝ) ≤ 1 + |y| := le_add_of_nonneg_right (abs_nonneg y)
  simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (kern n (1 + η + (j : ℝ)) θ y))

private lemma kern_inversion {n η : ℝ} (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (j : ℕ) (θ u : ℝ) :
    (∫ y : ℝ, kern n (1 + η + (j : ℝ)) θ y *
        Complex.exp (-(((y * u : ℝ) : ℂ) * Complex.I))) / (2 * (Real.pi : ℂ)) =
      profile n (1 + η + (j : ℝ)) θ u := by
  set p : ℝ := 1 + η + (j : ℝ)
  have hp : 0 < p := by dsimp only [p]; positivity
  have hK : Integrable (kern n p θ) := kern_integrable hn hη hη' j θ
  have hF_eq : 𝓕 (profile n p θ) = fun ξ : ℝ => kern n p θ (-2 * Real.pi * ξ) := by
    funext ξ
    exact fourier_profile_eq n p θ ξ
  have h2pi_ne : (-2 * Real.pi : ℝ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hF_int : Integrable (𝓕 (profile n p θ)) := by
    rw [hF_eq]
    exact hK.comp_mul_left' h2pi_ne
  have hinv := congrFun
    ((profile_continuous hn p θ).fourierInv_fourier_eq (profile_integrable hn hp θ) hF_int) u
  rw [Real.fourierInv_eq'] at hinv
  have hscale := MeasureTheory.Measure.integral_comp_mul_left
    (fun y : ℝ => kern n p θ y * Complex.exp (-(((y * u : ℝ) : ℂ) * Complex.I)))
    (-2 * Real.pi)
  have hmatch :
      (∫ ξ : ℝ, Complex.exp (((2 * Real.pi * inner ℝ ξ u : ℝ) : ℂ) * Complex.I) •
          𝓕 (profile n p θ) ξ) =
        ∫ ξ : ℝ, kern n p θ (-2 * Real.pi * ξ) *
          Complex.exp (-((((-2 * Real.pi * ξ) * u : ℝ) : ℂ) * Complex.I)) := by
    congr 1
    funext ξ
    rw [hF_eq, smul_eq_mul, mul_comm, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  rw [hmatch, hscale] at hinv
  have habs : |(-2 * Real.pi)⁻¹| = (2 * Real.pi)⁻¹ := by
    rw [abs_inv, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos]
  rw [habs, Complex.real_smul] at hinv
  have hdiv :
      (((2 * Real.pi)⁻¹ : ℝ) : ℂ) *
          (∫ y : ℝ, kern n p θ y * Complex.exp (-(((y * u : ℝ) : ℂ) * Complex.I))) =
        (∫ y : ℝ, kern n p θ y * Complex.exp (-(((y * u : ℝ) : ℂ) * Complex.I))) /
          (2 * (Real.pi : ℂ)) := by
    push_cast
    rw [div_eq_inv_mul]
  rw [← hdiv]
  exact hinv

private lemma inversion_identity {n η : ℝ} (hn : 0 < n) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (j : ℕ) (θ : ℝ) (Bfn Tfn : ℝ → ℂ)
    (hB_int : IntegrableOn Bfn (Set.Ioi (0 : ℝ)))
    (hT_eq : ∀ y : ℝ, Tfn y =
      ∫ u : ℝ in Set.Ioi (0 : ℝ), Complex.exp (-(((y * u : ℝ) : ℂ) * Complex.I)) * Bfn u) :
    (∫ u : ℝ in Set.Ioi (0 : ℝ),
      let x := Real.exp u / n
      Bfn u * ((x ^ (1 + η + (j : ℝ)) : ℝ) : ℂ) *
        Complex.exp ((-84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) * (x : ℂ))) =
      (∫ y : ℝ, Tfn y * kern n (1 + η + (j : ℝ)) θ y) / (2 * (Real.pi : ℂ)) := by
  set p : ℝ := 1 + η + (j : ℝ)
  have hK_int : Integrable (kern n p θ) := kern_integrable hn hη hη' j θ
  have hbase :
      Integrable (fun q : ℝ × ℝ => kern n p θ q.1 * Bfn q.2)
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    hK_int.mul_prod hB_int
  have hphase_meas :
      Measurable (fun q : ℝ × ℝ => Complex.exp (-(((q.1 * q.2 : ℝ) : ℂ) * Complex.I))) := by
    fun_prop
  have hprod :
      Integrable
        (fun q : ℝ × ℝ =>
          Bfn q.2 * (kern n p θ q.1 * Complex.exp (-(((q.1 * q.2 : ℝ) : ℂ) * Complex.I))))
        (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hprod' :
        Integrable
          (fun q : ℝ × ℝ =>
            (kern n p θ q.1 * Bfn q.2) *
              Complex.exp (-(((q.1 * q.2 : ℝ) : ℂ) * Complex.I)))
          (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
      refine hbase.norm.mono' (hbase.aestronglyMeasurable.mul hphase_meas.aestronglyMeasurable)
        (.of_forall fun q => ?_)
      have hnorm : ‖Complex.exp (-(((q.1 * q.2 : ℝ) : ℂ) * Complex.I))‖ = 1 := by
        simp [Complex.norm_exp, Complex.mul_re]
      rw [norm_mul, hnorm, mul_one]
    refine hprod'.congr (.of_forall fun q => ?_)
    ring
  have hinner (y : ℝ) :
      Tfn y * kern n p θ y =
        ∫ u : ℝ in Set.Ioi (0 : ℝ),
          Bfn u * (kern n p θ y * Complex.exp (-(((y * u : ℝ) : ℂ) * Complex.I))) := by
    rw [hT_eq y, ← MeasureTheory.integral_mul_const]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro u _
    ring
  have hswap :
      (∫ y : ℝ, Tfn y * kern n p θ y) =
        ∫ u : ℝ in Set.Ioi (0 : ℝ),
          Bfn u * (∫ y : ℝ, kern n p θ y * Complex.exp (-(((y * u : ℝ) : ℂ) * Complex.I))) := by
    simp_rw [hinner]
    rw [MeasureTheory.integral_integral_swap hprod]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro u _
    dsimp only
    rw [MeasureTheory.integral_const_mul]
  rw [hswap, ← MeasureTheory.integral_div]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only
  rw [mul_div_assoc, kern_inversion hn hη hη' j θ u]
  dsimp only [profile, X, rate, p]
  have hneg : -((84 : ℂ) - 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I) =
      -84 + 2 * (Real.pi : ℂ) * (θ : ℂ) * Complex.I := by ring
  rw [hneg, mul_assoc]

end

end ConcOneVarZeroInv

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedOneVariableZeroInversion : (by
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
    GRH → ∀ (q N j : ℕ) [NeZero q], 3 ≤ q → 2 ≤ N →
      ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
      ∀ (R η θ : ℝ), 0 ≤ R → 0 < η → η ≤ 1/16 →
        MeasureTheory.Integrable (fun y : ℝ => (1+|y|)*‖K N j η θ y‖) ∧
        J q N χ j R η θ =
          (∫ y : ℝ, T q χ R η y*K N j η θ y)/(2*(Real.pi : ℂ))) := by
  classical
  intro GRH point G P M D K₁ m Z B T sinc w W J K₂ hGRH q N j _ hq hN χ hp R η θ hR hη hη'
  have hn : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK_eq : K₂ N j η θ = ConcOneVarZeroInv.kern (N : ℝ) (1 + η + (j : ℝ)) θ := rfl
  refine ⟨?_, ?_⟩
  · rw [hK_eq]
    exact ConcOneVarZeroInv.kern_weighted_integrable hn hη hη' j θ
  · obtain ⟨hB_int, _, hT_eq⟩ :=
      Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroLaplaceDensity
        hGRH q hq χ hp R η hR hη hη'
    exact ConcOneVarZeroInv.inversion_identity hn hη hη' j θ _ _ hB_int hT_eq
