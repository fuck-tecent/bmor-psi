import Mathlib
import Conjectures.Goldbach.SpectralLargeSieveAndDeshouillersIwaniec.KernelMellin

/-!
# The Mellin transform Ktilde of D_s and its vertical-line bounds (Lemma A.4)

* `Cint p q` = int (1+iu)^(-p) (1-iu)^(-q) du (Cauchy's integral).
* `Ktilde s v` = (2 pi)^(-2v-2) Gamma(v) Gamma(v+2) Cint (s+v+2) (s-v): the expression the
  computation of Prop. A.3 produces before Cauchy's Beta evaluation.
* `Iint`: the absolute-value majorant of Cauchy's integral; its size e^(pi |tau|) |tau|^(-2 sigma - 1).
* Gamma ratio bounds on vertical lines by the Beta integral (no Stirling formula).
* `Ktilde_L1_bound` (K4).
-/

namespace DISoft

open Complex MeasureTheory Set Filter Topology

noncomputable section

/-- Cauchy's integral C(p,q) = int_R (1+iu)^(-p) (1-iu)^(-q) du. -/
def Cint (p q : ℂ) : ℂ := ∫ u : ℝ, (1 + I * u) ^ (-p) * (1 - I * u) ^ (-q)

/-- The Mellin transform of D_s = K_s - A(s) on -1 < Re v < 0 (bilinear_norms.md, A.3, in the form
before the evaluation of Cauchy's integral). -/
def Ktilde (s v : ℂ) : ℂ :=
  (2 * (Real.pi : ℂ)) ^ (-2 * v - 2) * Complex.Gamma v * Complex.Gamma (v + 2) *
    Cint (s + v + 2) (s - v)

lemma one_add_I_mul_ne_zero' (u : ℝ) : (1 : ℂ) + I * u ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this

lemma one_sub_I_mul_eq (u : ℝ) : (1 : ℂ) - I * u = 1 + I * ((-u : ℝ) : ℂ) := by
  push_cast
  ring

lemma arg_one_add_I_mul (u : ℝ) : Complex.arg (1 + I * u) = Real.arctan u := by
  have hre : 0 < (1 + I * (u : ℂ)).re := by simp
  have hb := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))
  have ht := Complex.tan_arg (1 + I * (u : ℂ))
  simp only [add_re, one_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_zero, add_zero, add_im, one_im, mul_im, one_mul, zero_add, div_one] at ht
  have := Real.arctan_tan hb.1 hb.2
  rw [ht] at this
  exact this.symm

lemma norm_one_add_I_mul (u : ℝ) : ‖(1 : ℂ) + I * u‖ = Real.sqrt (1 + u ^ 2) := by
  rw [show (1 : ℂ) + I * u = ((1 : ℝ) : ℂ) + (u : ℝ) * I by push_cast; ring, Complex.norm_add_mul_I]
  ring_nf

lemma norm_cint_integrand (p q : ℂ) (u : ℝ) :
    ‖(1 + I * (u : ℂ)) ^ (-p) * (1 - I * u) ^ (-q)‖ =
      (1 + u ^ 2) ^ (-(p.re + q.re) / 2) * Real.exp (Real.arctan u * (p.im - q.im)) := by
  rw [one_sub_I_mul_eq u, norm_mul, norm_cpow_of_ne_zero (one_add_I_mul_ne_zero' u),
    norm_cpow_of_ne_zero (one_add_I_mul_ne_zero' (-u)), norm_one_add_I_mul, norm_one_add_I_mul,
    arg_one_add_I_mul, arg_one_add_I_mul, neg_sq, Real.arctan_neg]
  have hb : 0 < 1 + u ^ 2 := by positivity
  have hs : Real.sqrt (1 + u ^ 2) ^ (-p).re * Real.sqrt (1 + u ^ 2) ^ (-q).re =
      (1 + u ^ 2) ^ (-(p.re + q.re) / 2) := by
    rw [← Real.rpow_add (Real.sqrt_pos.mpr hb), Real.sqrt_eq_rpow, ← Real.rpow_mul hb.le]
    congr 1
    simp
    ring
  rw [div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg, ← Real.exp_neg]
  calc Real.sqrt (1 + u ^ 2) ^ (-p).re * Real.exp (-(Real.arctan u * (-p).im)) *
        (Real.sqrt (1 + u ^ 2) ^ (-q).re * Real.exp (-(-Real.arctan u * (-q).im)))
      = (Real.sqrt (1 + u ^ 2) ^ (-p).re * Real.sqrt (1 + u ^ 2) ^ (-q).re) *
          Real.exp (-(Real.arctan u * (-p).im) + -(-Real.arctan u * (-q).im)) := by
        rw [Real.exp_add]; ring
    _ = _ := by
        rw [hs]
        congr 2
        simp
        ring

/-- The majorant of Cauchy's integral: int (1+u^2)^(-(sigma+1)) e^(2 tau arctan u) du. -/
def Iint (σ τ : ℝ) : ℝ := ∫ u : ℝ, (1 + u ^ 2) ^ (-(σ + 1)) * Real.exp (Real.arctan u * (2 * τ))

lemma norm_Cint_le_Iint (s v : ℂ) :
    ‖Cint (s + v + 2) (s - v)‖ ≤ Iint s.re v.im := by
  unfold Cint Iint
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  congr 1
  funext u
  rw [norm_cint_integrand]
  have e1 : -((s + v + 2).re + (s - v).re) / 2 = -(s.re + 1) := by simp; ring
  have e2 : (s + v + 2).im - (s - v).im = 2 * v.im := by simp; ring
  rw [e1, e2]

lemma arctan_mul_le (u τ : ℝ) : Real.arctan u * (2 * τ) ≤ Real.pi * |τ| := by
  have h1 := Real.neg_pi_div_two_lt_arctan u
  have h2 := Real.arctan_lt_pi_div_two u
  have h3 : |Real.arctan u| ≤ Real.pi / 2 := abs_le.mpr ⟨h1.le, h2.le⟩
  calc Real.arctan u * (2 * τ) ≤ |Real.arctan u * (2 * τ)| := le_abs_self _
    _ = |Real.arctan u| * (2 * |τ|) := by rw [abs_mul, abs_mul, abs_two]
    _ ≤ Real.pi / 2 * (2 * |τ|) := by gcongr
    _ = Real.pi * |τ| := by ring

lemma integrable_Iint_integrand {σ : ℝ} (hσ : 0 ≤ σ) (τ : ℝ) :
    Integrable (fun u : ℝ => (1 + u ^ 2) ^ (-(σ + 1)) * Real.exp (Real.arctan u * (2 * τ))) := by
  have h := (integrable_one_add_sq_rpow (σ := σ + 1) (by linarith)).mul_const
    (Real.exp (Real.pi * |τ|))
  refine h.mono' (by fun_prop) (Eventually.of_forall (fun u => ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (arctan_mul_le u τ)) (by positivity)

lemma Iint_nonneg (σ τ : ℝ) : 0 ≤ Iint σ τ :=
  integral_nonneg (fun u => by positivity)

/-- Crude bound: I(sigma, tau) <= pi e^(pi |tau|). -/
lemma Iint_le_crude {σ : ℝ} (hσ : 0 ≤ σ) (τ : ℝ) :
    Iint σ τ ≤ Real.pi * Real.exp (Real.pi * |τ|) := by
  unfold Iint
  have key : ∀ u : ℝ, (1 + u ^ 2) ^ (-(σ + 1)) * Real.exp (Real.arctan u * (2 * τ)) ≤
      (1 + u ^ 2)⁻¹ * Real.exp (Real.pi * |τ|) := fun u => by
    have hb : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    have e1 : (1 + u ^ 2) ^ (-(σ + 1)) ≤ (1 + u ^ 2)⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
    exact mul_le_mul e1 (Real.exp_le_exp.mpr (arctan_mul_le u τ)) (by positivity) (by positivity)
  have h := integral_mono (integrable_Iint_integrand hσ τ)
    (integrable_inv_one_add_sq.mul_const _) key
  rw [integral_mul_const, integral_univ_inv_one_add_sq] at h
  exact h

lemma Iint_neg (σ τ : ℝ) : Iint σ (-τ) = Iint σ τ := by
  unfold Iint
  rw [← integral_neg_eq_self]
  congr 1
  funext u
  rw [neg_sq, Real.arctan_neg]
  ring_nf

/-! ## Decay of the majorant: I(sigma, tau) << e^(pi tau) tau^(-(2 sigma + 1)) -/

lemma half_le_arctan {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : y / 2 ≤ Real.arctan y := by
  have hx0 : 0 ≤ y / 2 := by linarith
  have hc : 1 / 2 ≤ Real.cos (y / 2) := by
    have := Real.one_sub_sq_div_two_le_cos (x := y / 2)
    nlinarith
  have hs := Real.sin_le hx0
  have htan : Real.tan (y / 2) ≤ y := by
    rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith)]
    nlinarith
  have hpi := Real.pi_gt_three
  calc y / 2 = Real.arctan (Real.tan (y / 2)) :=
        (Real.arctan_tan (by linarith) (by linarith)).symm
    _ ≤ Real.arctan y := Real.arctan_strictMono.monotone htan

lemma arctan_mul_le_large {u τ : ℝ} (hu : 1 ≤ u) (hτ : 0 ≤ τ) :
    Real.arctan u * (2 * τ) ≤ Real.pi * τ - τ / u := by
  have hu0 : 0 < u := by linarith
  have h1 := Real.arctan_inv_of_pos hu0
  have h2 := half_le_arctan (inv_nonneg.mpr hu0.le) (inv_le_one_of_one_le₀ hu)
  have h3 : Real.arctan u ≤ Real.pi / 2 - u⁻¹ / 2 := by linarith
  calc Real.arctan u * (2 * τ) ≤ (Real.pi / 2 - u⁻¹ / 2) * (2 * τ) :=
        mul_le_mul_of_nonneg_right h3 (by linarith)
    _ = Real.pi * τ - τ / u := by field_simp

lemma arctan_mul_le_small {u τ : ℝ} (hu : u ≤ 1) (hτ : 0 ≤ τ) :
    Real.arctan u * (2 * τ) ≤ Real.pi / 2 * τ := by
  have h := Real.arctan_strictMono.monotone hu
  rw [Real.arctan_one] at h
  nlinarith

/-- The auxiliary majorant on (0, oo): N! for x <= 1, x^(-3) for x > 1. -/
def hMaj (N : ℕ) (x : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun _ => ((2 * N + 2).factorial : ℝ)) x +
    (Ioi (1 : ℝ)).indicator (fun x => x ^ (-3 : ℝ)) x

lemma integrableOn_hMaj (N : ℕ) : IntegrableOn (hMaj N) (Ioi 0) := by
  have i1 : Integrable ((Ioc (0 : ℝ) 1).indicator (fun _ => ((2 * N + 2).factorial : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
  have i2 : Integrable ((Ioi (1 : ℝ)).indicator (fun x : ℝ => x ^ (-3 : ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos)
  exact (i1.add i2).integrableOn

lemma sq_rpow_eq (x r : ℝ) (hx : 0 ≤ x) : (x ^ 2) ^ r = x ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

lemma exp_neg_inv_le {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.exp (-(1 / x)) ≤ (k.factorial : ℝ) * x ^ k := by
  have h := Real.pow_div_factorial_le_exp (x := 1 / x) (by positivity) k
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  rw [div_le_iff₀ hk, one_div, inv_pow] at h
  have hxk : 0 < x ^ k := by positivity
  calc (1 : ℝ) = (x ^ k)⁻¹ * x ^ k := by field_simp
    _ ≤ Real.exp x⁻¹ * k.factorial * x ^ k := by
        have := mul_le_mul_of_nonneg_right h hxk.le
        linarith
    _ = (k.factorial : ℝ) * x ^ k * Real.exp (1 / x) := by rw [one_div]; ring

lemma maj_pointwise {N : ℕ} {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ N) {x : ℝ} (hx : 0 < x) :
    (x ^ 2) ^ (-(σ + 1)) * Real.exp (-(1 / x)) ≤ hMaj N x := by
  unfold hMaj
  have hx2 : 0 < x ^ 2 := by positivity
  rcases le_or_gt x 1 with hx1 | hx1
  · have hin : x ∈ Ioc (0 : ℝ) 1 := ⟨hx, hx1⟩
    have hout : x ∉ Ioi (1 : ℝ) := fun h => by simp at h; linarith
    rw [indicator_of_mem hin, indicator_of_notMem hout, add_zero]
    have he := exp_neg_inv_le hx (2 * N + 2)
    have hp : (x ^ 2) ^ (-(σ + 1)) * x ^ (2 * N + 2) ≤ 1 := by
      rw [show x ^ (2 * N + 2) = (x ^ 2) ^ ((N + 1 : ℕ) : ℝ) by
        rw [Real.rpow_natCast, ← pow_mul]; ring_nf, ← Real.rpow_add hx2]
      apply Real.rpow_le_one hx2.le (by nlinarith)
      push_cast
      linarith
    calc (x ^ 2) ^ (-(σ + 1)) * Real.exp (-(1 / x))
        ≤ (x ^ 2) ^ (-(σ + 1)) * (((2 * N + 2).factorial : ℝ) * x ^ (2 * N + 2)) :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = ((2 * N + 2).factorial : ℝ) * ((x ^ 2) ^ (-(σ + 1)) * x ^ (2 * N + 2)) := by ring
      _ ≤ ((2 * N + 2).factorial : ℝ) * 1 := by
          gcongr
      _ = _ := mul_one _
  · have hout : x ∉ Ioc (0 : ℝ) 1 := fun h => by linarith [h.2]
    rw [indicator_of_notMem hout, indicator_of_mem (show x ∈ Ioi (1 : ℝ) from hx1), zero_add]
    have he : Real.exp (-(1 / x)) ≤ 1 := Real.exp_le_one_iff.mpr (by
      have : 0 < 1 / x := by positivity
      linarith)
    rw [sq_rpow_eq x _ hx.le]
    calc x ^ (2 * -(σ + 1)) * Real.exp (-(1 / x)) ≤ x ^ (2 * -(σ + 1)) * 1 :=
          mul_le_mul_of_nonneg_left he (by positivity)
      _ = x ^ (2 * -(σ + 1)) := mul_one _
      _ ≤ x ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by linarith)

lemma integrableOn_kernel_aux {N : ℕ} {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ N) :
    IntegrableOn (fun x : ℝ => (x ^ 2) ^ (-(σ + 1)) * Real.exp (-(1 / x))) (Ioi 0) := by
  refine (integrableOn_hMaj N).mono' (by fun_prop) ?_
  refine (ae_restrict_mem measurableSet_Ioi).mono (fun x (hx : 0 < x) => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact maj_pointwise h1 h2 hx

/-- The constant H_N = int hMaj N. -/
def HN (N : ℕ) : ℝ := ∫ x in Ioi (0 : ℝ), hMaj N x

lemma G_le_HN {N : ℕ} {σ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ N) :
    ∫ x in Ioi (0 : ℝ), (x ^ 2) ^ (-(σ + 1)) * Real.exp (-(1 / x)) ≤ HN N := by
  refine setIntegral_mono_on (integrableOn_kernel_aux h1 h2) (integrableOn_hMaj N)
    measurableSet_Ioi (fun x (hx : 0 < x) => maj_pointwise h1 h2 hx)

lemma scaled_integral {σ τ : ℝ} (hτ : 0 < τ) :
    ∫ u in Ioi (0 : ℝ), (u ^ 2) ^ (-(σ + 1)) * Real.exp (-(τ / u)) =
      τ * (τ ^ 2) ^ (-(σ + 1)) *
        ∫ x in Ioi (0 : ℝ), (x ^ 2) ^ (-(σ + 1)) * Real.exp (-(1 / x)) := by
  have h := integral_comp_mul_left_Ioi (fun u : ℝ => (u ^ 2) ^ (-(σ + 1)) * Real.exp (-(τ / u)))
    0 hτ
  rw [mul_zero, smul_eq_mul] at h
  have h' : ∫ x in Ioi (0 : ℝ), ((τ * x) ^ 2) ^ (-(σ + 1)) * Real.exp (-(τ / (τ * x))) =
      (τ ^ 2) ^ (-(σ + 1)) * ∫ x in Ioi (0 : ℝ), (x ^ 2) ^ (-(σ + 1)) * Real.exp (-(1 / x)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun x (hx : 0 < x) => ?_)
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity),
      show τ / (τ * x) = 1 / x by field_simp]
    ring
  rw [h'] at h
  have hτ' : τ ≠ 0 := hτ.ne'
  rw [eq_inv_mul_iff_mul_eq₀ hτ'] at h
  rw [← h]
  ring

lemma integrableOn_scaled {N : ℕ} {σ τ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ N) (hτ : 0 < τ) :
    IntegrableOn (fun u : ℝ => (u ^ 2) ^ (-(σ + 1)) * Real.exp (-(τ / u))) (Ioi 0) := by
  have key : IntegrableOn (fun x : ℝ => (fun u : ℝ => (u ^ 2) ^ (-(σ + 1)) *
      Real.exp (-(τ / u))) (τ * x)) (Ioi 0) := by
    refine Integrable.congr ((integrableOn_kernel_aux h1 h2).const_mul ((τ ^ 2) ^ (-(σ + 1))))
      ((ae_restrict_mem measurableSet_Ioi).mono (fun x (hx : 0 < x) => ?_))
    simp only
    rw [mul_pow, Real.mul_rpow (by positivity) (by positivity),
      show τ / (τ * x) = 1 / x by field_simp]
    ring
  have h := (integrableOn_Ioi_comp_mul_left_iff
    (fun u : ℝ => (u ^ 2) ^ (-(σ + 1)) * Real.exp (-(τ / u))) 0 hτ).mp key
  rwa [mul_zero] at h

/-- I(sigma, tau) <= pi e^(pi tau / 2) + e^(pi tau) tau (tau^2)^(-(sigma+1)) H_N for tau > 0. -/
theorem Iint_le_decay {N : ℕ} {σ τ : ℝ} (h1 : 1 / 2 ≤ σ) (h2 : σ ≤ N) (hτ : 0 < τ) :
    Iint σ τ ≤ Real.pi * Real.exp (Real.pi / 2 * τ) +
      Real.exp (Real.pi * τ) * (τ * (τ ^ 2) ^ (-(σ + 1)) * HN N) := by
  unfold Iint
  set g : ℝ → ℝ := fun u => (u ^ 2) ^ (-(σ + 1)) * Real.exp (-(τ / u)) with hg
  have hpt : ∀ u : ℝ, (1 + u ^ 2) ^ (-(σ + 1)) * Real.exp (Real.arctan u * (2 * τ)) ≤
      (1 + u ^ 2)⁻¹ * Real.exp (Real.pi / 2 * τ) +
        (Ioi (1 : ℝ)).indicator (fun u => Real.exp (Real.pi * τ) * g u) u := by
    intro u
    have hb : 1 ≤ 1 + u ^ 2 := by nlinarith [sq_nonneg u]
    rcases le_or_gt u 1 with hu | hu
    · rw [indicator_of_notMem (show u ∉ Ioi (1 : ℝ) from fun h => by simp at h; linarith), add_zero]
      have e1 : (1 + u ^ 2) ^ (-(σ + 1)) ≤ (1 + u ^ 2)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hb (by linarith)
      exact mul_le_mul e1 (Real.exp_le_exp.mpr (arctan_mul_le_small hu hτ.le)) (by positivity)
        (by positivity)
    · rw [indicator_of_mem (show u ∈ Ioi (1 : ℝ) from hu)]
      have hu0 : 0 < u := by linarith
      have e1 : (1 + u ^ 2) ^ (-(σ + 1)) ≤ (u ^ 2) ^ (-(σ + 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have e2 : Real.exp (Real.arctan u * (2 * τ)) ≤ Real.exp (Real.pi * τ) * Real.exp (-(τ / u)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith [arctan_mul_le_large hu.le hτ.le])
      have h0 : 0 ≤ (1 + u ^ 2)⁻¹ * Real.exp (Real.pi / 2 * τ) := by positivity
      calc (1 + u ^ 2) ^ (-(σ + 1)) * Real.exp (Real.arctan u * (2 * τ))
          ≤ (u ^ 2) ^ (-(σ + 1)) * (Real.exp (Real.pi * τ) * Real.exp (-(τ / u))) :=
            mul_le_mul e1 e2 (by positivity) (by positivity)
        _ = Real.exp (Real.pi * τ) * g u := by rw [hg]; ring
        _ ≤ _ := le_add_of_nonneg_left h0
  have hi1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹ * Real.exp (Real.pi / 2 * τ)) :=
    integrable_inv_one_add_sq.mul_const _
  have hgi : IntegrableOn g (Ioi 0) := integrableOn_scaled h1 h2 hτ
  have hi2 : Integrable ((Ioi (1 : ℝ)).indicator (fun u => Real.exp (Real.pi * τ) * g u)) := by
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (hgi.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul _
  have hmono := integral_mono (integrable_Iint_integrand (by linarith) τ) (hi1.add hi2) hpt
  simp only [Pi.add_apply] at hmono
  rw [integral_add hi1 hi2, integral_mul_const, integral_univ_inv_one_add_sq,
    integral_indicator measurableSet_Ioi, integral_const_mul] at hmono
  have hsub : ∫ u in Ioi (1 : ℝ), g u ≤ ∫ u in Ioi (0 : ℝ), g u :=
    setIntegral_mono_set hgi ((ae_restrict_mem measurableSet_Ioi).mono
      (fun u (hu : 0 < u) => by rw [hg]; positivity))
      (Eventually.of_forall (fun u (hu : u ∈ Ioi (1 : ℝ)) =>
        (Ioi_subset_Ioi zero_le_one hu : u ∈ Ioi (0 : ℝ))))
  rw [hg, scaled_integral hτ] at hsub
  have hG := G_le_HN h1 h2
  have hc : 0 ≤ τ * (τ ^ 2) ^ (-(σ + 1)) := by positivity
  have h3 : ∫ u in Ioi (1 : ℝ), g u ≤ τ * (τ ^ 2) ^ (-(σ + 1)) * HN N :=
    hsub.trans (mul_le_mul_of_nonneg_left hG hc)
  calc _ ≤ Real.pi * Real.exp (Real.pi / 2 * τ) +
        Real.exp (Real.pi * τ) * ∫ u in Ioi (1 : ℝ), g u := hmono
    _ ≤ _ := by gcongr

end

end DISoft
