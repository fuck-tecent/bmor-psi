import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticInversion
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.PrimeArcSum
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.Library.CircleMethod
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.SingularSeries

section
namespace KawadaQuarticTail
open MeasureTheory Set Finset Filter FourierTransform
open KawadaQuarticIntegral KawadaQuarticInversion
noncomputable section

/- The integration by parts inequality follows WaringSingularIntegral.lean in
the project's HardyLittlewood1922WaringAsymptoticMajorMinor module. -/
private theorem norm_weighted_derivative_le {a b : ℝ} (hab : a ≤ b)
    (g g' : ℝ → ℝ) (f f' : ℝ → ℂ)
    (hg : ∀ x ∈ uIcc a b, HasDerivAt g (g' x) x)
    (hf : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hgi : IntervalIntegrable g' volume a b) (hfi : IntervalIntegrable f' volume a b)
    (hgn : ∀ x ∈ uIcc a b, 0 ≤ g x) (hgn' : ∀ x ∈ uIcc a b, g' x ≤ 0)
    (hfn : ∀ x, ‖f x‖ = 1) : ‖∫ x in a..b, (g x : ℂ) * f' x‖ ≤ 2 * g a := by
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun x hx => (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hg x hx)).hasDerivWithinAt)
    (fun x hx => (hf x hx).hasDerivWithinAt)
    ⟨Complex.ofRealCLM.integrable_comp hgi.1, Complex.ofRealCLM.integrable_comp hgi.2⟩ hfi
  have hdiff : ‖∫ x in a..b, (g' x : ℂ) * f x‖ ≤ g a - g b := by
    calc
      _ ≤ ∫ x in a..b, ‖(g' x : ℂ) * f x‖ := intervalIntegral.norm_integral_le_integral_norm hab
      _ = ∫ x in a..b, -g' x := intervalIntegral.integral_congr fun x hx => by
        simp [hfn, abs_of_nonpos (hgn' x hx)]
      _ = _ := by rw [intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hg hgi]; ring
  change (∫ x in a..b, (g x : ℂ) * f' x) = _ at hparts
  rw [hparts]
  calc
    _ ≤ ‖(g b : ℂ) * f b - (g a : ℂ) * f a‖ + ‖∫ x in a..b, (g' x : ℂ) * f x‖ := norm_sub_le _ _
    _ ≤ (‖(g b : ℂ) * f b‖ + ‖(g a : ℂ) * f a‖) + (g a - g b) := add_le_add (norm_sub_le _ _) hdiff
    _ = _ := by simp [hfn, abs_of_nonneg (hgn a left_mem_uIcc), abs_of_nonneg (hgn b right_mem_uIcc)]; ring

private lemma phase_norm (b x : ℝ) : ‖phase b x‖ = 1 := Circle.norm_coe _

theorem dyadic_trivial {R : ℝ} (hR : 1 < R) (b : ℝ) :
    ‖dyadicIntegral R b‖ ≤ R / Real.log R := by
  have hle : R ≤ 2*R := by linarith
  calc
    _ ≤ (Real.log R)⁻¹ * |2*R - R| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x hx
      rw [uIoc_of_le hle] at hx
      have hx1 := hR.trans hx.1
      simp only [norm_div, phase_norm, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.log_pos hx1), one_div]
      exact inv_anti₀ (Real.log_pos hR) (Real.log_le_log (by linarith) hx.1.le)
    _ = _ := by rw [abs_of_nonneg (by linarith)]; ring

theorem dyadic_decay {R b : ℝ} (hR : 1 < R) (hb : b ≠ 0) :
    ‖dyadicIntegral R b‖ ≤ 1 / (|b| * R^3 * Real.log R) := by
  let g (x : ℝ) := (x^3 * Real.log x)⁻¹
  let dg (x : ℝ) := -(3*x^2 * Real.log x + x^3 * x⁻¹) / (x^3 * Real.log x)^2
  let f (x : ℝ) := phase b (x^4)
  let c : ℂ := 8 * Real.pi * Complex.I * (b:ℂ)
  let df (x : ℝ) := c * (x:ℂ)^3 * f x
  have hle : R ≤ 2*R := by linarith
  have h1 (x : ℝ) (hx : x ∈ uIcc R (2*R)) : 1 < x := by
    rw [uIcc_of_le hle] at hx
    exact hR.trans_le hx.1
  have hg (x : ℝ) (hx : x ∈ uIcc R (2*R)) : HasDerivAt g (dg x) x := by
    have h := h1 x hx
    have h0 : 0 < x := by linarith
    have hd := ((hasDerivAt_pow 3 x).mul (Real.hasDerivAt_log h0.ne')).inv
      (mul_pos (pow_pos h0 3) (Real.log_pos h)).ne'
    convert hd using 1
  have hf (x : ℝ) : HasDerivAt f (df x) x := by
    have hd := (Real.hasDerivAt_fourierChar (x^4*b)).scomp x ((hasDerivAt_pow 4 x).mul_const b)
    apply hd.congr_deriv
    simp [f, df, c, phase, Complex.real_smul]
    ring
  have hcont : Continuous f := by
    apply continuous_subtype_val.comp
    exact Real.continuous_fourierChar.comp (by fun_prop)
  have hdgc : ContinuousOn dg (uIcc R (2*R)) := by
    intro x hx
    have hx1 := h1 x hx
    have hx0 : x ≠ 0 := by linarith
    have hlg := (Real.log_pos hx1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold dg
    fun_prop (disch := positivity)
  have hdfc : Continuous df := (continuous_const.mul (Complex.continuous_ofReal.pow _)).mul hcont
  have h := norm_weighted_derivative_le hle g dg f df hg (fun x _ => hf x)
    hdgc.intervalIntegrable (hdfc.intervalIntegrable _ _)
    (fun x hx => by have h := Real.log_pos (h1 x hx); have := h1 x hx; dsimp [g]; positivity)
    (fun x hx => by
      have hl := Real.log_pos (h1 x hx)
      have hx0 : 0 < x := lt_trans zero_lt_one (h1 x hx)
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    (fun x => phase_norm _ _)
  have hid : (∫ x in R..2*R, (g x : ℂ) * df x) = c * dyadicIntegral R b := by
    rw [dyadicIntegral, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x hx
    have hx1 := h1 x hx
    have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast (by linarith : x ≠ 0)
    have hl : (Real.log x : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hx1).ne'
    dsimp [f, df, g]
    push_cast
    field_simp
  rw [hid, norm_mul] at h
  have hc : 2*|b| ≤ ‖c‖ := by
    simp only [c, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one]
    nlinarith only [mul_nonneg (sub_nonneg.mpr Real.two_le_pi) (abs_nonneg b), abs_nonneg b]
  have hab := mul_le_mul_of_nonneg_right hc (norm_nonneg (dyadicIntegral R b))
  have hr0 : 0 < R := by linarith
  have hal : 0 < |b| := abs_pos.mpr hb
  have hlog := Real.log_pos hR
  unfold g at h
  apply (le_div_iff₀ (by positivity)).mpr
  have := (le_div_iff₀ (mul_pos (pow_pos hr0 3) hlog)).mp
    (show 2*|b| * ‖dyadicIntegral R b‖ ≤ 2/(R^3*Real.log R) by
      simpa [div_eq_mul_inv] using hab.trans h)
  linarith only [this]

/-- Exact integration of an inverse fourth-power majorant outside the central interval. -/
private theorem absolute_tail {f : ℝ → ℂ} {H C : ℝ} (hf : Integrable f) (hH : 0 < H)
    (hle : ∀ b : ℝ, H < |b| → ‖f b‖ ≤ C / |b|^4) :
    ‖(∫ b, f b) - ∫ b in -H..H, f b‖ ≤ 2*C/(3*H^3) := by
  have hright (g : ℝ → ℂ) (hg : Integrable g)
      (hb : ∀ b, H < b → ‖g b‖ ≤ C/b^4) : ‖∫ b in Ioi H, g b‖ ≤ C/(3*H^3) := by
    have he (t : ℝ) (ht : H < t) : C / t^4 = C * t^(-4 : ℝ) := by
      rw [Real.rpow_neg (hH.trans ht).le]
      norm_num [div_eq_mul_inv]
    have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) hH).const_mul C
    calc
      _ ≤ ∫ t in Ioi H, ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi H, C * t^(-4 : ℝ) :=
        setIntegral_mono_on hg.norm.integrableOn hi measurableSet_Ioi
          (fun t ht => (hb t ht).trans_eq (he t ht))
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-4:ℝ) < -1) hH]
        norm_num [Real.rpow_neg hH.le]
        ring
  have hr := hright f hf fun b hb =>
    (hle b (by simpa [abs_of_pos (hH.trans hb)] using hb)).trans_eq (by rw [abs_of_pos (hH.trans hb)])
  have hl := hright (fun b => f (-b)) hf.comp_neg (fun b hb => by
    simpa only [abs_neg, abs_of_pos (hH.trans hb)] using hle (-b)
      (by simpa only [abs_neg, abs_of_pos (hH.trans hb)] using hb))
  rw [integral_comp_neg_Ioi] at hl
  have hh : -H ≤ H := by linarith
  rw [intervalIntegral.integral_of_le hh, ← setIntegral_compl measurableSet_Ioc hf, compl_Ioc,
    setIntegral_union (Iic_disjoint_Ioi hh) measurableSet_Ioi hf.integrableOn hf.integrableOn]
  exact (norm_add_le _ _).trans ((add_le_add hl hr).trans_eq (by ring))

private lemma prod_thirteen {M : Type*} [CommMonoid M] (f : Fin 13 → M) :
    (∏ i, f i) = f 0 * f 1 * f 2 * ∏ j : Fin 10, f j.succ.succ.succ := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [mul_assoc]

def shortScale (P : ℝ) (j : Fin 10) : ℝ := scales P j.succ.succ.succ
def shortMass (P : ℝ) : ℝ := ∏ j : Fin 10, shortScale P j / Real.log (shortScale P j)
def integrand (P n b : ℝ) : ℂ := phase (-n) b *
  (dyadicIntegral P b * ∏ i, dyadicIntegral (scales P i) b)
def truncated (P n L : ℝ) : ℂ := ∫ b in -(L/P^4)..(L/P^4), integrand P n b

private lemma scales_gt {P : ℝ} (hP : 1 < P) (i : Fin 13) : 1 < scales P i := by
  apply Real.one_lt_rpow hP
  unfold exponent
  split_ifs <;> norm_num

private lemma first_scales (P : ℝ) : scales P 0 = P ∧ scales P 1 = P ∧ scales P 2 = P := by
  norm_num [scales, exponent]

private theorem integrand_integrable {P : ℝ} (hP : 1 < P) (n : ℝ) : Integrable (integrand P n) := by
  have he (b : ℝ) : integrand P n b = phase (-n) b * spectrum P (scales P) b := by
    simp [integrand, KawadaQuarticInversion.spectrum, transform_cut_eq_dyadic hP, fun i => transform_cut_eq_dyadic (scales_gt hP i)]
  simp_rw [show integrand P n = fun b => phase (-n) b * spectrum P (scales P) b from funext he]
  have hc : Continuous (phase (-n)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
  exact (spectrum_integrable _ hP (scales_gt hP)).bdd_mul hc.aestronglyMeasurable
    (.of_forall fun b => (phase_norm (-n) b).le)

private lemma integrand_decay {P b : ℝ} (hP : 1 < P) (n : ℝ) (hb : b ≠ 0) :
    ‖integrand P n b‖ ≤ (shortMass P / (P^3 * Real.log P)^4) / |b|^4 := by
  obtain ⟨h0,h1,h2⟩ := first_scales P
  rw [integrand, prod_thirteen, h0, h1, h2]
  simp only [norm_mul, phase_norm, one_mul, norm_prod]
  have hshort : (∏ j : Fin 10, ‖dyadicIntegral (scales P j.succ.succ.succ) b‖) ≤ shortMass P :=
    prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => dyadic_trivial (scales_gt hP _) b)
  have hfour := pow_le_pow_left₀ (norm_nonneg _) (dyadic_decay hP hb) 4
  calc
    _ = ‖dyadicIntegral P b‖^4 * ∏ j : Fin 10, ‖dyadicIntegral (scales P j.succ.succ.succ) b‖ := by ring
    _ ≤ (1 / (|b| * P^3 * Real.log P))^4 * shortMass P :=
      mul_le_mul hfour hshort (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Tail estimate at the cutoff LP⁻⁴, with all logarithmic weights retained.
This yields (5.19) with an additional factor (log P)⁻². -/
theorem tail_bound {P L : ℝ} (hP : 1 < P) (hL : 0 < L) (n : ℝ) :
    ‖(physicalIntegral P n (scales P) : ℂ) - truncated P n L‖ ≤
      2*shortMass P / (3*(Real.log P)^4*L^3) := by
  have hp0 : 0 < P := by linarith
  have hH : 0 < L/P^4 := by positivity
  have hh := absolute_tail (integrand_integrable hP n) hH
    (fun b hb => integrand_decay hP n (abs_pos.mp (hH.trans hb)))
  rw [show (∫ b, integrand P n b) = (physicalIntegral P n (scales P) : ℂ) from
    fourier_identification _ hP (scales_gt hP) n] at hh
  refine le_trans hh (le_of_eq ?_)
  field_simp

/-- The full archimedean scale, including the fourteen reciprocal logarithms. -/
def mainScale (P : ℝ) : ℝ := shortMass P / (Real.log P)^4

private lemma scale_ge_two {P : ℝ} (hP : 16 ≤ P) (i : Fin 13) : 2 ≤ scales P i := by
  have he : 1/4 ≤ exponent i := by
    unfold exponent
    split_ifs <;> norm_num
  calc
    (2:ℝ) = 16 ^ (1/4 : ℝ) := by
      rw [show (16:ℝ) = 2^4 by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]
      norm_num
    _ ≤ P ^ (1/4 : ℝ) := Real.rpow_le_rpow (by norm_num) hP (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) he

private lemma log_twice {R : ℝ} (hR : 2 ≤ R) : Real.log (2*R) ≤ 2*Real.log R := by
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_le_log (by norm_num) hR]

theorem full_lower {P : ℝ} (hP : 16 ≤ P) :
    mainScale P / 64^14 ≤ physicalIntegral P ((2*P)^4) (scales P) := by
  have hp1 : 1 < P := by linarith
  have hp0 : 0 < P := by linarith
  have hl := Real.log_pos hp1
  have hl2 := Real.log_pos (by linarith : 1 < 2*P)
  have hv (r : ℝ) (hr : 2 ≤ r) :
      (r / Real.log r)/64 ≤ r/(32*Real.log (2*r)) := by
    have h0 : 0 < r := by linarith
    have hlr := Real.log_pos (by linarith : 1 < r)
    have hlr2 := Real.log_pos (by linarith : 1 < 2*r)
    rw [div_div]
    apply div_le_div_of_nonneg_left h0.le (by positivity)
    linarith [log_twice hr]
  have hterm : (64*P^3*Real.log P)⁻¹ ≤ (32*P^3*Real.log (2*P))⁻¹ := by
    apply inv_anti₀ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (log_twice (by linarith : 2 ≤ P))
      (show 0 ≤ P^3 by positivity)]
  have hprod := prod_le_prod₀ (s := univ) (fun i _ =>
      show 0 ≤ (scales P i / Real.log (scales P i))/64 from by
        have := Real.log_pos (scales_gt hp1 i)
        have := scales_gt hp1 i
        positivity)
    (fun i _ => hv (scales P i) (scale_ge_two hP i))
  refine le_trans (le_of_eq ?_) ((mul_le_mul hterm hprod (by
    apply prod_nonneg
    intro i _
    have := scales_gt hp1 i
    have := Real.log_pos (scales_gt hp1 i)
    positivity) (by positivity)).trans (diminishing_ranges_lower_bound hP))
  obtain ⟨h0,h1,h2⟩ := first_scales P
  rw [prod_thirteen, h0, h1, h2, prod_div_distrib]
  simp only [prod_const, card_univ, Fintype.card_fin]
  unfold mainScale shortMass shortScale
  field_simp

/-- Positive lower bound on the real part of the actual truncated singular integral.
The cutoff is L/P⁴ and the constant is uniform for P ≥ 16 and L ≥ 64⁵. -/
theorem truncated_lower {P L : ℝ} (hP : 16 ≤ P) (hL : 64^5 ≤ L) :
    0 < mainScale P ∧ mainScale P / (2*64^14) ≤ (truncated P ((2*P)^4) L).re := by
  have hp1 : 1 < P := by linarith
  have hl := Real.log_pos hp1
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hm : 0 < shortMass P := by
    apply prod_pos
    intro i _
    have h := scales_gt hp1 i.succ.succ.succ
    exact div_pos (by simpa only [shortScale] using lt_trans zero_lt_one h) (Real.log_pos h)
  have hM : 0 < mainScale P := div_pos hm (by positivity)
  refine ⟨hM, ?_⟩
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64^5) hL 3
  have ha := tail_bound hp1 hLp ((2*P)^4)
  have hdiff := (Complex.re_le_norm _).trans ha
  rw [Complex.sub_re, Complex.ofReal_re] at hdiff
  have he : 2*shortMass P / (3*(Real.log P)^4*L^3) ≤ mainScale P/(2*64^14) := by
    unfold mainScale
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have heav : (2:ℝ)*(2*64^14) ≤ 3*L^3 := by norm_num at hpow ⊢; linarith
    nlinarith only [mul_le_mul_of_nonneg_left heav (mul_nonneg hm.le (pow_nonneg hl.le 4))]
  linarith only [full_lower hP, hdiff, he]

/-- The actual logarithmic cutoff chosen at the start of §5. -/
theorem paper_truncated_lower :
    ∀ᶠ P : ℝ in atTop, 0 < mainScale P ∧ mainScale P / (2*64^14) ≤
      (truncated P ((2*P)^4) ((Real.log P)^2000)).re := by
  filter_upwards [eventually_ge_atTop (16:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (64:ℝ)] with P hp hlog
  apply truncated_lower hp
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 64) hlog 5).trans
    (pow_le_pow_right₀ (by linarith) (by decide : 5 ≤ 2000))

end
end KawadaQuarticTail
end

section
namespace KawadaQuarticMajorArcs
open Finset Set MeasureTheory Filter FourierTransform
open AnalyticNumberTheory.AdditiveNumberTheory KawadaQuarticIntegral
open KawadaQuarticInversion KawadaQuarticTail
noncomputable section

def primeBlock (R : ℝ) : ℝ → ℂ := genExpSum (fun _ => 1) (fun p : ℕ => (p : ℤ)^4)
  ((Finset.Ioc ⌊R⌋₊ ⌊2*R⌋₊).filter Nat.Prime)

def gauss (q a : ℕ) : ℂ := KawadaGauss.unitGauss 4 q a / (q.totient : ℂ)

def fourteenScales (P : ℝ) : Fin 14 → ℝ := Fin.cons P (scales P)

def primeIntegrand (P : ℝ) (n : ℕ) (α : ℝ) : ℂ :=
  (∏ i, primeBlock (fourteenScales P i) α) * e (-α*(n:ℝ))

private lemma prime_bound {R : ℝ} (hR : 1 < R) (α : ℝ) : ‖primeBlock R α‖ ≤ 2*R := by
  have hcard := card_filter_le (s := Finset.Ioc ⌊R⌋₊ ⌊2*R⌋₊) (p := Nat.Prime)
  calc
    _ ≤ (((Finset.Ioc ⌊R⌋₊ ⌊2*R⌋₊).filter Nat.Prime).card : ℝ) := by
      simpa [primeBlock] using norm_genExpSum_le (fun _ : ℕ => (1:ℂ)) (fun p : ℕ => (p:ℤ)^4)
        ((Finset.Ioc ⌊R⌋₊ ⌊2*R⌋₊).filter Nat.Prime) α
    _ ≤ (⌊2*R⌋₊ : ℝ) := by exact_mod_cast hcard.trans (by rw [Nat.card_Ioc]; omega)
    _ ≤ 2*R := Nat.floor_le (by linarith)

private lemma gauss_bound {q : ℕ} (hq : 1 ≤ q) (a : ℕ) : ‖gauss q a‖ ≤ 1 := by
  have ht : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [gauss, norm_div, Complex.norm_natCast, div_le_one ht]
  exact KawadaGauss.PowerCase.norm_unitGauss_le_totient 4 q a

private lemma prod_error {ι : Type*} (s : Finset ι) (x y : ι → ℂ) (B : ι → ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hx : ∀ i, ‖x i‖ ≤ B i) (hy : ∀ i, ‖y i‖ ≤ B i)
    (hxy : ∀ i, ‖x i-y i‖ ≤ δ * B i) :
    ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ ≤ (s.card:ℝ) * δ * ∏ i ∈ s, B i := by
  classical
  have hB i := (norm_nonneg (x i)).trans (hx i)
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, prod_insert hi, card_insert_of_notMem hi, Nat.cast_add_one]
    have hprod : ‖∏ j ∈ s, y j‖ ≤ ∏ j ∈ s, B j := by
      rw [norm_prod]
      exact prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hy j)
    calc
      _ = ‖x i * ((∏ j ∈ s, x j) - ∏ j ∈ s, y j) +
            (x i-y i)*(∏ j ∈ s, y j)‖ := by congr 1; ring
      _ ≤ _ := norm_add_le _ _
      _ ≤ B i * ((s.card:ℝ)*δ*∏ j ∈ s, B j) + (δ*B i)*(∏ j ∈ s, B j) := by
        simp only [norm_mul]
        exact add_le_add (mul_le_mul (hx i) ih (norm_nonneg _) (hB i))
          (mul_le_mul (hxy i) hprod (norm_nonneg _) (mul_nonneg hδ (hB i)))
      _ = _ := by ring

private lemma phase_eq_e (b x : ℝ) : KawadaQuarticInversion.phase b x = e (x*b) := by
  simp only [KawadaQuarticInversion.phase, Real.fourierChar_apply, e]
  push_cast
  congr 1

private lemma gauss_phase_eq_e (x : ℝ) : KawadaGauss.phase x = e x := by
  unfold KawadaGauss.phase e
  congr 1
  ring

theorem primeBlock_eq_sum (R α : ℝ) :
    primeBlock R α = ∑ p ∈ KawadaWooley.primeDyadic R, KawadaWooley.oscillation 3 α p := by
  simp only [primeBlock,genExpSum,KawadaWooley.primeDyadic,KawadaWooley.oscillation,
    gauss_phase_eq_e,one_mul,Int.cast_pow,Int.cast_natCast]

theorem dyadic_eq_model (R b : ℝ) :
    dyadicIntegral R b = KawadaWooley.modelIntegral 3 R b := by
  unfold dyadicIntegral KawadaWooley.modelIntegral KawadaWooley.logPhase KawadaWooley.oscillation
  apply intervalIntegral.integral_congr
  intro x _
  simp only [phase_eq_e,gauss_phase_eq_e]
  rw [mul_comm (x^4) b]

/-- Connection to the single prime-progression estimate used by the paper. -/
theorem block_error_from_classes {R b E : ℝ} (q a : ℕ) (hq : 0 < q) (hqR : q ≤ R)
    (hE : 0 ≤ E) (h : ∀ r < q, Nat.Coprime r q →
      ‖KawadaWooley.classSum 3 q r R b -
        (q.totient:ℂ)⁻¹ * KawadaWooley.modelIntegral 3 R b‖ ≤ E) :
    ‖primeBlock R ((a:ℝ)/q+b) - gauss q a * dyadicIntegral R b‖ ≤ (q:ℝ)*E := by
  rw [primeBlock_eq_sum,dyadic_eq_model,gauss]
  exact KawadaWooley.sum_prime_arc_error 3 q a R b E hq hqR hE h

private lemma cont_dyadic {R : ℝ} (hR : 1 < R) : Continuous (dyadicIntegral R) := by
  rw [show dyadicIntegral R = fun b => 𝓕 (cut R) (-b) from funext fun b => by
    rw [← transform_cut_eq_dyadic hR, Real.fourierInv_eq_fourier_neg]]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ (cut_integrable hR)).comp continuous_neg

private lemma phase_split (P : ℝ) (n q a : ℕ) (b : ℝ) :
    (∏ i, gauss q a * dyadicIntegral (fourteenScales P i) b) *
        e (-((a:ℝ)/q+b)*(n:ℝ)) =
      KawadaGauss.normalizedFrequency 4 14 q n a * integrand P n b := by
  rw [prod_mul_distrib]
  simp only [prod_const, card_univ, Fintype.card_fin]
  rw [Fin.prod_univ_succ]
  simp only [fourteenScales, Fin.cons_zero, Fin.cons_succ, integrand, phase_eq_e,
    KawadaGauss.normalizedFrequency, gauss_phase_eq_e, gauss]
  rw [show -((a:ℝ)/q+b)*(n:ℝ) = -(a:ℝ)*n/q + b * -(n:ℝ) by ring, e_add]
  ring

set_option maxHeartbeats 800000 in
/-- The finite major-arc product, integrated over the actual disjoint arcs.
An error at most δ R in each unweighted prime sum is sufficient. -/
theorem finite_major_arc_assembly {P L δ : ℝ} (n : ℕ) (hP : 1 < P) (hL : 1 ≤ L)
    (hsep : 2*L^2 < P^4/L) (hδ : 0 ≤ δ)
    (hr : ∀ i, 1 < fourteenScales P i) (hlog : ∀ i, 1 ≤ Real.log (fourteenScales P i))
    (hpoint : ∀ i (q : ℕ), q ∈ majorArcDenoms L → ∀ a ∈ coprimeResidues q, ∀ b : ℝ,
      |b| ≤ L/P^4 →
      ‖primeBlock (fourteenScales P i) ((a:ℝ)/q+b) -
        gauss q a * dyadicIntegral (fourteenScales P i) b‖ ≤ δ * fourteenScales P i) :
    ‖majorArcIntegralFixed (primeIntegrand P n) L (P^4/L) -
      (∑ q ∈ majorArcDenoms L, KawadaGauss.singularTerm 4 14 q n) * truncated P n L‖ ≤
      (28 * 2^14) * δ * L^3 / P^4 * ∏ i, fourteenScales P i := by
  let R := fourteenScales P
  let H := P^4/L
  have hL0 : 0 < L := by linarith
  have hp0 : 0 < P := by linarith
  have hH : 0 < H := div_pos (pow_pos hp0 _) hL0
  have hwidth : 1/H = L/P^4 := by dsimp [H]; field_simp
  have hlo : -(1/H) ≤ 1/H := (neg_nonpos.mpr (by positivity)).trans (by positivity)
  let E := 14*δ * ∏ i, (2*R i)
  have hRi i : 0 < R i := zero_lt_one.trans (hr i)
  have hE : 0 ≤ E := mul_nonneg (by positivity) (prod_nonneg fun i _ => by linarith [hRi i])
  have hF : Continuous (primeIntegrand P n) := by
    have hc i : Continuous (primeBlock (R i)) := continuous_genExpSum _ _ _
    unfold primeIntegrand
    change Continuous (fun α => (∏ i, primeBlock (R i) α) * e (-α*(n:ℝ)))
    exact (by fun_prop : Continuous (fun α => ∏ i, primeBlock (R i) α)).mul (continuous_e.comp (by fun_prop))
  have hJ : Continuous (integrand P n) := by
    have hQ (i : Fin 13) : 1 < scales P i := by simpa [fourteenScales] using hr i.succ
    have hc (i : Fin 13) := cont_dyadic (hQ i)
    have hc0 := cont_dyadic hP
    unfold integrand
    simp only [phase_eq_e]
    exact (continuous_e.comp (by fun_prop)).mul (hc0.mul (by fun_prop))
  have hq1 (q : ℕ) (hq : q ∈ majorArcDenoms L) : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have herr (q a : ℕ) (hq : q ∈ majorArcDenoms L) (ha : a ∈ coprimeResidues q)
      (b : ℝ) (hb : |b| ≤ 1/H) :
      ‖primeIntegrand P n ((a:ℝ)/q+b) - KawadaGauss.normalizedFrequency 4 14 q n a * integrand P n b‖ ≤ E := by
    rw [← phase_split, primeIntegrand, ← sub_mul, norm_mul, norm_e, mul_one]
    let x i := primeBlock (R i) ((a:ℝ)/q+b)
    let y i := gauss q a * dyadicIntegral (R i) b
    have hy (i) : ‖y i‖ ≤ 2*R i := by
      simp only [y, norm_mul]
      calc
        _ ≤ 1 * (R i / Real.log (R i)) := mul_le_mul (gauss_bound (hq1 _ hq) _)
          (dyadic_trivial (hr i) b) (norm_nonneg _) zero_le_one
        _ ≤ 2*R i := by
          have hh : R i / Real.log (R i) ≤ R i := div_le_self (hRi i).le (hlog i)
          linarith [hRi i]
    have hxy i : ‖x i-y i‖ ≤ δ*(2*R i) :=
      (hpoint i q hq a ha b (hwidth ▸ hb)).trans
        (mul_le_mul_of_nonneg_left (by linarith [hRi i]) hδ)
    simpa only [card_univ,Fintype.card_fin,Nat.cast_ofNat] using
      prod_error univ x y (fun i => 2*R i) hδ (fun i => prime_bound (hr i) _) hy hxy
  have harc (q a : ℕ) (hq : q ∈ majorArcDenoms L) (ha : a ∈ coprimeResidues q) :
      ‖(∫ α in majorArcFixed q (a:ℤ) H, primeIntegrand P n α) -
          KawadaGauss.normalizedFrequency 4 14 q n a * truncated P n L‖ ≤ E*(2/H) := by
    rw [setIntegral_majorArcFixed_eq _ (hq1 q hq) _ hH, truncated, ← hwidth,
      ← intervalIntegral.integral_const_mul]
    simp only [Int.cast_natCast]
    have hcF : Continuous (fun β : ℝ => primeIntegrand P n ((a:ℝ)/q+β)) :=
      hF.comp (continuous_const.add continuous_id)
    have hcJ : Continuous (fun β : ℝ => KawadaGauss.normalizedFrequency 4 14 q n a * integrand P n β) :=
      (continuous_const (y := KawadaGauss.normalizedFrequency 4 14 q n a)).mul hJ
    rw [← intervalIntegral.integral_sub (hcF.intervalIntegrable _ _) (hcJ.intervalIntegrable _ _)]
    have he (b : ℝ) (hb : b ∈ uIoc (-(1/H)) (1/H)) :
        ‖primeIntegrand P n ((a:ℝ)/q+b) - KawadaGauss.normalizedFrequency 4 14 q n a * integrand P n b‖ ≤ E := by
      rw [uIoc_of_le hlo] at hb
      exact herr q a hq ha b (abs_le.mpr ⟨hb.1.le,hb.2⟩)
    have hw : |1/H - -(1/H)| = 2/H := by rw [abs_of_nonneg (sub_nonneg.mpr hlo)]; ring
    simpa only [hw] using intervalIntegral.norm_integral_le_of_norm_le_const he
  have hden : ((majorArcDenoms L).card:ℝ) ≤ L := by
    rw [majorArcDenoms, Nat.card_Icc, show ⌊L⌋₊+1-1=⌊L⌋₊ by omega]
    exact Nat.floor_le hL0.le
  have hnum (q : ℕ) (hq : q ∈ majorArcDenoms L) : ((coprimeResidues q).card:ℝ) ≤ L := by
    have hh : (coprimeResidues q).card ≤ q := by
      simpa [coprimeResidues] using card_filter_le (s := range q) (p := fun r => r.Coprime q)
    exact (Nat.cast_le.mpr hh).trans ((Nat.cast_le.mpr (Finset.mem_Icc.mp hq).2).trans (Nat.floor_le hL0.le))
  have hint : IntegrableOn (primeIntegrand P n) (majorArcsFixed L H) :=
    hF.integrableOn_Icc.mono_set (majorArcsFixed_subset_Icc hL hsep)
  have hseries : (∑ q ∈ majorArcDenoms L, KawadaGauss.singularTerm 4 14 q n) * truncated P n L =
      ∑ q ∈ majorArcDenoms L, ∑ a ∈ coprimeResidues q,
        KawadaGauss.normalizedFrequency 4 14 q n a * truncated P n L := by
    simp only [KawadaGauss.singularTerm, coprimeResidues, sum_mul]
  rw [majorArcIntegralFixed_eq_sum hsep hint,hseries,← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  have hn : 0 ≤ E*(2/H) := mul_nonneg hE (by positivity)
  calc
    _ ≤ ∑ q ∈ majorArcDenoms L, ‖∑ a ∈ coprimeResidues q,
        ((∫ α in majorArcFixed q (a:ℤ) H, primeIntegrand P n α) -
          KawadaGauss.normalizedFrequency 4 14 q n a * truncated P n L)‖ := norm_sum_le _ _
    _ ≤ ∑ _q ∈ majorArcDenoms L, L*(E*(2/H)) := by
      refine sum_le_sum fun q hq => (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _a ∈ coprimeResidues q, E*(2/H) := sum_le_sum fun a ha => harc q a hq ha
        _ = ((coprimeResidues q).card:ℝ)*(E*(2/H)) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (hnum _ hq) hn
    _ = ((majorArcDenoms L).card:ℝ)*(L*(E*(2/H))) := by simp
    _ ≤ L*(L*(E*(2/H))) := mul_le_mul_of_nonneg_right hden (mul_nonneg hL0.le hn)
    _ = (28 * 2^14) * δ * L^3/P^4 * ∏ i, fourteenScales P i := by
      simp only [H,E,R,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
      field_simp
      ring

private lemma prod_scales {M : Type*} [CommMonoid M] (P : ℝ) (f : ℝ → M) :
    (∏ i, f (fourteenScales P i)) = (f P)^4 * ∏ j : Fin 10, f (shortScale P j) := by
  rw [Fin.prod_univ_succ]
  simp only [fourteenScales,Fin.cons_zero,Fin.cons_succ]
  rw [Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_succ]
  have he (i : Fin 13) (hi : i.val < 3) : scales P i = P := by simp [scales,exponent,hi]
  change f P * (f (scales P 0) * (f (scales P 1) * (f (scales P 2) *
    ∏ j : Fin 10, f (shortScale P j)))) = _
  rw [he 0 (by decide),he 1 (by decide),he 2 (by decide)]
  simp [pow_succ,mul_assoc]

private lemma scale_ge_four {P : ℝ} (hp : 256 ≤ P) (i : Fin 14) : 4 ≤ fourteenScales P i := by
  refine Fin.cases (by simpa [fourteenScales] using (show 4 ≤ P by linarith)) ?_ i
  intro j
  simp only [fourteenScales,Fin.cons_succ,scales]
  have he : 1/4 ≤ exponent j := by unfold exponent; split_ifs <;> norm_num
  calc
    (4:ℝ) = 256 ^ (1/4 : ℝ) := by
      rw [show (256:ℝ) = 4^4 by norm_num, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 4)]
      norm_num
    _ ≤ P ^ (1/4 : ℝ) := Real.rpow_le_rpow (by norm_num) hp (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) he

/-- The error shape in (5.13) when each dyadic prime sum has the single-block
error C R/L⁵. The ten shorter scales retain their multiplicities. -/
theorem finite_major_arc_error {P L C : ℝ} (n : ℕ) (hp : 256 ≤ P) (hL : 1 ≤ L)
    (hsep : 2*L^2 < P^4/L) (hC : 0 ≤ C)
    (hpoint : ∀ i (q : ℕ), q ∈ majorArcDenoms L → ∀ a ∈ coprimeResidues q, ∀ b : ℝ,
      |b| ≤ L/P^4 → ‖primeBlock (fourteenScales P i) ((a:ℝ)/q+b) -
        gauss q a * dyadicIntegral (fourteenScales P i) b‖ ≤ C*fourteenScales P i/L^5) :
    ‖majorArcIntegralFixed (primeIntegrand P n) L (P^4/L) -
      (∑ q ∈ majorArcDenoms L, KawadaGauss.singularTerm 4 14 q n) * truncated P n L‖ ≤
      (28*2^14) * C * (∏ j : Fin 10, shortScale P j) / L^2 := by
  have hP : 1 < P := by linarith
  have hl : 0 < L := by linarith
  have hr (i) := scale_ge_four hp i
  apply (finite_major_arc_assembly (δ := C/L^5) n hP hL hsep (by positivity)
    (fun i => by linarith [hr i]) (fun i => (Real.le_log_iff_exp_le (by linarith [hr i])).mpr
      ((by linarith [Real.exp_one_lt_three] : Real.exp 1 ≤ 4).trans (hr i)))
    (fun i q hq a ha b hb => (hpoint i q hq a ha b hb).trans_eq (by ring))).trans
  rw [show (∏ i, fourteenScales P i) = P^4 * ∏ j : Fin 10, shortScale P j from prod_scales P id]
  apply le_of_eq
  field_simp

/-- Uniform upper bound in (5.18), in terms of the same weighted mass as the checked lower bound. -/
theorem full_integral_upper {P : ℝ} (hp : 256 ≤ P) (n : ℕ) :
    ‖(physicalIntegral P n (scales P) : ℂ)‖ ≤ (8/3) * mainScale P := by
  have hP : 1 < P := by linarith
  have hp0 : 0 < P := by linarith
  have hl := Real.log_pos hP
  have hm (b : ℝ) : ‖integrand P n b‖ ≤ (P/Real.log P)^4 * shortMass P := by
    rw [integrand]
    simp only [norm_mul, norm_prod, phase_eq_e, norm_e,one_mul]
    have he := Fin.prod_univ_succ (fun i : Fin 14 => ‖dyadicIntegral (fourteenScales P i) b‖)
    simp only [fourteenScales,Fin.cons_zero,Fin.cons_succ] at he
    rw [← he]
    have h := prod_le_prod₀ (s := univ)
      (fun (i : Fin 14) _ => norm_nonneg (dyadicIntegral (fourteenScales P i) b))
      (fun i _ => dyadic_trivial (by linarith [scale_ge_four hp i] : 1 < fourteenScales P i) b)
    exact h.trans_eq (prod_scales P (fun x => x / Real.log x))
  have hcent : ‖truncated P n 1‖ ≤ 2*mainScale P := by
    have hw : |1/P^4 - -(1/P^4)| = 2/P^4 := by
      rw [sub_neg_eq_add,abs_of_pos (by positivity)]; ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun b _ => hm b)).trans (le_of_eq ?_)
    rw [hw,mainScale]
    field_simp
  have ht := tail_bound hP (show (0:ℝ)<1 by norm_num) n
  have ht' : ‖(physicalIntegral P n (scales P) : ℂ) - truncated P n 1‖ ≤ (2/3)*mainScale P :=
    ht.trans_eq (by unfold mainScale; ring)
  have hh := norm_add_le ((physicalIntegral P n (scales P) : ℂ)-truncated P n 1) (truncated P n 1)
  rw [sub_add_cancel] at hh
  linarith

private lemma short_scales_vs_mass {P : ℝ} (hp : 256 ≤ P) :
    (∏ j : Fin 10, shortScale P j) ≤ mainScale P * (Real.log P)^14 := by
  have hp1 : 1 < P := by linarith
  have hlog := Real.log_pos hp1
  have hq (j : Fin 10) : 1 < shortScale P j := by
    have h := scale_ge_four hp j.succ.succ.succ.succ
    change 4 ≤ shortScale P j at h
    linarith
  have hle (j : Fin 10) : shortScale P j ≤ P := by
    unfold shortScale scales
    have he : exponent j.succ.succ.succ ≤ 1 := by unfold exponent; split_ifs <;> norm_num
    exact (Real.rpow_le_rpow_of_exponent_le hp1.le he).trans_eq (Real.rpow_one _)
  calc
    _ = ∏ j : Fin 10, (shortScale P j / Real.log (shortScale P j)) * Real.log (shortScale P j) :=
      prod_congr rfl fun j _ => (div_mul_cancel₀ _ (Real.log_pos (hq j)).ne').symm
    _ ≤ ∏ j : Fin 10, (shortScale P j / Real.log (shortScale P j)) * Real.log P := by
      apply prod_le_prod₀
      · intro j _
        have h := hq j
        have := Real.log_pos h
        positivity
      · intro j _
        apply mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith [hq j]) (hle j))
        exact div_nonneg (by linarith [hq j]) (Real.log_pos (hq j)).le
    _ = _ := by simp only [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,mainScale,shortMass]; field_simp

/-- At L=(log P)^2000 the integrated error saves L relative to the archimedean mass.
This controls the finite approximation in (5.13) at more than its stated precision. -/
theorem finite_major_arc_paper_error {P L C : ℝ} (n : ℕ) (hp : 256 ≤ P)
    (hL : L = (Real.log P)^2000) (hsep : 2*L^2 < P^4/L) (hC : 0 ≤ C)
    (hpoint : ∀ i (q : ℕ), q ∈ majorArcDenoms L → ∀ a ∈ coprimeResidues q, ∀ b : ℝ,
      |b| ≤ L/P^4 → ‖primeBlock (fourteenScales P i) ((a:ℝ)/q+b) -
        gauss q a * dyadicIntegral (fourteenScales P i) b‖ ≤ C*fourteenScales P i/L^5) :
    ‖majorArcIntegralFixed (primeIntegrand P n) L (P^4/L) -
      (∑ q ∈ majorArcDenoms L, KawadaGauss.singularTerm 4 14 q n) * truncated P n L‖ ≤
      (28*2^14) * C * mainScale P / L := by
  have hlog : 1 ≤ Real.log P := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_three])
  have hL1 : 1 ≤ L := by rw [hL]; exact one_le_pow₀ hlog
  have hL0 : 0 < L := by linarith
  have hE := finite_major_arc_error n hp hL1 hsep hC hpoint
  have hm := (truncated_lower (by linarith : 16 ≤ P) (L := (64:ℝ)^5) le_rfl).1
  have hpow : (Real.log P)^14 ≤ L := by rw [hL]; exact pow_le_pow_right₀ hlog (by omega)
  have hsize := (short_scales_vs_mass hp).trans (mul_le_mul_of_nonneg_left hpow hm.le)
  apply hE.trans
  calc
    _ ≤ (28*2^14)*C*(mainScale P*L)/L^2 := by gcongr
    _ = _ := by field_simp

end
end KawadaQuarticMajorArcs
end
