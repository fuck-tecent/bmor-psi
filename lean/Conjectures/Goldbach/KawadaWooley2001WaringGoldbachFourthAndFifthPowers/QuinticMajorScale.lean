import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticInversion
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticPrimeMinor
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuinticMoments
import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.SeriesPositivity

section
namespace KawadaQuinticTail
open MeasureTheory Set Finset Filter FourierTransform
open KawadaQuinticIntegral KawadaQuinticInversion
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
    ‖dyadicIntegral R b‖ ≤ 1 / (|b| * R^4 * Real.log R) := by
  let g (x : ℝ) := (x^4 * Real.log x)⁻¹
  let dg (x : ℝ) := -(4*x^3 * Real.log x + x^4 * x⁻¹) / (x^4 * Real.log x)^2
  let f (x : ℝ) := phase b (x^5)
  let c : ℂ := 10 * Real.pi * Complex.I * (b:ℂ)
  let df (x : ℝ) := c * (x:ℂ)^4 * f x
  have hle : R ≤ 2*R := by linarith
  have h1 (x : ℝ) (hx : x ∈ uIcc R (2*R)) : 1 < x := by
    rw [uIcc_of_le hle] at hx
    exact hR.trans_le hx.1
  have hg (x : ℝ) (hx : x ∈ uIcc R (2*R)) : HasDerivAt g (dg x) x := by
    have h := h1 x hx
    have h0 : 0 < x := by linarith
    have hd := ((hasDerivAt_pow 4 x).mul (Real.hasDerivAt_log h0.ne')).inv
      (mul_pos (pow_pos h0 4) (Real.log_pos h)).ne'
    convert hd using 1
  have hf (x : ℝ) : HasDerivAt f (df x) x := by
    have hd := (Real.hasDerivAt_fourierChar (x^5*b)).scomp x ((hasDerivAt_pow 5 x).mul_const b)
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
  have := (le_div_iff₀ (mul_pos (pow_pos hr0 4) hlog)).mp
    (show 2*|b| * ‖dyadicIntegral R b‖ ≤ 2/(R^4*Real.log R) by
      simpa [div_eq_mul_inv] using hab.trans h)
  linarith only [this]

/-- Exact integration of an inverse third-power majorant outside the central interval. -/
private theorem absolute_tail {f : ℝ → ℂ} {H C : ℝ} (hf : Integrable f) (hH : 0 < H)
    (hle : ∀ b : ℝ, H < |b| → ‖f b‖ ≤ C / |b|^3) :
    ‖(∫ b, f b) - ∫ b in -H..H, f b‖ ≤ 2*C/(2*H^2) := by
  have hright (g : ℝ → ℂ) (hg : Integrable g)
      (hb : ∀ b, H < b → ‖g b‖ ≤ C/b^3) : ‖∫ b in Ioi H, g b‖ ≤ C/(2*H^2) := by
    have he (t : ℝ) (ht : H < t) : C / t^3 = C * t^(-3 : ℝ) := by
      rw [Real.rpow_neg (hH.trans ht).le]
      norm_num [div_eq_mul_inv]
    have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hH).const_mul C
    calc
      _ ≤ ∫ t in Ioi H, ‖g t‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioi H, C * t^(-3 : ℝ) :=
        setIntegral_mono_on hg.norm.integrableOn hi measurableSet_Ioi
          (fun t ht => (hb t ht).trans_eq (he t ht))
      _ = _ := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hH]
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

private lemma prod_twenty {M : Type*} [CommMonoid M] (f : Fin 20 → M) :
    (∏ i, f i) = f 0 * f 1 * ∏ j : Fin 18, f j.succ.succ := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [mul_assoc]

def shortScale (P : ℝ) (j : Fin 18) : ℝ := scales P j.succ.succ
def shortMass (P : ℝ) : ℝ := ∏ j : Fin 18, shortScale P j / Real.log (shortScale P j)
def integrand (P n b : ℝ) : ℂ := phase (-n) b *
  (dyadicIntegral P b * ∏ i, dyadicIntegral (scales P i) b)
def truncated (P n L : ℝ) : ℂ := ∫ b in -(L/P^5)..(L/P^5), integrand P n b

private theorem integrand_integrable {P : ℝ} (hP : 1 < P) (n : ℝ) : Integrable (integrand P n) := by
  have he (b : ℝ) : integrand P n b = phase (-n) b * spectrum P (scales P) b := by
    simp [integrand, KawadaQuinticInversion.spectrum, transform_cut_eq_dyadic hP, fun i => transform_cut_eq_dyadic (scales_gt hP i)]
  simp_rw [show integrand P n = fun b => phase (-n) b * spectrum P (scales P) b from funext he]
  have hc : Continuous (phase (-n)) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp (by fun_prop))
  exact (spectrum_integrable _ hP (scales_gt hP)).bdd_mul hc.aestronglyMeasurable
    (.of_forall fun b => (phase_norm (-n) b).le)

private lemma integrand_decay {P b : ℝ} (hP : 1 < P) (n : ℝ) (hb : b ≠ 0) :
    ‖integrand P n b‖ ≤ (shortMass P / (P^4 * Real.log P)^3) / |b|^3 := by
  obtain ⟨h0,h1⟩ := first_scales P
  rw [integrand, prod_twenty, h0, h1]
  simp only [norm_mul, phase_norm, one_mul, norm_prod]
  have hshort : (∏ j : Fin 18, ‖dyadicIntegral (scales P j.succ.succ) b‖) ≤ shortMass P :=
    prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => dyadic_trivial (scales_gt hP _) b)
  have hlog := Real.log_pos hP
  have hthree := pow_le_pow_left₀ (norm_nonneg _) (dyadic_decay hP hb) 3
  calc
    _ = ‖dyadicIntegral P b‖^3 * ∏ j : Fin 18, ‖dyadicIntegral (scales P j.succ.succ) b‖ := by ring
    _ ≤ (1 / (|b| * P^4 * Real.log P))^3 * shortMass P :=
      mul_le_mul hthree hshort (prod_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Tail estimate at the cutoff LP⁻⁵, with all logarithmic weights retained.
This is the decay by L⁻² in (7.26). -/
theorem tail_bound {P L : ℝ} (hP : 1 < P) (hL : 0 < L) (n : ℝ) :
    ‖(physicalIntegral P n (scales P) : ℂ) - truncated P n L‖ ≤
      shortMass P / (P^2*(Real.log P)^3*L^2) := by
  have hp0 : 0 < P := by linarith
  have hH : 0 < L/P^5 := by positivity
  have hh := absolute_tail (integrand_integrable hP n) hH
    (fun b hb => integrand_decay hP n (abs_pos.mp (hH.trans hb)))
  rw [show (∫ b, integrand P n b) = (physicalIntegral P n (scales P) : ℂ) from
    fourier_identification _ hP (scales_gt hP) n] at hh
  refine le_trans hh (le_of_eq ?_)
  field_simp

/-- The full archimedean scale, including the twenty-one reciprocal logarithms. -/
def mainScale (P : ℝ) : ℝ := shortMass P / (P^2*(Real.log P)^3)

private lemma log_twice {R : ℝ} (hR : 2 ≤ R) : Real.log (2*R) ≤ 2*Real.log R := by
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith [Real.log_le_log (by norm_num) hR]

theorem full_lower {P : ℝ} (hP : 32 ≤ P) :
    mainScale P / 160^21 ≤ physicalIntegral P ((2*P)^5) (scales P) := by
  have hp1 : 1 < P := by linarith
  have hp0 : 0 < P := by linarith
  have hl := Real.log_pos hp1
  have hl2 := Real.log_pos (by linarith : 1 < 2*P)
  have hv (r : ℝ) (hr : 2 ≤ r) :
      (r / Real.log r)/160 ≤ r/(80*Real.log (2*r)) := by
    have h0 : 0 < r := by linarith
    have hlr := Real.log_pos (by linarith : 1 < r)
    have hlr2 := Real.log_pos (by linarith : 1 < 2*r)
    rw [div_div]
    apply div_le_div_of_nonneg_left h0.le (by positivity)
    linarith [log_twice hr]
  have hterm : (160*P^4*Real.log P)⁻¹ ≤ (80*P^4*Real.log (2*P))⁻¹ := by
    apply inv_anti₀ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (log_twice (by linarith : 2 ≤ P))
      (show 0 ≤ P^4 by positivity)]
  have hprod := prod_le_prod₀ (s := univ) (fun i _ =>
      show 0 ≤ (scales P i / Real.log (scales P i))/160 from by
        have := Real.log_pos (scales_gt hp1 i)
        have := scales_gt hp1 i
        positivity)
    (fun i _ => hv (scales P i) ((sieve_scale_bounds hP i).1))
  refine le_trans (le_of_eq ?_) ((mul_le_mul hterm hprod (by
    apply prod_nonneg
    intro i _
    have := scales_gt hp1 i
    have := Real.log_pos (scales_gt hp1 i)
    positivity) (by positivity)).trans (diminishing_ranges_lower_bound (by linarith)))
  obtain ⟨h0,h1⟩ := first_scales P
  rw [prod_twenty, h0, h1, prod_div_distrib]
  simp only [prod_const, card_univ, Fintype.card_fin]
  unfold mainScale shortMass shortScale
  field_simp

/-- Positive lower bound on the real part of the actual truncated singular integral.
The cutoff is L/P⁵. -/
theorem truncated_lower {P L : ℝ} (hP : 32 ≤ P) (hL : 160^11 ≤ L) :
    0 < mainScale P ∧ mainScale P / (2*160^21) ≤ (truncated P ((2*P)^5) L).re := by
  have hp1 : 1 < P := by linarith
  have hl := Real.log_pos hp1
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hm : 0 < shortMass P := by
    apply prod_pos
    intro i _
    have h := scales_gt hp1 i.succ.succ
    exact div_pos (by simpa only [shortScale] using lt_trans zero_lt_one h) (Real.log_pos h)
  have hM : 0 < mainScale P := div_pos hm (by positivity)
  refine ⟨hM, ?_⟩
  have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 160^11) hL 2
  have ha := tail_bound hp1 hLp ((2*P)^5)
  have hdiff := (Complex.re_le_norm _).trans ha
  rw [Complex.sub_re, Complex.ofReal_re] at hdiff
  have he : shortMass P / (P^2*(Real.log P)^3*L^2) ≤ mainScale P/(2*160^21) := by
    unfold mainScale
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have heav : (2:ℝ)*160^21 ≤ L^2 := by norm_num at hpow ⊢; linarith
    nlinarith only [mul_le_mul_of_nonneg_left heav (mul_nonneg (mul_nonneg hm.le (sq_nonneg P)) (pow_nonneg hl.le 3))]
  linarith only [full_lower hP, hdiff, he]

/-- The actual logarithmic cutoff chosen at the start of §6. -/
theorem paper_truncated_lower :
    ∀ᶠ P : ℝ in atTop, 0 < mainScale P ∧ mainScale P / (2*160^21) ≤
      (truncated P ((2*P)^5) ((Real.log P)^10000)).re := by
  filter_upwards [eventually_ge_atTop (32:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (160:ℝ)] with P hp hlog
  apply truncated_lower hp
  exact (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 160) hlog 11).trans
    (pow_le_pow_right₀ (by linarith) (by decide : 11 ≤ 10000))

end
end KawadaQuinticTail
end

section
namespace KawadaQuinticMajor
open MeasureTheory Set Finset Filter
open KawadaQuinticIntegral KawadaQuinticInversion KawadaQuinticTail
open AnalyticNumberTheory.AdditiveNumberTheory KawadaQuinticMoments
open scoped ComplexConjugate
noncomputable section

/-- The prime product G₂ of (6.25), using the one-based ranges in the sieve. -/
def G₂ (P : ℝ) := box (tailRanges (fun j => KawadaWooley.primeDyadic (rangeSize P j)))

/-- Each of the nine factors of G₂ occurs twice in the eighteen short scales. -/
theorem short_prod {M : Type*} [CommMonoid M] (f : ℝ → M) (P : ℝ) :
    (∏ i : Fin 18, f (shortScale P i)) = (∏ i : Fin 9, f (rangeSize P (min (i.val+2) 9)))^2 := by
  simp only [Fin.prod_univ_succ,shortScale,scales,rangeIndex,Fin.val_zero,Fin.val_succ]
  norm_num
  rw [sq]
  ac_rfl

theorem G₂_zero (P : ℝ) :
    ‖G₂ P 0‖ = ∏ i : Fin 9, ((KawadaWooley.primeDyadic (rangeSize P (min (i.val+2) 9))).card : ℝ) := by
  simp [G₂,KawadaQuinticMoments.box,tailRanges,fifth,genExpSum,norm_prod]

/-- Estimates the eighteen prime counts by the same eighteen archimedean masses.
Together with the bare scale P^-2 (log P)^-3 this is the scale in Lemmas 7.2 and 7.3. -/
theorem G₂_scale :
    ∀ᶠ P : ℝ in atTop, ‖G₂ P 0‖^2 ≤ 4^18*shortMass P ∧ shortMass P ≤ 4^18*‖G₂ P 0‖^2 := by
  have ht (i : Fin 18) : Tendsto (fun P : ℝ => shortScale P i) atTop atTop :=
    tendsto_rpow_atTop (by linarith only [(exponent_bounds i.succ.succ).1])
  have hm := Filter.eventually_all.mpr (fun i : Fin 18 => (ht i).eventually KawadaWooley.QuarticPrimeMinor.dyadic_prime_mass)
  filter_upwards [eventually_ge_atTop (2:ℝ),hm] with P hP h
  let g (R : ℝ) := ((KawadaWooley.primeDyadic R).card:ℝ)
  have hid : ‖G₂ P 0‖^2 = ∏ i : Fin 18, g (shortScale P i) := by rw [short_prod,G₂_zero]
  have hpair (i : Fin 18) : g (shortScale P i) ≤ 4*(shortScale P i/Real.log (shortScale P i)) ∧
      shortScale P i/Real.log (shortScale P i) ≤ 4*g (shortScale P i) := by
    let r := shortScale P i
    have hr : 1 < r := scales_gt (by linarith : 1 < P) i.succ.succ
    have hl := Real.log_pos hr
    obtain ⟨hlo,hhi⟩ := h i
    change r/4 ≤ g r*Real.log r at hlo
    change g r*Real.log r ≤ 4*r at hhi
    change g r ≤ 4*(r/Real.log r) ∧ r/Real.log r ≤ 4*g r
    rw [← mul_div_assoc]
    exact ⟨(le_div_iff₀ hl).mpr hhi,(div_le_iff₀ hl).mpr (by linarith)⟩
  rw [hid]
  constructor
  · simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,shortMass] using
      prod_le_prod₀ (s := univ) (fun i _ => Nat.cast_nonneg _) (fun i _ => (hpair i).1)
  · have hnon (i : Fin 18) : 0 ≤ shortScale P i/Real.log (shortScale P i) := by
      have hr : 1 < shortScale P i := scales_gt (by linarith : 1 < P) i.succ.succ
      exact div_nonneg (zero_lt_one.trans hr).le (Real.log_pos hr).le
    simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,shortMass] using
      prod_le_prod₀ (s := univ) (fun i _ => hnon i) (fun i _ => (hpair i).2)

private lemma conj_interval (f : ℝ → ℂ) (a b : ℝ) :
    conj (∫ x in a..b, f x) = ∫ x in a..b, conj (f x) := by
  simp only [intervalIntegral,map_sub,integral_conj]

private lemma phase_neg (b x : ℝ) : conj (phase b x) = phase (-b) x := by
  simp [phase,mul_neg,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

private lemma integral_neg (R b : ℝ) : conj (dyadicIntegral R b) = dyadicIntegral R (-b) := by
  simp only [dyadicIntegral,conj_interval,map_div₀,Complex.conj_ofReal,phase_neg]

theorem truncated_real (P n L : ℝ) : (truncated P n L).im = 0 := by
  have hh : conj (truncated P n L) = truncated P n L := by
    rw [truncated,conj_interval]
    have hn (b : ℝ) : conj (integrand P n b) = integrand P n (-b) := by
      simp only [integrand,map_mul,map_prod,integral_neg]
      have hs : conj (phase (-n) b) = phase (-n) (-b) := by
        simpa [phase,neg_mul,mul_neg] using phase_neg (-n) b
      rw [hs]
    simp_rw [hn]
    rw [intervalIntegral.integral_comp_neg,neg_neg]
  have hi := congrArg Complex.im hh
  simp only [Complex.conj_im] at hi
  linarith

/-- The finite arithmetic factor and truncated smooth integral in (7.17)
give a real contribution bounded below uniformly for all large odd targets. -/
theorem finite_main_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ P : ℝ in atTop, ∀ n : ℕ, (n:ℝ)=(2*P)^5 →
      (n:ℤ) ≡ 1 [ZMOD 2] →
      let L := (Real.log P)^10000
      let S := ∑ q ∈ majorArcDenoms L, KawadaGauss.singularTerm 5 21 q n
      c*mainScale P ≤ (S*truncated P n L).re := by
  obtain ⟨d,hd,h⟩ := KawadaGauss.PowerCase.quintic.truncated_series_uniform_lower
  have hL : Tendsto (fun P : ℝ => (Real.log P)^10000) atTop atTop :=
    (tendsto_pow_atTop (by decide : (10000:ℕ) ≠ 0)).comp Real.tendsto_log_atTop
  refine ⟨d/(2*160^21),by positivity,?_⟩
  filter_upwards [(tendsto_nat_floor_atTop.comp hL).eventually h,paper_truncated_lower]
    with P hS hJ n hn hmod
  dsimp only
  rw [Complex.mul_re,truncated_real,mul_zero,sub_zero,hn]
  apply (le_of_eq (by ring : (d/(2*160^21))*mainScale P=d*(mainScale P/(2*160^21)))).trans
  exact mul_le_mul (hS n hmod) hJ.2 (by have := hJ.1; positivity) (hd.trans_le (hS n hmod)).le

end
end KawadaQuinticMajor
end
