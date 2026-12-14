import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.HeckeDefs
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.IdealConvolution
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.CycloCounts
import Conjectures.Goldbach.AgfHighdegZzetaNineMitsuiTernaryTheorem.CycloCoeffs

/- Adapted from zc635, QGold5HeckeL2 (Apache-2.0).
The multiplicative functions are defined on all ideals, including zero.
Their values on nonzero ideals need only have modulus at most one. -/
open NumberField Finset Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace CMGoldNine

variable {K : Type} [Field K] [NumberField K]

def qMuCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (n : ℕ) : ℂ :=
  ∑ J ∈ idealLayer K n, (idealMu J : ℂ) * ξ J

lemma qDirCoeff_zero (ξ : Ideal (𝓞 K) →*₀ ℂ) : qDirCoeff ξ 0 = 0 := by
  simp [qDirCoeff, idealLayer_zero]

lemma qDirCoeff_one (ξ : Ideal (𝓞 K) →*₀ ℂ) : qDirCoeff ξ 1 = 1 := by
  rw [qDirCoeff, idealLayer_one, Finset.sum_singleton, map_one]

lemma qMuCoeff_zero (ξ : Ideal (𝓞 K) →*₀ ℂ) : qMuCoeff ξ 0 = 0 := by
  simp [qMuCoeff, idealLayer_zero]

lemma qPrimeCoeff_zero (ξ : Ideal (𝓞 K) →*₀ ℂ) : qPrimeCoeff ξ 0 = 0 := by
  simp [qPrimeCoeff, idealLayer_zero]

lemma qPrimeCoeff_one (ξ : Ideal (𝓞 K) →*₀ ℂ) : qPrimeCoeff ξ 1 = 0 := by
  rw [qPrimeCoeff, idealLayer_one, Finset.sum_singleton, vm_one, Complex.ofReal_zero, zero_mul]

lemma qLogCoeff_zero (ξ : Ideal (𝓞 K) →*₀ ℂ) : qLogCoeff ξ 0 = 0 := by
  simp [qLogCoeff]

lemma qLogCoeff_one (ξ : Ideal (𝓞 K) →*₀ ℂ) : qLogCoeff ξ 1 = 0 := by
  simp [qLogCoeff]

lemma qDirCoeff_idealOne (K : Type) [Field K] [NumberField K] :
    qDirCoeff (idealOne K) = fun n => (qRepCount K n : ℂ) := by
  funext n
  unfold qDirCoeff qRepCount
  rw [Finset.sum_congr rfl (fun J hJ => idealOne_apply (mem_idealLayer.mp hJ).1)]
  simp

variable {ξ ξ₂ : Ideal (𝓞 K) →*₀ ℂ}

lemma norm_qDirCoeff_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) :
    ‖qDirCoeff ξ n‖ ≤ (qRepCount K n : ℝ) := by
  unfold qDirCoeff qRepCount
  calc ‖∑ J ∈ idealLayer K n, ξ J‖
      ≤ ∑ J ∈ idealLayer K n, ‖ξ J‖ := norm_sum_le _ _
    _ ≤ ∑ _J ∈ idealLayer K n, (1 : ℝ) := Finset.sum_le_sum fun J _ => hξ J
    _ = ((idealLayer K n).card : ℝ) := by simp

lemma norm_qMuCoeff_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) :
    ‖qMuCoeff ξ n‖ ≤ (qRepCount K n : ℝ) := by
  unfold qMuCoeff qRepCount
  calc ‖∑ J ∈ idealLayer K n, (idealMu J : ℂ) * ξ J‖
      ≤ ∑ J ∈ idealLayer K n, ‖(idealMu J : ℂ) * ξ J‖ := norm_sum_le _ _
    _ ≤ ∑ _J ∈ idealLayer K n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun J _ => ?_
        rw [norm_mul, Complex.norm_intCast]
        apply (mul_le_of_le_one_right (abs_nonneg _) (hξ J)).trans
        exact_mod_cast idealMu_abs_le_one J
    _ = ((idealLayer K n).card : ℝ) := by simp

lemma norm_qPrimeCoeff_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) :
    ‖qPrimeCoeff ξ n‖ ≤ (deg K : ℝ) * Real.log (n : ℝ) := by
  unfold qPrimeCoeff
  calc ‖∑ J ∈ idealLayer K n, (vm J : ℂ) * ξ J‖
      ≤ ∑ J ∈ idealLayer K n, ‖(vm J : ℂ) * ξ J‖ := norm_sum_le _ _
    _ ≤ ∑ J ∈ idealLayer K n, vm J := by
        refine Finset.sum_le_sum fun J _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vm_nonneg J)]
        exact mul_le_of_le_one_right (vm_nonneg J) (hξ J)
    _ ≤ _ := sum_idealLayer_vm_le K n

lemma norm_qLogCoeff_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) (n : ℕ) :
    ‖qLogCoeff ξ n‖ ≤ (deg K : ℝ) := by
  unfold qLogCoeff
  split_ifs with h
  · rw [norm_zero]; exact Nat.cast_nonneg _
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog, div_le_iff₀ hlog]
    exact norm_qPrimeCoeff_le hξ n

private lemma summable_of_norm_le_qRepCount {f : ℕ → ℂ}
    (hf : ∀ n, ‖f n‖ ≤ (qRepCount K n : ℝ)) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable f s := by
  refine (LSeriesSummable_qRepCount K hs).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (hf n) (norm_nonneg _)

lemma LSeriesSummable_qDirCoeff (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qDirCoeff ξ) s :=
  summable_of_norm_le_qRepCount (norm_qDirCoeff_le hξ) hs

lemma LSeriesSummable_qMuCoeff (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qMuCoeff ξ) s :=
  summable_of_norm_le_qRepCount (norm_qMuCoeff_le hξ) hs

lemma LSeriesSummable_qLogCoeff (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qLogCoeff ξ) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (fun n _ => norm_qLogCoeff_le hξ n) hs

lemma abscissaOfAbsConv_qDirCoeff_le_one (hξ : ∀ J, ‖ξ J‖ ≤ 1) :
    LSeries.abscissaOfAbsConv (qDirCoeff ξ) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hs =>
    LSeriesSummable_qDirCoeff hξ hs)

lemma abscissaOfAbsConv_qLogCoeff_le_one (hξ : ∀ J, ‖ξ J‖ ≤ 1) :
    LSeries.abscissaOfAbsConv (qLogCoeff ξ) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hs =>
    LSeriesSummable_qLogCoeff hξ hs)

lemma logMul_qLogCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) :
    LSeries.logMul (qLogCoeff ξ) = qPrimeCoeff ξ := by
  funext n
  by_cases hn : n ≤ 1
  · interval_cases n <;> simp [LSeries.logMul, qLogCoeff_zero, qLogCoeff_one,
      qPrimeCoeff_zero, qPrimeCoeff_one]
  simp only [LSeries.logMul, qLogCoeff, ite_eq_right hn]
  have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
  field_simp [hlogne]

lemma LSeriesSummable_qPrimeCoeff (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (qPrimeCoeff ξ) s := by
  rw [← logMul_qLogCoeff]
  exact LSeriesSummable_logMul_of_lt_re (f := qLogCoeff ξ)
    (lt_of_le_of_lt (abscissaOfAbsConv_qLogCoeff_le_one hξ) (by exact_mod_cast hs))

/-- Convolution on ideal layers with a common multiplicative twist. -/
lemma qTwisted_conv_qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (f : Ideal (𝓞 K) → ℂ) (n : ℕ) :
    LSeries.convolution (fun k => ∑ J ∈ idealLayer K k, f J * ξ J) (qDirCoeff ξ) n =
      ∑ J ∈ idealLayer K n, (∑ D ∈ idealDivisors J, f D) * ξ J := by
  unfold qDirCoeff
  rw [idealLayer_conv]
  refine Finset.sum_congr rfl fun J hJ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun D hD => ?_
  rw [mul_assoc, ← map_mul, mul_idealDiv ((mem_idealDivisors (mem_idealLayer.mp hJ).1).mp hD)]

lemma qMuCoeff_conv_qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) :
    LSeries.convolution (qMuCoeff ξ) (qDirCoeff ξ) = LSeries.delta := by
  funext n
  unfold qMuCoeff
  rw [qTwisted_conv_qDirCoeff]
  by_cases hn : n = 1
  · subst n
    rw [idealLayer_one, Finset.sum_singleton, idealDivisors_one, Finset.sum_singleton,
      idealMu_one, Int.cast_one, map_one, one_mul]
    rfl
  simp only [LSeries.delta, ite_eq_right hn]
  refine Finset.sum_eq_zero fun J hJ => ?_
  obtain ⟨h0, hnorm⟩ := mem_idealLayer.mp hJ
  have hJ1 : J ≠ 1 := by
    intro h
    rw [h, map_one] at hnorm
    exact hn hnorm.symm
  rw [← Int.cast_sum, sum_idealDivisors_idealMu h0, ite_eq_right hJ1, Int.cast_zero, zero_mul]

lemma qPrimeCoeff_conv_qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) :
    LSeries.convolution (qPrimeCoeff ξ) (qDirCoeff ξ) = LSeries.logMul (qDirCoeff ξ) := by
  funext n
  unfold qPrimeCoeff
  rw [qTwisted_conv_qDirCoeff]
  simp only [LSeries.logMul, qDirCoeff]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n), Finset.mul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  obtain ⟨h0, hnorm⟩ := mem_idealLayer.mp hJ
  rw [← Complex.ofReal_sum, sum_idealDivisors_vm h0, hnorm]

lemma LSeries_qDirCoeff_ne_zero (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) : LSeries (qDirCoeff ξ) s ≠ 0 := by
  have hmul : LSeries (qMuCoeff ξ) s * LSeries (qDirCoeff ξ) s = 1 := by
    rw [← LSeries_convolution' (LSeriesSummable_qMuCoeff hξ hs) (LSeriesSummable_qDirCoeff hξ hs),
      qMuCoeff_conv_qDirCoeff ξ, LSeries_delta]
    rfl
  exact right_ne_zero_of_mul (hmul.symm ▸ one_ne_zero)

lemma LSeries_qPrimeCoeff_eq_neg_logDeriv (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (qPrimeCoeff ξ) s = -deriv (LSeries (qDirCoeff ξ)) s / LSeries (qDirCoeff ξ) s := by
  have hne := LSeries_qDirCoeff_ne_zero hξ hs
  have habs : LSeries.abscissaOfAbsConv (qDirCoeff ξ) < (s.re : EReal) :=
    lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hξ) (by exact_mod_cast hs)
  have hderiv := LSeries_deriv habs
  have hconv := LSeries_convolution' (LSeriesSummable_qPrimeCoeff hξ hs)
    (LSeriesSummable_qDirCoeff hξ hs)
  rw [qPrimeCoeff_conv_qDirCoeff ξ] at hconv
  rw [eq_div_iff hne, hderiv, neg_neg, ← hconv]

/-- Exponential identity `L(s, ξ) = exp(LSeries (qLogCoeff ξ) s)` for `Re(s) > 1`. -/
theorem LSeries_qDirCoeff_eq_exp_qLogCoeff (hξ : ∀ J, ‖ξ J‖ ≤ 1)
    {s : ℂ} (hs : 1 < s.re) :
    LSeries (qDirCoeff ξ) s = Complex.exp (LSeries (qLogCoeff ξ) s) := by
  let H : ℂ → ℂ := fun z => LSeries (qDirCoeff ξ) z * Complex.exp (-LSeries (qLogCoeff ξ) z)
  have hderiv_zero : ∀ z ∈ {w : ℂ | 1 < w.re}, deriv H z = 0 := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (qDirCoeff ξ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hξ) (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (qLogCoeff ξ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qLogCoeff_le_one hξ) (by exact_mod_cast hz)
    have hd1 := LSeries_hasDerivAt habs1
    have hd2 := (LSeries_hasDerivAt habs2).neg.cexp
    have hdH := hd1.mul hd2
    have hderivH : deriv H z =
        -LSeries (LSeries.logMul (qDirCoeff ξ)) z * Complex.exp (-LSeries (qLogCoeff ξ) z) +
          LSeries (qDirCoeff ξ) z *
            (Complex.exp (-LSeries (qLogCoeff ξ) z) * - -LSeries (LSeries.logMul (qLogCoeff ξ)) z) :=
      hdH.deriv
    rw [hderivH]
    have hconv : LSeries (LSeries.logMul (qDirCoeff ξ)) z =
        LSeries (qPrimeCoeff ξ) z * LSeries (qDirCoeff ξ) z := by
      rw [← qPrimeCoeff_conv_qDirCoeff ξ]
      exact LSeries_convolution' (LSeriesSummable_qPrimeCoeff hξ hz)
        (LSeriesSummable_qDirCoeff hξ hz)
    rw [logMul_qLogCoeff, hconv]
    ring
  have hopen_set : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv_set : Convex ℝ {w : ℂ | 1 < w.re} := convex_halfSpace_re_gt 1
  have hdiff : DifferentiableOn ℂ H {w : ℂ | 1 < w.re} := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (qDirCoeff ξ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hξ) (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (qLogCoeff ξ) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_qLogCoeff_le_one hξ) (by exact_mod_cast hz)
    exact ((LSeries_hasDerivAt habs1).differentiableAt.mul
      (LSeries_hasDerivAt habs2).differentiableAt.neg.cexp).differentiableWithinAt
  have hconst : ∀ z ∈ {w : ℂ | 1 < w.re}, H z = H 2 := fun z hz =>
    hopen_set.is_const_of_deriv_eq_zero hconv_set.isPreconnected hdiff hderiv_zero hz (by norm_num)
  have htend : Tendsto (fun x : ℝ => H (x : ℂ)) atTop (𝓝 1) := by
    have h1 := LSeries.tendsto_atTop (f := qDirCoeff ξ)
      (lt_of_le_of_lt (abscissaOfAbsConv_qDirCoeff_le_one hξ) (EReal.coe_lt_top 1))
    have h2 := LSeries.tendsto_atTop (f := qLogCoeff ξ)
      (lt_of_le_of_lt (abscissaOfAbsConv_qLogCoeff_le_one hξ) (EReal.coe_lt_top 1))
    rw [qDirCoeff_one] at h1
    rw [qLogCoeff_one] at h2
    have h3 : Tendsto (fun x : ℝ => Complex.exp (-LSeries (qLogCoeff ξ) (x : ℂ))) atTop
        (𝓝 (Complex.exp (-0))) := (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h2
    simpa only [neg_zero, Complex.exp_zero, mul_one] using h1.mul h3
  have hev_const : ∀ᶠ x : ℝ in atTop, H (x : ℂ) = H 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact hconst (x : ℂ) (by simpa using hx)
  have hH2 : H 2 = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_const.mono fun _ h => h.symm)) htend
  have hHs : H s = 1 := (hconst s hs).trans hH2
  dsimp [H] at hHs
  calc LSeries (qDirCoeff ξ) s
      = (LSeries (qDirCoeff ξ) s * Complex.exp (-LSeries (qLogCoeff ξ) s)) *
          Complex.exp (LSeries (qLogCoeff ξ) s) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (LSeries (qLogCoeff ξ) s) := by rw [hHs, one_mul]

private lemma three_four_one_pointwise {a b z : ℂ}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hsq : a ≠ 0 → b = a ^ 2) (hz : ‖z‖ = 1) :
    0 ≤ 3 + 4 * (a * z).re + (b * z ^ 2).re := by
  by_cases ha0 : a = 0
  · have hn : ‖b * z ^ 2‖ ≤ 1 := by simpa only [norm_mul, norm_pow, hz, one_pow, mul_one] using hb
    have hr : -(b * z ^ 2).re ≤ ‖b * z ^ 2‖ := (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    rw [ha0, zero_mul, Complex.zero_re]
    linarith only [hn, hr]
  rw [hsq ha0, ← mul_pow]
  set u : ℂ := a * z
  have hu : ‖u‖ ≤ 1 := by dsimp [u]; rw [norm_mul, hz, mul_one]; exact ha
  have hle : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
    have hn2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    nlinarith only [hu, norm_nonneg u, hn2]
  have hu2 : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by rw [sq, Complex.mul_re]; ring
  rw [hu2]
  nlinarith only [hle, sq_nonneg (u.re + 1)]

set_option maxHeartbeats 400000 in
/-- The principal term uses all ideals. At an ideal on which the middle character
vanishes, the last character can be arbitrary within the closed unit disk. -/
theorem qLSeries_three_four_one (hξ : ∀ J, ‖ξ J‖ ≤ 1) (hξ₂ : ∀ J, ‖ξ₂ J‖ ≤ 1)
    (hsq : ∀ J, ξ J ≠ 0 → ξ₂ J = ξ J ^ 2) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖LSeries (fun n => (qRepCount K n : ℂ)) (σ : ℂ)‖ ^ 3 *
      ‖LSeries (qDirCoeff ξ) ((σ : ℂ) + I * t)‖ ^ 4 *
      ‖LSeries (qDirCoeff ξ₂) ((σ : ℂ) + 2 * I * t)‖ := by
  rw [← qDirCoeff_idealOne K]
  have hξ₀ := norm_idealOne_le_one (K := K)
  rw [LSeries_qDirCoeff_eq_exp_qLogCoeff hξ₀ (by simpa using hσ),
    LSeries_qDirCoeff_eq_exp_qLogCoeff hξ (by simp; linarith only [hσ]),
    LSeries_qDirCoeff_eq_exp_qLogCoeff hξ₂ (by simp; linarith only [hσ])]
  simp only [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.2
  have hs1 := LSeriesSummable_qLogCoeff hξ₀ (s := (σ : ℂ)) (by simpa using hσ)
  have hs2 := LSeriesSummable_qLogCoeff hξ (s := (σ : ℂ) + I * t) (by simp; linarith only [hσ])
  have hs3 := LSeriesSummable_qLogCoeff hξ₂ (s := (σ : ℂ) + 2 * I * t)
    (by simp; linarith only [hσ])
  have hre1 : (LSeries (qLogCoeff (idealOne K)) (σ : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (qLogCoeff (idealOne K)) (σ : ℂ) n).re :=
    Complex.re_tsum hs1
  have hre2 : (LSeries (qLogCoeff ξ) ((σ : ℂ) + I * t)).re =
      ∑' n : ℕ, (LSeries.term (qLogCoeff ξ) ((σ : ℂ) + I * t) n).re :=
    Complex.re_tsum hs2
  have hre3 : (LSeries (qLogCoeff ξ₂) ((σ : ℂ) + 2 * I * t)).re =
      ∑' n : ℕ, (LSeries.term (qLogCoeff ξ₂) ((σ : ℂ) + 2 * I * t) n).re :=
    Complex.re_tsum hs3
  have hr1 : Summable (fun n => (LSeries.term (qLogCoeff (idealOne K)) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs1
  have hr2 : Summable (fun n => (LSeries.term (qLogCoeff ξ) ((σ : ℂ) + I * t) n).re) :=
    Complex.reCLM.summable hs2
  have hr3 : Summable (fun n => (LSeries.term (qLogCoeff ξ₂) ((σ : ℂ) + 2 * I * t) n).re) :=
    Complex.reCLM.summable hs3
  rw [hre1, hre2, hre3]
  simp only [Nat.cast_ofNat]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hr1.mul_left 3).tsum_add (hr2.mul_left 4),
    ← ((hr1.mul_left 3).add (hr2.mul_left 4)).tsum_add hr3]
  refine tsum_nonneg fun n => ?_
  by_cases hn1 : n ≤ 1
  · interval_cases n <;> simp [LSeries.term, qLogCoeff]
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  simp only [LSeries.term_of_ne_zero hn0, qLogCoeff, ite_eq_right hn1, qPrimeCoeff]
  have hcpow1 : (n : ℂ) ^ ((σ : ℂ)) = ((n : ℝ) ^ σ : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le]
  have hcpow2 : ((n : ℂ) ^ ((σ : ℂ) + I * t))⁻¹ =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t)) := by
    rw [← Complex.cpow_neg, show -((σ : ℂ) + I * t) = ((-σ : ℝ) : ℂ) + (-(I * t)) by push_cast; ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0), ← Complex.ofReal_natCast,
      Complex.ofReal_cpow hnpos.le]
  have hcpow3 : ((n : ℂ) ^ ((σ : ℂ) + 2 * I * t))⁻¹ =
      (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2 := by
    rw [← Complex.cpow_neg,
      show -((σ : ℂ) + 2 * I * t) = ((-σ : ℝ) : ℂ) + (-(I * t) + -(I * t)) by push_cast; ring,
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0),
      Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hn0),
      ← Complex.ofReal_natCast, Complex.ofReal_cpow hnpos.le, sq]
  have hphase_norm : ‖(n : ℂ) ^ (-(I * t))‖ = 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    simp
  have hrew1 : ((∑ z ∈ idealLayer K n, (vm z : ℂ) * idealOne K z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (σ : ℂ)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (idealOne K z).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow1, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_neg hnpos.le,
      mul_comm _ ((((Real.log (n : ℝ))⁻¹ * _) : ℝ) : ℂ),
      Complex.re_ofReal_mul, Complex.re_sum]
    have h1 : (Real.log (n : ℝ))⁻¹ * (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) / Real.log (n : ℝ) := by ring
    rw [h1]; congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew2 : ((∑ z ∈ idealLayer K n, (vm z : ℂ) * ξ z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (ξ z * (n : ℂ) ^ (-(I * t))).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow2, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ idealLayer K n, (vm z : ℂ) * ξ z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t))) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ idealLayer K n, (vm z : ℂ) * (ξ z * (n : ℂ) ^ (-(I * t))) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew3 : ((∑ z ∈ idealLayer K n, (vm z : ℂ) * ξ₂ z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + 2 * I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (ξ₂ z * ((n : ℂ) ^ (-(I * t))) ^ 2).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow3, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ idealLayer K n, (vm z : ℂ) * ξ₂ z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ idealLayer K n, (vm z : ℂ) * (ξ₂ z * ((n : ℂ) ^ (-(I * t))) ^ 2) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  rw [hrew1, hrew2, hrew3]
  have hcomb : (3 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (idealOne K z).re) +
      (4 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (ξ z * (n : ℂ) ^ (-(I * t))).re) +
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z * (ξ₂ z * ((n : ℂ) ^ (-(I * t))) ^ 2).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ idealLayer K n, vm z *
          (3 * (idealOne K z).re +
           4 * (ξ z * (n : ℂ) ^ (-(I * t))).re +
           (ξ₂ z * ((n : ℂ) ^ (-(I * t))) ^ 2).re) := by
    rw [← mul_assoc 3, ← mul_assoc 4, mul_comm 3 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)),
      mul_comm 4 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)), mul_assoc, mul_assoc,
      ← mul_add, ← mul_add]
    refine congrArg (fun x => ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) * x) ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hcomb]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz => mul_nonneg (vm_nonneg z) ?_)
  rw [idealOne_apply (mem_idealLayer.mp hz).1, Complex.one_re, mul_one]
  exact three_four_one_pointwise (hξ z) (hξ₂ z) (hsq z) hphase_norm

end CMGoldNine
end
