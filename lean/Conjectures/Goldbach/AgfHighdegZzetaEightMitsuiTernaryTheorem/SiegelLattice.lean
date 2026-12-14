import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.ModePNT
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.IdealConvolution
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloCounts
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.CycloCoeffs
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.Arithmetic
import Mathlib
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.ArchLattice
import Conjectures.Goldbach.AgfHighdegZzetaEightMitsuiTernaryTheorem.QCharBasic

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Hecke (Apache-2.0). -/

/- Adapted from zc635, QGold5HeckeL2 (Apache-2.0).
The multiplicative functions are defined on all ideals, including zero.
Their values on nonzero ideals need only have modulus at most one. -/
open NumberField Finset Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace CMGold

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

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.HeckeAbel (Apache-2.0). -/

/- Adapted from zc635, QGold5HeckeL2 (Apache-2.0).
Abel summation and the Mellin integral for a power saving in the ideal sums. -/
open NumberField MeasureTheory Finset Complex Filter Topology Set
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}
variable {δ D : ℝ}

lemma qDirSum_eq_sum_qDirCoeff (ξ : Ideal (𝓞 K) →*₀ ℂ) (N : ℕ) :
    qDirSum ξ N = ∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n :=
  sum_idealBall_eq_sum_norm N ξ

lemma norm_qDirSum_floor_le (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D) (hb : DirBound ξ δ D)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖qDirSum ξ ⌊t⌋₊‖ ≤ D * t ^ (1 - δ) := by
  have hD0 : 0 ≤ D := zero_le_one.trans hD
  by_cases hn : ⌊t⌋₊ = 0
  · have hzero : qDirSum ξ 0 = 0 := by
      rw [qDirSum_eq_sum_qDirCoeff]
      simp
    rw [hn, hzero, norm_zero]
    exact mul_nonneg hD0 (Real.rpow_nonneg ht _)
  exact (hb _ (Nat.one_le_iff_ne_zero.mpr hn)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le ht)
      (by linarith only [hδ'])) hD0)

lemma measurable_qDirSum_floor (ξ : Ideal (𝓞 K) →*₀ ℂ) :
    Measurable (fun t : ℝ => qDirSum ξ ⌊t⌋₊) :=
  (measurable_of_countable (fun N : ℕ => qDirSum ξ N)).comp Nat.measurable_floor

lemma qTail_integrable (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 - δ < s.re) :
    IntegrableOn (fun t : ℝ => qDirSum ξ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Set.Ioi u) := by
  have hp : (1 - δ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul D
  have hm_pow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi u)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, one_re]; linarith only [hs, hδ']) hu).aestronglyMeasurable
  refine hi.mono' ((measurable_qDirSum_floor ξ).aestronglyMeasurable.restrict.mul hm_pow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := hu.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
  simp only [neg_re, add_re, one_re]
  calc ‖qDirSum ξ ⌊t⌋₊‖ * t ^ (-(s.re + 1))
      ≤ (D * t ^ (1 - δ)) * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right (norm_qDirSum_floor_le hδ' hD hb htpos.le)
          (Real.rpow_nonneg htpos.le _)
    _ = D * t ^ ((1 - δ) - s.re - 1) := by
        rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring

lemma qTail_norm_le (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 - δ < s.re) :
    ‖qTail ξ u s‖ ≤
      D *
        u ^ ((1 - δ) - s.re) / (s.re - (1 - δ)) := by
  have hp : (1 - δ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul D
  calc ‖qTail ξ u s‖
      ≤ ∫ t in Set.Ioi u, D * t ^ ((1 - δ) - s.re - 1) := by
        apply norm_integral_le_of_norm_le hi
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := hu.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
        simp only [neg_re, add_re, one_re]
        calc ‖qDirSum ξ ⌊t⌋₊‖ * t ^ (-(s.re + 1))
            ≤ (D * t ^ (1 - δ)) * t ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right (norm_qDirSum_floor_le hδ' hD hb htpos.le)
                (Real.rpow_nonneg htpos.le _)
          _ = D * t ^ ((1 - δ) - s.re - 1) := by
              rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring
    _ = D * (-u ^ ((1 - δ) - s.re - 1 + 1) / ((1 - δ) - s.re - 1 + 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hu]
    _ = D * u ^ ((1 - δ) - s.re) / (s.re - (1 - δ)) := by
        have h1 : (1 - δ) - s.re - 1 + 1 = (1 - δ) - s.re := by ring
        rw [h1]
        have hne1 : (1 - δ) - s.re ≠ 0 := by linarith only [hs]
        have hne2 : s.re - (1 - δ) ≠ 0 := by linarith only [hs]
        have hneg : -u ^ ((1 - δ) - s.re) / ((1 - δ) - s.re) =
            u ^ ((1 - δ) - s.re) / (s.re - (1 - δ)) := by
          rw [div_eq_div_iff hne1 hne2]; ring
        rw [hneg]; ring

lemma qTail_eq_mellin (ξ : Ideal (𝓞 K) →*₀ ℂ) {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    qTail ξ u s = mellin ((Set.Ioi u).indicator (fun t : ℝ => qDirSum ξ ⌊t⌋₊)) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Set.Ioi u ∩ Set.Ioi 0 = Set.Ioi u := Set.inter_eq_left.2 fun t ht => hu.trans_lt ht
  rw [he]
  unfold qTail
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2; ring

lemma qTail_differentiableAt (_hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 - δ < s.re) :
    DifferentiableAt ℂ (qTail ξ u) s := by
  let B : ℝ → ℂ := (Set.Ioi u).indicator (fun t => qDirSum ξ ⌊t⌋₊)
  have hm : Measurable B := (measurable_qDirSum_floor ξ).indicator measurableSet_Ioi
  have hBbound : ∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ D * t ^ (1 - δ) := by
    intro t ht
    by_cases htu : t ∈ Set.Ioi u
    · simp only [B, Set.indicator_of_mem htu]
      exact norm_qDirSum_floor_le hδ' hD hb ht
    · simp only [B, Set.indicator_of_notMem htu, norm_zero]
      exact mul_nonneg (zero_le_one.trans hD) (Real.rpow_nonneg ht _)
  have hloc : LocallyIntegrableOn B (Set.Ioi 0) := by
    intro x hx
    have hmem : Set.Ioo (0 : ℝ) (x + 1) ∈ 𝓝[Set.Ioi 0] x :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hx (by linarith only))
    refine ⟨Set.Ioo (0 : ℝ) (x + 1), hmem, ?_⟩
    have hconst : IntegrableOn (fun _ : ℝ => D * (x + 1) ^ (1 - δ))
        (Set.Ioo (0 : ℝ) (x + 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht0 : 0 ≤ t := ht.1.le
    calc ‖B t‖ ≤ D * t ^ (1 - δ) := hBbound t ht0
      _ ≤ D * (x + 1) ^ (1 - δ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht0 ht.2.le (by linarith only [hδ']))
            (zero_le_one.trans hD)
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(-(1 - δ)))) := by
    refine Asymptotics.isBigO_iff.2 ⟨D, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
    exact hBbound t ht
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine Asymptotics.isBigO_iff.2 ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B, not_lt.2 ht.le]
  have hd_mel := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simp only [neg_re]; linarith only [hs] : (-s).re < -(1 - δ))
    hbot (by simp only [neg_re]; linarith only : -s.re - 1 < (-s).re)
  have heq : qTail ξ u = fun z => mellin B (-z) := funext (qTail_eq_mellin ξ hu.le)
  rw [heq]
  exact hd_mel.comp s differentiableAt_id.neg

lemma qLFunction_differentiableAt (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {s : ℂ} (hs : 1 - δ < s.re) :
    DifferentiableAt ℂ (qLFunction ξ) s :=
  differentiableAt_id.mul (qTail_differentiableAt hδ hδ' hD hb zero_lt_one hs)

lemma qLFunction_analyticAt (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {s : ℂ} (hs : 1 - δ < s.re) :
    AnalyticAt ℂ (qLFunction ξ) s := by
  have hopen : IsOpen {z : ℂ | (1 - δ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (qLFunction ξ) {z : ℂ | (1 - δ) < z.re} :=
    fun z hz => (qLFunction_differentiableAt hδ hδ' hD hb hz).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hs)

lemma qLFunction_cutoff (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hD : 1 ≤ D)
    (hb : DirBound ξ δ D) {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 - δ < s.re) :
    qLFunction ξ s = (∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)) -
      qDirSum ξ N * (N : ℂ) ^ (-s) + s * qTail ξ N s := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hi := qTail_integrable hδ hδ' hD hb zero_lt_one hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have h0 : qDirCoeff ξ 0 = 0 := by
    unfold qDirCoeff
    refine Finset.sum_eq_zero fun I hI => ?_
    obtain ⟨hne, heq⟩ := mem_idealLayer.mp hI
    exact (hne (Ideal.absNorm_eq_zero_iff.mp heq)).elim
  have hab := OAI.LargePrimeGaps.weighted_sum_abel h0 hN (by linarith only [hs, hδ'])
  have hint : (∫ t in (1 : ℝ)..(N : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, qDirCoeff ξ n) * (t : ℂ) ^ (-(s + 1))) =
      qTail ξ 1 s - qTail ξ N s := by
    have hcongr : (∫ t in (1 : ℝ)..(N : ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, qDirCoeff ξ n) * (t : ℂ) ^ (-(s + 1))) =
        ∫ t in (1 : ℝ)..(N : ℝ), qDirSum ξ ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) :=
      intervalIntegral.integral_congr fun t _ => by rw [qDirSum_eq_sum_qDirCoeff]
    rw [hcongr, ← htail]
    rfl
  rw [hint, ← qDirSum_eq_sum_qDirCoeff] at hab
  unfold qLFunction
  linear_combination -hab

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.HeckeAnalytic (Apache-2.0). -/

/- Adapted from zc635, QGold5HeckeL2 (Apache-2.0).
The truncation is chosen from the power saving and its constant. -/
open NumberField Finset Complex Filter Topology Set MeasureTheory
open scoped Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K] {ξ : Ideal (𝓞 K) →*₀ ℂ}

lemma qLFunction_eq_LSeries (hξ : ∀ J, ‖ξ J‖ ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    qLFunction ξ s = LSeries (qDirCoeff ξ) s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖qDirCoeff ξ k‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    have hcard : (fun n : ℕ => ((idealBall K n).card : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
      refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
        (a := dedekindZeta_residue K) ?_
      simpa using tendsto_card_idealBall_div K
    refine Asymptotics.IsBigO.trans (Asymptotics.isBigO_of_le _ fun n => ?_) hcard
    simp only [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _),
      card_idealBall_eq_sum_qRepCount, Nat.cast_sum]
    exact (Finset.sum_le_sum fun k _ => norm_qDirCoeff_le hξ k).trans (le_abs_self _)
  rw [LSeries_eq_mul_integral' (qDirCoeff ξ) zero_le_one hs hO]
  unfold qLFunction qTail
  refine congrArg (fun x => s * x) ?_
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [qDirSum_eq_sum_qDirCoeff]

private lemma summable_qRepCount_weight (K : Type) [Field K] [NumberField K]
    {η : ℝ} (hη : 0 < η) :
    Summable (fun n : ℕ => (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) := by
  have hL := (LSeriesSummable_qRepCount K (s := ((1 + η : ℝ) : ℂ))
    (by simp; linarith only [hη])).norm
  refine hL.congr fun n => ?_
  by_cases hn : n = 0
  · subst n; simp [qRepCount, idealLayer_zero]
  simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.ofReal_re,
    div_eq_mul_inv, ← Real.rpow_neg hnpos.le]
  congr 2; ring

private lemma finite_sum_norm_le (hξ : ∀ J, ‖ξ J‖ ≤ 1) {η : ℝ} (hη : 0 < η)
    {s : ℂ} (hs : 1 - η ≤ s.re) (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ ≤
      (∑' n : ℕ, (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) := by
  have hsumm := summable_qRepCount_weight K hη
  calc ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, ((qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        have hn0 : (0 : ℝ) < n := zero_lt_one.trans_le hn1
        rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
        calc ‖qDirCoeff ξ n‖ * (n : ℝ) ^ (-s.re)
            ≤ (qRepCount K n : ℝ) * (n : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (norm_qDirCoeff_le hξ n) (Real.rpow_nonneg hn0.le _)
          _ ≤ (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 + η) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])) (Nat.cast_nonneg _)
          _ = ((qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (n : ℝ) ^ (2 * η) := by
              rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
          _ ≤ ((qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)) * (N : ℝ) ^ (2 * η) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
                (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _))
    _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (hsumm.sum_le_tsum _ fun n _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- A saving of size δ gives an arbitrarily small growth exponent on a narrower strip. -/
theorem qLFunction_norm_small_power (K : Type) [Field K] [NumberField K]
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ) {D : ℝ},
      (∀ J, ‖ξ J‖ ≤ 1) → 1 ≤ D → DirBound ξ δ D → ∀ s : ℂ, 1 - η ≤ s.re →
        ‖qLFunction ξ s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε := by
  let η := δ * ε / 2
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η ≤ δ / 2 := by
    dsimp [η]; exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hδ.le hε') (by norm_num)
  let S := ∑' n : ℕ, (qRepCount K n : ℝ) * (n : ℝ) ^ (-1 - η)
  have hS : 0 ≤ S := tsum_nonneg fun n =>
    mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let C₀ := S + 1 + 2 / δ
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨C₀ * 2 ^ (2 * η), η, by positivity, hη, ?_⟩
  intro ξ D hξ hD hb s hs
  have hDpos : 0 < D := zero_lt_one.trans_le hD
  let A := D * (‖s‖ + 2)
  have hA1 : 1 ≤ A := one_le_mul_of_one_le_of_one_le hD (by linarith only [norm_nonneg s])
  have hA0 : 0 < A := zero_lt_one.trans_le hA1
  let B := A ^ (1 / δ)
  have hB1 : 1 ≤ B := Real.one_le_rpow hA1 (by positivity)
  have hB0 : 0 < B := zero_lt_one.trans_le hB1
  let N : ℕ := ⌈B⌉₊
  have hBN : B ≤ (N : ℝ) := Nat.le_ceil B
  have hNR : (1 : ℝ) ≤ N := hB1.trans hBN
  have hN1 : 1 ≤ N := by exact_mod_cast hNR
  have hNP : (0 : ℝ) < N := zero_lt_one.trans_le hNR
  have hN2 : (N : ℝ) ≤ 2 * B := by
    have hlt : (N : ℝ) < B + 1 := Nat.ceil_lt_add_one hB0.le
    linarith only [hlt, hB1]
  have hAN : A ≤ (N : ℝ) ^ δ := by
    calc A = B ^ δ := by
          dsimp [B]; rw [← Real.rpow_mul hA0.le, one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow hB0.le hBN hδ.le
  have hsδ : 1 - δ < s.re := by linarith only [hηδ, hs, hδ]
  have hgap : 1 / (s.re - (1 - δ)) ≤ 2 / δ := by
    rw [div_le_div_iff₀ (sub_pos.mpr hsδ) hδ]
    linarith only [hs, hηδ]
  have hbase : A * (N : ℝ) ^ ((1 - δ) - s.re) ≤ (N : ℝ) ^ (2 * η) := by
    calc A * (N : ℝ) ^ ((1 - δ) - s.re)
        ≤ (N : ℝ) ^ δ * (N : ℝ) ^ ((1 - δ) - s.re) :=
          mul_le_mul_of_nonneg_right hAN (by positivity)
      _ ≤ (N : ℝ) ^ (2 * η) := by
          rw [← Real.rpow_add hNP]
          exact Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hη])
  have hterm1 : ‖∑ n ∈ Finset.Icc 1 N, qDirCoeff ξ n * (n : ℂ) ^ (-s)‖ ≤
      S * (N : ℝ) ^ (2 * η) := finite_sum_norm_le hξ hη hs N
  have hterm2 : ‖qDirSum ξ N * (N : ℂ) ^ (-s)‖ ≤ (N : ℝ) ^ (2 * η) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNP, Complex.neg_re]
    have hDA : D ≤ A := le_mul_of_one_le_right hDpos.le (by linarith only [norm_nonneg s])
    calc ‖qDirSum ξ N‖ * (N : ℝ) ^ (-s.re)
        ≤ (D * (N : ℝ) ^ (1 - δ)) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hb N hN1) (by positivity)
      _ = D * (N : ℝ) ^ ((1 - δ) - s.re) := by
          rw [mul_assoc, ← Real.rpow_add hNP, sub_eq_add_neg (1 - δ)]
      _ ≤ _ := (mul_le_mul_of_nonneg_right hDA (by positivity)).trans hbase
  have hterm3 : ‖s * qTail ξ N s‖ ≤ (2 / δ) * (N : ℝ) ^ (2 * η) := by
    rw [norm_mul]
    have hDA : ‖s‖ * D ≤ A := by
      dsimp [A]; rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith only) hDpos.le
    calc ‖s‖ * ‖qTail ξ N s‖
        ≤ ‖s‖ * (D * (N : ℝ) ^ ((1 - δ) - s.re) / (s.re - (1 - δ))) :=
          mul_le_mul_of_nonneg_left (qTail_norm_le hδ hδ' hD hb hNP hsδ) (norm_nonneg s)
      _ = 1 / (s.re - (1 - δ)) * (‖s‖ * D * (N : ℝ) ^ ((1 - δ) - s.re)) := by ring
      _ ≤ _ := mul_le_mul hgap
        ((mul_le_mul_of_nonneg_right hDA (by positivity)).trans hbase)
        (by positivity) (by positivity)
  rw [qLFunction_cutoff hδ hδ' hD hb hN1 hsδ]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  calc _ ≤ (S * (N : ℝ) ^ (2 * η) + (N : ℝ) ^ (2 * η)) + (2 / δ) * (N : ℝ) ^ (2 * η) :=
        by exact add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = C₀ * (N : ℝ) ^ (2 * η) := by dsimp [C₀]; ring
    _ ≤ C₀ * (2 * B) ^ (2 * η) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hNP.le hN2 (by positivity)) hC₀.le
    _ = C₀ * 2 ^ (2 * η) * A ^ ε := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hB0.le, ← mul_assoc]
        dsimp [B]
        rw [← Real.rpow_mul hA0.le, show (1 / δ) * (2 * η) = ε by
          dsimp [η]; field_simp]

/-- The same small power controls the first derivative after shrinking the strip. -/
theorem deriv_qLFunction_norm_small_power (K : Type) [Field K] [NumberField K]
    {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hε : 0 < ε) (hε' : ε ≤ 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ (ξ : Ideal (𝓞 K) →*₀ ℂ) {D : ℝ},
      (∀ J, ‖ξ J‖ ≤ 1) → 1 ≤ D → DirBound ξ δ D → ∀ s : ℂ, 1 - η ≤ s.re →
        ‖qLFunction ξ s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε ∧
        ‖deriv (qLFunction ξ) s‖ ≤ C * (D * (‖s‖ + 2)) ^ ε := by
  obtain ⟨C, η, hC, hη, hbnd⟩ := qLFunction_norm_small_power K hδ hδ' hε hε'
  let r := min (η / 2) (δ / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hrη : r ≤ η / 2 := min_le_left _ _
  have hrδ : r ≤ δ / 4 := min_le_right _ _
  refine ⟨C + C * 2 ^ ε / r, r, by positivity, hr, ?_⟩
  intro ξ D hξ hD hb s hs
  have hD0 := zero_lt_one.trans_le hD
  have hre : ∀ z : ℂ, dist z s ≤ r → 1 - η ≤ z.re ∧ 1 - δ < z.re := by
    intro z hz
    have hd := Complex.re_le_norm (s - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hd
    constructor <;> linarith only [hd, hz, hs, hrδ, hrη, hδ]
  constructor
  · refine (hbnd ξ hξ hD hb s (by linarith only [hs, hrη, hη])).trans ?_
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hdiff : DiffContOnCl ℂ (qLFunction ξ) (Metric.ball s r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro z hz
    exact (qLFunction_differentiableAt hδ hδ' hD hb
      (hre z (Metric.mem_closedBall.mp hz)).2).differentiableWithinAt
  have hcircle : ∀ z ∈ Metric.sphere s r,
      ‖qLFunction ξ z‖ ≤ C * 2 ^ ε * (D * (‖s‖ + 2)) ^ ε := by
    intro z hz
    have hdist := Metric.mem_sphere.mp hz
    have hnorm : ‖z‖ + 2 ≤ 2 * (‖s‖ + 2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z - s) s
      linarith only [this, hdist, hrδ, hδ', norm_nonneg s]
    have hmul : D * (‖z‖ + 2) ≤ 2 * (D * (‖s‖ + 2)) := by
      rw [mul_left_comm 2]
      exact mul_le_mul_of_nonneg_left hnorm hD0.le
    calc ‖qLFunction ξ z‖
        ≤ C * (D * (‖z‖ + 2)) ^ ε := hbnd ξ hξ hD hb z (hre z hdist.le).1
      _ ≤ C * (2 * (D * (‖s‖ + 2))) ^ ε :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hmul hε.le) hC.le
      _ = C * 2 ^ ε * (D * (‖s‖ + 2)) ^ ε := by
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity), mul_assoc]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff hcircle).trans ?_
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (by positivity)

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SiegelDiff (Apache-2.0). -/

/- Mixed differences over a finite family of translations. The loss
from each translation is bounded independently of the base point. -/

open Filter Set Finset
open scoped ContDiff
noncomputable section
namespace CMGold

variable {E : Type*} [NormedAddCommGroup E]
variable {ι : Type*} [Fintype ι]

/-- Unnormalized sum of differences over a finite family of shifts. -/
def shiftDiff (u : ι → E) (f : E → ℂ) (x : E) : ℂ :=
  ∑ i, (f x - f (x + u i))

/-- Iteration reduces the derivative order needed for a power bound. -/
def manyDiff (u : ι → E) : ℕ → (E → ℂ) → E → ℂ
  | 0, f => f
  | n + 1, f => manyDiff u n (shiftDiff u f)

theorem differentiable_manyDiff (u : ι → E) (n : ℕ)
    {g : ℂ → E → ℂ} (hd : ∀ x, Differentiable ℂ fun s => g s x) (x : E) :
    Differentiable ℂ fun s => manyDiff u n (g s) x := by
  induction n generalizing g with
  | zero => exact hd x
  | succ n ih =>
    exact ih (g := fun s => shiftDiff u (g s)) fun y =>
      Differentiable.fun_sum fun i _ => (hd y).sub (hd (y + u i))

private lemma translated_rpow_bound {r : ℝ} (hr : r ≤ 0) {x y v : E}
    (hy : y ∈ Metric.closedBall x ‖v‖) :
    (1 + ‖y‖) ^ r ≤ (1 + ‖v‖) ^ (-r) * (1 + ‖x‖) ^ r := by
  have hyx : ‖x - y‖ ≤ ‖v‖ := by
    rw [norm_sub_rev, ← dist_eq_norm_sub]; exact Metric.mem_closedBall.mp hy
  have hxy : (1 + ‖x‖) / (1 + ‖v‖) ≤ 1 + ‖y‖ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hyx, norm_le_norm_sub_add x y, mul_nonneg (norm_nonneg y) (norm_nonneg v)]
  refine (Real.rpow_le_rpow_of_nonpos (by positivity) hxy hr).trans_eq ?_
  rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity),
    div_eq_mul_inv, mul_comm]

variable [NormedSpace ℝ E]

private lemma diff_derivative_bound {r C : ℝ} {n : ℕ} {f : E → ℂ}
    (hr : r ≤ 0) (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ x : E, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ C * (1 + ‖x‖) ^ r)
    (v x : E) :
    ‖iteratedFDeriv ℝ n (fun z => f z - f (z + v)) x‖ ≤
      (C * (1 + ‖v‖) ^ (-r) * ‖v‖) * (1 + ‖x‖) ^ r := by
  have hfn : ContDiff ℝ n f := hf.of_le (by simp)
  have hfv : ContDiff ℝ n (fun z => f (z + v)) := hfn.comp (contDiff_id.add contDiff_const)
  rw [fun_iteratedFDeriv_sub_apply hfn.contDiffAt hfv.contDiffAt,
    iteratedFDeriv_comp_add_right, norm_sub_rev]
  have hdiff : Differentiable ℝ (iteratedFDeriv ℝ n f) :=
    hf.differentiable_iteratedFDeriv (mod_cast ENat.natCast_lt_top n)
  have hb : ∀ y ∈ Metric.closedBall x ‖v‖, ‖fderiv ℝ (iteratedFDeriv ℝ n f) y‖ ≤
      C * ((1 + ‖v‖) ^ (-r) * (1 + ‖x‖) ^ r) := by
    intro y hy
    rw [norm_fderiv_iteratedFDeriv]
    exact (hbound y).trans (mul_le_mul_of_nonneg_left (translated_rpow_bound hr hy) hC)
  refine ((convex_closedBall x ‖v‖).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hdiff z) hb (Metric.mem_closedBall_self (norm_nonneg v))
    (show x + v ∈ Metric.closedBall x ‖v‖ by simp [Metric.mem_closedBall])).trans_eq ?_
  rw [add_sub_cancel_left]
  ring

private lemma shiftDiff_smooth {f : E → ℂ} (hf : ContDiff ℝ ∞ f) (u : ι → E) :
    ContDiff ℝ ∞ (shiftDiff u f) := by
  unfold shiftDiff
  exact ContDiff.sum fun i _ => hf.sub (hf.comp (contDiff_id.add contDiff_const))

private lemma shiftDiff_bound {r C : ℝ} {n : ℕ} {f : E → ℂ}
    (hr : r ≤ 0) (hC : 0 ≤ C) (hf : ContDiff ℝ ∞ f)
    (hbound : ∀ x : E, ‖iteratedFDeriv ℝ (n + 1) f x‖ ≤ C * (1 + ‖x‖) ^ r)
    (u : ι → E) (x : E) :
    ‖iteratedFDeriv ℝ n (shiftDiff u f) x‖ ≤
      (∑ i, C * (1 + ‖u i‖) ^ (-r) * ‖u i‖) * (1 + ‖x‖) ^ r := by
  have hfn : ContDiff ℝ n f := hf.of_le (by simp)
  have hu : ∀ i ∈ (univ : Finset ι), ContDiffAt ℝ n (fun z => f z - f (z + u i)) x :=
    fun i _ => (hfn.sub (hfn.comp (contDiff_id.add contDiff_const))).contDiffAt
  unfold shiftDiff
  rw [iteratedFDeriv_fun_sum_apply hu, Finset.sum_mul]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => diff_derivative_bound hr hC hf hbound (u i) x)

/-- A uniform bound for a derivative of order n gives the same decay for
an iterated sum of differences of order n. -/
theorem manyDiff_bound (u : ι → E) (n : ℕ) {r C : ℝ} (hr : r ≤ 0) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : E → ℂ, ContDiff ℝ ∞ f →
      (∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C * (1 + ‖x‖) ^ r) →
      ∀ x, ‖manyDiff u n f x‖ ≤ B * (1 + ‖x‖) ^ r := by
  induction n generalizing C with
  | zero =>
    refine ⟨C, hC, fun f _ hf x => ?_⟩
    simpa only [manyDiff, norm_iteratedFDeriv_zero] using hf x
  | succ n ih =>
    let C' : ℝ := ∑ i, C * (1 + ‖u i‖) ^ (-r) * ‖u i‖
    have hc' : 0 ≤ C' := Finset.sum_nonneg fun _ _ => by positivity
    obtain ⟨B,hB,h⟩ := ih hc'
    exact ⟨B, hB, fun f hf hb => h (shiftDiff u f) (shiftDiff_smooth hf u)
      (shiftDiff_bound hr hC hf hb u)⟩

end CMGold
end

end

section

/- Adapted for conductor eight from Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.SiegelLattice (Apache-2.0). -/

/- A zero mean character annihilates the sum of all translations over
a complete system of residues. Repeating the identity as often as the
degree gives enough decay for local normal convergence. -/

open NumberField Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace CMGold

variable {K : Type} [Field K] [NumberField K]

/-- The mixed embedding lattice has rank equal to the degree. -/
lemma summable_one_add_norm_emb_rpow (K : Type) [Field K] [NumberField K] {r : ℝ}
    (hr : r < -(deg K : ℝ)) :
    Summable (fun x : 𝓞 K => (1 + ‖emb x‖) ^ r) := by
  let j : 𝓞 K → mixedEmbedding.integerLattice K :=
    fun x => ⟨mixedEmbedding K (x : K), x, rfl⟩
  have hj : Function.Injective j := by
    intro x y h
    exact RingOfIntegers.coe_injective (mixedEmbedding_injective K (congrArg Subtype.val h))
  have h0 : r < - (Module.finrank ℤ (mixedEmbedding.integerLattice K) : ℝ) := by
    rw [ZLattice.rank ℝ, mixedEmbedding.finrank, ← deg_eq]
    exact hr
  refine Summable.of_norm_bounded_eventually
    ((ZLattice.summable_norm_rpow (mixedEmbedding.integerLattice K) r h0).comp_injective hj) ?_
  filter_upwards [Filter.eventually_cofinite_ne (0 : 𝓞 K)] with x hx
  have hn : 0 < ‖emb x‖ := by
    obtain ⟨v⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact (norm_pos_iff.mpr (emb_ne_zero hx v)).trans_le (norm_le_pi_norm _ v)
  change ‖(1 + ‖emb x‖) ^ r‖ ≤ ‖mixedEmbedding K (x : K)‖ ^ r
  rw [norm_mixedEmbedding_eq, Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_nonpos hn (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) (deg K)])

variable {d : 𝓞 K}

private lemma summable_char_factor (hd : d ≠ 0) (χ : QChar d)
    {f : 𝓞 K → ℂ} (hf : Summable f) :
    Summable fun x : 𝓞 K => qCharEval χ x * f x := by
  refine Summable.of_norm_bounded hf.norm fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ x)

omit [NumberField K] in
private lemma zero_sum_translated (χ : QChar d) [Fintype (QMod d)] (hχ : χ ≠ 1)
    (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i) (x : 𝓞 K) :
    ∑ i, qCharEval χ (x - rep i) = 0 := by
  refine (Fintype.sum_equiv (Equiv.subLeft (qModMk d x)) _ (fun j => χ j) ?_).trans
    (sum_qChar_apply_eq_zero_of_ne_one hχ)
  intro i
  simp only [qCharEval, map_sub, hrep, Equiv.subLeft_apply]

private lemma sum_translates_zero (hd : d ≠ 0) (χ : QChar d) [Fintype (QMod d)]
    (hχ : χ ≠ 1) (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i)
    {f : 𝓞 K → ℂ} (hf : Summable f) :
    ∑ i, ∑' x : 𝓞 K, qCharEval χ x * f (x + rep i) = 0 := by
  have he (i : QMod d) :
      ∑' x : 𝓞 K, qCharEval χ x * f (x + rep i) =
      ∑' x : 𝓞 K, qCharEval χ (x - rep i) * f x := by
    simpa using
      (Equiv.addRight (rep i)).tsum_eq (fun x => qCharEval χ (x - rep i) * f x)
  have hs (i : QMod d) : Summable fun x => qCharEval χ (x - rep i) * f x := by
    refine Summable.of_norm_bounded hf.norm fun x => ?_
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ _)
  simp_rw [he]
  rw [← Summable.tsum_finsetSum fun i _ => hs i]
  simp_rw [← Finset.sum_mul, zero_sum_translated χ hχ rep hrep, zero_mul, tsum_zero]

private lemma sum_shiftDiff (hd : d ≠ 0) (χ : QChar d) [Fintype (QMod d)] (hχ : χ ≠ 1)
    (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i)
    {g : Arch K → ℂ} (hg : Summable (fun x => g (emb x))) :
    Summable (fun x => shiftDiff (fun i => emb (rep i)) g (emb x)) ∧
    ∑' x, qCharEval χ x * shiftDiff (fun i => emb (rep i)) g (emb x) =
      (Fintype.card (QMod d) : ℂ) * ∑' x, qCharEval χ x * g (emb x) := by
  have hs (i : QMod d) : Summable fun x => g (emb (x + rep i)) :=
    hg.comp_injective (Equiv.addRight (rep i)).injective
  simp only [shiftDiff, ← emb_add]
  refine ⟨summable_sum fun i _ => hg.sub (hs i), ?_⟩
  have hc := summable_char_factor hd χ hg
  have hc' (i : QMod d) := summable_char_factor hd χ (hs i)
  simp_rw [Finset.mul_sum, mul_sub]
  rw [Summable.tsum_finsetSum fun i _ => hc.sub (hc' i)]
  simp_rw [fun i => hc.tsum_sub (hc' i)]
  rw [Finset.sum_sub_distrib, sum_translates_zero hd χ hχ rep hrep hg, sub_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma sum_manyDiff (hd : d ≠ 0) (χ : QChar d) [Fintype (QMod d)] (hχ : χ ≠ 1)
    (rep : QMod d → 𝓞 K) (hrep : ∀ i, qModMk d (rep i) = i)
    {g : Arch K → ℂ} (hg : Summable (fun x => g (emb x))) (n : ℕ) :
    ∑' x, qCharEval χ x * manyDiff (fun i => emb (rep i)) n g (emb x) =
      (Fintype.card (QMod d) : ℂ) ^ n * ∑' x, qCharEval χ x * g (emb x) := by
  induction n generalizing g with
  | zero => simp [manyDiff]
  | succ n ih =>
    obtain ⟨hs,he⟩ := sum_shiftDiff hd χ hχ rep hrep hg
    rw [manyDiff, ih hs, he, pow_succ, mul_assoc]

/-- A smooth holomorphic family on the archimedean vector space gives
a holomorphic continuation of the lattice sum against a nontrivial character.
Only a bound on the derivative of order equal to the degree is required
outside the half-plane of absolute convergence. -/
theorem analytic_lattice_sum (hd : d ≠ 0) {χ : QChar d} (hχ : χ ≠ 1)
    (g : ℂ → Arch K → ℂ) (hhol : ∀ x, Differentiable ℂ fun s => g s x)
    (hsm : ∀ s, ContDiff ℝ ∞ (g s))
    (hbound : ∀ S : Set ℂ, IsCompact S → (∀ s ∈ S, 0 < s.re) →
      ∃ C σ : ℝ, 0 < C ∧ 0 < σ ∧ ∀ s ∈ S, ∀ x : Arch K,
        ‖iteratedFDeriv ℝ (deg K) (g s) x‖ ≤ C * (1 + ‖x‖)^(-(deg K : ℝ) - σ))
    (hsum : ∀ s : ℂ, 1 < s.re → Summable (fun z : 𝓞 K => g s (emb z))) :
    ∃ Lext : ℂ → ℂ, DifferentiableOn ℂ Lext {s : ℂ | 0 < s.re} ∧
      ∀ s : ℂ, 1 < s.re → Lext s = ∑' z : 𝓞 K, qCharEval χ z * g s (emb z) := by
  let : Fintype (QMod d) := fintypeQMod hd
  choose rep hrep using (qModMk_surjective d)
  let u : QMod d → Arch K := fun i => emb (rep i)
  let N := (Fintype.card (QMod d) : ℂ) ^ deg K
  have hN : N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')
  let term : 𝓞 K → ℂ → ℂ := fun z s => qCharEval χ z * manyDiff u (deg K) (g s) (emb z)
  have hterm (z : 𝓞 K) : Differentiable ℂ (term z) :=
    (differentiable_const _).mul (differentiable_manyDiff u (deg K) hhol (emb z))
  have hdiff : DifferentiableOn ℂ (fun s => ∑' z, term z s) {s : ℂ | 0 < s.re} := by
    intro s₀ hs₀
    change 0 < s₀.re at hs₀
    let S := Metric.closedBall s₀ (s₀.re / 2)
    have hS : ∀ s ∈ S, 0 < s.re := by
      intro s hs
      have h := Complex.re_le_norm (s₀ - s)
      rw [Complex.sub_re, norm_sub_rev, ← dist_eq_norm_sub] at h
      linarith only [h, Metric.mem_closedBall.mp hs, hs₀]
    obtain ⟨C,σ,hC,hσ,hb⟩ := hbound S (isCompact_closedBall _ _) hS
    have hr : -(deg K : ℝ) - σ < -(deg K : ℝ) := by linarith only [hσ]
    obtain ⟨B,_,hB⟩ := manyDiff_bound u (deg K)
      (hr.le.trans (neg_nonpos.mpr (Nat.cast_nonneg _))) hC.le
    let U := Metric.ball s₀ (s₀.re / 2)
    have hu : IsOpen U := Metric.isOpen_ball
    have hsumB := (summable_one_add_norm_emb_rpow K hr).mul_left B
    have hle : ∀ z : 𝓞 K, ∀ s ∈ U, ‖term z s‖ ≤ B * (1 + ‖emb z‖) ^ (-(deg K : ℝ) - σ) := by
      intro z s hs
      dsimp only [term]
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_qCharEval_le_one hd χ z)).trans
        (hB _ (hsm s) (hb s (Metric.ball_subset_closedBall hs)) (emb z))
    have H := Complex.differentiableOn_tsum_of_summable_norm hsumB
      (fun z => (hterm z).differentiableOn) hu hle
    exact (H.differentiableAt (Metric.ball_mem_nhds _ (half_pos hs₀))).differentiableWithinAt
  refine ⟨fun s => N⁻¹ * ∑' z, term z s, (differentiableOn_const _).mul hdiff, ?_⟩
  intro s hs
  have he : ∑' z, term z s = N * ∑' z : 𝓞 K, qCharEval χ z * g s (emb z) :=
    sum_manyDiff hd χ hχ rep hrep (hsum s hs) (deg K)
  exact (congrArg (N⁻¹ * ·) he).trans (inv_mul_cancel_left₀ hN _)

end CMGold
end

end
