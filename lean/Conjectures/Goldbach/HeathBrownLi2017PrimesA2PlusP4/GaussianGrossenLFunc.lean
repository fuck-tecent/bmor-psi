import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianSiegelWalfisz
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.GaussianGrossenAngleSum

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology Set GaussianChen

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

noncomputable section

/-!
# Gaussian Grossencharacter L-Functions `L(s, χ, k)` (`k ≠ 0`)

Constructs the analytic continuation of `L(s, χ, k) = ∑_{z primary} χ(z) (z/‖z‖)^{4k} N(z)^{-s}`
to `Re(s) > 1/2`, proves small-power growth bounds for `L` and `L'`, proves the 3-4-1 inequality
and uniform strip lower bound `‖L(σ + it, χ, k)‖ ≥ c * ((N(d)+2) * (|k|+2) * (|t|+2))^{-ε}`
for ALL `d ≠ 0`, ALL even `χ : GaussianChar d`, and ALL `k ≠ 0` (no Siegel zero since `(χ, k)² = (χ², 2k)` has `2k ≠ 0`!).
-/

/-- Möbius-twisted Grossencharacter Dirichlet coefficient. -/
def gGrossenMuCoeff {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryNormSet n, (gMu z : ℂ) * gCharEval χ z * gAngleChar k z

/-- Prime-power Grossencharacter Dirichlet coefficient `Λ(z) χ(z) (z/‖z‖)^{4k}`. -/
def gGrossenPrimeCoeff {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z

/-- Log-series Grossencharacter Dirichlet coefficient `gGrossenPrimeCoeff χ k n / log n`. -/
def gGrossenLogCoeff {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else gGrossenPrimeCoeff χ k n / (Real.log (n : ℝ) : ℂ)

lemma gGrossenPrimeCoeff_zero {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) :
    gGrossenPrimeCoeff χ k 0 = 0 := by
  simp [gGrossenPrimeCoeff, gPrimaryNormSet_zero]

lemma gGrossenPrimeCoeff_one {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) :
    gGrossenPrimeCoeff χ k 1 = 0 := by
  simp [gGrossenPrimeCoeff, gPrimaryNormSet_one, gLambda_one]

lemma gGrossenLogCoeff_one {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) :
    gGrossenLogCoeff χ k 1 = 0 := by
  simp [gGrossenLogCoeff]

lemma norm_gGrossenMuCoeff_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (k : ℤ) (n : ℕ) :
    ‖gGrossenMuCoeff χ k n‖ ≤ (gRepCount n : ℝ) := by
  unfold gGrossenMuCoeff gRepCount
  calc ‖∑ z ∈ gPrimaryNormSet n, (gMu z : ℂ) * gCharEval χ z * gAngleChar k z‖
      ≤ ∑ z ∈ gPrimaryNormSet n, ‖(gMu z : ℂ) * gCharEval χ z * gAngleChar k z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ gPrimaryNormSet n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [norm_mul, norm_mul]
        have h1 : ‖(gMu z : ℂ)‖ ≤ 1 := by unfold gMu; split_ifs <;> simp
        have h2 : ‖gCharEval χ z‖ ≤ 1 := norm_gCharEval_le_one hd χ z
        have h3 : ‖gAngleChar k z‖ ≤ 1 := norm_gAngleChar_le_one k z
        have h12 : ‖(gMu z : ℂ)‖ * ‖gCharEval χ z‖ ≤ 1 :=
          (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
        exact (mul_le_mul h12 h3 (norm_nonneg _) zero_le_one).trans (by norm_num)
    _ = ((gPrimaryNormSet n).card : ℝ) := by simp

lemma norm_gGrossenPrimeCoeff_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (k : ℤ) (n : ℕ) :
    ‖gGrossenPrimeCoeff χ k n‖ ≤ 2 * Real.log (n : ℝ) := by
  by_cases hn1 : n ≤ 1
  · have h0 : gGrossenPrimeCoeff χ k n = 0 := by
      interval_cases n
      · exact gGrossenPrimeCoeff_zero χ k
      · exact gGrossenPrimeCoeff_one χ k
    rw [h0, norm_zero]
    have hlog : 0 ≤ Real.log (n : ℝ) := by interval_cases n <;> simp
    linarith only [hlog]
  unfold gGrossenPrimeCoeff
  let F := (gPrimaryNormSet n).filter (fun z => gLambda z ≠ 0)
  have hsum : ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z =
      ∑ z ∈ F, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun z _ => by by_cases h : gLambda z = 0 <;> simp [h]
  rw [hsum]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  calc ‖∑ z ∈ F, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z‖
      ≤ ∑ z ∈ F, ‖(gLambda z : ℂ) * gCharEval χ z * gAngleChar k z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ F, Real.log (n : ℝ) := by
        refine Finset.sum_le_sum fun z hz => ?_
        rcases mem_gPrimaryNormSet.1 (Finset.mem_filter.1 hz).1 with ⟨hzp, hzn⟩
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
        have hle := gLambda_le_log_gnorm (isPrimary_ne_zero hzp)
        rw [hzn] at hle
        have h1 := norm_gCharEval_le_one hd χ z
        have h2 := norm_gAngleChar_le_one k z
        have h12 : ‖gCharEval χ z‖ * ‖gAngleChar k z‖ ≤ 1 :=
          (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans (by norm_num)
        rw [mul_assoc]
        exact (mul_le_of_le_one_right (gLambda_nonneg z) h12).trans hle
    _ = (F.card : ℝ) * Real.log (n : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_gLambda_ne_zero_norm_le_two n) hlog_nn

lemma norm_gGrossenLogCoeff_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (k : ℤ) (n : ℕ) :
    ‖gGrossenLogCoeff χ k n‖ ≤ 2 := by
  unfold gGrossenLogCoeff
  split_ifs with h
  · norm_num
  · have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog, div_le_iff₀ hlog]
    exact norm_gGrossenPrimeCoeff_le hd χ k n

lemma LSeriesSummable_gGrossenDirCoeff {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (k : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gGrossenDirCoeff χ k) s := by
  refine (LSeriesSummable_gRepCount hs).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_gGrossenDirCoeff_le hd χ k n) (norm_nonneg _)

lemma LSeriesSummable_gGrossenMuCoeff {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (k : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gGrossenMuCoeff χ k) s := by
  refine (LSeriesSummable_gRepCount hs).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_gGrossenMuCoeff_le hd χ k n) (norm_nonneg _)

lemma LSeriesSummable_gGrossenLogCoeff {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (k : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gGrossenLogCoeff χ k) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 2) (fun n _ => norm_gGrossenLogCoeff_le hd χ k n) hs

lemma LSeriesSummable_gGrossenPrimeCoeff {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d) (k : ℤ)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gGrossenPrimeCoeff χ k) s := by
  have habs : LSeries.abscissaOfAbsConv (gGrossenLogCoeff χ k) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hz =>
      LSeriesSummable_gGrossenLogCoeff hd χ k hz)
  have hlog := LSeriesSummable_logMul_of_lt_re (f := gGrossenLogCoeff χ k)
    (lt_of_le_of_lt habs (by exact_mod_cast hs))
  refine (LSeriesSummable_congr s fun {n} hn => ?_).2 hlog
  simp only [LSeries.logMul, gGrossenLogCoeff]
  by_cases h1 : n = 1
  · subst h1; simp [gGrossenPrimeCoeff_one]
  · have hgt : ¬ n ≤ 1 := by omega
    rw [ite_eq_right hgt]
    have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hclog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hclog]; field_simp [hlogne]

lemma gGrossenMuCoeff_conv_dirCoeff {d : GaussianInt} {χ : GaussianChar d}
    (he : IsEvenChar χ) (k : ℤ) :
    LSeries.convolution (gGrossenMuCoeff χ k) (gGrossenDirCoeff χ k) = LSeries.delta := by
  ext n
  have hconv := gPrimaryNormSet_conv
    (fun x => (gMu x : ℂ) * gCharEval χ x * gAngleChar k x)
    (fun y => gCharEval χ y * gAngleChar k y) n
  change LSeries.convolution (gGrossenMuCoeff χ k) (gGrossenDirCoeff χ k) n = _ at hconv
  rw [hconv]
  have hrew : ∀ z ∈ gPrimaryNormSet n,
      ∑ e ∈ gDivisors z,
        ((gMu e : ℂ) * gCharEval χ e * gAngleChar k e) *
          (gCharEval χ (primary (z / e)) * gAngleChar k (primary (z / e))) =
        (gCharEval χ z * gAngleChar k z) * ∑ e ∈ gDivisors z, (gMu e : ℂ) := by
    intro z hz
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e hde => ?_
    have hzp := (mem_gPrimaryNormSet.1 hz).1
    have hmul1 : gCharEval χ e * gCharEval χ (primary (z / e)) = gCharEval χ z := by
      rw [← gCharEval_mul, ← isEvenChar_primary he, primary_mul_cofactor hde, primary_eq_self hzp]
    have hmul2 : gAngleChar k e * gAngleChar k (primary (z / e)) = gAngleChar k z := by
      rw [← gAngleChar_mul, ← gAngleChar_primary k, primary_mul_cofactor hde, primary_eq_self hzp]
    calc ((gMu e : ℂ) * gCharEval χ e * gAngleChar k e) *
          (gCharEval χ (primary (z / e)) * gAngleChar k (primary (z / e)))
        = (gCharEval χ e * gCharEval χ (primary (z / e))) *
          (gAngleChar k e * gAngleChar k (primary (z / e))) * (gMu e : ℂ) := by ring
      _ = (gCharEval χ z * gAngleChar k z) * (gMu e : ℂ) := by rw [hmul1, hmul2]
  rw [Finset.sum_congr rfl hrew]
  by_cases hn1 : n = 1
  · subst hn1
    simp [gPrimaryNormSet_one, gDivisors_one, gMu_one, gCharEval_one, gAngleChar_one, LSeries.delta]
  · simp only [LSeries.delta, ite_eq_right hn1]
    refine Finset.sum_eq_zero fun z hz => ?_
    rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, hzn⟩
    have hnu : ¬ IsUnit z := fun hu => hn1 (hzn ▸ (isUnit_iff_gnorm_eq_one z).1 hu)
    have hmu0 : ∑ e ∈ gDivisors z, gMu e = 0 := by
      rw [sum_gDivisors_gMu (isPrimary_ne_zero hzp), ite_eq_right hnu]
    have hmuC : ∑ e ∈ gDivisors z, (gMu e : ℂ) = 0 := by exact_mod_cast hmu0
    rw [hmuC, mul_zero]

lemma gGrossenPrimeCoeff_conv_dirCoeff {d : GaussianInt} {χ : GaussianChar d}
    (he : IsEvenChar χ) (k : ℤ) :
    LSeries.convolution (gGrossenPrimeCoeff χ k) (gGrossenDirCoeff χ k) =
      LSeries.logMul (gGrossenDirCoeff χ k) := by
  ext n
  have hconv := gPrimaryNormSet_conv
    (fun x => (gLambda x : ℂ) * gCharEval χ x * gAngleChar k x)
    (fun y => gCharEval χ y * gAngleChar k y) n
  change LSeries.convolution (gGrossenPrimeCoeff χ k) (gGrossenDirCoeff χ k) n = _ at hconv
  rw [hconv]
  have hrew : ∀ z ∈ gPrimaryNormSet n,
      ∑ e ∈ gDivisors z,
        ((gLambda e : ℂ) * gCharEval χ e * gAngleChar k e) *
          (gCharEval χ (primary (z / e)) * gAngleChar k (primary (z / e))) =
        (Real.log (n : ℝ) : ℂ) * (gCharEval χ z * gAngleChar k z) := by
    intro z hz
    rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, hzn⟩
    have hsum_lam : ∑ e ∈ gDivisors z, (gLambda e : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← hzn, ← Complex.ofReal_sum, sum_gDivisors_gLambda (isPrimary_ne_zero hzp)]
    rw [← hsum_lam, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e hde => ?_
    have hmul1 : gCharEval χ e * gCharEval χ (primary (z / e)) = gCharEval χ z := by
      rw [← gCharEval_mul, ← isEvenChar_primary he, primary_mul_cofactor hde, primary_eq_self hzp]
    have hmul2 : gAngleChar k e * gAngleChar k (primary (z / e)) = gAngleChar k z := by
      rw [← gAngleChar_mul, ← gAngleChar_primary k, primary_mul_cofactor hde, primary_eq_self hzp]
    calc ((gLambda e : ℂ) * gCharEval χ e * gAngleChar k e) *
          (gCharEval χ (primary (z / e)) * gAngleChar k (primary (z / e)))
        = (gLambda e : ℂ) *
          ((gCharEval χ e * gCharEval χ (primary (z / e))) *
           (gAngleChar k e * gAngleChar k (primary (z / e)))) := by ring
      _ = (gLambda e : ℂ) * (gCharEval χ z * gAngleChar k z) := by rw [hmul1, hmul2]
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  simp only [LSeries.logMul, gGrossenDirCoeff]
  rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]

lemma LSeries_gGrossenMuCoeff_mul_dirCoeff {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) (k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenMuCoeff χ k) s * LSeries (gGrossenDirCoeff χ k) s = 1 := by
  rw [← LSeries_convolution' (LSeriesSummable_gGrossenMuCoeff hd χ k hs)
      (LSeriesSummable_gGrossenDirCoeff hd χ k hs),
    gGrossenMuCoeff_conv_dirCoeff he k, LSeries_delta]
  rfl

lemma LSeries_gGrossenDirCoeff_ne_zero {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) (k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenDirCoeff χ k) s ≠ 0 :=
  right_ne_zero_of_mul ((LSeries_gGrossenMuCoeff_mul_dirCoeff hd he k hs).symm ▸ one_ne_zero)

lemma LSeries_gGrossenMuCoeff_eq_inv {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) (k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenMuCoeff χ k) s = (LSeries (gGrossenDirCoeff χ k) s)⁻¹ := by
  have hne := LSeries_gGrossenDirCoeff_ne_zero hd he k hs
  exact eq_inv_of_mul_eq_one_left (LSeries_gGrossenMuCoeff_mul_dirCoeff hd he k hs)

theorem LSeries_gGrossenDirCoeff_eq_exp {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) (k : ℤ) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenDirCoeff χ k) s = Complex.exp (LSeries (gGrossenLogCoeff χ k) s) := by
  have habsD : LSeries.abscissaOfAbsConv (gGrossenDirCoeff χ k) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hz =>
      LSeriesSummable_gGrossenDirCoeff hd χ k hz)
  have habsL : LSeries.abscissaOfAbsConv (gGrossenLogCoeff χ k) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hz =>
      LSeriesSummable_gGrossenLogCoeff hd χ k hz)
  let H : ℂ → ℂ := fun z => LSeries (gGrossenDirCoeff χ k) z * Complex.exp (-LSeries (gGrossenLogCoeff χ k) z)
  have hderiv_zero : ∀ z ∈ {w : ℂ | 1 < w.re}, deriv H z = 0 := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (gGrossenDirCoeff χ k) < (z.re : EReal) :=
      lt_of_le_of_lt habsD (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (gGrossenLogCoeff χ k) < (z.re : EReal) :=
      lt_of_le_of_lt habsL (by exact_mod_cast hz)
    have hdH : HasDerivAt H
        ((-LSeries (LSeries.logMul (gGrossenDirCoeff χ k)) z) * Complex.exp (-LSeries (gGrossenLogCoeff χ k) z) +
          LSeries (gGrossenDirCoeff χ k) z *
            (Complex.exp (-LSeries (gGrossenLogCoeff χ k) z) * (- -LSeries (LSeries.logMul (gGrossenLogCoeff χ k)) z))) z :=
      (LSeries_hasDerivAt habs1).mul (LSeries_hasDerivAt habs2).neg.cexp
    rw [hdH.deriv]
    have hlog_eq : LSeries (LSeries.logMul (gGrossenLogCoeff χ k)) z = LSeries (gGrossenPrimeCoeff χ k) z := by
      refine LSeries_congr (fun {n} hn => ?_) z
      simp only [LSeries.logMul, gGrossenLogCoeff]
      by_cases h1 : n = 1
      · subst h1; simp [gGrossenPrimeCoeff_one]
      · have hgt : ¬ n ≤ 1 := by omega
        rw [ite_eq_right hgt]
        have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
        have hclog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
        rw [hclog]; field_simp [hlogne]
    have hconv : LSeries (LSeries.logMul (gGrossenDirCoeff χ k)) z =
        LSeries (gGrossenPrimeCoeff χ k) z * LSeries (gGrossenDirCoeff χ k) z := by
      rw [← gGrossenPrimeCoeff_conv_dirCoeff he k]
      exact LSeries_convolution' (LSeriesSummable_gGrossenPrimeCoeff hd χ k hz)
        (LSeriesSummable_gGrossenDirCoeff hd χ k hz)
    rw [hlog_eq, hconv]; ring
  have hopen_set : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv_set : Convex ℝ {w : ℂ | 1 < w.re} := convex_halfSpace_re_gt 1
  have hdiff : DifferentiableOn ℂ H {w : ℂ | 1 < w.re} := fun z hz =>
    ((LSeries_hasDerivAt (lt_of_le_of_lt habsD (by exact_mod_cast hz))).differentiableAt.mul
      (LSeries_hasDerivAt (lt_of_le_of_lt habsL (by exact_mod_cast hz))).differentiableAt.neg.cexp).differentiableWithinAt
  have hconst : ∀ z ∈ {w : ℂ | 1 < w.re}, H z = H 2 := fun z hz =>
    hopen_set.is_const_of_deriv_eq_zero hconv_set.isPreconnected hdiff hderiv_zero hz (by norm_num)
  have htend : Tendsto (fun x : ℝ => H (x : ℂ)) atTop (𝓝 1) := by
    have h1 := LSeries.tendsto_atTop (f := gGrossenDirCoeff χ k) (lt_of_le_of_lt habsD (EReal.coe_lt_top 1))
    have h2 := LSeries.tendsto_atTop (f := gGrossenLogCoeff χ k) (lt_of_le_of_lt habsL (EReal.coe_lt_top 1))
    rw [gGrossenDirCoeff_one] at h1
    rw [gGrossenLogCoeff_one] at h2
    have h3 : Tendsto (fun x : ℝ => Complex.exp (-LSeries (gGrossenLogCoeff χ k) (x : ℂ))) atTop
        (𝓝 (Complex.exp (-0))) := (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h2
    simpa only [neg_zero, Complex.exp_zero, mul_one] using h1.mul h3
  have hev_const : ∀ᶠ x : ℝ in atTop, H (x : ℂ) = H 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact hconst (x : ℂ) (by simpa using hx)
  have hH2 : H 2 = 1 := tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_const.mono fun _ h => h.symm)) htend
  have hHs : H s = 1 := (hconst s hs).trans hH2
  dsimp [H] at hHs
  calc LSeries (gGrossenDirCoeff χ k) s
      = (LSeries (gGrossenDirCoeff χ k) s * Complex.exp (-LSeries (gGrossenLogCoeff χ k) s)) *
          Complex.exp (LSeries (gGrossenLogCoeff χ k) s) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (LSeries (gGrossenLogCoeff χ k) s) := by rw [hHs, one_mul]

/-- The 3-4-1 trigonometric inequality for Grossencharacter L-series on `Re(s) > 1`. -/
theorem gGrossenLSeries_three_four_one {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) (k : ℤ) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖LSeries (gDirCoeff (1 : GaussianChar d)) (σ : ℂ)‖ ^ 3 *
      ‖LSeries (gGrossenDirCoeff χ k) ((σ : ℂ) + I * t)‖ ^ 4 *
      ‖LSeries (gGrossenDirCoeff (χ ^ 2) (2 * k)) ((σ : ℂ) + 2 * I * t)‖ := by
  have he1 : IsEvenChar (1 : GaussianChar d) := isEvenChar_one
  have he2 : IsEvenChar (χ ^ 2) := by rw [sq]; exact isEvenChar_mul he he
  rw [LSeries_gDirCoeff_eq_exp_gLogCoeff hd he1 (by simpa using hσ),
    LSeries_gGrossenDirCoeff_eq_exp hd he k (by simp; linarith only [hσ]),
    LSeries_gGrossenDirCoeff_eq_exp hd he2 (2 * k) (by simp; linarith only [hσ])]
  simp only [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.2
  have hs1 := LSeriesSummable_gLogCoeff hd (1 : GaussianChar d) (s := (σ : ℂ)) (by simpa using hσ)
  have hs2 := LSeriesSummable_gGrossenLogCoeff hd χ k (s := (σ : ℂ) + I * t) (by simp; linarith only [hσ])
  have hs3 := LSeriesSummable_gGrossenLogCoeff hd (χ ^ 2) (2 * k) (s := (σ : ℂ) + 2 * I * t)
    (by simp; linarith only [hσ])
  have hr1 : Summable (fun n => (LSeries.term (gLogCoeff (1 : GaussianChar d)) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs1
  have hr2 : Summable (fun n => (LSeries.term (gGrossenLogCoeff χ k) ((σ : ℂ) + I * t) n).re) :=
    Complex.reCLM.summable hs2
  have hr3 : Summable (fun n => (LSeries.term (gGrossenLogCoeff (χ ^ 2) (2 * k)) ((σ : ℂ) + 2 * I * t) n).re) :=
    Complex.reCLM.summable hs3
  rw [LSeries, LSeries, LSeries, Complex.re_tsum hs1, Complex.re_tsum hs2, Complex.re_tsum hs3]
  simp only [Nat.cast_ofNat]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hr1.mul_left 3).tsum_add (hr2.mul_left 4),
    ← ((hr1.mul_left 3).add (hr2.mul_left 4)).tsum_add hr3]
  refine tsum_nonneg fun n => ?_
  by_cases hn1 : n ≤ 1
  · interval_cases n <;> simp [LSeries.term, gLogCoeff, gGrossenLogCoeff]
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  simp only [LSeries.term_of_ne_zero hn0, gLogCoeff, gGrossenLogCoeff, ite_eq_right hn1,
    gPrimeCoeff, gGrossenPrimeCoeff]
  have hcpow1 : (n : ℂ) ^ (σ : ℂ) = ((n : ℝ) ^ σ : ℝ) := by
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
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]; simp
  have hrew1 : ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (1 : GaussianChar d) z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (σ : ℂ)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval (1 : GaussianChar d) z).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow1, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_neg hnpos.le,
      mul_comm _ ((((Real.log (n : ℝ))⁻¹ * _) : ℝ) : ℂ), Complex.re_ofReal_mul, Complex.re_sum]
    have h1 : (Real.log (n : ℝ))⁻¹ * (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) / Real.log (n : ℝ) := by ring
    rw [h1]; congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew2 : ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval χ z * gAngleChar k z * (n : ℂ) ^ (-(I * t))).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow2, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval χ z * gAngleChar k z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t))) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * (gCharEval χ z * gAngleChar k z * (n : ℂ) ^ (-(I * t))) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew3 : ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (χ ^ 2) z * gAngleChar (2 * k) z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + 2 * I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * ((gCharEval χ z * gAngleChar k z * (n : ℂ) ^ (-(I * t))) ^ 2).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow3, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (χ ^ 2) z * gAngleChar (2 * k) z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * ((gCharEval χ z * gAngleChar k z * (n : ℂ) ^ (-(I * t))) ^ 2) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hch2 : gCharEval (χ ^ 2) z = gCharEval χ z ^ 2 := by
        unfold gCharEval; rw [sq, MulChar.mul_apply, sq]
      rw [hch2, ← gAngleChar_sq k z, mul_pow, mul_pow]; push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  rw [hrew1, hrew2, hrew3]
  have hcomb : (3 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval (1 : GaussianChar d) z).re) +
      (4 : ℝ) * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval χ z * gAngleChar k z * (n : ℂ) ^ (-(I * t))).re) +
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * ((gCharEval χ z * gAngleChar k z * (n : ℂ) ^ (-(I * t))) ^ 2).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z *
          (3 * (gCharEval (1 : GaussianChar d) z).re +
           4 * (gCharEval χ z * gAngleChar k z * (n : ℂ) ^ (-(I * t))).re +
           ((gCharEval χ z * gAngleChar k z * (n : ℂ) ^ (-(I * t))) ^ 2).re) := by
    rw [← mul_assoc 3, ← mul_assoc 4, mul_comm 3 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)),
      mul_comm 4 ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)), mul_assoc, mul_assoc, ← mul_add, ← mul_add]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hcomb]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z _ => mul_nonneg (gLambda_nonneg z) ?_)
  by_cases hcop : IsCoprime z d
  · have h1 : (gCharEval (1 : GaussianChar d) z).re = 1 := by
      unfold gCharEval; rw [MulChar.one_apply (isUnit_gModMk_iff.2 hcop)]; simp
    set u : ℂ := gCharEval χ z * gAngleChar k z * (n : ℂ) ^ (-(I * t))
    have hu : ‖u‖ ≤ 1 := by
      dsimp [u]; rw [norm_mul, norm_mul, hphase_norm, mul_one]
      exact (mul_le_mul (norm_gCharEval_le_one hd χ z) (norm_gAngleChar_le_one k z)
        (norm_nonneg _) zero_le_one).trans (by norm_num)
    have hsq : u.re ^ 2 + u.im ^ 2 ≤ 1 := by
      have hn2 : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith only [hu, norm_nonneg u, hn2]
    have hu2 : (u ^ 2).re = u.re ^ 2 - u.im ^ 2 := by rw [sq, Complex.mul_re]; ring
    rw [h1, hu2]; nlinarith only [hsq, sq_nonneg (u.re + 1)]
  · have h1 : gCharEval (1 : GaussianChar d) z = 0 := gCharEval_eq_zero_of_not_isCoprime _ hcop
    have h2 : gCharEval χ z = 0 := gCharEval_eq_zero_of_not_isCoprime _ hcop
    simp [h1, h2]

/-! ### Part 2: Analytic Continuation and Growth Bounds for `gGrossenLFunction χ k` -/

lemma norm_gGrossenDirSum_floor_le {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) {k : ℤ} (hne : χ ≠ 1 ∨ k ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖gGrossenDirSum χ k ⌊t⌋₊‖ ≤ 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
  calc ‖gGrossenDirSum χ k ⌊t⌋₊‖
      ≤ 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * Real.sqrt (⌊t⌋₊ : ℝ) :=
        norm_gGrossenDirSum_le hd he hne ⌊t⌋₊
    _ ≤ 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * Real.sqrt t :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le ht)) (by positivity)
    _ = 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
        congr 1; exact Real.sqrt_eq_rpow t

lemma measurable_gGrossenDirSum_floor {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) :
    Measurable (fun t : ℝ => gGrossenDirSum χ k ⌊t⌋₊) :=
  (measurable_of_countable (fun N : ℕ => gGrossenDirSum χ k N)).comp Nat.measurable_floor

/-- Abel summation tail integral `∫_{u}^∞ gGrossenDirSum χ k ⌊t⌋₊ * t^{-(s+1)} dt`. -/
def gGrossenTail {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi u, gGrossenDirSum χ k ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))

/-- Analytic continuation of Grossencharacter `L(s, χ, k)` to `Re(s) > 1/2`. -/
def gGrossenLFunction {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (s : ℂ) : ℂ :=
  s * gGrossenTail χ k 1 s

lemma gGrossenTail_integrable {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {k : ℤ} (hne : χ ≠ 1 ∨ k ≠ 0)
    {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun t : ℝ => gGrossenDirSum χ k ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Set.Ioi u) := by
  have hp : (1 / 2 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul
    (4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ))
  have hm_pow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi u)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, one_re]; linarith only [hs]) hu).aestronglyMeasurable
  refine hi.mono' ((measurable_gGrossenDirSum_floor χ k).aestronglyMeasurable.restrict.mul hm_pow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := hu.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
  simp only [neg_re, add_re, one_re]
  calc ‖gGrossenDirSum χ k ⌊t⌋₊‖ * t ^ (-(s.re + 1))
      ≤ (4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right (norm_gGrossenDirSum_floor_le hd he hne htpos.le)
          (Real.rpow_nonneg htpos.le _)
    _ = 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
        rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring

lemma gGrossenTail_norm_le {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {k : ℤ} (hne : χ ≠ 1 ∨ k ≠ 0)
    {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖gGrossenTail χ k u s‖ ≤
      4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
  have hp : (1 / 2 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul
    (4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ))
  calc ‖gGrossenTail χ k u s‖
      ≤ ∫ t in Set.Ioi u, 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) *
          t ^ ((1 / 2 : ℝ) - s.re - 1) := by
        apply norm_integral_le_of_norm_le hi
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := hu.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
        simp only [neg_re, add_re, one_re]
        calc ‖gGrossenDirSum χ k ⌊t⌋₊‖ * t ^ (-(s.re + 1))
            ≤ (4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right (norm_gGrossenDirSum_floor_le hd he hne htpos.le)
                (Real.rpow_nonneg htpos.le _)
          _ = 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
              rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring
    _ = 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) *
          (-u ^ ((1 / 2 : ℝ) - s.re - 1 + 1) / ((1 / 2 : ℝ) - s.re - 1 + 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hu]
    _ = 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ) * u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
        have h1 : (1 / 2 : ℝ) - s.re - 1 + 1 = (1 / 2 : ℝ) - s.re := by ring
        rw [h1]
        have hne1 : (1 / 2 : ℝ) - s.re ≠ 0 := by linarith only [hs]
        have hne2 : s.re - 1 / 2 ≠ 0 := by linarith only [hs]
        have hneg : -u ^ ((1 / 2 : ℝ) - s.re) / ((1 / 2 : ℝ) - s.re) =
            u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
          rw [div_eq_div_iff hne1 hne2]; ring
        rw [hneg]; ring

lemma gGrossenTail_eq_mellin {d : GaussianInt} (χ : GaussianChar d) (k : ℤ)
    {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    gGrossenTail χ k u s = mellin ((Set.Ioi u).indicator (fun t : ℝ => gGrossenDirSum χ k ⌊t⌋₊)) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Set.Ioi u ∩ Set.Ioi 0 = Set.Ioi u := Set.inter_eq_left.2 fun t ht => hu.trans_lt ht
  rw [he]
  unfold gGrossenTail
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul]; rw [mul_comm]; congr 2; ring

lemma gGrossenTail_differentiableAt {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {k : ℤ} (hne : χ ≠ 1 ∨ k ≠ 0)
    {u : ℝ} (hu : 0 < u) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (gGrossenTail χ k u) s := by
  let C0 : ℝ := 4000 * ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)
  let B : ℝ → ℂ := (Set.Ioi u).indicator (fun t => gGrossenDirSum χ k ⌊t⌋₊)
  have hm : Measurable B := (measurable_gGrossenDirSum_floor χ k).indicator measurableSet_Ioi
  have hBbound : ∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ C0 * t ^ (1 / 2 : ℝ) := by
    intro t ht
    by_cases htu : t ∈ Set.Ioi u
    · simp only [B, Set.indicator_of_mem htu]
      exact norm_gGrossenDirSum_floor_le hd he hne ht
    · simp only [B, Set.indicator_of_notMem htu, norm_zero]
      exact mul_nonneg (by dsimp [C0]; positivity) (Real.rpow_nonneg ht _)
  have hloc : LocallyIntegrableOn B (Set.Ioi 0) := by
    intro x hx
    refine ⟨Set.Ioo (0 : ℝ) (x + 1), nhdsWithin_le_nhds (Ioo_mem_nhds hx (by linarith only)), ?_⟩
    have hconst : IntegrableOn (fun _ : ℝ => C0 * (x + 1) ^ (1 / 2 : ℝ)) (Set.Ioo (0 : ℝ) (x + 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    calc ‖B t‖ ≤ C0 * t ^ (1 / 2 : ℝ) := hBbound t ht.1.le
      _ ≤ C0 * (x + 1) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2.le (by norm_num))
            (by dsimp [C0]; positivity)
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(-(1 / 2 : ℝ)))) := by
    refine Asymptotics.isBigO_iff.2 ⟨C0, ?_⟩
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp only [neg_neg, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht _)]
    exact hBbound t ht
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t ^ (-(-s.re - 1))) := by
    refine Asymptotics.isBigO_iff.2 ⟨0, ?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B, not_lt.2 ht.le]
  have hd_mel := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simp only [neg_re]; linarith only [hs] : (-s).re < -(1 / 2 : ℝ))
    hbot (by simp only [neg_re]; linarith only : -s.re - 1 < (-s).re)
  have heq : gGrossenTail χ k u = fun z => mellin B (-z) := funext (gGrossenTail_eq_mellin χ k hu.le)
  rw [heq]
  exact hd_mel.comp s differentiableAt_id.neg

lemma gGrossenLFunction_differentiableAt {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {k : ℤ} (hne : χ ≠ 1 ∨ k ≠ 0) {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (gGrossenLFunction χ k) s :=
  differentiableAt_id.mul (gGrossenTail_differentiableAt hd he hne zero_lt_one hs)

lemma gGrossenLFunction_analyticAt {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {k : ℤ} (hne : χ ≠ 1 ∨ k ≠ 0) {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (gGrossenLFunction χ k) s := by
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (gGrossenLFunction χ k) {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    fun z hz => (gGrossenLFunction_differentiableAt hd he hne hz).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hs)

lemma gGrossenLFunction_eq_LSeries {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d} (k : ℤ)
    {s : ℂ} (hs : 1 < s.re) : gGrossenLFunction χ k s = LSeries (gGrossenDirCoeff χ k) s := by
  have hO : (fun n : ℕ => ∑ j ∈ Finset.Icc 1 n, ‖gGrossenDirCoeff χ k j‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.2 ⟨20, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [Real.rpow_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    calc ∑ j ∈ Finset.Icc 1 n, ‖gGrossenDirCoeff χ k j‖
        ≤ ∑ j ∈ Finset.Icc 1 n, (gRepCount j : ℝ) :=
          Finset.sum_le_sum fun j _ => norm_gGrossenDirCoeff_le hd χ k j
      _ = ((gPrimaryBall n).card : ℝ) := by rw [card_gPrimaryBall_eq_sum_gRepCount, Nat.cast_sum]
      _ ≤ 20 * (n : ℝ) := card_gPrimaryBall_le_twenty hn
  rw [LSeries_eq_mul_integral' (gGrossenDirCoeff χ k) zero_le_one hs hO]
  unfold gGrossenLFunction gGrossenTail
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => by rw [gGrossenDirSum_eq_sum_coeff]

lemma gGrossenLFunction_cutoff {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {k : ℤ} (hne : χ ≠ 1 ∨ k ≠ 0)
    {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 / 2 < s.re) :
    gGrossenLFunction χ k s =
      (∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeff χ k n * (n : ℂ) ^ (-s)) -
      gGrossenDirSum χ k N * (N : ℂ) ^ (-s) + s * gGrossenTail χ k N s := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hi := gGrossenTail_integrable hd he hne zero_lt_one hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hab := OAI.LargePrimeGaps.weighted_sum_abel (gGrossenDirCoeff_zero χ k) hN (by linarith only [hs])
  have hint : (∫ t in (1 : ℝ)..(N : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, gGrossenDirCoeff χ k n) * (t : ℂ) ^ (-(s + 1))) =
      gGrossenTail χ k 1 s - gGrossenTail χ k N s := by
    have hcongr : (∫ t in (1 : ℝ)..(N : ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, gGrossenDirCoeff χ k n) * (t : ℂ) ^ (-(s + 1))) =
        ∫ t in (1 : ℝ)..(N : ℝ), gGrossenDirSum χ k ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) :=
      intervalIntegral.integral_congr fun t _ => by rw [gGrossenDirSum_eq_sum_coeff]
    rw [hcongr, ← htail]; rfl
  rw [hint, ← gGrossenDirSum_eq_sum_coeff] at hab
  unfold gGrossenLFunction
  linear_combination -hab

/-- Small-power bound for `gGrossenLFunction χ k` near `Re(s) = 1`. -/
theorem gGrossenLFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → ∀ k : ℤ, (χ ≠ 1 ∨ k ≠ 0) → ∀ s : ℂ, 1 - ε ≤ s.re →
        ‖gGrossenLFunction χ k s‖ ≤
          K * ((((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
  have hsumm : Summable (fun n : ℕ => (gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) := by
    have hL := (LSeriesSummable_gRepCount (s := ((1 + ε : ℝ) : ℂ)) (by simp; linarith only [hε])).norm
    refine hL.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [gRepCount_zero]
    · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero hn)
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos, Complex.ofReal_re,
        div_eq_mul_inv, ← Real.rpow_neg hnpos.le]
      congr 2; ring
  let Sε : ℝ := ∑' n : ℕ, (gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)
  have hSε : 0 ≤ Sε := tsum_nonneg fun n => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  let K₀ : ℝ := Sε + 20000
  have hK₀ : 0 < K₀ := by dsimp [K₀]; linarith only [hSε]
  refine ⟨K₀ * (2 : ℝ) ^ (2 * ε), by positivity, fun d hd χ he k hne s hs => ?_⟩
  have hd1 : (1 : ℝ) ≤ gnorm d := by exact_mod_cast (gnorm_pos_iff d).2 hd
  let M : ℝ := ((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)
  have hM1 : 1 ≤ M := by
    dsimp [M]; nlinarith [Nat.cast_nonneg (α := ℝ) k.natAbs, hd1]
  let B : ℝ := M ^ 2 * (‖s‖ + 2) ^ 2
  have hB : 4 ≤ B := by
    dsimp [B]
    have h1 : 1 ≤ M ^ 2 := by nlinarith
    have h2 : 4 ≤ (‖s‖ + 2) ^ 2 := by nlinarith [norm_nonneg s]
    nlinarith
  have hBpos : 0 < B := by linarith only [hB]
  let N : ℕ := ⌈B⌉₊
  have hBN : B ≤ (N : ℝ) := Nat.le_ceil B
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith only [hB, hBN])
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNP : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have hN2 : (N : ℝ) ≤ 2 * B := by linarith [Nat.ceil_lt_add_one hBpos.le, hB]
  have hs_half : 1 / 2 < s.re := by linarith only [hs, hε1]
  have hs_quarter : 1 / 4 ≤ s.re - 1 / 2 := by linarith only [hs, hε1]
  rw [gGrossenLFunction_cutoff hd he hne hN1 hs_half]
  have hterm1 : ‖∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeff χ k n * (n : ℂ) ^ (-s)‖ ≤ Sε * (N : ℝ) ^ (2 * ε) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeff χ k n * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖gGrossenDirCoeff χ k n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
          have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hn).2
          have hn0 : (0 : ℝ) < n := by linarith only [hn1]
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0, Complex.neg_re]
          calc ‖gGrossenDirCoeff χ k n‖ * (n : ℝ) ^ (-s.re)
              ≤ (gRepCount n : ℝ) * (n : ℝ) ^ (-s.re) :=
                mul_le_mul_of_nonneg_right (norm_gGrossenDirCoeff_le hd χ k n) (Real.rpow_nonneg hn0.le _)
            _ ≤ (gRepCount n : ℝ) * (n : ℝ) ^ (-1 + ε) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])) (Nat.cast_nonneg _)
            _ = ((gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (n : ℝ) ^ (2 * ε) := by
                rw [mul_assoc, ← Real.rpow_add hn0]; congr 2; ring
            _ ≤ ((gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn0.le hnN (by positivity))
                  (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le _))
      _ = (∑ n ∈ Finset.Icc 1 N, (gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) := by
          rw [Finset.sum_mul]
      _ ≤ Sε * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_right
            (hsumm.sum_le_tsum _ fun _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (Real.rpow_nonneg hNP.le _)
  have hM_le_rtN : M ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    refine (Real.le_sqrt (by positivity) hNP.le).2 ?_
    have : M ^ 2 ≤ B := by
      dsimp [B]
      have h2 : (1 : ℝ) ≤ (‖s‖ + 2) ^ 2 := by nlinarith [norm_nonneg s]
      nlinarith [sq_nonneg M, h2]
    exact this.trans hBN
  have hterm2 : ‖gGrossenDirSum χ k N * (N : ℂ) ^ (-s)‖ ≤ 4000 * (N : ℝ) ^ (2 * ε) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNP, Complex.neg_re]
    have h1 := norm_gGrossenDirSum_floor_le hd he hne hNP.le
    rw [Nat.floor_natCast] at h1
    calc ‖gGrossenDirSum χ k N‖ * (N : ℝ) ^ (-s.re)
        ≤ (4000 * M * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-s.re) := by
          dsimp [M]; rw [← mul_assoc 4000]; exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNP.le _)
      _ ≤ (4000 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-s.re) := by gcongr
      _ = 4000 * (N : ℝ) ^ (1 - s.re) := by
          rw [mul_assoc 4000, mul_assoc 4000, ← Real.rpow_add hNP, ← Real.rpow_add hNP]; congr 2; ring
      _ ≤ 4000 * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hε]))
            (by norm_num)
  have hterm3 : ‖s * gGrossenTail χ k N s‖ ≤ 16000 * (N : ℝ) ^ (2 * ε) := by
    rw [norm_mul]
    have htl := gGrossenTail_norm_le hd he hne hNP hs_half
    have hsM : ‖s‖ * M ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      refine (Real.le_sqrt (by positivity) hNP.le).2 ?_
      have : (‖s‖ * M) ^ 2 ≤ B := by
        rw [mul_pow]; dsimp [B]
        have : ‖s‖ ^ 2 ≤ (‖s‖ + 2) ^ 2 := by nlinarith [norm_nonneg s]
        nlinarith [sq_nonneg M]
      exact this.trans hBN
    have hdiv4 : 1 / (s.re - 1 / 2) ≤ 4 := by
      rw [div_le_iff₀ (by linarith only [hs_quarter])]; linarith only [hs_quarter]
    calc ‖s‖ * ‖gGrossenTail χ k N s‖
        ≤ ‖s‖ * (4000 * M * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2)) := by
          dsimp [M]; rw [← mul_assoc 4000]; exact mul_le_mul_of_nonneg_left htl (norm_nonneg s)
      _ = 4000 * (‖s‖ * M) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * (1 / (s.re - 1 / 2)) := by ring
      _ ≤ 4000 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * 4 := by gcongr
      _ = 16000 * (N : ℝ) ^ (1 - s.re) := by
          rw [show 4000 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * 4 =
            16000 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re)) by ring,
            ← Real.rpow_add hNP]; congr 2; ring
      _ ≤ 16000 * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hε]))
            (by norm_num)
  calc ‖(∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeff χ k n * (n : ℂ) ^ (-s)) -
          gGrossenDirSum χ k N * (N : ℂ) ^ (-s) + s * gGrossenTail χ k N s‖
      ≤ (‖∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeff χ k n * (n : ℂ) ^ (-s)‖ +
          ‖gGrossenDirSum χ k N * (N : ℂ) ^ (-s)‖) + ‖s * gGrossenTail χ k N s‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ K₀ * (N : ℝ) ^ (2 * ε) := by dsimp [K₀]; linarith only [hterm1, hterm2, hterm3]
    _ ≤ K₀ * (2 * B) ^ (2 * ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hNP.le hN2 (by positivity)) hK₀.le
    _ = K₀ * (2 : ℝ) ^ (2 * ε) * B ^ (2 * ε) := by rw [Real.mul_rpow (by norm_num) hBpos.le]; ring

/-- Cauchy derivative bound for `deriv (gGrossenLFunction χ k)` near `Re(s) = 1`. -/
theorem deriv_gGrossenLFunction_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → ∀ k : ℤ, (χ ≠ 1 ∨ k ≠ 0) → ∀ s : ℂ, 1 - ε / 2 ≤ s.re →
        ‖deriv (gGrossenLFunction χ k) s‖ ≤
          K * ((((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
  obtain ⟨K, hK, hb⟩ := gGrossenLFunction_norm_small_power hε hε1
  refine ⟨K * (4 : ℝ) ^ (2 * ε) / (ε / 2), by positivity, fun d hd χ he k hne s hs => ?_⟩
  have hε2 : 0 < ε / 2 := by positivity
  have hre : ∀ z : ℂ, dist z s ≤ ε / 2 → 1 - ε ≤ z.re := by
    intro z hz
    have hd' := Complex.re_le_norm (s - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hd'
    linarith only [hd', hz, hs]
  have hdiff : DiffContOnCl ℂ (gGrossenLFunction χ k) (Metric.ball s (ε / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    have hzr := hre z (Metric.mem_closedBall.1 hz)
    exact (gGrossenLFunction_differentiableAt hd he hne (by linarith only [hzr, hε1])).differentiableWithinAt
  have hbnd : ∀ z ∈ Metric.sphere s (ε / 2),
      ‖gGrossenLFunction χ k z‖ ≤
        K * (4 : ℝ) ^ (2 * ε) * ((((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
    intro z hz
    have hdist := Metric.mem_sphere.1 hz
    have hzr := hre z hdist.le
    have hnorm : ‖z‖ + 2 ≤ 2 * (‖s‖ + 2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z - s) s
      rw [hdist] at this; linarith only [this, hε1, norm_nonneg s]
    have hsq : (((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖z‖ + 2) ^ 2 ≤
        4 * ((((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) := by
      have hsq' : (‖z‖ + 2) ^ 2 ≤ 4 * (‖s‖ + 2) ^ 2 := by nlinarith [hnorm, norm_nonneg z, norm_nonneg s]
      nlinarith [sq_nonneg (((k.natAbs : ℝ) + 1) * (gnorm d : ℝ))]
    calc ‖gGrossenLFunction χ k z‖
        ≤ K * ((((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖z‖ + 2) ^ 2) ^ (2 * ε) :=
          hb d hd χ he k hne z hzr
      _ ≤ K * (4 * ((((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2)) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK.le
      _ = K * (4 : ℝ) ^ (2 * ε) *
            ((((k.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hdiff hbnd
  convert hder using 1; ring

/-! ### Part 3: Uniform Strip Lower Bound on `1 ≤ σ ≤ 2` for `k ≠ 0` (No Siegel Zero!) -/

private lemma gGrossen_line_upper_bounds {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (k : ℤ) (t : ℝ),
      (∀ (χ : GaussianChar d), IsEvenChar χ → ∀ m : ℤ, m ≠ 0 → m.natAbs ≤ 2 * k.natAbs →
        ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
          ‖gGrossenLFunction χ m s‖ ≤
            K * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε ∧
          ‖deriv (gGrossenLFunction χ m) s‖ ≤
            K * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε) ∧
      (∀ s : ℂ, 1 < s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
        ‖LSeries (gDirCoeff (1 : GaussianChar d)) s‖ ≤
          K * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε * (1 + 1 / ‖s - 1‖)) := by
  have hε4 : 0 < ε / 4 := by linarith only [hε]
  have hε4_le : ε / 4 ≤ 1 / 4 := by linarith only [hε1]
  obtain ⟨K1, hK1_pos, hK1⟩ := gGrossenLFunction_norm_small_power hε4 hε4_le
  obtain ⟨K2, hK2_pos, hK2⟩ := deriv_gGrossenLFunction_norm_small_power hε4 hε4_le
  obtain ⟨Ce, hCe_pos, hCe⟩ := norm_gEulerFactor_le_rpow (ε := ε / 2) (by linarith only [hε])
  obtain ⟨Kz, hKz_ge1, hKz⟩ := OAI.LargePrimeGaps.zetaRegular_bounds (ε := ε / 4) hε4 (by linarith only [hε1])
  obtain ⟨Kc, hKc_ge1, hKc⟩ := OAI.LargePrimeGaps.character_line_bounds (ε := ε / 4) hε4 (by linarith only [hε1])
  let K : ℝ := 1 + K1 * (64 : ℝ) ^ (ε / 2) + K2 * (64 : ℝ) ^ (ε / 2) + Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2)
  have hK_ge1 : 1 ≤ K := by
    have h1 : 0 ≤ K1 * (64 : ℝ) ^ (ε / 2) := by positivity
    have h2 : 0 ≤ K2 * (64 : ℝ) ^ (ε / 2) := by positivity
    have h3 : 0 ≤ Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) := by positivity
    dsimp [K]; linarith only [h1, h2, h3]
  refine ⟨K, hK_ge1, fun d hd k t => ⟨?_, ?_⟩⟩
  · intro χ he m hm hm_le s hs hnorm
    let X : ℝ := ((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) * (|t| + 2)
    have hX1 : 1 ≤ X := by
      dsimp [X]
      have h1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)]
      have h2 : (1 : ℝ) ≤ (k.natAbs : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
      have h3 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
    have hbase : (((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2 ≤ 64 * X ^ 2 := by
      have hm_r : (m.natAbs : ℝ) + 1 ≤ 2 * ((k.natAbs : ℝ) + 2) := by
        have : (m.natAbs : ℝ) ≤ 2 * (k.natAbs : ℝ) := by exact_mod_cast hm_le
        linarith
      have hd_r : (gnorm d : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith
      have hprod : ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * (‖s‖ + 2) ≤ 8 * X := by
        have h1 : ((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) ≤
            (2 * ((k.natAbs : ℝ) + 2)) * ((gnorm d : ℝ) + 2) :=
          mul_le_mul hm_r hd_r (Nat.cast_nonneg _) (by positivity)
        have h2 := mul_le_mul h1 hnorm (by positivity) (by positivity)
        dsimp [X]; linarith
      have hsq := pow_le_pow_left₀ (by positivity) hprod 2
      linarith [show (((m.natAbs : ℝ) + 1) * (gnorm d : ℝ) * (‖s‖ + 2)) ^ 2 =
        (((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2 by ring,
        show (8 * X) ^ 2 = 64 * X ^ 2 by ring]
    have hpow : ((((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * (ε / 4)) ≤
        (64 : ℝ) ^ (ε / 2) * X ^ ε := by
      rw [show 2 * (ε / 4) = ε / 2 by ring]
      calc ((((m.natAbs : ℝ) + 1) * (gnorm d : ℝ)) ^ 2 * (‖s‖ + 2) ^ 2) ^ (ε / 2)
          ≤ (64 * X ^ 2) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hbase (by positivity)
        _ = (64 : ℝ) ^ (ε / 2) * (X ^ 2) ^ (ε / 2) := Real.mul_rpow (by norm_num) (by positivity)
        _ = (64 : ℝ) ^ (ε / 2) * X ^ ε := by
            rw [← Real.rpow_natCast X 2, ← Real.rpow_mul (by linarith only [hX1])]
            congr 2; push_cast; ring
    constructor
    · have hb := hK1 d hd χ he m (Or.inr hm) s (by linarith only [hs, hε4])
      have hK1_le : K1 * (64 : ℝ) ^ (ε / 2) ≤ K := by
        dsimp [K]; linarith [show 0 ≤ K2 * (64 : ℝ) ^ (ε / 2) by positivity,
          show 0 ≤ Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) by positivity]
      calc ‖gGrossenLFunction χ m s‖
          ≤ K1 * ((64 : ℝ) ^ (ε / 2) * X ^ ε) := hb.trans (mul_le_mul_of_nonneg_left hpow hK1_pos.le)
        _ = (K1 * (64 : ℝ) ^ (ε / 2)) * X ^ ε := by ring
        _ ≤ K * X ^ ε := mul_le_mul_of_nonneg_right hK1_le (by positivity)
    · have hb := hK2 d hd χ he m (Or.inr hm) s (by linarith only [hs, hε4])
      have hK2_le : K2 * (64 : ℝ) ^ (ε / 2) ≤ K := by
        dsimp [K]; linarith [show 0 ≤ K1 * (64 : ℝ) ^ (ε / 2) by positivity,
          show 0 ≤ Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) by positivity]
      calc ‖deriv (gGrossenLFunction χ m) s‖
          ≤ K2 * ((64 : ℝ) ^ (ε / 2) * X ^ ε) := hb.trans (mul_le_mul_of_nonneg_left hpow hK2_pos.le)
        _ = (K2 * (64 : ℝ) ^ (ε / 2)) * X ^ ε := by ring
        _ ≤ K * X ^ ε := mul_le_mul_of_nonneg_right hK2_le (by positivity)
  · intro s hs hnorm
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    have hs0 : 0 < s.re := by linarith only [hs]
    rw [LSeries_gDirCoeff_one_eq_eulerFactor_mul_gZeta hd hs, gZeta,
      show riemannZeta s = OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1) from by
        have h := OAI.LargePrimeGaps.zetaRegular_eq hs0 hs1; linear_combination -h,
      norm_mul, norm_mul]
    have hE := hCe d hd s hs0.le
    have hC : ‖chi4.LFunction s‖ ≤ Kc * (6 * (|t| + 2)) ^ (ε / 2) := by
      have h := (hKc 4 chi4 t).1 s hs.le hnorm
      rw [OAI.LargePrimeGaps.characterRegular_eq_nonprincipal chi4_ne_one hs0] at h
      have h6 : ((4 : ℕ) : ℝ) + 2 = 6 := by norm_num
      rw [h6, show 2 * (ε / 4) = ε / 2 by ring] at h; exact h
    have hZ : ‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ ≤
        Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by
      have hz0 := (hKz s (by linarith only [hs, hε4])).1
      rw [show 2 * (ε / 4) = ε / 2 by ring] at hz0
      have hz1 : ‖OAI.LargePrimeGaps.zetaRegular s‖ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) :=
        hz0.trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hnorm (by positivity)) (by linarith only [hKz_ge1]))
      have hge1 : 1 ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) :=
        one_le_mul_of_one_le_of_one_le hKz_ge1
          (Real.one_le_rpow (by linarith only [abs_nonneg t]) (by positivity))
      calc ‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖
          ≤ ‖OAI.LargePrimeGaps.zetaRegular s‖ + 1 / ‖s - 1‖ := by
            have := norm_add_le (OAI.LargePrimeGaps.zetaRegular s) (1 / (s - 1))
            rwa [norm_div, norm_one] at this
        _ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) + 1 / ‖s - 1‖ := add_le_add hz1 le_rfl
        _ ≤ Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) := by
            have hinv : 0 ≤ 1 / ‖s - 1‖ := by positivity
            nlinarith only [hge1, hinv]
    have hpow_t : (4 * (|t| + 2)) ^ (ε / 2) * (6 * (|t| + 2)) ^ (ε / 2) =
        (24 : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.mul_rpow (by norm_num) (by positivity),
        show (4 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2) * ((6 : ℝ) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) =
          ((4 : ℝ) ^ (ε / 2) * (6 : ℝ) ^ (ε / 2)) * ((|t| + 2) ^ (ε / 2) * (|t| + 2) ^ (ε / 2)) by ring,
        ← Real.mul_rpow (by norm_num) (by norm_num), ← Real.rpow_add (by positivity)]
      norm_num
    have hpow_d : (gnorm d : ℝ) ^ (ε / 2) ≤ (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ ε := by
      have h1 : (gnorm d : ℝ) ≤ ((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), Nat.cast_nonneg (α := ℝ) k.natAbs]
      have hge1 : (1 : ℝ) ≤ ((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (gnorm d), Nat.cast_nonneg (α := ℝ) k.natAbs]
      exact (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 (by positivity)).trans
        (Real.rpow_le_rpow_of_exponent_le hge1 (by linarith only [hε]))
    have hK_le : Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2) ≤ K := by
      dsimp [K]; linarith [show 0 ≤ K1 * (64 : ℝ) ^ (ε / 2) by positivity,
        show 0 ≤ K2 * (64 : ℝ) ^ (ε / 2) by positivity]
    have hmul : ‖gEulerFactor d s‖ * (‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ * ‖chi4.LFunction s‖) ≤
        (Ce * (gnorm d : ℝ) ^ (ε / 2)) *
          ((Kz * (4 * (|t| + 2)) ^ (ε / 2) * (1 + 1 / ‖s - 1‖)) * (Kc * (6 * (|t| + 2)) ^ (ε / 2))) :=
      mul_le_mul hE (mul_le_mul hZ hC (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    calc ‖gEulerFactor d s‖ * (‖OAI.LargePrimeGaps.zetaRegular s + 1 / (s - 1)‖ * ‖chi4.LFunction s‖)
        ≤ (Ce * Kc * Kz * (24 : ℝ) ^ (ε / 2)) *
            ((gnorm d : ℝ) ^ (ε / 2) * (|t| + 2) ^ ε) * (1 + 1 / ‖s - 1‖) := by
          refine hmul.trans_eq ?_
          linear_combination Ce * Kc * Kz * (gnorm d : ℝ) ^ (ε / 2) * (1 + 1 / ‖s - 1‖) * hpow_t
      _ ≤ K * ((((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2)) ^ ε * (|t| + 2) ^ ε) *
            (1 + 1 / ‖s - 1‖) := by gcongr
      _ = K * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) * (|t| + 2)) ^ ε * (1 + 1 / ‖s - 1‖) := by
          rw [← Real.mul_rpow (by positivity) (by positivity)]

private lemma gGrossen_lipschitz {f : ℂ → ℂ} {t D : ℝ}
    (hf : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ f s)
    (hb : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) → ‖deriv f s‖ ≤ D)
    {z w : ℂ} (hz : 1 ≤ z.re) (hw : 1 ≤ w.re)
    (hzn : ‖z‖ + 2 ≤ 4 * (|t| + 2)) (hwn : ‖w‖ + 2 ≤ 4 * (|t| + 2)) :
    ‖f z - f w‖ ≤ D * ‖z - w‖ := by
  let S : Set ℂ := {s : ℂ | 1 ≤ s.re} ∩ Metric.closedBall 0 (4 * (|t| + 2) - 2)
  have hS : Convex ℝ S := (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
  refine Convex.norm_image_sub_le_of_norm_deriv_le (s := S) (fun s hs => hf s hs.1) ?_ hS
    ⟨hw, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hwn]⟩
    ⟨hz, by simp [Metric.mem_closedBall, dist_zero_right]; linarith only [hzn]⟩
  intro s hs
  exact hb s hs.1 (by have := hs.2; simp only [Metric.mem_closedBall, dist_zero_right] at this; linarith only [this])

/-- **Uniform Strip Lower Bound for Nonzero-Frequency Grossencharacters (`k ≠ 0`)**:
holds for ALL `d ≠ 0`, ALL even `χ : GaussianChar d` (principal OR nonprincipal, primitive OR imprimitive!),
and ALL `k ≠ 0`, on `1 ≤ σ ≤ 2`. No Siegel zero exists because `2 * k ≠ 0`! -/
theorem gGrossenLFunction_strip_lower {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d),
      IsEvenChar χ → ∀ k : ℤ, k ≠ 0 → ∀ σ t : ℝ, 1 ≤ σ → σ ≤ 2 →
        c * (((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) * (|t| + 2)) ^ (-ε) ≤
          ‖gGrossenLFunction χ k ((σ : ℂ) + I * t)‖ := by
  obtain ⟨K, hK, hup⟩ := gGrossen_line_upper_bounds (ε := ε / 9) (by linarith only [hε]) (by linarith only [hε1])
  have hK0 : 0 < K := by linarith only [hK]
  let c₁ : ℝ := 1 / (256 * K ^ 7)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  let c : ℝ := c₁ / (4 * K ^ 2)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c, hc, fun d hd χ he k hk σ t hσ hσ2 => ?_⟩
  have h2k : 2 * k ≠ 0 := by omega
  have he2 : IsEvenChar (χ ^ 2) := by rw [sq]; exact isEvenChar_mul he he
  let X : ℝ := ((gnorm d : ℝ) + 2) * ((k.natAbs : ℝ) + 2) * (|t| + 2)
  let P : ℝ := X ^ (ε / 9)
  have hX1 : 1 ≤ X := by
    dsimp [X]
    have h1 : (1 : ℝ) ≤ (gnorm d : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) (gnorm d)]
    have h2 : (1 : ℝ) ≤ (k.natAbs : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k.natAbs]
    have h3 : (1 : ℝ) ≤ |t| + 2 := by linarith [abs_nonneg t]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hX0 : 0 < X := by linarith only [hX1]
  have hP1 : 1 ≤ P := Real.one_le_rpow hX1 (by positivity)
  have hP0 : 0 < P := by linarith only [hP1]
  have hKP : 1 ≤ K * P := one_le_mul_of_one_le_of_one_le hK hP1
  have hnp := (hup d hd k t).1
  have hpr := (hup d hd k t).2
  have hf_diff : ∀ s : ℂ, 1 ≤ s.re → DifferentiableAt ℂ (gGrossenLFunction χ k) s :=
    fun s hs => gGrossenLFunction_differentiableAt hd he (Or.inr hk) (by linarith only [hs])
  have hf_deriv : ∀ s : ℂ, 1 ≤ s.re → ‖s‖ + 2 ≤ 4 * (|t| + 2) →
      ‖deriv (gGrossenLFunction χ k) s‖ ≤ K * P :=
    fun s hs hn => (hnp χ he k hk (by omega) s hs hn).2
  have hn0 : ‖(1 : ℂ) + I * t‖ + 2 ≤ 4 * (|t| + 2) := by
    simpa using OAI.LargePrimeGaps.line_sample_norm (t := t) (u := t) (δ := 0) le_rfl zero_le_one
      (by linarith only [abs_nonneg t])
  -- Step 1: Line lower bound on Re(s) = 1 via three_four_one_lower (NO Siegel zero case!)
  have hline : c₁ / P ^ 7 ≤ ‖gGrossenLFunction χ k (1 + I * t)‖ := by
    have hLo : 1 / (256 * (K * P) ^ 6 * (K * P)) ≤ ‖gGrossenLFunction χ k (1 + I * t)‖ := by
      refine OAI.LargePrimeGaps.three_four_one_lower (norm_nonneg _) hKP hKP fun δ hδ hδ1 => ?_
      have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := t)
        (by linarith only [abs_nonneg t])
      have hnδ2 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
        simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
          OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
      have hL0 : ‖LSeries (gDirCoeff (1 : GaussianChar d)) ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * (K * P) / δ := by
        have hn : ‖(1 : ℂ) + δ‖ + 2 ≤ 4 * (|t| + 2) := by
          simpa using OAI.LargePrimeGaps.line_sample_norm hδ.le hδ1 (t := t) (u := 0) (by simp)
        have h1 := hpr (1 + δ) (by simp; linarith only [hδ]) hn
        have hden : ‖(1 : ℂ) + δ - 1‖ = δ := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        rw [hden] at h1
        have hcast : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + δ := by push_cast; ring
        rw [hcast]
        have h12 : 1 + 1 / δ ≤ 2 / δ := by
          rw [le_div_iff₀ hδ, add_mul, one_mul, one_div_mul_cancel hδ.ne']; linarith only [hδ1]
        exact h1.trans ((mul_le_mul_of_nonneg_left h12 (by positivity)).trans_eq (by ring))
      have hLχ : ‖LSeries (gGrossenDirCoeff χ k) (((1 + δ : ℝ) : ℂ) + I * t)‖ ≤
          ‖gGrossenLFunction χ k (1 + I * t)‖ + (K * P) * δ := by
        have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
        rw [hcast, ← gGrossenLFunction_eq_LSeries hd k (by simp; linarith only [hδ])]
        have hl := gGrossen_lipschitz hf_diff hf_deriv (z := 1 + δ + I * t) (w := 1 + I * t)
          (by simp; linarith only [hδ]) (by simp) hnδ hn0
        have hden : ‖(1 : ℂ) + δ + I * t - (1 + I * t)‖ = δ := by
          rw [show (1 : ℂ) + δ + I * t - (1 + I * t) = (δ : ℂ) by ring,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
        rw [hden] at hl
        have ht := norm_add_le (gGrossenLFunction χ k (1 + δ + I * t) - gGrossenLFunction χ k (1 + I * t))
          (gGrossenLFunction χ k (1 + I * t))
        rw [sub_add_cancel] at ht; linarith only [ht, hl]
      have hL2 : ‖LSeries (gGrossenDirCoeff (χ ^ 2) (2 * k)) (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤ K * P := by
        have hcast : ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t := by push_cast; ring
        rw [hcast, ← gGrossenLFunction_eq_LSeries hd (2 * k) (by simp; linarith only [hδ])]
        have h2k_abs : (2 * k).natAbs ≤ 2 * k.natAbs := by rw [Int.natAbs_mul]; norm_num
        exact (hnp (χ ^ 2) he2 (2 * k) h2k h2k_abs (1 + δ + 2 * I * t) (by simp; linarith only [hδ]) hnδ2).1
      have hprod := gGrossenLSeries_three_four_one hd he k (by linarith only [hδ] : 1 < 1 + δ) t
      exact hprod.trans (by gcongr)
    calc c₁ / P ^ 7 = 1 / (256 * (K * P) ^ 6 * (K * P)) := by dsimp [c₁]; field_simp [hK0.ne', hP0.ne']
      _ ≤ ‖gGrossenLFunction χ k (1 + I * t)‖ := hLo
  -- Step 2: Extend from σ = 1 to 1 ≤ σ ≤ 2 (near σ = 1 via Lipschitz, away from σ = 1 via 3-4-1)
  let δ : ℝ := σ - 1
  have hδ : 0 ≤ δ := by linarith only [hσ]
  have hδ1 : δ ≤ 1 := by linarith only [hσ2]
  have hs_eq : (1 : ℂ) + (δ : ℂ) + I * t = (σ : ℂ) + I * t := by dsimp [δ]; push_cast; ring
  have hstrip : c / P ^ 9 ≤ ‖gGrossenLFunction χ k (1 + (δ : ℂ) + I * t)‖ := by
    by_cases hnear : δ ≤ c₁ / (2 * K * P ^ 8)
    · have hnδ := OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := t)
        (by linarith only [abs_nonneg t])
      have hdif := gGrossen_lipschitz hf_diff hf_deriv (z := 1 + I * t) (w := 1 + δ + I * t)
        (by simp) (by simp; linarith only [hδ]) hn0 hnδ
      have hnorm : ‖(1 : ℂ) + I * t - (1 + δ + I * t)‖ = δ := by
        rw [show (1 : ℂ) + I * t - (1 + δ + I * t) = -(δ : ℂ) by ring, norm_neg,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hδ]
      rw [hnorm] at hdif
      have hdb : ‖gGrossenLFunction χ k (1 + I * t) - gGrossenLFunction χ k (1 + δ + I * t)‖ ≤ c₁ / (2 * P ^ 7) := by
        calc _ ≤ K * P * δ := hdif
          _ ≤ K * P * (c₁ / (2 * K * P ^ 8)) := mul_le_mul_of_nonneg_left hnear (by positivity)
          _ = c₁ / (2 * P ^ 7) := by field_simp [hK0.ne', hP0.ne']
      have htri := norm_add_le
        (gGrossenLFunction χ k (1 + I * t) - gGrossenLFunction χ k (1 + δ + I * t))
        (gGrossenLFunction χ k (1 + δ + I * t))
      rw [sub_add_cancel] at htri
      have hva : c₁ / (2 * P ^ 7) ≤ ‖gGrossenLFunction χ k (1 + δ + I * t)‖ := by
        have heq : c₁ / P ^ 7 = 2 * (c₁ / (2 * P ^ 7)) := by ring
        rw [heq] at hline; linarith only [htri, hdb, hline]
      have hP9 : P ^ 7 ≤ P ^ 9 := pow_le_pow_right₀ hP1 (by norm_num)
      have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
      have hden_le : 2 * P ^ 7 ≤ 4 * K ^ 2 * P ^ 9 := by
        have h1 : 2 * P ^ 7 ≤ 4 * P ^ 9 := by nlinarith [hP9, show 0 ≤ P ^ 7 by positivity]
        nlinarith [hK2, show 0 ≤ P ^ 9 by positivity]
      calc c / P ^ 9 = c₁ / (4 * K ^ 2 * P ^ 9) := by dsimp [c]; ring
        _ ≤ c₁ / (2 * P ^ 7) := div_le_div_of_nonneg_left hc₁.le (by positivity) hden_le
        _ ≤ ‖gGrossenLFunction χ k (1 + δ + I * t)‖ := hva
    · have hδ0 : 0 < δ := lt_trans (by positivity : 0 < c₁ / (2 * K * P ^ 8)) (lt_of_not_ge hnear)
      have hL0 : ‖LSeries (gDirCoeff (1 : GaussianChar d)) ((1 + δ : ℝ) : ℂ)‖ ≤ 2 * K * P / δ := by
        have hn : ‖(1 : ℂ) + δ‖ + 2 ≤ 4 * (|t| + 2) := by
          simpa using OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := 0) (by simp)
        have h1 := hpr (1 + δ) (by simp; linarith only [hδ0]) hn
        have hden : ‖(1 : ℂ) + δ - 1‖ = δ := by
          simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ0]
        rw [hden] at h1
        have hcast : ((1 + δ : ℝ) : ℂ) = (1 : ℂ) + δ := by push_cast; ring
        rw [hcast]
        have h12 : 1 + 1 / δ ≤ 2 / δ := by
          rw [le_div_iff₀ hδ0, add_mul, one_mul, one_div_mul_cancel hδ0.ne']; linarith only [hδ1]
        exact h1.trans ((mul_le_mul_of_nonneg_left h12 (by positivity)).trans_eq (by ring))
      have hL2 : ‖LSeries (gGrossenDirCoeff (χ ^ 2) (2 * k)) (((1 + δ : ℝ) : ℂ) + 2 * I * t)‖ ≤
          2 * K * P / δ := by
        have hcast : ((1 + δ : ℝ) : ℂ) + 2 * I * t = (1 : ℂ) + δ + 2 * I * t := by push_cast; ring
        have hnδ2 : ‖(1 : ℂ) + δ + 2 * I * t‖ + 2 ≤ 4 * (|t| + 2) := by
          simpa only [show I * ((2 * t : ℝ) : ℂ) = 2 * I * t by push_cast; ring] using
            OAI.LargePrimeGaps.line_sample_norm hδ hδ1 (t := t) (u := 2 * t) (by rw [abs_mul]; norm_num)
        rw [hcast, ← gGrossenLFunction_eq_LSeries hd (2 * k) (by simp; linarith only [hδ0])]
        have h2k_abs : (2 * k).natAbs ≤ 2 * k.natAbs := by rw [Int.natAbs_mul]; norm_num
        have h1 := (hnp (χ ^ 2) he2 (2 * k) h2k h2k_abs (1 + δ + 2 * I * t) (by simp; linarith only [hδ0]) hnδ2).1
        have h2 : K * P ≤ 2 * K * P / δ := by rw [le_div_iff₀ hδ0]; nlinarith [hδ1, hKP]
        exact h1.trans h2
      have hprod := gGrossenLSeries_three_four_one hd he k (by linarith only [hδ0] : 1 < 1 + δ) t
      have hcast : ((1 + δ : ℝ) : ℂ) + I * t = (1 : ℂ) + δ + I * t := by push_cast; ring
      rw [hcast, ← gGrossenLFunction_eq_LSeries hd k (by simp; linarith only [hδ0])] at hprod
      have hu : 1 ≤ (2 * K * P / δ) ^ 3 * ‖gGrossenLFunction χ k (1 + δ + I * t)‖ ^ 4 * (2 * K * P / δ) :=
        hprod.trans (by gcongr)
      have hp : (1 : ℝ) ^ 4 ≤ ((2 * K * P / δ) * ‖gGrossenLFunction χ k (1 + δ + I * t)‖) ^ 4 := by
        convert hu using 1 <;> ring
      have hv := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) hp
      have hint : δ / (2 * K * P) ≤ ‖gGrossenLFunction χ k (1 + δ + I * t)‖ := by
        rw [div_le_iff₀ (by positivity : 0 < 2 * K * P)]
        have heq : (2 * K * P / δ) * ‖gGrossenLFunction χ k (1 + δ + I * t)‖ =
            ‖gGrossenLFunction χ k (1 + δ + I * t)‖ * (2 * K * P) / δ := by ring
        rw [heq] at hv; simpa only [one_mul] using (le_div_iff₀ hδ0).1 hv
      calc c / P ^ 9 = (c₁ / (2 * K * P ^ 8)) / (2 * K * P) := by
            dsimp [c]; field_simp [hK0.ne', hP0.ne']; ring
        _ ≤ δ / (2 * K * P) := div_le_div_of_nonneg_right (le_of_not_ge hnear) (by positivity)
        _ ≤ ‖gGrossenLFunction χ k (1 + δ + I * t)‖ := hint
  have hP9 : P ^ 9 = X ^ ε := by
    dsimp [P]; rw [← Real.rpow_mul_natCast hX0.le]; congr 1; push_cast; ring
  rw [hs_eq, hP9] at hstrip
  change c * X ^ (-ε) ≤ ‖gGrossenLFunction χ k ((σ : ℂ) + I * t)‖
  simpa only [Real.rpow_neg hX0.le, div_eq_mul_inv] using hstrip

lemma gGrossenLFunction_ne_zero_of_one_le_re {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} (he : IsEvenChar χ) {k : ℤ} (hk : k ≠ 0)
    {s : ℂ} (hs : 1 ≤ s.re) : gGrossenLFunction χ k s ≠ 0 := by
  by_cases hs2 : s.re ≤ 2
  · obtain ⟨c, hc, hstrip⟩ := gGrossenLFunction_strip_lower (ε := 1) zero_lt_one le_rfl
    have h := hstrip d hd χ he k hk s.re s.im hs hs2
    have hseq : (s.re : ℂ) + I * (s.im : ℂ) = s := by apply Complex.ext <;> simp
    rw [hseq] at h
    exact norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h)
  · push Not at hs2
    rw [gGrossenLFunction_eq_LSeries hd k (by linarith only [hs2])]
    exact LSeries_gGrossenDirCoeff_ne_zero hd he k (by linarith only [hs2])

end

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
