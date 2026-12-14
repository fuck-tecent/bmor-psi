import Mathlib
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianArithmetic
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianCharacters
import Conjectures.Goldbach.GaussianChenRepresentation.GaussianLFunctions
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.GaussianGrossenCharFI

/-!
# Gaussian Hecke Grössencharacter L-Functions (FI 1998 Stack B)

Defines the Dirichlet coefficients (`gGrossenDirCoeffM`, `gGrossenPrimeCoeffM`,
`gGrossenMuCoeffM`, `gGrossenLogCoeffM`), the analytically continued Hecke Grössencharacter
L-function `gGrossenLFunctionM χ m s` (and `4k`-harmonic wrapper `gGrossenLFunction χ k s`) on
`Re(s) > 1/2`, and proves:
1. Dirichlet convolution identities (`1 / L`, `-L' / L`, `L = exp(L_log)`), Euler product,
   and the 3-4-1 inequality on `Re(s) > 1`.
2. Analyticity on `Re(s) > 1/2` whenever `χ ≠ 1 ∨ m ≠ 0`.
3. Uniform small-power convexity bounds for `gGrossenLFunctionM` and `deriv (gGrossenLFunctionM)`
   in `(gnorm d, |m|, ‖s‖)` near `Re(s) = 1`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

noncomputable section

open Finset Filter Topology MeasureTheory GaussianChen Complex
open scoped BigOperators Classical

/-! ### Part 1: Dirichlet coefficients and L-series identities on `Re(s) > 1` -/

/-- Dirichlet coefficients of `L_G(s, χ, m)`: sum of `gGrossenCharM χ m z` over primary `z` of norm `n`. -/
def gGrossenDirCoeffM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryNormSet n, gGrossenCharM χ m z

/-- Primary-quadrant `4k` Dirichlet coefficients. -/
def gGrossenDirCoeff {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (n : ℕ) : ℂ :=
  gGrossenDirCoeffM χ (4 * k) n

/-- Von Mangoldt coefficients weighted by `gGrossenCharM χ m`. -/
def gGrossenPrimeCoeffM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gGrossenCharM χ m z

/-- Primary-quadrant `4k` von Mangoldt coefficients. -/
def gGrossenPrimeCoeff {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (n : ℕ) : ℂ :=
  gGrossenPrimeCoeffM χ (4 * k) n

/-- Möbius coefficients weighted by `gGrossenCharM χ m`. -/
def gGrossenMuCoeffM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (n : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryNormSet n, (gMu z : ℂ) * gGrossenCharM χ m z

/-- Primary-quadrant `4k` Möbius coefficients. -/
def gGrossenMuCoeff {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (n : ℕ) : ℂ :=
  gGrossenMuCoeffM χ (4 * k) n

/-- Logarithmic Dirichlet coefficients `gGrossenPrimeCoeffM χ m n / log n` (for `n ≥ 2`). -/
def gGrossenLogCoeffM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (n : ℕ) : ℂ :=
  if n ≤ 1 then 0 else gGrossenPrimeCoeffM χ m n / (Real.log (n : ℝ) : ℂ)

lemma gGrossenDirCoeffM_zero {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenDirCoeffM χ m 0 = 0 := by
  simp [gGrossenDirCoeffM, gPrimaryNormSet_zero]

lemma gGrossenDirCoeffM_one {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenDirCoeffM χ m 1 = 1 := by
  simp [gGrossenDirCoeffM, gPrimaryNormSet_one, gGrossenCharM_one]

lemma gGrossenPrimeCoeffM_zero {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenPrimeCoeffM χ m 0 = 0 := by
  simp [gGrossenPrimeCoeffM, gPrimaryNormSet_zero]

lemma gGrossenPrimeCoeffM_one {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenPrimeCoeffM χ m 1 = 0 := by
  simp [gGrossenPrimeCoeffM, gPrimaryNormSet_one, gLambda_one]

lemma gGrossenMuCoeffM_zero {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenMuCoeffM χ m 0 = 0 := by
  simp [gGrossenMuCoeffM, gPrimaryNormSet_zero]

lemma gGrossenMuCoeffM_one {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenMuCoeffM χ m 1 = 1 := by
  simp [gGrossenMuCoeffM, gPrimaryNormSet_one, gMu_one, gGrossenCharM_one]

lemma gGrossenLogCoeffM_zero {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenLogCoeffM χ m 0 = 0 := by
  simp [gGrossenLogCoeffM]

lemma gGrossenLogCoeffM_one {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    gGrossenLogCoeffM χ m 1 = 0 := by
  simp [gGrossenLogCoeffM]

lemma gGrossenDirCoeffM_m_zero {d : GaussianInt} (χ : GaussianChar d) (n : ℕ) :
    gGrossenDirCoeffM χ 0 n = gDirCoeff χ n := by
  unfold gGrossenDirCoeffM gDirCoeff
  refine Finset.sum_congr rfl fun z hz => ?_
  exact gGrossenCharM_m_zero χ (isPrimary_ne_zero (mem_gPrimaryNormSet.1 hz).1)

lemma gGrossenPrimeCoeffM_m_zero {d : GaussianInt} (χ : GaussianChar d) (n : ℕ) :
    gGrossenPrimeCoeffM χ 0 n = gPrimeCoeff χ n := by
  unfold gGrossenPrimeCoeffM gPrimeCoeff
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [gGrossenCharM_m_zero χ (isPrimary_ne_zero (mem_gPrimaryNormSet.1 hz).1)]

lemma gGrossenMuCoeffM_m_zero {d : GaussianInt} (χ : GaussianChar d) (n : ℕ) :
    gGrossenMuCoeffM χ 0 n = gMuCoeff χ n := by
  unfold gGrossenMuCoeffM gMuCoeff
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [gGrossenCharM_m_zero χ (isPrimary_ne_zero (mem_gPrimaryNormSet.1 hz).1)]

lemma norm_gGrossenDirCoeffM_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    (m : ℤ) (n : ℕ) : ‖gGrossenDirCoeffM χ m n‖ ≤ (gRepCount n : ℝ) := by
  calc ‖gGrossenDirCoeffM χ m n‖
      ≤ ∑ z ∈ gPrimaryNormSet n, ‖gGrossenCharM χ m z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ gPrimaryNormSet n, (1 : ℝ) :=
        Finset.sum_le_sum fun z _ => norm_gGrossenCharM_le_one hd χ m z
    _ = ((gPrimaryNormSet n).card : ℝ) := by simp
    _ = (gRepCount n : ℝ) := rfl

lemma norm_gGrossenMuCoeffM_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    (m : ℤ) (n : ℕ) : ‖gGrossenMuCoeffM χ m n‖ ≤ (gRepCount n : ℝ) := by
  calc ‖gGrossenMuCoeffM χ m n‖
      ≤ ∑ z ∈ gPrimaryNormSet n, ‖(gMu z : ℂ) * gGrossenCharM χ m z‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ gPrimaryNormSet n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [norm_mul, Complex.norm_intCast]
        have hmu : |(gMu z : ℝ)| ≤ 1 := by
          unfold gMu; split_ifs
          · rw [Int.cast_pow, Int.cast_neg, Int.cast_one, abs_pow, abs_neg, abs_one, one_pow]
          · simp
        calc |(gMu z : ℝ)| * ‖gGrossenCharM χ m z‖
            ≤ 1 * 1 := mul_le_mul hmu (norm_gGrossenCharM_le_one hd χ m z) (norm_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    _ = (gRepCount n : ℝ) := by simp [gRepCount]

lemma norm_gGrossenPrimeCoeffM_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    (m : ℤ) (n : ℕ) : ‖gGrossenPrimeCoeffM χ m n‖ ≤ 2 * Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp [gGrossenPrimeCoeffM_zero]
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hn)
  calc ‖gGrossenPrimeCoeffM χ m n‖
      ≤ ∑ z ∈ gPrimaryNormSet n, ‖(gLambda z : ℂ) * gGrossenCharM χ m z‖ := norm_sum_le _ _
    _ ≤ ∑ z ∈ (gPrimaryNormSet n).filter (fun z => gLambda z ≠ 0), Real.log (n : ℝ) := by
        rw [← Finset.sum_filter_of_ne (p := fun z => gLambda z ≠ 0)]
        · refine Finset.sum_le_sum fun z hz => ?_
          have hzn := (mem_gPrimaryNormSet.1 (Finset.mem_filter.1 hz).1).2
          have hzp := (mem_gPrimaryNormSet.1 (Finset.mem_filter.1 hz).1).1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (gLambda_nonneg z)]
          calc gLambda z * ‖gGrossenCharM χ m z‖
              ≤ gLambda z * 1 := mul_le_mul_of_nonneg_left (norm_gGrossenCharM_le_one hd χ m z) (gLambda_nonneg z)
            _ = gLambda z := mul_one _
            _ ≤ Real.log (gnorm z : ℝ) := gLambda_le_log_gnorm (isPrimary_ne_zero hzp)
            _ = Real.log (n : ℝ) := by rw [hzn]
        · intro z _ hne h0
          apply hne
          rw [h0, Complex.ofReal_zero, zero_mul, norm_zero]
    _ = (((gPrimaryNormSet n).filter (fun z => gLambda z ≠ 0)).card : ℝ) * Real.log (n : ℝ) := by simp
    _ ≤ 2 * Real.log (n : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hlog_nn
        exact_mod_cast card_gLambda_ne_zero_norm_le_two n

lemma norm_gGrossenLogCoeffM_le {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    (m : ℤ) (n : ℕ) : ‖gGrossenLogCoeffM χ m n‖ ≤ 2 := by
  unfold gGrossenLogCoeffM
  split_ifs with hn
  · simp
  · have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlog_pos]
    exact (div_le_iff₀ hlog_pos).2 (norm_gGrossenPrimeCoeffM_le hd χ m n)

lemma LSeriesSummable_gGrossenDirCoeffM {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    (m : ℤ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gGrossenDirCoeffM χ m) s := by
  refine (LSeriesSummable_gRepCount hs).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_gGrossenDirCoeffM_le hd χ m n) (norm_nonneg _)

lemma LSeriesSummable_gGrossenMuCoeffM {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    (m : ℤ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gGrossenMuCoeffM χ m) s := by
  refine (LSeriesSummable_gRepCount hs).norm.of_norm_bounded fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (norm_gGrossenMuCoeffM_le hd χ m n) (norm_nonneg _)

lemma LSeriesSummable_gGrossenLogCoeffM {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    (m : ℤ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gGrossenLogCoeffM χ m) s :=
  LSeriesSummable_of_bounded_of_one_lt_re (m := 2) (fun n _ => norm_gGrossenLogCoeffM_le hd χ m n) hs

lemma LSeriesSummable_gGrossenPrimeCoeffM {d : GaussianInt} (hd : d ≠ 0) (χ : GaussianChar d)
    (m : ℤ) {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (gGrossenPrimeCoeffM χ m) s := by
  have habs : LSeries.abscissaOfAbsConv (gGrossenLogCoeffM χ m) ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun _ hz =>
      LSeriesSummable_gGrossenLogCoeffM hd χ m hz)
  have hlog := LSeriesSummable_logMul_of_lt_re (f := gGrossenLogCoeffM χ m)
    (lt_of_le_of_lt habs (by exact_mod_cast hs))
  refine (LSeriesSummable_congr s fun {n} hn => ?_).2 hlog
  simp only [LSeries.logMul, gGrossenLogCoeffM]
  by_cases h1 : n = 1
  · subst h1; simp [gGrossenPrimeCoeffM_one]
  · have hgt : ¬ n ≤ 1 := by omega
    rw [ite_eq_right hgt]
    have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hclog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
    rw [hclog]
    field_simp [hlogne]

lemma abscissaOfAbsConv_gGrossenDirCoeffM_le_one {d : GaussianInt} (hd : d ≠ 0)
    (χ : GaussianChar d) (m : ℤ) :
    LSeries.abscissaOfAbsConv (gGrossenDirCoeffM χ m) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
  exact LSeriesSummable_gGrossenDirCoeffM hd χ m (by simpa using hx)

lemma abscissaOfAbsConv_gGrossenLogCoeffM_le_one {d : GaussianInt} (hd : d ≠ 0)
    (χ : GaussianChar d) (m : ℤ) :
    LSeries.abscissaOfAbsConv (gGrossenLogCoeffM χ m) ≤ 1 := by
  refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
  exact LSeriesSummable_gGrossenLogCoeffM hd χ m (by simpa using hx)

lemma gGrossenMuCoeffM_conv_gGrossenDirCoeffM {d : GaussianInt} {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) :
    LSeries.convolution (gGrossenMuCoeffM χ m) (gGrossenDirCoeffM χ m) = LSeries.delta := by
  ext n
  have hconv := gPrimaryNormSet_conv
    (fun x => (gMu x : ℂ) * gGrossenCharM χ m x) (gGrossenCharM χ m) n
  change LSeries.convolution (gGrossenMuCoeffM χ m) (gGrossenDirCoeffM χ m) n = _ at hconv
  rw [hconv]
  have hrew : ∀ z ∈ gPrimaryNormSet n,
      ∑ e ∈ gDivisors z, ((gMu e : ℂ) * gGrossenCharM χ m e) * gGrossenCharM χ m (primary (z / e)) =
        gGrossenCharM χ m z * ∑ e ∈ gDivisors z, (gMu e : ℂ) := by
    intro z hz
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e hde => ?_
    have hzp := (mem_gPrimaryNormSet.1 hz).1
    have hmul : gGrossenCharM χ m e * gGrossenCharM χ m (primary (z / e)) = gGrossenCharM χ m z := by
      rw [← gGrossenCharM_mul, ← gGrossenCharM_primary hc, primary_mul_cofactor hde,
        primary_eq_self hzp]
    calc ((gMu e : ℂ) * gGrossenCharM χ m e) * gGrossenCharM χ m (primary (z / e))
        = (gGrossenCharM χ m e * gGrossenCharM χ m (primary (z / e))) * (gMu e : ℂ) := by ring
      _ = gGrossenCharM χ m z * (gMu e : ℂ) := by rw [hmul]
  rw [Finset.sum_congr rfl hrew]
  by_cases hn1 : n = 1
  · subst hn1
    simp [gPrimaryNormSet_one, gDivisors_one, gMu_one, gGrossenCharM_one, LSeries.delta]
  · simp only [LSeries.delta, ite_eq_right hn1]
    refine Finset.sum_eq_zero fun z hz => ?_
    rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, hzn⟩
    have hnu : ¬ IsUnit z := fun hu => hn1 (hzn ▸ (isUnit_iff_gnorm_eq_one z).1 hu)
    have hmu0 : ∑ e ∈ gDivisors z, gMu e = 0 := by
      rw [sum_gDivisors_gMu (isPrimary_ne_zero hzp), ite_eq_right hnu]
    have hmuC : ∑ e ∈ gDivisors z, (gMu e : ℂ) = 0 := by exact_mod_cast hmu0
    rw [hmuC, mul_zero]

lemma gGrossenPrimeCoeffM_conv_gGrossenDirCoeffM {d : GaussianInt} {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) :
    LSeries.convolution (gGrossenPrimeCoeffM χ m) (gGrossenDirCoeffM χ m) =
      LSeries.logMul (gGrossenDirCoeffM χ m) := by
  ext n
  have hconv := gPrimaryNormSet_conv
    (fun x => (gLambda x : ℂ) * gGrossenCharM χ m x) (gGrossenCharM χ m) n
  change LSeries.convolution (gGrossenPrimeCoeffM χ m) (gGrossenDirCoeffM χ m) n = _ at hconv
  rw [hconv]
  have hrew : ∀ z ∈ gPrimaryNormSet n,
      ∑ e ∈ gDivisors z, ((gLambda e : ℂ) * gGrossenCharM χ m e) * gGrossenCharM χ m (primary (z / e)) =
        (Real.log (n : ℝ) : ℂ) * gGrossenCharM χ m z := by
    intro z hz
    rcases mem_gPrimaryNormSet.1 hz with ⟨hzp, hzn⟩
    have hsum_lam : ∑ e ∈ gDivisors z, (gLambda e : ℂ) = (Real.log (n : ℝ) : ℂ) := by
      rw [← hzn, ← Complex.ofReal_sum, sum_gDivisors_gLambda (isPrimary_ne_zero hzp)]
    rw [← hsum_lam, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e hde => ?_
    have hmul : gGrossenCharM χ m e * gGrossenCharM χ m (primary (z / e)) = gGrossenCharM χ m z := by
      rw [← gGrossenCharM_mul, ← gGrossenCharM_primary hc, primary_mul_cofactor hde,
        primary_eq_self hzp]
    calc ((gLambda e : ℂ) * gGrossenCharM χ m e) * gGrossenCharM χ m (primary (z / e))
        = (gLambda e : ℂ) * (gGrossenCharM χ m e * gGrossenCharM χ m (primary (z / e))) := by ring
      _ = (gLambda e : ℂ) * gGrossenCharM χ m z := by rw [hmul]
  rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
  simp only [LSeries.logMul, gGrossenDirCoeffM]
  rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]

lemma LSeries_gGrossenMuCoeffM_mul_DirCoeffM {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    {m : ℤ} (hc : IsCompatibleGrossenChar χ m) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenMuCoeffM χ m) s * LSeries (gGrossenDirCoeffM χ m) s = 1 := by
  rw [← LSeries_convolution' (LSeriesSummable_gGrossenMuCoeffM hd χ m hs)
    (LSeriesSummable_gGrossenDirCoeffM hd χ m hs),
    gGrossenMuCoeffM_conv_gGrossenDirCoeffM hc, LSeries_delta]
  rfl

lemma LSeries_gGrossenDirCoeffM_ne_zero {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    {m : ℤ} (hc : IsCompatibleGrossenChar χ m) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenDirCoeffM χ m) s ≠ 0 :=
  right_ne_zero_of_mul ((LSeries_gGrossenMuCoeffM_mul_DirCoeffM hd hc hs).symm ▸ one_ne_zero)

lemma LSeries_gGrossenMuCoeffM_eq_inv {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    {m : ℤ} (hc : IsCompatibleGrossenChar χ m) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenMuCoeffM χ m) s = (LSeries (gGrossenDirCoeffM χ m) s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (LSeries_gGrossenMuCoeffM_mul_DirCoeffM hd hc hs)

lemma LSeries_gGrossenPrimeCoeffM_eq_neg_logDeriv {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} {m : ℤ} (hc : IsCompatibleGrossenChar χ m) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenPrimeCoeffM χ m) s =
      -deriv (LSeries (gGrossenDirCoeffM χ m)) s / LSeries (gGrossenDirCoeffM χ m) s := by
  have hne := LSeries_gGrossenDirCoeffM_ne_zero hd hc hs
  have habs : LSeries.abscissaOfAbsConv (gGrossenDirCoeffM χ m) < (s.re : EReal) :=
    lt_of_le_of_lt (abscissaOfAbsConv_gGrossenDirCoeffM_le_one hd χ m) (by exact_mod_cast hs)
  have hderiv := LSeries_deriv habs
  have hconv := LSeries_convolution' (LSeriesSummable_gGrossenPrimeCoeffM hd χ m hs)
    (LSeriesSummable_gGrossenDirCoeffM hd χ m hs)
  rw [gGrossenPrimeCoeffM_conv_gGrossenDirCoeffM hc] at hconv
  rw [eq_div_iff hne, hderiv, neg_neg, ← hconv]

/-- Exponential identity `L_G(s, χ, m) = exp(LSeries (gGrossenLogCoeffM χ m) s)` on `Re(s) > 1`. -/
theorem LSeries_gGrossenDirCoeffM_eq_exp_gGrossenLogCoeffM {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} {m : ℤ} (hc : IsCompatibleGrossenChar χ m) {s : ℂ} (hs : 1 < s.re) :
    LSeries (gGrossenDirCoeffM χ m) s = Complex.exp (LSeries (gGrossenLogCoeffM χ m) s) := by
  let H : ℂ → ℂ := fun z =>
    LSeries (gGrossenDirCoeffM χ m) z * Complex.exp (-LSeries (gGrossenLogCoeffM χ m) z)
  have hderiv_zero : ∀ z ∈ {w : ℂ | 1 < w.re}, deriv H z = 0 := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (gGrossenDirCoeffM χ m) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_gGrossenDirCoeffM_le_one hd χ m) (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (gGrossenLogCoeffM χ m) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_gGrossenLogCoeffM_le_one hd χ m) (by exact_mod_cast hz)
    have hd1 := LSeries_hasDerivAt habs1
    have hd2 := (LSeries_hasDerivAt habs2).neg.cexp
    have hdH := hd1.mul hd2
    have hderivH : deriv H z =
        -LSeries (LSeries.logMul (gGrossenDirCoeffM χ m)) z *
            Complex.exp (-LSeries (gGrossenLogCoeffM χ m) z) +
          LSeries (gGrossenDirCoeffM χ m) z *
            (Complex.exp (-LSeries (gGrossenLogCoeffM χ m) z) *
              - -LSeries (LSeries.logMul (gGrossenLogCoeffM χ m)) z) :=
      hdH.deriv
    rw [hderivH]
    have hlog_eq : LSeries (LSeries.logMul (gGrossenLogCoeffM χ m)) z =
        LSeries (gGrossenPrimeCoeffM χ m) z := by
      refine LSeries_congr (fun {n} hn => ?_) z
      simp only [LSeries.logMul, gGrossenLogCoeffM]
      by_cases h1 : n = 1
      · subst h1; simp [gGrossenPrimeCoeffM_one]
      · have hgt : ¬ n ≤ 1 := by omega
        rw [ite_eq_right hgt]
        have hlogne : (Real.log (n : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.2 (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
        have hclog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
        rw [hclog]
        field_simp [hlogne]
    have hconv : LSeries (LSeries.logMul (gGrossenDirCoeffM χ m)) z =
        LSeries (gGrossenPrimeCoeffM χ m) z * LSeries (gGrossenDirCoeffM χ m) z := by
      rw [← gGrossenPrimeCoeffM_conv_gGrossenDirCoeffM hc]
      exact LSeries_convolution' (LSeriesSummable_gGrossenPrimeCoeffM hd χ m hz)
        (LSeriesSummable_gGrossenDirCoeffM hd χ m hz)
    rw [hlog_eq, hconv]
    ring
  have hopen_set : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hconv_set : Convex ℝ {w : ℂ | 1 < w.re} := convex_halfSpace_re_gt 1
  have hdiff : DifferentiableOn ℂ H {w : ℂ | 1 < w.re} := by
    intro z hz
    have habs1 : LSeries.abscissaOfAbsConv (gGrossenDirCoeffM χ m) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_gGrossenDirCoeffM_le_one hd χ m) (by exact_mod_cast hz)
    have habs2 : LSeries.abscissaOfAbsConv (gGrossenLogCoeffM χ m) < (z.re : EReal) :=
      lt_of_le_of_lt (abscissaOfAbsConv_gGrossenLogCoeffM_le_one hd χ m) (by exact_mod_cast hz)
    exact ((LSeries_hasDerivAt habs1).differentiableAt.mul
      (LSeries_hasDerivAt habs2).differentiableAt.neg.cexp).differentiableWithinAt
  have hconst : ∀ z ∈ {w : ℂ | 1 < w.re}, H z = H 2 := fun z hz =>
    hopen_set.is_const_of_deriv_eq_zero hconv_set.isPreconnected hdiff hderiv_zero hz (by norm_num)
  have htend : Tendsto (fun x : ℝ => H (x : ℂ)) atTop (𝓝 1) := by
    have h1 := LSeries.tendsto_atTop (f := gGrossenDirCoeffM χ m)
      (lt_of_le_of_lt (abscissaOfAbsConv_gGrossenDirCoeffM_le_one hd χ m) (EReal.coe_lt_top 1))
    have h2 := LSeries.tendsto_atTop (f := gGrossenLogCoeffM χ m)
      (lt_of_le_of_lt (abscissaOfAbsConv_gGrossenLogCoeffM_le_one hd χ m) (EReal.coe_lt_top 1))
    rw [gGrossenDirCoeffM_one] at h1
    rw [gGrossenLogCoeffM_one] at h2
    have h3 : Tendsto (fun x : ℝ => Complex.exp (-LSeries (gGrossenLogCoeffM χ m) (x : ℂ))) atTop
        (𝓝 (Complex.exp (-0))) :=
      (Complex.continuous_exp.comp continuous_neg).continuousAt.tendsto.comp h2
    simpa only [neg_zero, Complex.exp_zero, mul_one] using h1.mul h3
  have hev_const : ∀ᶠ x : ℝ in atTop, H (x : ℂ) = H 2 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact hconst (x : ℂ) (by simpa using hx)
  have hH2 : H 2 = 1 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_const.mono fun _ h => h.symm)) htend
  have hHs : H s = 1 := (hconst s hs).trans hH2
  dsimp only [H] at hHs
  calc LSeries (gGrossenDirCoeffM χ m) s
      = (LSeries (gGrossenDirCoeffM χ m) s * Complex.exp (-LSeries (gGrossenLogCoeffM χ m) s)) *
          Complex.exp (LSeries (gGrossenLogCoeffM χ m) s) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (LSeries (gGrossenLogCoeffM χ m) s) := by rw [hHs, one_mul]

/-- **Euler product** for Gaussian Hecke Grössencharacter L-series on `Re(s) > 1`:
`∏_{p ∈ gPrimaryPrimes N} (1 - χ(p) (p/|p|)^m N(p)^{-s})⁻¹ → L_G(s, χ, m)` as `N → ∞`. -/
theorem LSeries_gGrossenDirCoeffM_eulerProduct {d : GaussianInt} (hd : d ≠ 0)
    {χ : GaussianChar d} {m : ℤ} (hc : IsCompatibleGrossenChar χ m) {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => ∏ p ∈ gPrimaryPrimes N,
        ((1 : ℂ) - gGrossenCharM χ m p * (gnorm p : ℂ) ^ (-s))⁻¹)
      atTop (𝓝 (LSeries (gGrossenDirCoeffM χ m) s)) := by
  -- Express each Euler factor as exp(∑_{j≥1} (ψ(p) N(p)^{-s})^j / j) and compare finite sums to L_log
  rw [LSeries_gGrossenDirCoeffM_eq_exp_gGrossenLogCoeffM hd hc hs]
  let w : GaussianInt → ℂ := fun p => gGrossenCharM χ m p * (gnorm p : ℂ) ^ (-s)
  have hw_lt : ∀ p : GaussianInt, IsPrimaryPrime p → ‖w p‖ < 1 := by
    intro p hp
    have hgn2 : 2 ≤ gnorm p := gnorm_prime_ge_two hp.2
    have hgn_pos : (0 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (by omega : 0 < gnorm p)
    have hgn_gt1 : (1 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (by omega : 1 < gnorm p)
    dsimp only [w]
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hgn_pos,
      Complex.neg_re]
    calc ‖gGrossenCharM χ m p‖ * (gnorm p : ℝ) ^ (-s.re)
        ≤ 1 * (gnorm p : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (norm_gGrossenCharM_le_one hd χ m p) (Real.rpow_nonneg hgn_pos.le _)
      _ = (gnorm p : ℝ) ^ (-s.re) := one_mul _
      _ < (gnorm p : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hgn_gt1 (by linarith only [hs])
      _ = 1 := Real.rpow_zero _
  have hfac_exp : ∀ p : GaussianInt, IsPrimaryPrime p →
      ((1 : ℂ) - w p)⁻¹ = Complex.exp (∑' k : ℕ, w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
    intro p hp
    have hlt := hw_lt p hp
    have hne : (1 : ℂ) - w p ≠ 0 := by
      intro h0
      have : w p = 1 := sub_eq_zero.1 h0 |>.symm
      rw [this, norm_one] at hlt
      exact lt_irrefl 1 hlt
    have hlog := Complex.hasSum_taylorSeries_neg_log hlt
    have htsum : ∑' k : ℕ, w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) = -Complex.log (1 - w p) := by
      have h1 := hlog.tsum_eq
      rw [hlog.summable.tsum_eq_zero_add] at h1
      simpa only [pow_zero, Nat.cast_zero, div_zero, zero_add] using h1
    rw [htsum, Complex.exp_neg, Complex.exp_log hne]
  have hprod_eq : ∀ N : ℕ,
      ∏ p ∈ gPrimaryPrimes N, ((1 : ℂ) - w p)⁻¹ =
        Complex.exp (∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ, w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
    intro N
    rw [Complex.exp_sum]
    refine Finset.prod_congr rfl fun p hp => hfac_exp p (mem_gPrimaryPrimes.1 hp).1
  have hfun_eq : (fun N : ℕ => ∏ p ∈ gPrimaryPrimes N, ((1 : ℂ) - w p)⁻¹) =
      (fun N : ℕ => Complex.exp (∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ, w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ))) :=
    funext hprod_eq
  change Tendsto (fun N : ℕ => ∏ p ∈ gPrimaryPrimes N, ((1 : ℂ) - w p)⁻¹) atTop _
  rw [hfun_eq]
  refine Complex.continuous_exp.continuousAt.tendsto.comp ?_
  -- Show the double sum over p ∈ gPrimaryPrimes N converges to LSeries (gGrossenLogCoeffM χ m) s
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hsumm_log : Summable (fun n : ℕ => ‖LSeries.term (gGrossenLogCoeffM χ m) s n‖) :=
    (LSeriesSummable_gGrossenLogCoeffM hd χ m hs).norm
  have htail := (tendsto_iff_norm_sub_tendsto_zero.1 hsumm_log.hasSum.tendsto_sum_nat)
  -- Easier: use tail of ∑_{n > N} 2 / n^{Re s} -> 0
  have hsumm_real : Summable (fun n : ℕ => (2 : ℝ) / (n : ℝ) ^ s.re) := by
    have h := (Real.summable_one_div_nat_rpow.2 hs).mul_left 2
    refine h.congr fun n => by ring
  have htail_real : Tendsto (fun N : ℕ => ∑' n : ℕ, if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0)
      atTop (𝓝 0) := by
    have hsub : ∀ N : ℕ,
        (∑' n : ℕ, if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0) =
          (∑' n : ℕ, (2 : ℝ) / (n : ℝ) ^ s.re) - ∑ n ∈ Finset.range (N + 1), (2 : ℝ) / (n : ℝ) ^ s.re := by
      intro N
      have hsplit := hsumm_real.sum_add_tsum_nat_add (N + 1)
      have hshift : (∑' n : ℕ, if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0) =
          ∑' k : ℕ, (2 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ s.re := by
        have hi : Summable (fun n : ℕ => if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0) :=
          hsumm_real.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
            (fun n => by split_ifs; exact le_rfl; positivity)
        rw [← hi.sum_add_tsum_nat_add (N + 1)]
        have hzero : ∑ n ∈ Finset.range (N + 1), (if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0) = 0 :=
          Finset.sum_eq_zero fun n hn => by
            have : ¬ N < n := by rw [Finset.mem_range] at hn; omega
            rw [ite_eq_right this]
        rw [hzero, zero_add]
        refine tsum_congr fun k => by rw [ite_eq_left (by omega)]
      rw [hshift]
      linarith only [hsplit]
    simp_rw [hsub]
    have ht := hsumm_real.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have ht' : Tendsto (fun N : ℕ => (∑' n : ℕ, (2 : ℝ) / (n : ℝ) ^ s.re) -
        ∑ n ∈ Finset.range (N + 1), (2 : ℝ) / (n : ℝ) ^ s.re) atTop
        (𝓝 ((∑' n : ℕ, (2 : ℝ) / (n : ℝ) ^ s.re) - ∑' n : ℕ, (2 : ℝ) / (n : ℝ) ^ s.re)) :=
      tendsto_const_nhds.sub ht
    simpa only [sub_self] using ht'
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 htail_real) (ε / 2) (by linarith only [hε])
  refine ⟨N₀, fun N hN => ?_⟩
  have hterm_eq : ∀ p : GaussianInt, IsPrimaryPrime p → ∀ k : ℕ,
      w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) =
        ((gLambda (primary (p ^ (k + 1))) : ℂ) * gGrossenCharM χ m (primary (p ^ (k + 1))) /
          (Real.log (gnorm (primary (p ^ (k + 1))) : ℝ) : ℂ)) /
          ((gnorm (primary (p ^ (k + 1))) : ℕ) : ℂ) ^ s := by
    intro p hp k
    have hgn_eq : gnorm (primary (p ^ (k + 1))) = gnorm p ^ (k + 1) := by
      rw [gnorm_primary, gnorm_pow]
    have hgn2 : 2 ≤ gnorm p := gnorm_prime_ge_two hp.2
    have hgn_pos : (0 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (by omega : 0 < gnorm p)
    have hlogp_pos : 0 < Real.log (gnorm p : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < gnorm p))
    have hlogp_ne : (Real.log (gnorm p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlogp_pos.ne'
    have hlam : gLambda (primary (p ^ (k + 1))) = Real.log (gnorm p : ℝ) :=
      gLambda_prime_pow hp (Nat.succ_pos k)
    have hlog_pow : Real.log (gnorm (primary (p ^ (k + 1))) : ℝ) =
        ((k + 1 : ℕ) : ℝ) * Real.log (gnorm p : ℝ) := by
      rw [hgn_eq, Nat.cast_pow, Real.log_pow]
    have hch_pow : gGrossenCharM χ m (primary (p ^ (k + 1))) = gGrossenCharM χ m p ^ (k + 1) := by
      rw [gGrossenCharM_primary hc]
      induction (k + 1) with
      | zero => simp [gGrossenCharM_one]
      | succ j ih => rw [pow_succ, pow_succ, gGrossenCharM_mul, ih]
    have hcpow : ((gnorm p ^ (k + 1) : ℕ) : ℂ) ^ s = ((gnorm p : ℂ) ^ s) ^ (k + 1) := by
      induction (k + 1) with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          Complex.ofReal_natCast, Complex.ofReal_natCast, ih, pow_succ]
    have hcpow_neg : ((gnorm p : ℂ) ^ (-s)) ^ (k + 1) = (((gnorm p : ℂ) ^ s) ^ (k + 1))⁻¹ := by
      rw [Complex.cpow_neg, inv_pow]
    dsimp only [w]
    rw [mul_pow, hcpow_neg, hlam, hlog_pow, hch_pow, hgn_eq, hcpow]
    have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]
    field_simp [hlogp_ne, hk_ne]
  -- Split each prime's power sum into norm ≤ N and norm > N
  have hsum_split : ∀ p ∈ gPrimaryPrimes N,
      (∑' k : ℕ, w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) =
        (∑ k ∈ (Finset.range (N + 1)).filter (fun k => gnorm p ^ (k + 1) ≤ N),
          w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) +
        (∑' k : ℕ, if N < gnorm p ^ (k + 1) then w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0) := by
    intro p hp
    have hpp := (mem_gPrimaryPrimes.1 hp).1
    have hgn2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
    have hsumm : Summable (fun k : ℕ => w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) := by
      have h1 := (Complex.hasSum_taylorSeries_neg_log (hw_lt p hpp)).summable
      exact (summable_nat_add_iff 1).2 h1
    have hfin_eq : (Finset.range (N + 1)).filter (fun k => gnorm p ^ (k + 1) ≤ N) =
        (Finset.range (N + 1)).filter (fun k => ¬ N < gnorm p ^ (k + 1)) := by
      ext k; simp [not_lt]
    have hlarge : ∀ k : ℕ, N + 1 ≤ k → N < gnorm p ^ (k + 1) := by
      intro k hk
      have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (k + 1) ≤ gnorm p ^ (k + 1) := Nat.pow_le_pow_left hgn2 _
      omega
    have h1 := hsumm.sum_add_tsum_nat_add (N + 1)
    rw [← h1, ← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1))
      (fun k => gnorm p ^ (k + 1) ≤ N)]
    rw [add_assoc]
    congr 1
    have hs_if : Summable (fun k : ℕ => if N < gnorm p ^ (k + 1) then w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0) :=
      hsumm.norm.of_norm_bounded fun k => by split_ifs; exact le_rfl; simp only [norm_zero]; exact norm_nonneg _
    rw [← hs_if.sum_add_tsum_nat_add (N + 1)]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => by simp only [not_le]
    · refine tsum_congr fun k => by rw [ite_eq_left (hlarge (k + (N + 1)) (by omega))]
  -- Identify the finite part ∑_{p ∈ gPrimaryPrimes N} ∑_{gnorm p^(k+1) ≤ N} with ∑_{n ≤ N} LSeries.term ...
  have hfin_match :
      (∑ p ∈ gPrimaryPrimes N,
        ∑ k ∈ (Finset.range (N + 1)).filter (fun k => gnorm p ^ (k + 1) ≤ N),
          w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) =
      ∑ n ∈ Finset.range (N + 1), LSeries.term (gGrossenLogCoeffM χ m) s n := by
    -- Bijection between {(p, k) | p primary prime, gnorm p^(k+1) ≤ N} and prime-power z ∈ gPrimaryBall N
    have hball_eq : ∑ n ∈ Finset.range (N + 1), LSeries.term (gGrossenLogCoeffM χ m) s n =
        ∑ z ∈ (gPrimaryBall N).filter (fun z => gLambda z ≠ 0),
          ((gLambda z : ℂ) * gGrossenCharM χ m z / (Real.log (gnorm z : ℝ) : ℂ)) /
            (gnorm z : ℂ) ^ s := by
      have hIcc : ∑ n ∈ Finset.range (N + 1), LSeries.term (gGrossenLogCoeffM χ m) s n =
          ∑ n ∈ Finset.Icc 1 N, LSeries.term (gGrossenLogCoeffM χ m) s n := by
        rw [Finset.sum_range_succ', LSeries.term_zero, add_zero]
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro a _ b _ h; omega
        · intro n hn; rw [Finset.mem_Icc] at hn; exact ⟨n - 1, Finset.mem_range.2 (by omega), by omega⟩
        · intro k _; rfl
      rw [hIcc]
      have hterm_sum : ∀ n ∈ Finset.Icc 1 N,
          LSeries.term (gGrossenLogCoeffM χ m) s n =
            ∑ z ∈ gPrimaryNormSet n,
              (if gLambda z ≠ 0 then
                ((gLambda z : ℂ) * gGrossenCharM χ m z / (Real.log (gnorm z : ℝ) : ℂ)) /
                  (gnorm z : ℂ) ^ s
              else 0) := by
        intro n hn
        have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.1 hn).1; omega
        rw [LSeries.term_of_ne_zero hn0]
        by_cases hn1 : n ≤ 1
        · have hn_eq : n = 1 := by have := (Finset.mem_Icc.1 hn).1; omega
          subst hn_eq
          simp [gGrossenLogCoeffM_one, gPrimaryNormSet_one, gLambda_one]
        · unfold gGrossenLogCoeffM gGrossenPrimeCoeffM
          rw [ite_eq_right hn1, Finset.sum_div, Finset.sum_div]
          refine Finset.sum_congr rfl fun z hz => ?_
          have hzn := (mem_gPrimaryNormSet.1 hz).2
          by_cases hlam : gLambda z ≠ 0
          · rw [ite_eq_left hlam, hzn]
          · push Not at hlam
            rw [ite_eq_right (not_not.2 hlam), hlam, Complex.ofReal_zero, zero_mul, zero_div, zero_div]
      rw [Finset.sum_congr rfl hterm_sum,
        ← sum_gPrimaryBall_eq_sum_norm N (fun z =>
          if gLambda z ≠ 0 then
            ((gLambda z : ℂ) * gGrossenCharM χ m z / (Real.log (gnorm z : ℝ) : ℂ)) /
              (gnorm z : ℂ) ^ s
          else 0),
        Finset.sum_filter]
    rw [hball_eq, Finset.sum_sigma']
    refine Finset.sum_bij (fun pk _ => primary (pk.1 ^ (pk.2 + 1))) ?_ ?_ ?_ ?_
    · rintro ⟨p, k⟩ hpk
      simp only [Finset.mem_sigma, mem_gPrimaryPrimes, Finset.mem_filter, Finset.mem_range] at hpk
      have hpp := hpk.1.1
      have hne : p ^ (k + 1) ≠ 0 := pow_ne_zero _ hpp.2.ne_zero
      have hlam_pos : 0 < gLambda (primary (p ^ (k + 1))) := by
        rw [gLambda_prime_pow hpp (Nat.succ_pos k)]
        exact Real.log_pos (by exact_mod_cast (by have := gnorm_prime_ge_two hpp.2; omega : 1 < gnorm p))
      exact Finset.mem_filter.2 ⟨mem_gPrimaryBall.2 ⟨isPrimary_primary hne,
        by rw [gnorm_primary, gnorm_pow]; exact hpk.2.2⟩, hlam_pos.ne'⟩
    · rintro ⟨p₁, k₁⟩ h1 ⟨p₂, k₂⟩ h2 heq
      simp only [Finset.mem_sigma, mem_gPrimaryPrimes, Finset.mem_filter, Finset.mem_range] at h1 h2
      have hp1 := h1.1.1
      have hp2 := h2.1.1
      have hass_pow : Associated (p₁ ^ (k₁ + 1)) (p₂ ^ (k₂ + 1)) :=
        associated_iff_primary_eq.2 heq
      have hdvd : p₁ ∣ p₂ ^ (k₂ + 1) :=
        hass_pow.dvd_iff_dvd_right.1 (dvd_pow_self p₁ (Nat.succ_ne_zero k₁))
      have hdvd2 : p₁ ∣ p₂ := hp1.2.dvd_of_dvd_pow hdvd
      have hass : Associated p₁ p₂ := by
        rcases hdvd2 with ⟨c, hc⟩
        rcases hp2.2.irreducible.isUnit_or_isUnit hc with hu | hu
        · exact (hp1.2.not_isUnit hu).elim
        · exact ⟨hu.unit, by rw [hu.unit_spec, ← hc]⟩
      have hp_eq : p₁ = p₂ := primary_unique hp1.1 hp2.1 hass
      subst hp_eq
      have hgn_eq : gnorm p₁ ^ (k₁ + 1) = gnorm p₁ ^ (k₂ + 1) := by
        have := congrArg gnorm heq
        simpa only [gnorm_primary, gnorm_pow] using this
      have hgt1 : 1 < gnorm p₁ := by have := gnorm_prime_ge_two hp1.2; omega
      have hk_eq : k₁ + 1 = k₂ + 1 := Nat.pow_right_injective hgt1 hgn_eq
      exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
    · intro z hz
      rcases Finset.mem_filter.1 hz with ⟨hball, hlam_ne⟩
      rcases mem_gPrimaryBall.1 hball with ⟨hzp, hzN⟩
      obtain ⟨p, hp_mem, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hlam_ne
      have hz_eq : z = primary (p ^ gVal z p) := by
        by_contra hneq; exact hterm_ne (by simp [hneq])
      have hpp := (mem_gPrimeFactors.1 hp_mem).2.1
      have hpdvd := (mem_gPrimeFactors.1 hp_mem).2.2
      have hk1 : 1 ≤ gVal z p :=
        (gVal_pos_iff (isPrimary_ne_zero hzp) hpp.2).2 hpdvd
      have hgn_le : gnorm p ^ gVal z p ≤ N := by
        rw [← gnorm_pow, ← gnorm_primary, ← hz_eq]; exact hzN
      have hgnp_le : gnorm p ≤ N := le_trans (Nat.le_self_pow (by omega) _) hgn_le
      have hk_le : gVal z p - 1 < N + 1 := by
        have hgn2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
        have h1 : gVal z p < 2 ^ gVal z p := Nat.lt_two_pow_self
        have h2 : 2 ^ gVal z p ≤ gnorm p ^ gVal z p := Nat.pow_le_pow_left hgn2 _
        omega
      refine ⟨⟨p, gVal z p - 1⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, mem_gPrimaryPrimes, Finset.mem_filter, Finset.mem_range]
        refine ⟨⟨hpp, hgnp_le⟩, hk_le, ?_⟩
        rw [Nat.sub_add_cancel hk1]
        exact hgn_le
      · dsimp only
        rw [Nat.sub_add_cancel hk1, ← hz_eq]
    · rintro ⟨p, k⟩ hpk
      simp only [Finset.mem_sigma, mem_gPrimaryPrimes] at hpk
      exact hterm_eq p hpk.1.1 k
  -- Bound the tail difference
  have hsum_rew :
      (∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ, w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ)) =
        (∑ n ∈ Finset.range (N + 1), LSeries.term (gGrossenLogCoeffM χ m) s n) +
        (∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ, if N < gnorm p ^ (k + 1) then
          w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0) := by
    rw [Finset.sum_congr rfl hsum_split, Finset.sum_add_distrib, hfin_match]
  have hL_split : LSeries (gGrossenLogCoeffM χ m) s =
      (∑ n ∈ Finset.range (N + 1), LSeries.term (gGrossenLogCoeffM χ m) s n) +
      (∑' n : ℕ, if N < n then LSeries.term (gGrossenLogCoeffM χ m) s n else 0) := by
    have hs_if : Summable (fun n : ℕ => if N < n then LSeries.term (gGrossenLogCoeffM χ m) s n else 0) :=
      (LSeriesSummable_gGrossenLogCoeffM hd χ m hs).norm.of_norm_bounded fun n => by split_ifs <;> simp
    have h1 := (LSeriesSummable_gGrossenLogCoeffM hd χ m hs).sum_add_tsum_nat_add (N + 1)
    unfold LSeries
    rw [← h1]
    congr 1
    rw [← hs_if.sum_add_tsum_nat_add (N + 1)]
    have hzero : ∑ n ∈ Finset.range (N + 1),
        (if N < n then LSeries.term (gGrossenLogCoeffM χ m) s n else 0) = 0 :=
      Finset.sum_eq_zero fun n hn => by
        rw [Finset.mem_range] at hn; rw [ite_eq_right (by omega)]
    rw [hzero, zero_add]
    exact tsum_congr fun k => by rw [ite_eq_left (by omega)]
  -- Bound tail 1: prime-power tail over p ∈ gPrimaryPrimes N with gnorm p^(k+1) > N
  -- Each distinct (p, k) gives a distinct primary prime power p^(k+1) of norm n > N;
  -- at most 2 primary prime powers have any given norm n, and each has norm ≤ 1 / n^{Re s}.
  have htail1 : ‖∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ, if N < gnorm p ^ (k + 1) then
        w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0‖ ≤
      ∑' n : ℕ, if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0 := by
    have hreal_bd : ∀ p ∈ gPrimaryPrimes N,
        ‖∑' k : ℕ, if N < gnorm p ^ (k + 1) then w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0‖ ≤
          ∑' k : ℕ, if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0 := by
      intro p hp
      have hpp := (mem_gPrimaryPrimes.1 hp).1
      have hgn2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
      have hgn_pos : (0 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (by omega : 0 < gnorm p)
      have hgeom : Summable (fun k : ℕ => ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re)) := by
        have hlt1 : (gnorm p : ℝ) ^ (-s.re) < 1 := by
          have h1 : (1 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (by omega : 1 < gnorm p)
          calc (gnorm p : ℝ) ^ (-s.re) < (gnorm p : ℝ) ^ (0 : ℝ) :=
                Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith only [hs])
            _ = 1 := Real.rpow_zero _
        have h := (summable_geometric_of_lt_one (Real.rpow_nonneg hgn_pos.le _) hlt1).mul_left
          ((gnorm p : ℝ) ^ (-s.re))
        refine h.congr fun k => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_mul hgn_pos.le, ← Real.rpow_add hgn_pos,
          Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hgn_pos.le]
        congr 1; push_cast; ring
      have hs_rhs : Summable (fun k : ℕ =>
          if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0) :=
        hgeom.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs; exact le_rfl; positivity)
      have hterm_le : ∀ k : ℕ,
          ‖if N < gnorm p ^ (k + 1) then w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0‖ ≤
            if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0 := by
        intro k
        split_ifs with hlt
        · rw [norm_div, norm_pow, Complex.norm_natCast]
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          have hw_le : ‖w p‖ ≤ (gnorm p : ℝ) ^ (-s.re) := by
            dsimp only [w]
            rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hgn_pos,
              Complex.neg_re]
            exact mul_le_of_le_one_left (Real.rpow_nonneg hgn_pos.le _) (norm_gGrossenCharM_le_one hd χ m p)
          calc ‖w p‖ ^ (k + 1) / ((k + 1 : ℕ) : ℝ)
              ≤ ‖w p‖ ^ (k + 1) := div_le_self (by positivity) hk1
            _ ≤ ((gnorm p : ℝ) ^ (-s.re)) ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) hw_le _
            _ = ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) := by
                rw [Nat.cast_pow, ← Real.rpow_natCast ((gnorm p : ℝ) ^ (-s.re)),
                  ← Real.rpow_mul hgn_pos.le, ← Real.rpow_natCast (gnorm p : ℝ),
                  ← Real.rpow_mul hgn_pos.le]
                congr 1; ring
        · simp
      have hs_norm : Summable (fun k : ℕ =>
          ‖if N < gnorm p ^ (k + 1) then w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0‖) :=
        hs_rhs.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
      exact (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hterm_le hs_rhs)
    -- Bound ∑_{p ∈ gPrimaryPrimes N} ∑'_{k} (if N < gnorm p^(k+1) then ...) ≤ ∑'_{n} (if N < n then 2 / n^{Re s})
    -- By comparing finite truncations k < M and letting M → ∞!
    have hfin_bound : ∀ M : ℕ,
        ∑ p ∈ gPrimaryPrimes N,
          ∑ k ∈ Finset.range M,
            (if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0) ≤
          ∑' n : ℕ, if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0 := by
      intro M
      let S : Finset (Σ _p : GaussianInt, ℕ) :=
        ((gPrimaryPrimes N).sigma (fun _ => Finset.range M)).filter (fun pk => N < gnorm pk.1 ^ (pk.2 + 1))
      have hrew : ∑ p ∈ gPrimaryPrimes N, ∑ k ∈ Finset.range M,
            (if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0) =
          ∑ pk ∈ S, ((gnorm pk.1 ^ (pk.2 + 1) : ℕ) : ℝ) ^ (-s.re) := by
        rw [Finset.sum_sigma', Finset.sum_filter]
      rw [hrew]
      let T : Finset ℕ := S.image (fun pk => gnorm pk.1 ^ (pk.2 + 1))
      have hfib : ∑ pk ∈ S, ((gnorm pk.1 ^ (pk.2 + 1) : ℕ) : ℝ) ^ (-s.re) =
          ∑ n ∈ T, ∑ pk ∈ S.filter (fun pk => gnorm pk.1 ^ (pk.2 + 1) = n),
            ((gnorm pk.1 ^ (pk.2 + 1) : ℕ) : ℝ) ^ (-s.re) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun pk hpk => Finset.mem_image_of_mem _ hpk) _
      rw [hfib]
      have hstep : ∑ n ∈ T, ∑ pk ∈ S.filter (fun pk => gnorm pk.1 ^ (pk.2 + 1) = n),
            ((gnorm pk.1 ^ (pk.2 + 1) : ℕ) : ℝ) ^ (-s.re) ≤
          ∑ n ∈ T, (if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0) := by
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨pk0, hpk0, rfl⟩ := Finset.mem_image.1 hn
        have hlt : N < gnorm pk0.1 ^ (pk0.2 + 1) := (Finset.mem_filter.1 hpk0).2
        rw [ite_eq_left hlt]
        have hcongr : ∑ pk ∈ S.filter (fun pk => gnorm pk.1 ^ (pk.2 + 1) = gnorm pk0.1 ^ (pk0.2 + 1)),
              ((gnorm pk.1 ^ (pk.2 + 1) : ℕ) : ℝ) ^ (-s.re) =
            ((S.filter (fun pk => gnorm pk.1 ^ (pk.2 + 1) = gnorm pk0.1 ^ (pk0.2 + 1))).card : ℝ) *
              ((gnorm pk0.1 ^ (pk0.2 + 1) : ℕ) : ℝ) ^ (-s.re) := by
          rw [Finset.sum_congr rfl fun pk hpk => by rw [(Finset.mem_filter.1 hpk).2],
            Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hcard_le2 : (S.filter (fun pk => gnorm pk.1 ^ (pk.2 + 1) = gnorm pk0.1 ^ (pk0.2 + 1))).card ≤ 2 := by
          let f : (Σ _p : GaussianInt, ℕ) → GaussianInt := fun pk => primary (pk.1 ^ (pk.2 + 1))
          have hmaps : Set.MapsTo f
              ↑(S.filter (fun pk => gnorm pk.1 ^ (pk.2 + 1) = gnorm pk0.1 ^ (pk0.2 + 1)))
              ↑((gPrimaryNormSet (gnorm pk0.1 ^ (pk0.2 + 1))).filter (fun z => gLambda z ≠ 0)) := by
            intro pk hpk
            simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_sigma, mem_gPrimaryPrimes] at hpk ⊢
            have hpp := hpk.1.1.1.1
            have hne : pk.1 ^ (pk.2 + 1) ≠ 0 := pow_ne_zero _ hpp.2.ne_zero
            have hlam_pos : 0 < gLambda (primary (pk.1 ^ (pk.2 + 1))) := by
              rw [gLambda_prime_pow hpp (Nat.succ_pos pk.2)]
              exact Real.log_pos (by exact_mod_cast (by have := gnorm_prime_ge_two hpp.2; omega : 1 < gnorm pk.1))
            exact ⟨mem_gPrimaryNormSet.2 ⟨isPrimary_primary hne,
              by rw [gnorm_primary, gnorm_pow]; exact hpk.2⟩, hlam_pos.ne'⟩
          have hinj : Set.InjOn f ↑(S.filter (fun pk => gnorm pk.1 ^ (pk.2 + 1) = gnorm pk0.1 ^ (pk0.2 + 1))) := by
            rintro ⟨p₁, k₁⟩ h1 ⟨p₂, k₂⟩ h2 heq
            dsimp only [f] at heq
            simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_sigma, mem_gPrimaryPrimes] at h1 h2
            have hp1 := h1.1.1.1.1
            have hp2 := h2.1.1.1.1
            have hass_pow : Associated (p₁ ^ (k₁ + 1)) (p₂ ^ (k₂ + 1)) :=
              associated_iff_primary_eq.2 heq
            have hdvd : p₁ ∣ p₂ := hp1.2.dvd_of_dvd_pow
              (hass_pow.dvd_iff_dvd_right.1 (dvd_pow_self p₁ (Nat.succ_ne_zero k₁)))
            have hass : Associated p₁ p₂ := by
              rcases hdvd with ⟨c, hc⟩
              rcases hp2.2.irreducible.isUnit_or_isUnit hc with hu | hu
              · exact (hp1.2.not_isUnit hu).elim
              · exact ⟨hu.unit, by rw [hu.unit_spec, ← hc]⟩
            have hpeq : p₁ = p₂ := primary_unique hp1.1 hp2.1 hass
            subst hpeq
            have hgn_eq : gnorm p₁ ^ (k₁ + 1) = gnorm p₁ ^ (k₂ + 1) := by
              have := congrArg gnorm heq
              simpa only [gnorm_primary, gnorm_pow] using this
            have hk_eq : k₁ + 1 = k₂ + 1 :=
              Nat.pow_right_injective (by have := gnorm_prime_ge_two hp1.2; omega) hgn_eq
            exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
          exact (Finset.card_le_card_of_injOn f hmaps hinj).trans
            (card_gLambda_ne_zero_norm_le_two _)
        have hpos : (0 : ℝ) < ((gnorm pk0.1 ^ (pk0.2 + 1) : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < gnorm pk0.1 ^ (pk0.2 + 1))
        rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv]
        have hcardR : ((S.filter (fun pk => gnorm pk.1 ^ (pk.2 + 1) = gnorm pk0.1 ^ (pk0.2 + 1))).card : ℝ) ≤ 2 := by
          exact_mod_cast hcard_le2
        exact div_le_div_of_nonneg_right hcardR (Real.rpow_nonneg hpos.le _)
      have hs_tail : Summable (fun n : ℕ => if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0) :=
        hsumm_real.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
          (fun n => by split_ifs; exact le_rfl; positivity)
      exact hstep.trans (hs_tail.sum_le_tsum T fun n _ => by split_ifs <;> positivity)
    calc ‖∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ, if N < gnorm p ^ (k + 1) then
            w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0‖
        ≤ ∑ p ∈ gPrimaryPrimes N, ‖∑' k : ℕ, if N < gnorm p ^ (k + 1) then
            w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0‖ := norm_sum_le _ _
      _ ≤ ∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ, if N < gnorm p ^ (k + 1) then
            ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0 := Finset.sum_le_sum hreal_bd
      _ ≤ ∑' n : ℕ, if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0 := by
          have htend_fin : Tendsto (fun M : ℕ =>
              ∑ p ∈ gPrimaryPrimes N, ∑ k ∈ Finset.range M,
                if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0)
              atTop (𝓝 (∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ,
                if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0)) := by
            have hpt : ∀ p ∈ gPrimaryPrimes N, Tendsto (fun M : ℕ =>
                ∑ k ∈ Finset.range M,
                  if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0)
                atTop (𝓝 (∑' k : ℕ,
                  if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0)) := by
              intro p hp
              have hpp := (mem_gPrimaryPrimes.1 hp).1
              have hgn2 : 2 ≤ gnorm p := gnorm_prime_ge_two hpp.2
              have hgn_pos : (0 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (by omega : 0 < gnorm p)
              have hlt1 : (gnorm p : ℝ) ^ (-s.re) < 1 := by
                have h1 : (1 : ℝ) < (gnorm p : ℝ) := by exact_mod_cast (by omega : 1 < gnorm p)
                calc (gnorm p : ℝ) ^ (-s.re) < (gnorm p : ℝ) ^ (0 : ℝ) :=
                      Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith only [hs])
                  _ = 1 := Real.rpow_zero _
              have hgeom : Summable (fun k : ℕ => ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re)) := by
                have h := (summable_geometric_of_lt_one (Real.rpow_nonneg hgn_pos.le _) hlt1).mul_left
                  ((gnorm p : ℝ) ^ (-s.re))
                refine h.congr fun k => ?_
                rw [← Real.rpow_natCast, ← Real.rpow_mul hgn_pos.le, ← Real.rpow_add hgn_pos,
                  Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hgn_pos.le]
                congr 1; push_cast; ring
              have hs_p : Summable (fun k : ℕ =>
                  if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0) :=
                hgeom.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
                  (fun k => by split_ifs; exact le_rfl; positivity)
              exact hs_p.hasSum.tendsto_sum_nat
            have hgen : ∀ (S : Finset GaussianInt),
                (∀ p ∈ S, Tendsto (fun M : ℕ =>
                  ∑ k ∈ Finset.range M,
                    if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0)
                  atTop (𝓝 (∑' k : ℕ,
                    if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0))) →
                Tendsto (fun M : ℕ => ∑ p ∈ S, ∑ k ∈ Finset.range M,
                    if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0)
                  atTop (𝓝 (∑ p ∈ S, ∑' k : ℕ,
                    if N < gnorm p ^ (k + 1) then ((gnorm p ^ (k + 1) : ℕ) : ℝ) ^ (-s.re) else 0)) := by
              intro S
              induction S using Finset.induction_on with
              | empty => intro _; simp
              | @insert a U ha ih =>
                intro hS
                have h1 := hS a (Finset.mem_insert_self a U)
                have h2 := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
                simpa only [Finset.sum_insert ha] using h1.add h2
            exact hgen (gPrimaryPrimes N) hpt
          exact le_of_tendsto htend_fin (Eventually.of_forall hfin_bound)
  -- Bound tail 2: LSeries tail over n > N
  have htail2 : ‖∑' n : ℕ, if N < n then LSeries.term (gGrossenLogCoeffM χ m) s n else 0‖ ≤
      ∑' n : ℕ, if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0 := by
    have hs_tail : Summable (fun n : ℕ => if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0) :=
      hsumm_real.of_nonneg_of_le (fun n => by split_ifs <;> positivity)
        (fun n => by split_ifs; exact le_rfl; positivity)
    have hle : ∀ n : ℕ, ‖if N < n then LSeries.term (gGrossenLogCoeffM χ m) s n else 0‖ ≤
        if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0 := by
      intro n
      split_ifs with hlt
      · have hn0 : n ≠ 0 := by omega
        have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        rw [LSeries.term_of_ne_zero hn0, norm_div, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
        exact div_le_div_of_nonneg_right (norm_gGrossenLogCoeffM_le hd χ m n) (Real.rpow_nonneg hnpos.le _)
      · simp
    have hs_norm : Summable (fun n : ℕ => ‖if N < n then LSeries.term (gGrossenLogCoeffM χ m) s n else 0‖) :=
      hs_tail.of_nonneg_of_le (fun _ => norm_nonneg _) hle
    exact (norm_tsum_le_tsum_norm hs_norm).trans (hs_norm.tsum_le_tsum hle hs_tail)
  have hsmall := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => by split_ifs <;> positivity)] at hsmall
  rw [dist_eq_norm, hsum_rew, hL_split]
  have hcancel :
      ((∑ n ∈ Finset.range (N + 1), LSeries.term (gGrossenLogCoeffM χ m) s n) +
        ∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ, if N < gnorm p ^ (k + 1) then
          w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0) -
      ((∑ n ∈ Finset.range (N + 1), LSeries.term (gGrossenLogCoeffM χ m) s n) +
        ∑' n : ℕ, if N < n then LSeries.term (gGrossenLogCoeffM χ m) s n else 0) =
      (∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ, if N < gnorm p ^ (k + 1) then
          w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0) -
      (∑' n : ℕ, if N < n then LSeries.term (gGrossenLogCoeffM χ m) s n else 0) := by ring
  rw [hcancel]
  calc ‖(∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ, if N < gnorm p ^ (k + 1) then
            w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0) -
          (∑' n : ℕ, if N < n then LSeries.term (gGrossenLogCoeffM χ m) s n else 0)‖
      ≤ ‖∑ p ∈ gPrimaryPrimes N, ∑' k : ℕ, if N < gnorm p ^ (k + 1) then
            w p ^ (k + 1) / ((k + 1 : ℕ) : ℂ) else 0‖ +
          ‖∑' n : ℕ, if N < n then LSeries.term (gGrossenLogCoeffM χ m) s n else 0‖ :=
        norm_sub_le _ _
    _ ≤ (∑' n : ℕ, if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0) +
          (∑' n : ℕ, if N < n then (2 : ℝ) / (n : ℝ) ^ s.re else 0) := add_le_add htail1 htail2
    _ < ε / 2 + ε / 2 := add_lt_add hsmall hsmall
    _ = ε := add_halves ε

/-- **3-4-1 trigonometric inequality** for Gaussian Hecke Grössencharacter L-series on `Re(s) > 1`. -/
theorem gGrossenLSeries_three_four_one {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    {m : ℤ} (hc : IsCompatibleGrossenChar χ m) {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖LSeries (gDirCoeff (1 : GaussianChar d)) (σ : ℂ)‖ ^ 3 *
      ‖LSeries (gGrossenDirCoeffM χ m) ((σ : ℂ) + I * t)‖ ^ 4 *
      ‖LSeries (gGrossenDirCoeffM (χ ^ 2) (2 * m)) ((σ : ℂ) + 2 * I * t)‖ := by
  have he1 : IsEvenChar (1 : GaussianChar d) := isEvenChar_one
  have hc2 : IsCompatibleGrossenChar (χ ^ 2) (2 * m) := isCompatibleGrossenChar_sq hc
  rw [LSeries_gDirCoeff_eq_exp_gLogCoeff hd he1 (by simpa using hσ),
    LSeries_gGrossenDirCoeffM_eq_exp_gGrossenLogCoeffM hd hc (by simp; linarith only [hσ]),
    LSeries_gGrossenDirCoeffM_eq_exp_gGrossenLogCoeffM hd hc2 (by simp; linarith only [hσ])]
  simp only [Complex.norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  rw [← Real.exp_zero]
  apply Real.exp_le_exp.2
  have hs1 := LSeriesSummable_gLogCoeff hd (1 : GaussianChar d) (s := (σ : ℂ)) (by simpa using hσ)
  have hs2 := LSeriesSummable_gGrossenLogCoeffM hd χ m (s := (σ : ℂ) + I * t) (by simp; linarith only [hσ])
  have hs3 := LSeriesSummable_gGrossenLogCoeffM hd (χ ^ 2) (2 * m) (s := (σ : ℂ) + 2 * I * t)
    (by simp; linarith only [hσ])
  have hre1 : (LSeries (gLogCoeff (1 : GaussianChar d)) (σ : ℂ)).re =
      ∑' n : ℕ, (LSeries.term (gLogCoeff (1 : GaussianChar d)) (σ : ℂ) n).re := Complex.re_tsum hs1
  have hre2 : (LSeries (gGrossenLogCoeffM χ m) ((σ : ℂ) + I * t)).re =
      ∑' n : ℕ, (LSeries.term (gGrossenLogCoeffM χ m) ((σ : ℂ) + I * t) n).re := Complex.re_tsum hs2
  have hre3 : (LSeries (gGrossenLogCoeffM (χ ^ 2) (2 * m)) ((σ : ℂ) + 2 * I * t)).re =
      ∑' n : ℕ, (LSeries.term (gGrossenLogCoeffM (χ ^ 2) (2 * m)) ((σ : ℂ) + 2 * I * t) n).re :=
    Complex.re_tsum hs3
  have hr1 : Summable (fun n => (LSeries.term (gLogCoeff (1 : GaussianChar d)) (σ : ℂ) n).re) :=
    Complex.reCLM.summable hs1
  have hr2 : Summable (fun n => (LSeries.term (gGrossenLogCoeffM χ m) ((σ : ℂ) + I * t) n).re) :=
    Complex.reCLM.summable hs2
  have hr3 : Summable (fun n => (LSeries.term (gGrossenLogCoeffM (χ ^ 2) (2 * m)) ((σ : ℂ) + 2 * I * t) n).re) :=
    Complex.reCLM.summable hs3
  rw [hre1, hre2, hre3]
  simp only [Nat.cast_ofNat]
  rw [← tsum_mul_left, ← tsum_mul_left, ← (hr1.mul_left 3).tsum_add (hr2.mul_left 4),
    ← ((hr1.mul_left 3).add (hr2.mul_left 4)).tsum_add hr3]
  refine tsum_nonneg fun n => ?_
  by_cases hn1 : n ≤ 1
  · interval_cases n <;> simp [LSeries.term, gLogCoeff, gGrossenLogCoeffM]
  have hn0 : n ≠ 0 := by omega
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  simp only [LSeries.term_of_ne_zero hn0, gLogCoeff, gGrossenLogCoeffM, ite_eq_right hn1,
    gPrimeCoeff, gGrossenPrimeCoeffM]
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
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hnpos]
    simp
  have hrew1 : ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gCharEval (1 : GaussianChar d) z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ (σ : ℂ)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval (1 : GaussianChar d) z).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow1, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
      mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_neg hnpos.le,
      mul_comm _ ((((Real.log (n : ℝ))⁻¹ * _) : ℝ) : ℂ), Complex.re_ofReal_mul, Complex.re_sum]
    have h1 : (Real.log (n : ℝ))⁻¹ * (n : ℝ) ^ (-σ) = (n : ℝ) ^ (-σ) / Real.log (n : ℝ) := by ring
    rw [h1]; congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew2 : ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gGrossenCharM χ m z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * (gGrossenCharM χ m z * (n : ℂ) ^ (-(I * t))).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow2, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gGrossenCharM χ m z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * (n : ℂ) ^ (-(I * t))) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * (gGrossenCharM χ m z * (n : ℂ) ^ (-(I * t))) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => by push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  have hrew3 : ((∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gGrossenCharM (χ ^ 2) (2 * m) z) /
      (Real.log (n : ℝ) : ℂ) / (n : ℂ) ^ ((σ : ℂ) + 2 * I * t)).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z * ((gGrossenCharM χ m z * (n : ℂ) ^ (-(I * t))) ^ 2).re := by
    rw [div_eq_mul_inv, div_eq_mul_inv, hcpow3, ← Complex.ofReal_inv]
    have hmov : (∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * gGrossenCharM (χ ^ 2) (2 * m) z) *
          (((Real.log (n : ℝ))⁻¹ : ℝ) : ℂ) * ((((n : ℝ) ^ (-σ) : ℝ) : ℂ) * ((n : ℂ) ^ (-(I * t))) ^ 2) =
        ((((n : ℝ) ^ (-σ) / Real.log (n : ℝ) : ℝ) : ℂ)) *
          ∑ z ∈ gPrimaryNormSet n, (gLambda z : ℂ) * ((gGrossenCharM χ m z * (n : ℂ) ^ (-(I * t))) ^ 2) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← gGrossenCharM_sq, mul_pow]; push_cast; ring
    rw [hmov, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun z _ => by simp
  rw [hrew1, hrew2, hrew3]
  have hcomb :
      3 * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
            ∑ z ∈ gPrimaryNormSet n, gLambda z * (gCharEval (1 : GaussianChar d) z).re) +
          4 * (((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
            ∑ z ∈ gPrimaryNormSet n, gLambda z * (gGrossenCharM χ m z * (n : ℂ) ^ (-(I * t))).re) +
          ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
            ∑ z ∈ gPrimaryNormSet n, gLambda z * ((gGrossenCharM χ m z * (n : ℂ) ^ (-(I * t))) ^ 2).re =
      ((n : ℝ) ^ (-σ) / Real.log (n : ℝ)) *
        ∑ z ∈ gPrimaryNormSet n, gLambda z *
          (3 * (gCharEval (1 : GaussianChar d) z).re +
            4 * (gGrossenCharM χ m z * (n : ℂ) ^ (-(I * t))).re +
            ((gGrossenCharM χ m z * (n : ℂ) ^ (-(I * t))) ^ 2).re) := by
    have hmul3 : ∀ (a b : ℝ) (f : GaussianInt → ℝ),
        a * (b * ∑ z ∈ gPrimaryNormSet n, f z) = ∑ z ∈ gPrimaryNormSet n, a * (b * f z) := by
      intro a b f; rw [Finset.mul_sum, Finset.mul_sum]
    rw [hmul3, hmul3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hcomb]
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz => ?_)
  refine mul_nonneg (gLambda_nonneg z) ?_
  have hz_ne : z ≠ 0 := isPrimary_ne_zero (mem_gPrimaryNormSet.1 hz).1
  by_cases hcop : IsCoprime z d
  · have hu : IsUnit (gModMk d z) := isUnit_gModMk_iff.2 hcop
    have h1 : (gCharEval (1 : GaussianChar d) z).re = 1 := by
      unfold gCharEval; rw [MulChar.one_apply hu, Complex.one_re]
    let w : ℂ := gGrossenCharM χ m z * (n : ℂ) ^ (-(I * t))
    have hw_norm : ‖w‖ = 1 := by
      dsimp only [w]
      rw [norm_mul, hphase_norm, mul_one]
      unfold gGrossenCharM gCharEval
      rw [norm_mul, norm_gChar_apply hd χ (gModMk d z), ite_eq_left hu, one_mul,
        norm_gAngCharM hz_ne m]
    have hre2_eq : (w ^ 2).re = 2 * w.re ^ 2 - 1 := by
      have hsq : w.re ^ 2 + w.im ^ 2 = 1 := by
        have := Complex.sq_norm w; rw [hw_norm, one_pow, Complex.normSq_apply] at this; linarith
      have : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by rw [sq, Complex.mul_re]; ring
      linarith
    rw [h1]
    change 0 ≤ 3 * 1 + 4 * w.re + (w ^ 2).re
    rw [hre2_eq]
    nlinarith [sq_nonneg (w.re + 1)]
  · have h0a : gCharEval (1 : GaussianChar d) z = 0 := gCharEval_eq_zero_of_not_isCoprime _ hcop
    have h0b : gGrossenCharM χ m z = 0 := by
      unfold gGrossenCharM; rw [gCharEval_eq_zero_of_not_isCoprime _ hcop, zero_mul]
    simp [h0a, h0b]

/-! ### Part 2: Analytic continuation to `Re(s) > 1/2` and small-power convexity bounds -/

/-- Partial sum of `gGrossenCharM χ m` over `gPrimaryBall N`. -/
def gGrossenDirSumM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (N : ℕ) : ℂ :=
  ∑ z ∈ gPrimaryBall N, gGrossenCharM χ m z

lemma gGrossenDirSumM_eq_sum {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (N : ℕ) :
    gGrossenDirSumM χ m N = ∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n :=
  sum_gPrimaryBall_eq_sum_norm N (gGrossenCharM χ m)

lemma norm_gGrossenDirSumM_floor_le {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) (hnt : χ ≠ 1 ∨ m ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖gGrossenDirSumM χ m ⌊t⌋₊‖ ≤
      100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
  calc ‖gGrossenDirSumM χ m ⌊t⌋₊‖
      ≤ 100 * (|(m : ℝ)| + 1) * Real.sqrt ((gnorm d : ℝ) * (⌊t⌋₊ : ℝ)) :=
        norm_sum_gPrimaryBall_grossenM_nontrivial_le hd hc hnt ⌊t⌋₊
    _ = 100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * Real.sqrt (⌊t⌋₊ : ℝ) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    _ ≤ 100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * Real.sqrt t :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le ht)) (by positivity)
    _ = 100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * t ^ (1 / 2 : ℝ) := by
        congr 1; exact Real.sqrt_eq_rpow t

lemma measurable_gGrossenDirSumM_floor {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) :
    Measurable (fun t : ℝ => gGrossenDirSumM χ m ⌊t⌋₊) :=
  (measurable_of_countable (fun N : ℕ => gGrossenDirSumM χ m N)).comp Nat.measurable_floor

/-- Abel summation tail integral `∫_u^∞ gGrossenDirSumM χ m ⌊t⌋₊ * t^{-(s+1)} dt`. -/
def gGrossenTailM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi u, gGrossenDirSumM χ m ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))

/-- Analytic continuation of nontrivial compatible Gaussian Hecke Grössencharacter L-function
`L_G(s, χ, m)` to `Re(s) > 1/2`. -/
def gGrossenLFunctionM {d : GaussianInt} (χ : GaussianChar d) (m : ℤ) (s : ℂ) : ℂ :=
  s * gGrossenTailM χ m 1 s

/-- Primary-quadrant `4k`-harmonic Hecke Grössencharacter L-function `L_G(s, χ, 4k)`. -/
def gGrossenLFunction {d : GaussianInt} (χ : GaussianChar d) (k : ℤ) (s : ℂ) : ℂ :=
  gGrossenLFunctionM χ (4 * k) s

lemma gGrossenLFunctionM_m_zero {d : GaussianInt} (χ : GaussianChar d) (s : ℂ) :
    gGrossenLFunctionM χ 0 s = gLFunction χ s := by
  unfold gGrossenLFunctionM gGrossenTailM gLFunction gTail
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  congr 1
  unfold gGrossenDirSumM gDirSum
  refine Finset.sum_congr rfl fun z hz => ?_
  exact gGrossenCharM_m_zero χ (isPrimary_ne_zero (mem_gPrimaryBall.1 hz).1)

lemma gGrossenLFunction_k_zero {d : GaussianInt} (χ : GaussianChar d) (s : ℂ) :
    gGrossenLFunction χ 0 s = gLFunction χ s := by
  simpa [gGrossenLFunction] using gGrossenLFunctionM_m_zero χ s

lemma gGrossenTailM_integrable {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) (hnt : χ ≠ 1 ∨ m ≠ 0) {u : ℝ} (hu : 0 < u)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun t : ℝ => gGrossenDirSumM χ m ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1))) (Set.Ioi u) := by
  have hp : (1 / 2 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul
    (100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ))
  have hm_pow : AEStronglyMeasurable (fun t : ℝ => (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi u)) :=
    (integrableOn_Ioi_cpow_of_lt (by simp only [neg_re, add_re, one_re]; linarith only [hs]) hu).aestronglyMeasurable
  refine hi.mono' ((measurable_gGrossenDirSumM_floor χ m).aestronglyMeasurable.restrict.mul hm_pow) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have htpos : 0 < t := hu.trans ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
  simp only [neg_re, add_re, one_re]
  calc ‖gGrossenDirSumM χ m ⌊t⌋₊‖ * t ^ (-(s.re + 1))
      ≤ (100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-(s.re + 1)) :=
        mul_le_mul_of_nonneg_right (norm_gGrossenDirSumM_floor_le hd hc hnt htpos.le)
          (Real.rpow_nonneg htpos.le _)
    _ = 100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
        rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring

lemma gGrossenTailM_norm_le {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) (hnt : χ ≠ 1 ∨ m ≠ 0) {u : ℝ} (hu : 0 < u)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    ‖gGrossenTailM χ m u s‖ ≤
      100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
  have hp : (1 / 2 : ℝ) - s.re - 1 < -1 := by linarith only [hs]
  have hi := (integrableOn_Ioi_rpow_of_lt hp hu).const_mul
    (100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ))
  calc ‖gGrossenTailM χ m u s‖
      ≤ ∫ t in Set.Ioi u, 100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
        apply norm_integral_le_of_norm_le hi
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have htpos : 0 < t := hu.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
        simp only [neg_re, add_re, one_re]
        calc ‖gGrossenDirSumM χ m ⌊t⌋₊‖ * t ^ (-(s.re + 1))
            ≤ (100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * t ^ (1 / 2 : ℝ)) * t ^ (-(s.re + 1)) :=
              mul_le_mul_of_nonneg_right (norm_gGrossenDirSumM_floor_le hd hc hnt htpos.le)
                (Real.rpow_nonneg htpos.le _)
          _ = 100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * t ^ ((1 / 2 : ℝ) - s.re - 1) := by
              rw [mul_assoc, ← Real.rpow_add htpos]; congr 2; ring
    _ = 100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * (-u ^ ((1 / 2 : ℝ) - s.re - 1 + 1) /
          ((1 / 2 : ℝ) - s.re - 1 + 1)) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt hp hu]
    _ = 100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
        have h1 : (1 / 2 : ℝ) - s.re - 1 + 1 = (1 / 2 : ℝ) - s.re := by ring
        rw [h1]
        have hne1 : (1 / 2 : ℝ) - s.re ≠ 0 := by linarith only [hs]
        have hne2 : s.re - 1 / 2 ≠ 0 := by linarith only [hs]
        have hneg : -u ^ ((1 / 2 : ℝ) - s.re) / ((1 / 2 : ℝ) - s.re) =
            u ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2) := by
          rw [div_eq_div_iff hne1 hne2]; ring
        rw [hneg]; ring

lemma gGrossenTailM_eq_mellin {d : GaussianInt} (χ : GaussianChar d) (m : ℤ)
    {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    gGrossenTailM χ m u s =
      mellin ((Set.Ioi u).indicator (fun t : ℝ => gGrossenDirSumM χ m ⌊t⌋₊)) (-s) := by
  rw [mellin]
  simp_rw [← Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have he : Set.Ioi u ∩ Set.Ioi 0 = Set.Ioi u := Set.inter_eq_left.2 fun t ht => hu.trans_lt ht
  rw [he]
  unfold gGrossenTailM
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2; ring

lemma gGrossenTailM_differentiableAt {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) (hnt : χ ≠ 1 ∨ m ≠ 0) {u : ℝ} (hu : 0 < u)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (gGrossenTailM χ m u) s := by
  let B : ℝ → ℂ := (Set.Ioi u).indicator (fun t => gGrossenDirSumM χ m ⌊t⌋₊)
  let M : ℝ := 100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ)
  have hM_nn : 0 ≤ M := by dsimp only [M]; positivity
  have hm : Measurable B := (measurable_gGrossenDirSumM_floor χ m).indicator measurableSet_Ioi
  have hBbound : ∀ t : ℝ, 0 ≤ t → ‖B t‖ ≤ M * t ^ (1 / 2 : ℝ) := by
    intro t ht
    by_cases htu : t ∈ Set.Ioi u
    · simp only [B, Set.indicator_of_mem htu]
      exact norm_gGrossenDirSumM_floor_le hd hc hnt ht
    · simp only [B, Set.indicator_of_notMem htu, norm_zero]
      exact mul_nonneg hM_nn (Real.rpow_nonneg ht _)
  have hloc : LocallyIntegrableOn B (Set.Ioi 0) := by
    intro x hx
    have hmem : Set.Ioo (0 : ℝ) (x + 1) ∈ 𝓝[Set.Ioi 0] x :=
      nhdsWithin_le_nhds (Ioo_mem_nhds hx (by linarith only))
    refine ⟨Set.Ioo (0 : ℝ) (x + 1), hmem, ?_⟩
    have hconst : IntegrableOn (fun _ : ℝ => M * (x + 1) ^ (1 / 2 : ℝ)) (Set.Ioo (0 : ℝ) (x + 1)) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    refine hconst.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    calc ‖B t‖ ≤ M * t ^ (1 / 2 : ℝ) := hBbound t ht.1.le
      _ ≤ M * (x + 1) ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.1.le ht.2.le (by norm_num)) hM_nn
  have htop : B =O[atTop] (fun t : ℝ => t ^ (-(-(1 / 2 : ℝ)))) := by
    refine Asymptotics.isBigO_iff.2 ⟨M, ?_⟩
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
  have heq : gGrossenTailM χ m u = fun z => mellin B (-z) := funext (gGrossenTailM_eq_mellin χ m hu.le)
  rw [heq]
  exact hd_mel.comp s differentiableAt_id.neg

lemma gGrossenLFunctionM_differentiableAt {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    {m : ℤ} (hc : IsCompatibleGrossenChar χ m) (hnt : χ ≠ 1 ∨ m ≠ 0)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (gGrossenLFunctionM χ m) s :=
  differentiableAt_id.mul (gGrossenTailM_differentiableAt hd hc hnt zero_lt_one hs)

lemma gGrossenLFunctionM_analyticAt {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) (hnt : χ ≠ 1 ∨ m ≠ 0)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (gGrossenLFunctionM χ m) s := by
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ (gGrossenLFunctionM χ m) {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    fun z hz => (gGrossenLFunctionM_differentiableAt hd hc hnt hz).differentiableWithinAt
  exact hdiff.analyticAt (hopen.mem_nhds hs)

lemma gGrossenLFunction_analyticAt {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d}
    (he : IsEvenChar χ) {k : ℤ} (hnt : χ ≠ 1 ∨ k ≠ 0) {s : ℂ} (hs : 1 / 2 < s.re) :
    AnalyticAt ℂ (gGrossenLFunction χ k) s :=
  gGrossenLFunctionM_analyticAt hd ((isCompatibleGrossenChar_mul_four_iff χ k).2 he)
    (hnt.imp id (fun hk => mul_ne_zero (by norm_num) hk)) hs

lemma gGrossenLFunctionM_eq_LSeries {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d} {m : ℤ}
    {s : ℂ} (hs : 1 < s.re) :
    gGrossenLFunctionM χ m s = LSeries (gGrossenDirCoeffM χ m) s := by
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖gGrossenDirCoeffM χ m k‖) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.2 ⟨20, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp only [Real.rpow_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _), abs_of_nonneg (Nat.cast_nonneg _)]
    calc ∑ k ∈ Finset.Icc 1 n, ‖gGrossenDirCoeffM χ m k‖
        ≤ ∑ k ∈ Finset.Icc 1 n, (gRepCount k : ℝ) :=
          Finset.sum_le_sum fun k _ => norm_gGrossenDirCoeffM_le hd χ m k
      _ = ((gPrimaryBall n).card : ℝ) := by
          rw [card_gPrimaryBall_eq_sum_gRepCount, Nat.cast_sum]
      _ ≤ 20 * (n : ℝ) := card_gPrimaryBall_le_twenty hn
  rw [LSeries_eq_mul_integral' (gGrossenDirCoeffM χ m) zero_le_one hs hO]
  unfold gGrossenLFunctionM gGrossenTailM
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [gGrossenDirSumM_eq_sum]

lemma gGrossenLFunctionM_cutoff {d : GaussianInt} (hd : d ≠ 0) {χ : GaussianChar d} {m : ℤ}
    (hc : IsCompatibleGrossenChar χ m) (hnt : χ ≠ 1 ∨ m ≠ 0) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 1 / 2 < s.re) :
    gGrossenLFunctionM χ m s =
      (∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)) -
        gGrossenDirSumM χ m N * (N : ℂ) ^ (-s) + s * gGrossenTailM χ m N s := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hi := gGrossenTailM_integrable hd hc hnt zero_lt_one hs
  have htail := intervalIntegral.integral_Ioi_sub_Ioi hi hNR
  have hab := OAI.LargePrimeGaps.weighted_sum_abel (gGrossenDirCoeffM_zero χ m) hN (by linarith only [hs])
  have hint : (∫ t in (1 : ℝ)..(N : ℝ),
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, gGrossenDirCoeffM χ m n) * (t : ℂ) ^ (-(s + 1))) =
      gGrossenTailM χ m 1 s - gGrossenTailM χ m N s := by
    have hcongr : (∫ t in (1 : ℝ)..(N : ℝ),
        (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, gGrossenDirCoeffM χ m n) * (t : ℂ) ^ (-(s + 1))) =
        ∫ t in (1 : ℝ)..(N : ℝ), gGrossenDirSumM χ m ⌊t⌋₊ * (t : ℂ) ^ (-(s + 1)) :=
      intervalIntegral.integral_congr fun t _ => by rw [gGrossenDirSumM_eq_sum]
    rw [hcongr, ← htail]
    rfl
  rw [hint, ← gGrossenDirSumM_eq_sum] at hab
  unfold gGrossenLFunctionM
  linear_combination -hab

/-- **Uniform small-power convexity bound** for `gGrossenLFunctionM χ m` near `Re(s) = 1`:
for all `0 < ε ≤ 1/4`, there is `K > 0` such that for all `d ≠ 0`, compatible `(χ, m)` with
`χ ≠ 1 ∨ m ≠ 0`, and `Re(s) ≥ 1 - ε`:
`‖gGrossenLFunctionM χ m s‖ ≤ K * (gnorm d * (|m| + 1)^2 * (‖s‖ + 2)^2)^(2ε)`. -/
theorem gGrossenLFunctionM_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (m : ℤ),
      IsCompatibleGrossenChar χ m → (χ ≠ 1 ∨ m ≠ 0) → ∀ s : ℂ, 1 - ε ≤ s.re →
        ‖gGrossenLFunctionM χ m s‖ ≤
          K * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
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
  let K₀ : ℝ := Sε + 500
  have hK₀ : 0 < K₀ := by dsimp [K₀]; linarith only [hSε]
  refine ⟨K₀ * (2 : ℝ) ^ (2 * ε), by positivity, fun d hd χ m hc hnt s hs => ?_⟩
  have hd1 : (1 : ℝ) ≤ gnorm d := by exact_mod_cast (gnorm_pos_iff d).2 hd
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| + 1 := by linarith [abs_nonneg (m : ℝ)]
  have hm1_sq : (1 : ℝ) ≤ (|(m : ℝ)| + 1) ^ 2 := by nlinarith only [hm1]
  let B : ℝ := (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2
  have hB : 4 ≤ B := by
    dsimp [B]
    have h1 : 4 ≤ (‖s‖ + 2) ^ 2 := by nlinarith only [norm_nonneg s]
    have h2 : (1 : ℝ) ≤ (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 := by nlinarith only [hd1, hm1_sq]
    nlinarith only [h1, h2]
  have hBpos : 0 < B := by linarith only [hB]
  let N : ℕ := ⌈B⌉₊
  have hBN : B ≤ (N : ℝ) := Nat.le_ceil B
  have hN1 : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith only [hB, hBN])
  have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNP : (0 : ℝ) < (N : ℝ) := by linarith only [hNR]
  have hN2 : (N : ℝ) ≤ 2 * B := by
    have hlt : (N : ℝ) < B + 1 := Nat.ceil_lt_add_one hBpos.le
    linarith only [hlt, hB]
  have hs_half : 1 / 2 < s.re := by linarith only [hs, hε1]
  have hs_quarter : 1 / 4 ≤ s.re - 1 / 2 := by linarith only [hs, hε1]
  rw [gGrossenLFunctionM_cutoff hd hc hnt hN1 hs_half]
  -- Term 1: finite sum bound
  have hterm1 : ‖∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)‖ ≤ Sε * (N : ℝ) ^ (2 * ε) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((gRepCount n : ℝ) * (n : ℝ) ^ (-1 - ε)) * (N : ℝ) ^ (2 * ε) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
          have hnN : (n : ℝ) ≤ N := by exact_mod_cast (Finset.mem_Icc.1 hn).2
          have hn0 : (0 : ℝ) < n := by linarith only [hn1]
          rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn0,
            Complex.neg_re]
          calc ‖gGrossenDirCoeffM χ m n‖ * (n : ℝ) ^ (-s.re)
              ≤ (gRepCount n : ℝ) * (n : ℝ) ^ (-s.re) :=
                mul_le_mul_of_nonneg_right (norm_gGrossenDirCoeffM_le hd χ m n) (Real.rpow_nonneg hn0.le _)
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
            (hsumm.sum_le_tsum _ fun n _ => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
            (Real.rpow_nonneg hNP.le _)
  -- Term 2: boundary term
  have hsqrt_dm : (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have hsq : ((|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ)) ^ 2 ≤ (N : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      have h1 : (1 : ℝ) ≤ (‖s‖ + 2) ^ 2 := by nlinarith only [norm_nonneg s]
      have h2 : (|(m : ℝ)| + 1) ^ 2 * (gnorm d : ℝ) ≤ B := by
        dsimp [B]
        have hnn : 0 ≤ (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 := by positivity
        nlinarith only [h1, hnn]
      exact h2.trans hBN
    exact (Real.le_sqrt (by positivity) hNP.le).2 hsq
  have hterm2 : ‖gGrossenDirSumM χ m N * (N : ℂ) ^ (-s)‖ ≤ 100 * (N : ℝ) ^ (2 * ε) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNP, Complex.neg_re]
    have h1 := norm_gGrossenDirSumM_floor_le hd hc hnt hNP.le
    rw [Nat.floor_natCast] at h1
    calc ‖gGrossenDirSumM χ m N‖ * (N : ℝ) ^ (-s.re)
        ≤ (100 * ((|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ)) * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-s.re) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hNP.le _)
          linarith only [h1]
      _ ≤ (100 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * (N : ℝ) ^ (-s.re) := by
          gcongr
      _ = 100 * (N : ℝ) ^ (1 - s.re) := by
          rw [mul_assoc 100, mul_assoc 100, ← Real.rpow_add hNP, ← Real.rpow_add hNP]
          congr 2; ring
      _ ≤ 100 * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hε]))
            (by norm_num)
  -- Term 3: tail term
  have hterm3 : ‖s * gGrossenTailM χ m N s‖ ≤ 400 * (N : ℝ) ^ (2 * ε) := by
    rw [norm_mul]
    have htl := gGrossenTailM_norm_le hd hc hnt hNP hs_half
    have hs_sqrt : ‖s‖ * ((|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : (‖s‖ * ((|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ))) ^ 2 ≤ (N : ℝ) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        have h1 : ‖s‖ ^ 2 ≤ (‖s‖ + 2) ^ 2 := by nlinarith only [norm_nonneg s]
        have hnn : 0 ≤ (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 := by positivity
        have h2 : ‖s‖ ^ 2 * ((|(m : ℝ)| + 1) ^ 2 * (gnorm d : ℝ)) ≤ B := by
          dsimp [B]; nlinarith only [h1, hnn]
        exact h2.trans hBN
      exact (Real.le_sqrt (by positivity) hNP.le).2 hsq
    have hdiv4 : 1 / (s.re - 1 / 2) ≤ 4 := by
      rw [div_le_iff₀ (by linarith only [hs_quarter])]
      linarith only [hs_quarter]
    calc ‖s‖ * ‖gGrossenTailM χ m N s‖
        ≤ ‖s‖ * (100 * (|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) / (s.re - 1 / 2)) :=
          mul_le_mul_of_nonneg_left htl (norm_nonneg s)
      _ = 100 * (‖s‖ * ((|(m : ℝ)| + 1) * Real.sqrt (gnorm d : ℝ))) *
            (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * (1 / (s.re - 1 / 2)) := by ring
      _ ≤ 100 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * 4 := by
          have hnn1 : 0 ≤ (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) := Real.rpow_nonneg hNP.le _
          have hnn2 : 0 ≤ 1 / (s.re - 1 / 2) := by positivity
          have ha := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs_sqrt (by norm_num : (0 : ℝ) ≤ 100)) hnn1
          exact mul_le_mul ha hdiv4 hnn2 (by positivity)
      _ = 400 * (N : ℝ) ^ (1 - s.re) := by
          rw [show 100 * (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re) * 4 =
            400 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((1 / 2 : ℝ) - s.re)) by ring,
            ← Real.rpow_add hNP]
          congr 2; ring
      _ ≤ 400 * (N : ℝ) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNR (by linarith only [hs, hε]))
            (by norm_num)
  calc ‖(∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)) -
          gGrossenDirSumM χ m N * (N : ℂ) ^ (-s) + s * gGrossenTailM χ m N s‖
      ≤ ‖(∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)) -
          gGrossenDirSumM χ m N * (N : ℂ) ^ (-s)‖ + ‖s * gGrossenTailM χ m N s‖ := norm_add_le _ _
    _ ≤ (‖∑ n ∈ Finset.Icc 1 N, gGrossenDirCoeffM χ m n * (n : ℂ) ^ (-s)‖ +
          ‖gGrossenDirSumM χ m N * (N : ℂ) ^ (-s)‖) + ‖s * gGrossenTailM χ m N s‖ :=
        (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (Sε * (N : ℝ) ^ (2 * ε) + 100 * (N : ℝ) ^ (2 * ε)) + 400 * (N : ℝ) ^ (2 * ε) := by
        linarith only [hterm1, hterm2, hterm3]
    _ = K₀ * (N : ℝ) ^ (2 * ε) := by dsimp [K₀]; ring
    _ ≤ K₀ * (2 * B) ^ (2 * ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hNP.le hN2 (by positivity)) hK₀.le
    _ = K₀ * (2 : ℝ) ^ (2 * ε) * B ^ (2 * ε) := by
        rw [Real.mul_rpow (by norm_num) hBpos.le]; ring

/-- Cauchy derivative small-power bound for `deriv (gGrossenLFunctionM χ m)` near `Re(s) = 1`. -/
theorem deriv_gGrossenLFunctionM_norm_small_power {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ (d : GaussianInt), d ≠ 0 → ∀ (χ : GaussianChar d) (m : ℤ),
      IsCompatibleGrossenChar χ m → (χ ≠ 1 ∨ m ≠ 0) → ∀ s : ℂ, 1 - ε / 2 ≤ s.re →
        ‖deriv (gGrossenLFunctionM χ m) s‖ ≤
          K * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
  obtain ⟨K, hK, hb⟩ := gGrossenLFunctionM_norm_small_power hε hε1
  refine ⟨K * (4 : ℝ) ^ (2 * ε) / (ε / 2), by positivity, fun d hd χ m hc hnt s hs => ?_⟩
  have hε2 : 0 < ε / 2 := by positivity
  have hre : ∀ z : ℂ, dist z s ≤ ε / 2 → 1 - ε ≤ z.re := by
    intro z hz
    have hd' := Complex.re_le_norm (s - z)
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm] at hd'
    linarith only [hd', hz, hs]
  have hdiff : DiffContOnCl ℂ (gGrossenLFunctionM χ m) (Metric.ball s (ε / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hε2.ne']
    intro z hz
    have hzr := hre z (Metric.mem_closedBall.1 hz)
    exact (gGrossenLFunctionM_differentiableAt hd hc hnt (by linarith only [hzr, hε1])).differentiableWithinAt
  have hbnd : ∀ z ∈ Metric.sphere s (ε / 2),
      ‖gGrossenLFunctionM χ m z‖ ≤
        K * (4 : ℝ) ^ (2 * ε) * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
    intro z hz
    have hdist := Metric.mem_sphere.1 hz
    have hzr := hre z hdist.le
    have hnorm : ‖z‖ + 2 ≤ 2 * (‖s‖ + 2) := by
      have : ‖z‖ ≤ dist z s + ‖s‖ := by simpa [dist_eq_norm] using norm_add_le (z - s) s
      rw [hdist] at this
      linarith only [this, hε1, norm_nonneg s]
    have hsq : (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖z‖ + 2) ^ 2 ≤
        4 * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) := by
      have hsq' : (‖z‖ + 2) ^ 2 ≤ 4 * (‖s‖ + 2) ^ 2 := by nlinarith only [hnorm, norm_nonneg z, norm_nonneg s]
      have hdm : 0 ≤ (gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 := by positivity
      nlinarith only [hsq', hdm]
    calc ‖gGrossenLFunctionM χ m z‖
        ≤ K * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖z‖ + 2) ^ 2) ^ (2 * ε) :=
          hb d hd χ m hc hnt z hzr
      _ ≤ K * (4 * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2)) ^ (2 * ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsq (by positivity)) hK.le
      _ = K * (4 : ℝ) ^ (2 * ε) * ((gnorm d : ℝ) * (|(m : ℝ)| + 1) ^ 2 * (‖s‖ + 2) ^ 2) ^ (2 * ε) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
  have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hdiff hbnd
  convert hder using 1
  ring

end

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
