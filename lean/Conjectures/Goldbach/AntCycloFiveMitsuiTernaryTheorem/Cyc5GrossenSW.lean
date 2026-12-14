import Mathlib
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5HeckeL2
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5ContourTools
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SectorSW1
import Conjectures.Goldbach.AntCycloFiveMitsuiTernaryTheorem.Cyc5SWDefs

/-!
# Grossencharakter Siegel-Walfisz from Zero-Free Strip Bounds (`Cyc5GrossenSW`)

Proves `grossen_sw_of_strip : HeckeLogDerivStripProp → GrossenSiegelWalfiszProp` by combining:
1. Series, coefficient, and logarithmic-derivative alignment between `hecke_LFunction`,
   `hecke_LFunction_mul_sub_one`, and `LSeries (hecke_vonMangoldtCoeff q χ m k1 k2)`.
2. Uniform vertical-line tail bounds on `Re s = σ₀ ∈ (1, 2]` deduced directly from
   `HeckeLogDerivStripProp` at `q = 1, T = 2`.
3. Cauchy rectangle contour shifting (`ct_riesz_contour_shift_pole` and
   `ct_riesz_contour_shift_holo`), 2nd-order multiplicative finite-difference unsmoothing
   (`ct_unsmooth_nonneg` and `ct_unsmooth_complex`), and asymptotic balancing
   (`ct_balance_contour_error`).
4. Lifting from `Y = X` to all `1 ≤ Y ≤ X` via trivial ball bounds for small `Y` and
   re-application at `Y` for large `Y`.
-/

namespace Cyc5Mitsui

open Complex Real

/-! ## Section 1: Series, Coefficient, and Logarithmic-Derivative Alignment -/

lemma gsw_LSeries_term_eq (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (s : ℂ) (n : ℕ) :
    LSeries.term (hecke_vonMangoldtCoeff q χ m k1 k2) s n =
      hecke_vonMangoldtCoeff q χ m k1 k2 n * (n : ℂ) ^ (-s) := by
  by_cases hn : n = 0
  · subst hn
    simp [LSeries.term_zero, hecke_vonMangoldtCoeff_zero]
  · rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg]

lemma gsw_LSeries_eq_vonMangoldtSeries (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (s : ℂ) :
    LSeries (hecke_vonMangoldtCoeff q χ m k1 k2) s =
      hecke_vonMangoldtSeries q χ m k1 k2 s := by
  unfold LSeries hecke_vonMangoldtSeries
  exact tsum_congr (gsw_LSeries_term_eq q χ m k1 k2 s)

lemma gsw_LSeriesSummable (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (hecke_vonMangoldtCoeff q χ m k1 k2) s := by
  unfold LSeriesSummable
  have h := hecke_vonMangoldtSeries_summable q χ m k1 k2 hs
  refine h.congr fun n => (gsw_LSeries_term_eq q χ m k1 k2 s n).symm

lemma gsw_neg_logDeriv_LFunction_eq_LSeries (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {s : ℂ} (hs : 1 < s.re) :
    -(deriv (hecke_LFunction q χ m k1 k2) s / hecke_LFunction q χ m k1 k2 s) =
      LSeries (hecke_vonMangoldtCoeff q χ m k1 k2) s := by
  have hev : hecke_LFunction q χ m k1 k2 =ᶠ[nhds s] hecke_LSeries q χ m k1 k2 := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact hecke_LFunction_eq_LSeries q χ m k1 k2 hz
  rw [hev.deriv_eq, hev.eq_of_nhds, hecke_neg_logDeriv_eq_vonMangoldt q χ m k1 k2 hs,
    gsw_LSeries_eq_vonMangoldtSeries]

lemma gsw_neg_logDeriv_mul_sub_one_eq (q : ℕ) [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    -(deriv (hecke_LFunction_mul_sub_one q) s / hecke_LFunction_mul_sub_one q s) =
      LSeries (hecke_vonMangoldtCoeff q 1 0 0 0) s - 1 / (s - 1) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h0
    have h1 : s = 1 := sub_eq_zero.mp h0
    rw [h1, Complex.one_re] at hs
    linarith
  have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev_L : hecke_LFunction q 1 0 0 0 =ᶠ[nhds s] hecke_LSeries q 1 0 0 0 := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact hecke_LFunction_eq_LSeries q 1 0 0 0 hz
  have hev_mul : hecke_LFunction_mul_sub_one q =ᶠ[nhds s]
      fun z : ℂ => (z - 1) * hecke_LSeries q 1 0 0 0 z := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    have hz1 : z ≠ 1 := by
      intro h0
      rw [h0, Complex.one_re] at hz
      linarith
    rw [← hecke_mul_sub_one_LFunction_eq q hz1, hecke_LFunction_eq_LSeries q 1 0 0 0 hz]
  have hd_L : DifferentiableAt ℂ (hecke_LSeries q 1 0 0 0) s :=
    (hecke_LSeries_differentiableOn q 1 0 0 0).differentiableAt (hopen.mem_nhds hs)
  have hd_mul : HasDerivAt (fun z : ℂ => (z - 1) * hecke_LSeries q 1 0 0 0 z)
      (1 * hecke_LSeries q 1 0 0 0 s + (s - 1) * deriv (hecke_LSeries q 1 0 0 0) s) s :=
    ((hasDerivAt_id s).sub_const (1 : ℂ)).mul hd_L.hasDerivAt
  have hL_ne : hecke_LSeries q 1 0 0 0 s ≠ 0 := hecke_LSeries_ne_zero q 1 0 0 0 hs
  rw [hev_mul.deriv_eq, hev_mul.eq_of_nhds, hd_mul.deriv,
    gsw_LSeries_eq_vonMangoldtSeries, ← hecke_neg_logDeriv_eq_vonMangoldt q 1 0 0 0 hs]
  field_simp [hs1, hL_ne]
  ring

open scoped Classical in
lemma gsw_grossen_principal_zero (q : ℕ) [NeZero q] {x : Cyc5} (hx : x ≠ 0) :
    hecke_grossen q 1 0 0 0 x = if IsCoprime x (q : Cyc5) then (1 : ℂ) else 0 := by
  rw [ssw_grossen_eq_fourier q 1 0 0 0 hx, ssw_alphaV_principal_zero, ssw_alpha1_principal_zero]
  simp [hecke_charEval_principal]

lemma gsw_grossen_one_principal_zero {x : Cyc5} (hx : x ≠ 0) :
    hecke_grossen 1 1 0 0 0 x = 1 := by
  rw [gsw_grossen_principal_zero 1 hx]
  simp [isCoprime_one_right]

lemma gsw_coeff_principal_nonneg_and_real (q : ℕ) [NeZero q] (n : ℕ) :
    0 ≤ (hecke_vonMangoldtCoeff q 1 0 0 0 n).re ∧
      hecke_vonMangoldtCoeff q 1 0 0 0 n = ((hecke_vonMangoldtCoeff q 1 0 0 0 n).re : ℂ) := by
  have him : (hecke_vonMangoldtCoeff q 1 0 0 0 n).im = 0 := by
    unfold hecke_vonMangoldtCoeff
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hxp := (mem_hecke_normSlice.mp hx).1
    rw [gsw_grossen_principal_zero q hxp.1]
    split_ifs <;> simp
  have hre : 0 ≤ (hecke_vonMangoldtCoeff q 1 0 0 0 n).re := by
    unfold hecke_vonMangoldtCoeff
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun x hx => ?_
    have hxp := (mem_hecke_normSlice.mp hx).1
    rw [gsw_grossen_principal_zero q hxp.1]
    split_ifs
    · simpa using cLambda_nonneg x
    · simp
  refine ⟨hre, ?_⟩
  apply Complex.ext
  · simp
  · simpa using him

lemma gsw_coeff_one_re_eq (n : ℕ) :
    (hecke_vonMangoldtCoeff 1 1 0 0 0 n).re = ∑ x ∈ hecke_normSlice n, cLambda x := by
  unfold hecke_vonMangoldtCoeff
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hxp := (mem_hecke_normSlice.mp hx).1
  rw [gsw_grossen_one_principal_zero hxp.1, mul_one, Complex.ofReal_re]

lemma gsw_norm_coeff_le_one (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) (n : ℕ) :
    ‖hecke_vonMangoldtCoeff q χ m k1 k2 n‖ ≤ (hecke_vonMangoldtCoeff 1 1 0 0 0 n).re := by
  rw [gsw_coeff_one_re_eq]
  unfold hecke_vonMangoldtCoeff
  calc ‖∑ x ∈ hecke_normSlice n, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x‖
      ≤ ∑ x ∈ hecke_normSlice n, ‖(cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x‖ :=
        norm_sum_le _ _
    _ ≤ ∑ x ∈ hecke_normSlice n, cLambda x := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cLambda_nonneg x)]
        calc cLambda x * ‖hecke_grossen q χ m k1 k2 x‖
            ≤ cLambda x * 1 := mul_le_mul_of_nonneg_left
              (hecke_grossen_norm_le_one q χ m k1 k2 x) (cLambda_nonneg x)
          _ = cLambda x := mul_one _

lemma gsw_sum_coeff_eq_ball (q : ℕ) (χ : hecke_Char q) (m k1 k2 : ℤ) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, hecke_vonMangoldtCoeff q χ m k1 k2 n =
      ∑ x ∈ cPrimaryBall N, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x :=
  (hecke_sum_cPrimaryBall_eq_sum_normSlice N
    (fun x => (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x)).symm

/-! ## Section 2: Uniform Vertical-Line Tail Bound from `HeckeLogDerivStripProp` -/

lemma gsw_norm_vonMangoldtSeries_le_one_re (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ)
    {σ₀ : ℝ} (hσ₀ : 1 < σ₀) (t : ℝ) :
    ‖LSeries (hecke_vonMangoldtCoeff q χ m k1 k2) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ‖LSeries (hecke_vonMangoldtCoeff 1 1 0 0 0) (σ₀ : ℂ)‖ := by
  have hs : 1 < ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re := by simpa using hσ₀
  have hsum_t := (gsw_LSeriesSummable q χ m k1 k2 hs).norm
  have hsum_1 := hecke_vonMangoldtSeries_summable 1 1 0 0 0 (s := (σ₀ : ℂ)) (by simpa using hσ₀)
  have hre_term : ∀ n : ℕ,
      ‖LSeries.term (hecke_vonMangoldtCoeff q χ m k1 k2) ((σ₀ : ℂ) + (t : ℂ) * Complex.I) n‖ ≤
        (hecke_vonMangoldtCoeff 1 1 0 0 0 n * (n : ℂ) ^ (-(σ₀ : ℂ))).re := by
    intro n
    rw [gsw_LSeries_term_eq]
    by_cases hn : n = 0
    · subst hn; simp [hecke_vonMangoldtCoeff_zero]
    · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      have hre_cpow : (n : ℂ) ^ (-(σ₀ : ℂ)) = (((n : ℝ) ^ (-σ₀) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg,
          Complex.ofReal_cpow (Nat.cast_nonneg n)]
      have hre_val : (hecke_vonMangoldtCoeff 1 1 0 0 0 n * (n : ℂ) ^ (-(σ₀ : ℂ))).re =
          (hecke_vonMangoldtCoeff 1 1 0 0 0 n).re * (n : ℝ) ^ (-σ₀) := by
        rw [hre_cpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      rw [hre_val, norm_mul, hecke_norm_natCast_cpow n hn0]
      have hre_s : ((σ₀ : ℂ) + (t : ℂ) * Complex.I).re = σ₀ := by simp
      rw [hre_s]
      exact mul_le_mul_of_nonneg_right (gsw_norm_coeff_le_one q χ m k1 k2 n)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hhas_re := Complex.hasSum_re hsum_1.hasSum
  have hre_tsum : (LSeries (hecke_vonMangoldtCoeff 1 1 0 0 0) (σ₀ : ℂ)).re =
      ∑' n : ℕ, (hecke_vonMangoldtCoeff 1 1 0 0 0 n * (n : ℂ) ^ (-(σ₀ : ℂ))).re := by
    rw [gsw_LSeries_eq_vonMangoldtSeries, hecke_vonMangoldtSeries]
    exact hhas_re.tsum_eq.symm
  have hL_norm : ‖LSeries (hecke_vonMangoldtCoeff q χ m k1 k2) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      ∑' n : ℕ, ‖LSeries.term (hecke_vonMangoldtCoeff q χ m k1 k2)
        ((σ₀ : ℂ) + (t : ℂ) * Complex.I) n‖ := by
    unfold LSeries
    exact norm_tsum_le_tsum_norm hsum_t
  calc ‖LSeries (hecke_vonMangoldtCoeff q χ m k1 k2) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ ∑' n : ℕ, ‖LSeries.term (hecke_vonMangoldtCoeff q χ m k1 k2)
            ((σ₀ : ℂ) + (t : ℂ) * Complex.I) n‖ := hL_norm
    _ ≤ ∑' n : ℕ, (hecke_vonMangoldtCoeff 1 1 0 0 0 n * (n : ℂ) ^ (-(σ₀ : ℂ))).re :=
        hsum_t.tsum_le_tsum hre_term hhas_re.summable
    _ = (LSeries (hecke_vonMangoldtCoeff 1 1 0 0 0) (σ₀ : ℂ)).re := hre_tsum.symm
    _ ≤ |(LSeries (hecke_vonMangoldtCoeff 1 1 0 0 0) (σ₀ : ℂ)).re| := le_abs_self _
    _ ≤ ‖LSeries (hecke_vonMangoldtCoeff 1 1 0 0 0) (σ₀ : ℂ)‖ := Complex.abs_re_le_norm _

/-- Uniform vertical-line upper bound `O(1 / (σ₀ - 1))` for all `LSeries (hecke_vonMangoldtCoeff ...)`
on `1 < σ₀ ≤ 2`, deduced directly from `HeckeLogDerivStripProp` at `q = 1, T = 2`. -/
lemma gsw_vertical_tail_bound (hStrip : HeckeLogDerivStripProp) :
    ∃ C_tail : ℝ, 0 < C_tail ∧
      ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) {σ₀ : ℝ} (t : ℝ),
        1 < σ₀ → σ₀ ≤ 2 →
        ‖LSeries (hecke_vonMangoldtCoeff q χ m k1 k2) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C_tail / (σ₀ - 1) := by
  obtain ⟨c_eta, C_B, hc_eta, hCB, D, hS⟩ := hStrip 1 zero_lt_one
  have h1 := hS 1 1 0 0 0 2 le_rfl
  dsimp only at h1
  simp only [true_and, ↓reduceIte] at h1
  set Q1 : ℝ := max 4 ((1 : ℝ) * (1 + |(0 : ℝ)| + |(0 : ℝ)| + |(0 : ℝ)| + 2))
  set B1 : ℝ := C_B * (1 : ℝ) ^ (1 : ℝ) * (Real.log Q1) ^ D
  have hB1_nn : 0 ≤ B1 := by
    have hQ1 : 1 ≤ Q1 := le_trans (by norm_num) (le_max_left _ _)
    exact mul_nonneg (mul_nonneg hCB.le (by norm_num)) (pow_nonneg (Real.log_nonneg hQ1) D)
  refine ⟨B1 + 1, by linarith, fun q _ χ m k1 k2 σ₀ t hσ1 hσ2 => ?_⟩
  have hη_nn : 0 ≤ min (1 / 16 : ℝ) (c_eta / ((1 : ℝ) ^ (1 : ℝ) *
      (Real.log (max 4 ((1 : ℝ) * (1 + |(0 : ℝ)| + |(0 : ℝ)| + |(0 : ℝ)| + 2)))) ^ 2)) :=
    le_min (by norm_num) (div_nonneg hc_eta.le (mul_nonneg (by positivity) (sq_nonneg _)))
  have hbd_G_raw := h1.2 (σ₀ : ℂ)
    (by simp only [Complex.ofReal_re, Nat.cast_one, Int.cast_zero]; linarith)
    (by simp [hσ2]) (by simp)
  rw [gsw_neg_logDeriv_mul_sub_one_eq 1 (by simpa using hσ1)] at hbd_G_raw
  have hbd_G : ‖LSeries (hecke_vonMangoldtCoeff 1 1 0 0 0) (σ₀ : ℂ) - 1 / ((σ₀ : ℂ) - 1)‖ ≤ B1 := by
    simpa [B1, Q1] using hbd_G_raw
  have hinv_norm : ‖(1 : ℂ) / ((σ₀ : ℂ) - 1)‖ = 1 / (σ₀ - 1) := by
    rw [norm_div, norm_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hL1_le : ‖LSeries (hecke_vonMangoldtCoeff 1 1 0 0 0) (σ₀ : ℂ)‖ ≤ (B1 + 1) / (σ₀ - 1) := by
    have htri : ‖LSeries (hecke_vonMangoldtCoeff 1 1 0 0 0) (σ₀ : ℂ)‖ ≤
        ‖LSeries (hecke_vonMangoldtCoeff 1 1 0 0 0) (σ₀ : ℂ) - 1 / ((σ₀ : ℂ) - 1)‖ +
        ‖(1 : ℂ) / ((σ₀ : ℂ) - 1)‖ := by
      have h := norm_add_le
        (LSeries (hecke_vonMangoldtCoeff 1 1 0 0 0) (σ₀ : ℂ) - 1 / ((σ₀ : ℂ) - 1))
        ((1 : ℂ) / ((σ₀ : ℂ) - 1))
      rwa [sub_add_cancel] at h
    have hB1_div : B1 ≤ B1 / (σ₀ - 1) := by
      rw [le_div_iff₀ (by linarith : 0 < σ₀ - 1)]
      nlinarith
    have hsum_div : B1 / (σ₀ - 1) + 1 / (σ₀ - 1) = (B1 + 1) / (σ₀ - 1) := by ring
    linarith
  exact (gsw_norm_vonMangoldtSeries_le_one_re q χ m k1 k2 hσ1 t).trans hL1_le

lemma gsw_vertical_tail_pole_bound {C_tail : ℝ}
    (htail : ∀ (q : ℕ) [NeZero q] (χ : hecke_Char q) (m k1 k2 : ℤ) {σ₀ : ℝ} (t : ℝ),
      1 < σ₀ → σ₀ ≤ 2 →
      ‖LSeries (hecke_vonMangoldtCoeff q χ m k1 k2) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C_tail / (σ₀ - 1))
    (q : ℕ) [NeZero q] {σ₀ : ℝ} (hσ1 : 1 < σ₀) (hσ2 : σ₀ ≤ 2) {t : ℝ} (ht : 2 ≤ |t|) :
    ‖LSeries (hecke_vonMangoldtCoeff q 1 0 0 0) ((σ₀ : ℂ) + (t : ℂ) * Complex.I) -
      1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤ (C_tail + 1) / (σ₀ - 1) := by
  have h1 := htail q 1 0 0 0 t hσ1 hσ2
  have h2 : ‖(1 : ℂ) / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤ 1 := by
    rw [norm_div, norm_one]
    have him : |t| ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by
      calc |t| = |(((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1).im| := by simp
        _ ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1‖ := Complex.abs_im_le_norm _
    have hge1 : 1 ≤ ‖((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1‖ := by linarith
    exact (div_le_one (by linarith)).mpr hge1
  have h3 : (1 : ℝ) ≤ 1 / (σ₀ - 1) := (one_le_div (by linarith : 0 < σ₀ - 1)).mpr (by linarith)
  calc ‖LSeries (hecke_vonMangoldtCoeff q 1 0 0 0) ((σ₀ : ℂ) + (t : ℂ) * Complex.I) -
          1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖
      ≤ ‖LSeries (hecke_vonMangoldtCoeff q 1 0 0 0) ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ +
          ‖(1 : ℂ) / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ := norm_sub_le _ _
    _ ≤ C_tail / (σ₀ - 1) + 1 := add_le_add h1 h2
    _ ≤ C_tail / (σ₀ - 1) + 1 / (σ₀ - 1) := by linarith
    _ = (C_tail + 1) / (σ₀ - 1) := by ring

/-! ## Section 3: Explicit Strip Parameter Bounds -/

lemma gsw_log_le_rpow_div {δ : ℝ} (hδ : 0 < δ) {u : ℝ} (hu : 1 ≤ u) :
    Real.log u ≤ u ^ δ / δ := by
  have hu0 : 0 < u := by linarith
  have h1 : Real.log (u ^ δ) ≤ u ^ δ - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 δ)
  rw [Real.log_rpow hu0] at h1
  exact (le_div_iff₀' hδ).mpr (by linarith)

/-- Given `A, B, D, c_eta, C_B, C_tail`, verify that for `L = log X` above an explicit threshold,
the strip width `eta ≥ c / L^(1/2)` and the strip & tail bounds are both `≤ L^(D + 2) / 4`. -/
lemma gsw_strip_params {A B D : ℕ} {c_eta C_B C_tail L : ℝ}
    (hc_eta : 0 < c_eta) (hCB : 0 < C_B) (_hCtail : 0 < C_tail)
    (hL : max (max 100 ((16 * (2 * B + 2 * A + (D + 2) + 12 : ℝ)) ^ 16))
      (max (4 * C_B) (4 * (C_tail + 1))) ≤ L)
    {q : ℕ} (hq1 : 1 ≤ q) (hqB : (q : ℝ) ≤ L ^ B)
    {m k1 k2 : ℤ} (hmB : |(m : ℝ)| ≤ L ^ B) (hk1B : |(k1 : ℝ)| ≤ L ^ B)
    (hk2B : |(k2 : ℝ)| ≤ L ^ B) :
    let ε : ℝ := 1 / (4 * (B : ℝ) + 4)
    let D' : ℕ := D + 2
    let T : ℝ := L ^ (2 * A + D' + 10)
    let Q : ℝ := max 4 ((q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T))
    let eta : ℝ := min (1 / 16 : ℝ) (c_eta / ((q : ℝ) ^ ε * (Real.log Q) ^ 2))
    let c : ℝ := min (1 / 16 : ℝ) c_eta
    2 ≤ T ∧
    1 - eta ≤ 1 - c / L ^ (1 / 2 : ℝ) ∧
    3 / 4 ≤ 1 - c / L ^ (1 / 2 : ℝ) ∧
    C_B * (q : ℝ) ^ ε * (Real.log Q) ^ D ≤ L ^ D' / 4 ∧
    (C_tail + 1) * L ≤ L ^ D' / 4 := by
  intro ε D' T Q eta c
  set M : ℕ := 2 * B + 2 * A + D' + 12
  have hL100 : (100 : ℝ) ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLM16 : (16 * (M : ℝ)) ^ 16 ≤ L := by
    have h := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
    have hMeq : (M : ℝ) = (2 * B + 2 * A + (D + 2) + 12 : ℝ) := by
      dsimp [M, D']; push_cast; ring
    rwa [hMeq]
  have hLCB : 4 * C_B ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLCt : 4 * (C_tail + 1) ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hT2 : 2 ≤ T := by
    dsimp [T]
    calc (2 : ℝ) ≤ L ^ 1 := by simpa using (by linarith : (2 : ℝ) ≤ L)
      _ ≤ L ^ (2 * A + D' + 10) := pow_le_pow_right₀ hL1 (by omega)
  -- Bound Q ≤ L ^ M
  have hQ_le : Q ≤ L ^ M := by
    have h4 : (4 : ℝ) ≤ L ^ M := by
      calc (4 : ℝ) ≤ L ^ 1 := by simpa using (by linarith : (4 : ℝ) ≤ L)
        _ ≤ L ^ M := pow_le_pow_right₀ hL1 (by omega)
    have h1 : (1 : ℝ) ≤ L ^ B := one_le_pow₀ hL1
    have hLB_le : L ^ B ≤ L ^ (B + 2 * A + D' + 10) := pow_le_pow_right₀ hL1 (by omega)
    have hT_le : T ≤ L ^ (B + 2 * A + D' + 10) := pow_le_pow_right₀ hL1 (by omega)
    have hsum_le : 1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T ≤
        L ^ (B + 2 * A + D' + 12) := by
      have h5 : (5 : ℝ) ≤ L ^ 2 := by nlinarith
      calc 1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T
          ≤ 5 * L ^ (B + 2 * A + D' + 10) := by linarith
        _ ≤ L ^ 2 * L ^ (B + 2 * A + D' + 10) :=
            mul_le_mul_of_nonneg_right h5 (pow_nonneg hL0.le _)
        _ = L ^ (B + 2 * A + D' + 12) := by rw [← pow_add]; congr 1; omega
    have hq_prod : (q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T) ≤ L ^ M := by
      calc (q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T)
          ≤ L ^ B * L ^ (B + 2 * A + D' + 12) :=
            mul_le_mul hqB hsum_le (by positivity) (pow_nonneg hL0.le _)
        _ = L ^ M := by rw [← pow_add]; congr 1; omega
    exact max_le h4 hq_prod
  -- Bound log Q ≤ L ^ (1 / 8)
  have hQ_pos : 0 < Q := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_left _ _)
  have hQ_ge4 : 4 ≤ Q := le_max_left _ _
  have hlogQ_pos : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlogQ_le : Real.log Q ≤ L ^ (1 / 8 : ℝ) := by
    have h1 : Real.log Q ≤ (M : ℝ) * Real.log L := by
      calc Real.log Q ≤ Real.log (L ^ M) := Real.log_le_log hQ_pos hQ_le
        _ = (M : ℝ) * Real.log L := Real.log_pow L M
    have h2 : Real.log L ≤ 16 * L ^ (1 / 16 : ℝ) := by
      have h := gsw_log_le_rpow_div (δ := (1 / 16 : ℝ)) (by norm_num) hL1
      linarith [show L ^ (1 / 16 : ℝ) / (1 / 16 : ℝ) = 16 * L ^ (1 / 16 : ℝ) by ring]
    have h3 : 16 * (M : ℝ) ≤ L ^ (1 / 16 : ℝ) := by
      have hpow : (16 * (M : ℝ)) ^ (16 : ℝ) ≤ L := by
        simpa [Real.rpow_natCast] using hLM16
      have hMnn : 0 ≤ 16 * (M : ℝ) := by positivity
      calc 16 * (M : ℝ) = ((16 * (M : ℝ)) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) := by
            rw [← Real.rpow_mul hMnn]; norm_num
        _ ≤ L ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    calc Real.log Q ≤ (M : ℝ) * Real.log L := h1
      _ ≤ (M : ℝ) * (16 * L ^ (1 / 16 : ℝ)) := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg M)
      _ = (16 * (M : ℝ)) * L ^ (1 / 16 : ℝ) := by ring
      _ ≤ L ^ (1 / 16 : ℝ) * L ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hL0.le _)
      _ = L ^ (1 / 8 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
  -- Bound q ^ ε ≤ L ^ (1 / 4)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hq_eps_le : (q : ℝ) ^ ε ≤ L ^ (1 / 4 : ℝ) := by
    have hBε : (B : ℝ) * ε ≤ 1 / 4 := by
      dsimp [ε]
      rw [show (B : ℝ) * (1 / (4 * (B : ℝ) + 4)) = (B : ℝ) / (4 * (B : ℝ) + 4) by ring,
        div_le_iff₀ (by positivity)]
      linarith
    calc (q : ℝ) ^ ε ≤ (L ^ B) ^ ε := Real.rpow_le_rpow (Nat.cast_nonneg q) hqB hε_pos.le
      _ = L ^ ((B : ℝ) * ε) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      _ ≤ L ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hBε
  -- Bound q ^ ε * (log Q)^2 ≤ L ^ (1 / 2)
  have hden_le : (q : ℝ) ^ ε * (Real.log Q) ^ 2 ≤ L ^ (1 / 2 : ℝ) := by
    have hlog2 : (Real.log Q) ^ 2 ≤ L ^ (1 / 4 : ℝ) := by
      calc (Real.log Q) ^ 2 ≤ (L ^ (1 / 8 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hlogQ_pos.le hlogQ_le 2
        _ = L ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast (L ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul hL0.le]; norm_num
    calc (q : ℝ) ^ ε * (Real.log Q) ^ 2
        ≤ L ^ (1 / 4 : ℝ) * L ^ (1 / 4 : ℝ) :=
          mul_le_mul hq_eps_le hlog2 (sq_nonneg _) (Real.rpow_nonneg hL0.le _)
      _ = L ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hL0]; norm_num
  have hL12_ge1 : (1 : ℝ) ≤ L ^ (1 / 2 : ℝ) := Real.one_le_rpow hL1 (by norm_num)
  have hL12_pos : 0 < L ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hL0 _
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hden_pos : 0 < (q : ℝ) ^ ε * (Real.log Q) ^ 2 :=
    mul_pos (Real.rpow_pos_of_pos hq0 ε) (sq_pos_of_pos hlogQ_pos)
  have heta_ge : c / L ^ (1 / 2 : ℝ) ≤ eta := by
    dsimp [eta, c]
    refine le_min ?_ ?_
    · calc min (1 / 16 : ℝ) c_eta / L ^ (1 / 2 : ℝ)
          ≤ (1 / 16 : ℝ) / L ^ (1 / 2 : ℝ) := div_le_div_of_nonneg_right (min_le_left _ _) hL12_pos.le
        _ ≤ 1 / 16 := div_le_self (by norm_num) hL12_ge1
    · calc min (1 / 16 : ℝ) c_eta / L ^ (1 / 2 : ℝ)
          ≤ c_eta / L ^ (1 / 2 : ℝ) := div_le_div_of_nonneg_right (min_le_right _ _) hL12_pos.le
        _ ≤ c_eta / ((q : ℝ) ^ ε * (Real.log Q) ^ 2) :=
            div_le_div_of_nonneg_left hc_eta.le hden_pos hden_le
  have hσ1_ge : 3 / 4 ≤ 1 - c / L ^ (1 / 2 : ℝ) := by
    have hc16 : c ≤ 1 / 16 := min_le_left _ _
    have hdiv : c / L ^ (1 / 2 : ℝ) ≤ 1 / 16 := by
      calc c / L ^ (1 / 2 : ℝ) ≤ (1 / 16 : ℝ) / L ^ (1 / 2 : ℝ) :=
            div_le_div_of_nonneg_right hc16 hL12_pos.le
        _ ≤ 1 / 16 := div_le_self (by norm_num) hL12_ge1
    linarith
  -- Bound C_B * q^ε * (log Q)^D ≤ L^D' / 4
  have hBF_le : C_B * (q : ℝ) ^ ε * (Real.log Q) ^ D ≤ L ^ D' / 4 := by
    have hq_le_L : (q : ℝ) ^ ε ≤ L :=
      hq_eps_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 4 : ℝ) ≤ 1))
    have hlog_le_L : Real.log Q ≤ L :=
      hlogQ_le.trans (by simpa using Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (1 / 8 : ℝ) ≤ 1))
    have hlogD : (Real.log Q) ^ D ≤ L ^ D := pow_le_pow_left₀ hlogQ_pos.le hlog_le_L D
    calc C_B * (q : ℝ) ^ ε * (Real.log Q) ^ D
        ≤ C_B * L * L ^ D :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_le_L hCB.le) hlogD
            (pow_nonneg hlogQ_pos.le D) (mul_nonneg hCB.le hL0.le)
      _ = (4 * C_B) * L ^ (D + 1) / 4 := by rw [pow_succ]; ring
      _ ≤ L * L ^ (D + 1) / 4 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLCB (pow_nonneg hL0.le _)) (by norm_num)
      _ = L ^ D' / 4 := by dsimp [D']; rw [pow_succ]; ring
  -- Bound (C_tail + 1) * L ≤ L^D' / 4
  have hB0_le : (C_tail + 1) * L ≤ L ^ D' / 4 := by
    have hL2_le : L ^ 2 ≤ L ^ D' := pow_le_pow_right₀ hL1 (by omega)
    calc (C_tail + 1) * L = (4 * (C_tail + 1)) * L / 4 := by ring
      _ ≤ L * L / 4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hLCt hL0.le) (by norm_num)
      _ = L ^ 2 / 4 := by ring
      _ ≤ L ^ D' / 4 := div_le_div_of_nonneg_right hL2_le (by norm_num)
  exact ⟨hT2, by linarith, hσ1_ge, hBF_le, hB0_le⟩

/-! ## Section 4: Contour Bound at Shifted Points `Y = X * exp(k * h)` -/

lemma gsw_shift_contour_le {X h σ₁ σ₀ T L : ℝ} {D' : ℕ} {k : ℤ}
    (hX : 4 ≤ X) (hh0 : 0 < h) (hh1 : h ≤ 1 / 4) (hk1 : -2 ≤ k) (hk2 : k ≤ 2)
    (hσ₁0 : 0 < σ₁) (hσ₁1 : σ₁ ≤ 1) (hσ₀0 : 0 < σ₀) (hσ₀2 : σ₀ ≤ 2)
    (hL0 : 0 < L) (hT0 : 0 < T) :
    let Y : ℝ := X * Real.exp ((k : ℝ) * h)
    2 ≤ Y ∧
    4 * (L ^ D' / 4) * Y ^ σ₁ + 4 * (L ^ D' / 4 + L ^ D' / 4) * Y ^ σ₀ / T ^ 2 ≤
      4 * L ^ D' * X ^ σ₁ + 4 * (2 * L ^ D') * X ^ σ₀ / T ^ 2 := by
  intro Y
  have hXpos : 0 < X := by linarith
  have hkh_lo : -(1 / 2 : ℝ) ≤ (k : ℝ) * h := by
    have hk' : (-2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  have hkh_hi : (k : ℝ) * h ≤ 1 / 2 := by
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
    nlinarith
  have hexp_ge : 1 / 2 ≤ Real.exp ((k : ℝ) * h) := by
    calc (1 / 2 : ℝ) = 1 + (-(1 / 2 : ℝ)) := by norm_num
      _ ≤ Real.exp (-(1 / 2 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      _ ≤ Real.exp ((k : ℝ) * h) := Real.exp_le_exp.mpr hkh_lo
  have hexp_le : Real.exp ((k : ℝ) * h) ≤ 2 := by
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
      rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
    have h12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    exact (Real.exp_le_exp.mpr hkh_hi).trans h12
  have hY2 : 2 ≤ Y := by dsimp [Y]; nlinarith
  have hY_le : Y ≤ 2 * X := by dsimp [Y]; nlinarith
  have hYσ₁ : Y ^ σ₁ ≤ 2 * X ^ σ₁ := by
    calc Y ^ σ₁ ≤ (2 * X) ^ σ₁ := Real.rpow_le_rpow (by linarith) hY_le hσ₁0.le
      _ = 2 ^ σ₁ * X ^ σ₁ := Real.mul_rpow (by norm_num) hXpos.le
      _ ≤ 2 ^ (1 : ℝ) * X ^ σ₁ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₁1)
            (Real.rpow_nonneg hXpos.le _)
      _ = 2 * X ^ σ₁ := by rw [Real.rpow_one]
  have hYσ₀ : Y ^ σ₀ ≤ 4 * X ^ σ₀ := by
    calc Y ^ σ₀ ≤ (2 * X) ^ σ₀ := Real.rpow_le_rpow (by linarith) hY_le hσ₀0.le
      _ = 2 ^ σ₀ * X ^ σ₀ := Real.mul_rpow (by norm_num) hXpos.le
      _ ≤ 2 ^ (2 : ℝ) * X ^ σ₀ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ₀2)
            (Real.rpow_nonneg hXpos.le _)
      _ = 4 * X ^ σ₀ := by norm_num
  refine ⟨hY2, ?_⟩
  have ht1 : 4 * (L ^ D' / 4) * Y ^ σ₁ ≤ 4 * L ^ D' * X ^ σ₁ := by
    have h := mul_le_mul_of_nonneg_left hYσ₁ (pow_nonneg hL0.le D')
    have hnn : 0 ≤ L ^ D' * X ^ σ₁ := by positivity
    linarith [show 4 * (L ^ D' / 4) * Y ^ σ₁ = L ^ D' * Y ^ σ₁ by ring]
  have ht2 : 4 * (L ^ D' / 4 + L ^ D' / 4) * Y ^ σ₀ / T ^ 2 ≤
      4 * (2 * L ^ D') * X ^ σ₀ / T ^ 2 := by
    rw [show 4 * (L ^ D' / 4 + L ^ D' / 4) * Y ^ σ₀ / T ^ 2 =
        (2 * L ^ D' / T ^ 2) * Y ^ σ₀ by ring,
      show 4 * (2 * L ^ D') * X ^ σ₀ / T ^ 2 = (2 * L ^ D' / T ^ 2) * (4 * X ^ σ₀) by ring]
    exact mul_le_mul_of_nonneg_left hYσ₀ (by positivity)
  linarith

/-! ## Section 5: Evaluation at `Y = X` (Principal and Non-Principal Cases) -/

/-- Principal Grossencharakter Siegel-Walfisz at `Y = X` (`χ = 1, m = k1 = k2 = 0`). -/
lemma gsw_principal_at_X (hStrip : HeckeLogDerivStripProp) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, 10 ^ 6 ≤ X0 ∧
      ∀ (X : ℝ), X0 ≤ X →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ B →
          ‖(∑ x ∈ cPrimaryBall ⌊X⌋₊, (cLambda x : ℂ) * hecke_grossen q 1 0 0 0 x) - (X : ℂ)‖ ≤
            C * X / (Real.log X) ^ A := by
  set ε : ℝ := 1 / (4 * (B : ℝ) + 4)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨c_eta, C_B, hc_eta, hCB, D, hS⟩ := hStrip ε hε
  obtain ⟨C_tail, hCtail, htail⟩ := gsw_vertical_tail_bound hStrip
  set D' : ℕ := D + 2
  set c : ℝ := min (1 / 16 : ℝ) c_eta
  have hc_pos : 0 < c := lt_min (by norm_num) hc_eta
  obtain ⟨C_bal, hCbal, hbal⟩ := ct_balance_contour_error A D'
    (α := (1 / 2 : ℝ)) (c := c) (by norm_num) (by norm_num) hc_pos
  set L0 : ℝ := max (max 100 ((16 * (2 * B + 2 * A + (D + 2) + 12 : ℝ)) ^ 16))
    (max (4 * C_B) (4 * (C_tail + 1)))
  set X0 : ℝ := max (10 ^ 6) (Real.exp L0)
  refine ⟨C_bal, hCbal, X0, le_max_left _ _, ?_⟩
  intro X hX q hq hqB
  have : NeZero q := ⟨by omega⟩
  have hX106 : (10 ^ 6 : ℝ) ≤ X := le_trans (le_max_left _ _) hX
  have hXexp : Real.exp L0 ≤ X := le_trans (le_max_right _ _) hX
  have hX4 : 4 ≤ X := by linarith
  have hL0_le : L0 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos L0) hXexp
    rwa [Real.log_exp] at h
  set L : ℝ := Real.log X
  have hL100 : 100 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL0_le
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hp := gsw_strip_params (A := A) (B := B) (D := D) hc_eta hCB hCtail hL0_le hq hqB
    (m := 0) (k1 := 0) (k2 := 0) (by simp; positivity) (by simp; positivity) (by simp; positivity)
  set T : ℝ := L ^ (2 * A + D' + 10)
  set h : ℝ := 1 / (4 * L ^ (A + 1))
  set σ₀ : ℝ := 1 + 1 / L
  set σ₁ : ℝ := 1 - c / L ^ (1 / 2 : ℝ)
  set E_a : ℝ := 4 * L ^ D' * X ^ σ₁ + 4 * (2 * L ^ D') * X ^ σ₀ / T ^ 2
  have hT2 : 2 ≤ T := hp.1
  have hσ₁_ge : 3 / 4 ≤ σ₁ := hp.2.2.1
  have hσ₁_le1 : σ₁ ≤ 1 := by
    dsimp [σ₁]; linarith [div_pos hc_pos (Real.rpow_pos_of_pos hLpos (1 / 2 : ℝ))]
  have hσ₀_gt1 : 1 < σ₀ := by dsimp [σ₀]; linarith [one_div_pos.mpr hLpos]
  have hσ₀_le2 : σ₀ ≤ 2 := by
    dsimp [σ₀]; linarith [(div_le_one hLpos).mpr hL1]
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh1 : h ≤ 1 / 4 := by
    dsimp [h]
    have hpow : (1 : ℝ) ≤ L ^ (A + 1) := one_le_pow₀ hL1
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  -- Extract holomorphic G on [σ₁, σ₀] × [-T, T] from hStrip
  have hS_q := hS q 1 0 0 0 T hT2
  dsimp only at hS_q
  simp only [true_and, ↓reduceIte] at hS_q
  let G : ℂ → ℂ := fun s => -(deriv (hecke_LFunction_mul_sub_one q) s /
    hecke_LFunction_mul_sub_one q s)
  let F : ℂ → ℂ := fun s => G s + 1 / (s - 1)
  have hF_sub : (fun s : ℂ => F s - 1 / (s - 1)) = G := by
    ext s; dsimp [F]; ring
  have hrect_sub : {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₀ ∧ |s.im| ≤ T} ⊆
      {s : ℂ | 1 - min (1 / 16 : ℝ) (c_eta / ((q : ℝ) ^ ε *
        (Real.log (max 4 ((q : ℝ) * (1 + |(0 : ℝ)| + |(0 : ℝ)| + |(0 : ℝ)| + T)))) ^ 2)) ≤ s.re ∧
        s.re ≤ 2 ∧ |s.im| ≤ T} := by
    intro s hs
    exact ⟨le_trans hp.2.1 hs.1, le_trans hs.2.1 hσ₀_le2, hs.2.2⟩
  have hG_diff : DifferentiableOn ℂ (fun s : ℂ => F s - 1 / (s - 1))
      {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₀ ∧ |s.im| ≤ T} := by
    rw [hF_sub]
    exact hS_q.1.mono hrect_sub
  have hG_bd : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₀ → |s.im| ≤ T →
      ‖F s - 1 / (s - 1)‖ ≤ L ^ D' / 4 := by
    intro s hs1 hs2 hs3
    have hmem := hrect_sub ⟨hs1, hs2, hs3⟩
    have hbd := hS_q.2 s hmem.1 hmem.2.1 hmem.2.2
    have hsub : F s - 1 / (s - 1) = G s := by dsimp [F]; ring
    rw [hsub]
    exact hbd.trans hp.2.2.2.1
  have hF_eq : ∀ t : ℝ, F ((σ₀ : ℂ) + (t : ℂ) * Complex.I) =
      LSeries (hecke_vonMangoldtCoeff q 1 0 0 0) ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    dsimp [F, G]
    rw [gsw_neg_logDeriv_mul_sub_one_eq q (by simp [hσ₀_gt1])]
    ring
  have hB0 : ∀ t : ℝ, T ≤ |t| →
      ‖F ((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1 / (((σ₀ : ℂ) + (t : ℂ) * Complex.I) - 1)‖ ≤
        L ^ D' / 4 := by
    intro t ht
    rw [hF_eq t]
    have hb := gsw_vertical_tail_pole_bound htail q hσ₀_gt1 hσ₀_le2 (le_trans hT2 ht)
    have hinv : (C_tail + 1) / (σ₀ - 1) = (C_tail + 1) * L := by
      dsimp [σ₀]; field_simp [hLpos.ne']; ring
    rw [hinv] at hb
    exact hb.trans hp.2.2.2.2
  have habs := gsw_LSeriesSummable q 1 0 0 0 (s := (σ₀ : ℂ)) (by simpa using hσ₀_gt1)
  -- Apply ct_riesz_contour_shift_pole at all 5 shift points Y = X * exp(k * h)
  let b : ℕ → ℝ := fun n => (hecke_vonMangoldtCoeff q 1 0 0 0 n).re
  have hb_eq : (fun n => (b n : ℂ)) = hecke_vonMangoldtCoeff q 1 0 0 0 := by
    ext n; exact (gsw_coeff_principal_nonneg_and_real q n).2.symm
  have happrox : ∀ k : ℤ, -2 ≤ k → k ≤ 2 →
      let Y : ℝ := X * Real.exp ((k : ℝ) * h)
      ‖sm_logRieszSum (fun n => (b n : ℂ)) Y -
        ((Y - 1 - Real.log Y - (Real.log Y) ^ 2 / 2 : ℝ) : ℂ)‖ ≤ E_a := by
    intro k hk1 hk2 Y
    rw [hb_eq]
    have hsh := gsw_shift_contour_le (D' := D') (T := T) hX4 hh0 hh1 hk1 hk2
      (by linarith) hσ₁_le1 (by linarith) hσ₀_le2 hLpos (by linarith)
    have hcs := ct_riesz_contour_shift_pole (a := hecke_vonMangoldtCoeff q 1 0 0 0) (F := F)
      hsh.1 hσ₁_ge hσ₀_gt1 hσ₀_le2 hT2 (by linarith) (by positivity) (by positivity)
      habs hF_eq hG_diff hG_bd hB0
    exact hcs.trans hsh.2
  have hunsm := ct_unsmooth_nonneg (b := b)
    (fun n => (gsw_coeff_principal_nonneg_and_real q n).1)
    hX4 hh0 hh1 (by positivity) happrox
  have hbalX := hbal X hX4
  have hre_ball : (∑ x ∈ cPrimaryBall ⌊X⌋₊, (cLambda x : ℂ) * hecke_grossen q 1 0 0 0 x) =
      ((∑ n ∈ Finset.Icc 1 ⌊X⌋₊, b n : ℝ) : ℂ) := by
    rw [← gsw_sum_coeff_eq_ball, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => (gsw_coeff_principal_nonneg_and_real q n).2
  rw [hre_ball, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hunsm.trans hbalX

/-- Non-principal Grossencharakter Siegel-Walfisz at `Y = X`. -/
lemma gsw_nonprincipal_at_X (hStrip : HeckeLogDerivStripProp) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, 10 ^ 6 ≤ X0 ∧
      ∀ (X : ℝ), X0 ≤ X →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ B →
          ∀ (χ : hecke_Char q) (m k1 k2 : ℤ),
            ¬(χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0) →
            |(m : ℝ)| ≤ (Real.log X) ^ B →
            |(k1 : ℝ)| ≤ (Real.log X) ^ B →
            |(k2 : ℝ)| ≤ (Real.log X) ^ B →
            ‖∑ x ∈ cPrimaryBall ⌊X⌋₊, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x‖ ≤
              C * X / (Real.log X) ^ A := by
  set ε : ℝ := 1 / (4 * (B : ℝ) + 4)
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨c_eta, C_B, hc_eta, hCB, D, hS⟩ := hStrip ε hε
  obtain ⟨C_tail, hCtail, htail⟩ := gsw_vertical_tail_bound hStrip
  obtain ⟨C_1, hC1, X0_1, _, hP1⟩ := gsw_principal_at_X hStrip A 0
  set D' : ℕ := D + 2
  set c : ℝ := min (1 / 16 : ℝ) c_eta
  have hc_pos : 0 < c := lt_min (by norm_num) hc_eta
  obtain ⟨C_bal, hCbal, hbal⟩ := ct_balance_contour_error A D'
    (α := (1 / 2 : ℝ)) (c := c) (by norm_num) (by norm_num) hc_pos
  set L0 : ℝ := max (max 100 ((16 * (2 * B + 2 * A + (D + 2) + 12 : ℝ)) ^ 16))
    (max (4 * C_B) (4 * (C_tail + 1)))
  set X0 : ℝ := max (max (10 ^ 6) (Real.exp L0)) X0_1
  refine ⟨2 * C_bal + 4 * C_1, by positivity, X0,
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro X hX q hq hqB χ m k1 k2 hne hmB hk1B hk2B
  have : NeZero q := ⟨by omega⟩
  have hX106 : (10 ^ 6 : ℝ) ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXexp : Real.exp L0 ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hX1 : X0_1 ≤ X := le_trans (le_max_right _ _) hX
  have hX4 : 4 ≤ X := by linarith
  have hL0_le : L0 ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos L0) hXexp
    rwa [Real.log_exp] at h
  set L : ℝ := Real.log X
  have hL100 : 100 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL0_le
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hp := gsw_strip_params (A := A) (B := B) (D := D) hc_eta hCB hCtail hL0_le hq hqB
    hmB hk1B hk2B
  set T : ℝ := L ^ (2 * A + D' + 10)
  set h : ℝ := 1 / (4 * L ^ (A + 1))
  set σ₀ : ℝ := 1 + 1 / L
  set σ₁ : ℝ := 1 - c / L ^ (1 / 2 : ℝ)
  set E_a : ℝ := 4 * L ^ D' * X ^ σ₁ + 4 * (2 * L ^ D') * X ^ σ₀ / T ^ 2
  have hT2 : 2 ≤ T := hp.1
  have hσ₁_ge : 3 / 4 ≤ σ₁ := hp.2.2.1
  have hσ₁_le1 : σ₁ ≤ 1 := by
    dsimp [σ₁]; linarith [div_pos hc_pos (Real.rpow_pos_of_pos hLpos (1 / 2 : ℝ))]
  have hσ₀_gt1 : 1 < σ₀ := by dsimp [σ₀]; linarith [one_div_pos.mpr hLpos]
  have hσ₀_le2 : σ₀ ≤ 2 := by
    dsimp [σ₀]; linarith [(div_le_one hLpos).mpr hL1]
  have hh0 : 0 < h := by dsimp [h]; positivity
  have hh1 : h ≤ 1 / 4 := by
    dsimp [h]
    have hpow : (1 : ℝ) ≤ L ^ (A + 1) := one_le_pow₀ hL1
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  -- Extract holomorphic F on [σ₁, σ₀] × [-T, T] from hStrip
  have hS_q := hS q χ m k1 k2 T hT2
  dsimp only at hS_q
  simp only [hne, ↓reduceIte] at hS_q
  let F : ℂ → ℂ := fun s => -(deriv (hecke_LFunction q χ m k1 k2) s /
    hecke_LFunction q χ m k1 k2 s)
  have hrect_sub : {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₀ ∧ |s.im| ≤ T} ⊆
      {s : ℂ | 1 - min (1 / 16 : ℝ) (c_eta / ((q : ℝ) ^ ε *
        (Real.log (max 4 ((q : ℝ) * (1 + |(m : ℝ)| + |(k1 : ℝ)| + |(k2 : ℝ)| + T)))) ^ 2)) ≤ s.re ∧
        s.re ≤ 2 ∧ |s.im| ≤ T} := by
    intro s hs
    exact ⟨le_trans hp.2.1 hs.1, le_trans hs.2.1 hσ₀_le2, hs.2.2⟩
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | σ₁ ≤ s.re ∧ s.re ≤ σ₀ ∧ |s.im| ≤ T} :=
    hS_q.1.mono hrect_sub
  have hF_bd : ∀ s : ℂ, σ₁ ≤ s.re → s.re ≤ σ₀ → |s.im| ≤ T → ‖F s‖ ≤ L ^ D' / 4 := by
    intro s hs1 hs2 hs3
    have hmem := hrect_sub ⟨hs1, hs2, hs3⟩
    exact (hS_q.2 s hmem.1 hmem.2.1 hmem.2.2).trans hp.2.2.2.1
  have hF_eq : ∀ t : ℝ, F ((σ₀ : ℂ) + (t : ℂ) * Complex.I) =
      LSeries (hecke_vonMangoldtCoeff q χ m k1 k2) ((σ₀ : ℂ) + (t : ℂ) * Complex.I) := by
    intro t
    exact gsw_neg_logDeriv_LFunction_eq_LSeries q χ m k1 k2 (by simp [hσ₀_gt1])
  have hB0 : ∀ t : ℝ, T ≤ |t| → ‖F ((σ₀ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ L ^ D' / 4 := by
    intro t _
    rw [hF_eq t]
    have hb := htail q χ m k1 k2 t hσ₀_gt1 hσ₀_le2
    have hinv : C_tail / (σ₀ - 1) = C_tail * L := by
      dsimp [σ₀]; field_simp [hLpos.ne']; ring
    rw [hinv] at hb
    have hle : C_tail * L ≤ (C_tail + 1) * L := by linarith
    exact (hb.trans hle).trans hp.2.2.2.2
  have habs := gsw_LSeriesSummable q χ m k1 k2 (s := (σ₀ : ℂ)) (by simpa using hσ₀_gt1)
  -- Apply ct_riesz_contour_shift_holo at k ∈ {0, 1, 2}
  have ha_est : ∀ k : ℕ, k ≤ 2 →
      ‖sm_logRieszSum (hecke_vonMangoldtCoeff q χ m k1 k2) (X * Real.exp ((k : ℝ) * h))‖ ≤ E_a := by
    intro k hk
    have hsh := gsw_shift_contour_le (D' := D') (T := T) (k := (k : ℤ)) hX4 hh0 hh1 (by omega)
      (by exact_mod_cast hk) (by linarith) hσ₁_le1 (by linarith) hσ₀_le2 hLpos (by linarith)
    simp only [Int.cast_natCast] at hsh
    have hcs := ct_riesz_contour_shift_holo (a := hecke_vonMangoldtCoeff q χ m k1 k2) (F := F)
      hsh.1 hσ₁_ge (by linarith) hσ₀_le2 hT2 (by positivity) (by positivity)
      habs hF_eq hF_diff hF_bd hB0
    exact hcs.trans hsh.2
  -- Majorant b n = (hecke_vonMangoldtCoeff 1 1 0 0 0 n).re from Step A (q = 1)
  let b : ℕ → ℝ := fun n => (hecke_vonMangoldtCoeff 1 1 0 0 0 n).re
  set E_b : ℝ := 2 * C_1 * X / L ^ A
  have hb_at : ∀ Y : ℝ, X ≤ Y → Y ≤ 2 * X →
      |(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, b n) - Y| ≤ E_b := by
    intro Y hYX hY2X
    have hY0 : X0_1 ≤ Y := le_trans hX1 hYX
    have hpY := hP1 Y hY0 1 le_rfl (by simp)
    have hre_ball : (∑ x ∈ cPrimaryBall ⌊Y⌋₊, (cLambda x : ℂ) * hecke_grossen 1 1 0 0 0 x) =
        ((∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, b n : ℝ) : ℂ) := by
      rw [← gsw_sum_coeff_eq_ball, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => (gsw_coeff_principal_nonneg_and_real 1 n).2
    rw [hre_ball, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hpY
    have hlogY : L ≤ Real.log Y := Real.log_le_log (by linarith) hYX
    calc |(∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, b n) - Y|
        ≤ C_1 * Y / (Real.log Y) ^ A := hpY
      _ ≤ C_1 * (2 * X) / L ^ A :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hY2X hC1.le)
            (pow_pos hLpos A) (pow_le_pow_left₀ hLpos.le hlogY A)
      _ = E_b := by dsimp [E_b]; ring
  have hX2h_ge : X ≤ X * Real.exp (2 * h) :=
    le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by linarith))
  have hX2h_le : X * Real.exp (2 * h) ≤ 2 * X := by
    have h2h : 2 * h ≤ 1 / 2 := by linarith
    have hexp : Real.exp (2 * h) ≤ 2 := by
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 ≤ 2 ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      have h12 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      exact (Real.exp_le_exp.mpr h2h).trans h12
    nlinarith
  have hb_X := hb_at X le_rfl (by linarith)
  have hb_Xh := hb_at (X * Real.exp (2 * h)) hX2h_ge hX2h_le
  have hunsm := ct_unsmooth_complex (a := hecke_vonMangoldtCoeff q χ m k1 k2) (b := b)
    (fun n => gsw_norm_coeff_le_one q χ m k1 k2 n)
    hX4 hh0 hh1 (by positivity) (by positivity) ha_est hb_X hb_Xh
  have hbalX := hbal X hX4
  rw [← gsw_sum_coeff_eq_ball]
  have hEa_nn : 0 ≤ 4 * E_a / h ^ 2 := by positivity
  calc ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, hecke_vonMangoldtCoeff q χ m k1 k2 n‖
      ≤ 4 * E_a / h ^ 2 + 6 * h * X + 2 * E_b := hunsm
    _ ≤ 2 * (3 * h * X + 4 * E_a / h ^ 2 + 1) + 2 * E_b := by linarith
    _ ≤ 2 * (C_bal * X / L ^ A) + 2 * (2 * C_1 * X / L ^ A) := by
        dsimp [E_b]; linarith
    _ = (2 * C_bal + 4 * C_1) * X / L ^ A := by ring

open scoped Classical in
/-- Combined Grossencharakter Siegel-Walfisz at `Y = X`. -/
lemma gsw_at_X (hStrip : HeckeLogDerivStripProp) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ X0 : ℝ, 10 ^ 6 ≤ X0 ∧
      ∀ (X : ℝ), X0 ≤ X →
        ∀ (q : ℕ), 1 ≤ q → (q : ℝ) ≤ (Real.log X) ^ B →
          ∀ (χ : hecke_Char q) (m k1 k2 : ℤ),
            |(m : ℝ)| ≤ (Real.log X) ^ B →
            |(k1 : ℝ)| ≤ (Real.log X) ^ B →
            |(k2 : ℝ)| ≤ (Real.log X) ^ B →
            ‖(∑ x ∈ cPrimaryBall ⌊X⌋₊, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
              (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then (X : ℂ) else 0)‖ ≤
              C * X / (Real.log X) ^ A := by
  obtain ⟨C1, hC1, X0_1, hX01, hP⟩ := gsw_principal_at_X hStrip A B
  obtain ⟨C2, hC2, X0_2, _, hNP⟩ := gsw_nonprincipal_at_X hStrip A B
  refine ⟨max C1 C2, lt_max_of_lt_left hC1, max X0_1 X0_2, le_trans hX01 (le_max_left _ _), ?_⟩
  intro X hX q hq hqB χ m k1 k2 hmB hk1B hk2B
  have hX1 : X0_1 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : X0_2 ≤ X := le_trans (le_max_right _ _) hX
  have hXpos : 0 ≤ X := by linarith
  have hlog_nn : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  by_cases hp : χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0
  · simp only [hp]
    rcases hp with ⟨rfl, rfl, rfl, rfl⟩
    exact (hP X hX1 q hq hqB).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C1 C2) hXpos)
        (pow_nonneg hlog_nn A))
  · simp only [hp, ↓reduceIte, sub_zero]
    exact (hNP X hX2 q hq hqB χ m k1 k2 hp hmB hk1B hk2B).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C1 C2) hXpos)
        (pow_nonneg hlog_nn A))

/-! ## Section 6: Lifting `Y = X` to All `1 ≤ Y ≤ X` (`grossen_sw_of_strip`) -/

open scoped Classical in
/-- Main theorem: uniform zero-free strip logarithmic-derivative bounds imply 3-parameter Hecke
Grossencharakter Siegel-Walfisz uniformly for `1 ≤ Y ≤ X`. -/
theorem grossen_sw_of_strip (hStrip : HeckeLogDerivStripProp) :
    GrossenSiegelWalfiszProp := by
  intro A B
  obtain ⟨C_main, hCmain, X0_main, hX0m, hMain⟩ := gsw_at_X hStrip A (B + 1)
  obtain ⟨C_ball, hCball, hball⟩ := card_cPrimaryBall_le
  set L_thr : ℝ := max (max 100 ((4 * ((A : ℝ) + 2)) ^ 2)) (2 * (2 : ℝ) ^ B)
  set X0 : ℝ := max (max (10 ^ 6) (Real.exp L_thr)) (X0_main ^ 2)
  set C : ℝ := max (C_ball + 1) ((2 : ℝ) ^ A * C_main)
  refine ⟨C, lt_max_of_lt_left (by positivity), X0,
    le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro X hX q hq hqB χ m k1 k2 hmB hk1B hk2B Y hY1 hYX
  have hX106 : (10 ^ 6 : ℝ) ≤ X :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hXexp : Real.exp L_thr ≤ X :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
  have hXm2 : X0_main ^ 2 ≤ X := le_trans (le_max_right _ _) hX
  have hLthr : L_thr ≤ Real.log X := by
    have h := Real.log_le_log (Real.exp_pos L_thr) hXexp
    rwa [Real.log_exp] at h
  set L : ℝ := Real.log X
  have hL100 : 100 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hLthr
  have hLpos : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  by_cases hY_small : Y ≤ X / L ^ (A + 2)
  · -- Small Y: trivial ball bound
    have hsum_le : ‖∑ x ∈ cPrimaryBall ⌊Y⌋₊, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x‖ ≤
        C_ball * Y * L := by
      have : NeZero q := ⟨by omega⟩
      have hMle : (⌊Y⌋₊ : ℝ) ≤ X := (Nat.floor_le (by linarith)).trans hYX
      calc ‖∑ x ∈ cPrimaryBall ⌊Y⌋₊, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x‖
          ≤ ∑ x ∈ cPrimaryBall ⌊Y⌋₊, ‖(cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _x ∈ cPrimaryBall ⌊Y⌋₊, L := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (cLambda_nonneg x)]
            calc cLambda x * ‖hecke_grossen q χ m k1 k2 x‖
                ≤ cLambda x * 1 := mul_le_mul_of_nonneg_left
                  (hecke_grossen_norm_le_one q χ m k1 k2 x) (cLambda_nonneg x)
              _ = cLambda x := mul_one _
              _ ≤ L := ssw_cLambda_le_log hMle hx
        _ = ((cPrimaryBall ⌊Y⌋₊).card : ℝ) * L := by simp [nsmul_eq_mul]
        _ ≤ (C_ball * (⌊Y⌋₊ : ℝ)) * L := mul_le_mul_of_nonneg_right (hball ⌊Y⌋₊) hLpos.le
        _ ≤ (C_ball * Y) * L :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le (by linarith))
              hCball.le) hLpos.le
        _ = C_ball * Y * L := by ring
    have hite_le : ‖if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then (Y : ℂ) else 0‖ ≤ Y := by
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      · rw [norm_zero]; linarith
    have hYL : Y * L ≤ X / L ^ A := by
      calc Y * L ≤ (X / L ^ (A + 2)) * L := mul_le_mul_of_nonneg_right hY_small hLpos.le
        _ = X / L ^ (A + 1) := by
            rw [show A + 2 = (A + 1) + 1 by omega, pow_succ]; field_simp [hLpos.ne']
        _ ≤ X / L ^ A := div_le_div_of_nonneg_left (by linarith) (pow_pos hLpos A)
            (pow_le_pow_right₀ hL1 (Nat.le_succ A))
    calc ‖(∑ x ∈ cPrimaryBall ⌊Y⌋₊, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
            (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then (Y : ℂ) else 0)‖
        ≤ ‖∑ x ∈ cPrimaryBall ⌊Y⌋₊, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x‖ +
            ‖if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then (Y : ℂ) else 0‖ := norm_sub_le _ _
      _ ≤ C_ball * Y * L + Y := add_le_add hsum_le hite_le
      _ ≤ (C_ball + 1) * (Y * L) := by nlinarith
      _ ≤ (C_ball + 1) * (X / L ^ A) := mul_le_mul_of_nonneg_left hYL (by positivity)
      _ = (C_ball + 1) * X / L ^ A := by ring
      _ ≤ C * X / L ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
            (pow_nonneg hLpos.le A)
  · -- Large Y: log Y ≥ L / 2, Y ≥ X0_main, and L^B ≤ (log Y)^(B + 1)
    have hY_gt : X / L ^ (A + 2) < Y := not_le.mp hY_small
    have hL_sq : (4 * ((A : ℝ) + 2)) ^ 2 ≤ L :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hLthr
    have hL_2B : 2 * (2 : ℝ) ^ B ≤ L := le_trans (le_max_right _ _) hLthr
    have hlogY_ge : L / 2 ≤ Real.log Y := by
      have h1 : Real.log (X / L ^ (A + 2)) ≤ Real.log Y :=
        Real.log_le_log (div_pos (by linarith) (pow_pos hLpos _)) hY_gt.le
      rw [Real.log_div (by linarith) (pow_ne_zero _ hLpos.ne'), Real.log_pow] at h1
      have hlogL : Real.log L ≤ 2 * L ^ (1 / 2 : ℝ) := by
        have h := gsw_log_le_rpow_div (δ := (1 / 2 : ℝ)) (by norm_num) hL1
        linarith [show L ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) = 2 * L ^ (1 / 2 : ℝ) by ring]
      have h4A : 4 * ((A : ℝ) + 2) ≤ L ^ (1 / 2 : ℝ) := by
        have hpow : (4 * ((A : ℝ) + 2)) ^ (2 : ℝ) ≤ L := by
          simpa [Real.rpow_natCast] using hL_sq
        calc 4 * ((A : ℝ) + 2) = ((4 * ((A : ℝ) + 2)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ L ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
      have hprod : ((A + 2 : ℕ) : ℝ) * Real.log L ≤ L / 2 := by
        have hL12_sq : L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) = L := by
          rw [← Real.rpow_add hLpos]; norm_num
        push_cast
        have h2 : ((A : ℝ) + 2) * Real.log L ≤ ((A : ℝ) + 2) * (2 * L ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogL (by positivity)
        have h3 : (4 * ((A : ℝ) + 2)) * L ^ (1 / 2 : ℝ) ≤ L ^ (1 / 2 : ℝ) * L ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h4A (Real.rpow_nonneg hLpos.le _)
        linarith
      linarith
    have hlogY_pos : 0 < Real.log Y := by linarith
    have hY_ge_X0m : X0_main ≤ Y := by
      have hX0m_pos : 0 < X0_main := by linarith
      have hlog_m : Real.log X0_main ≤ Real.log Y := by
        have h2 : 2 * Real.log X0_main ≤ L := by
          have := Real.log_le_log (sq_pos_of_pos hX0m_pos) hXm2
          rwa [Real.log_pow, Nat.cast_ofNat] at this
        linarith
      exact (Real.log_le_log_iff hX0m_pos (by linarith)).mp hlog_m
    have hLB_le : L ^ B ≤ (Real.log Y) ^ (B + 1) := by
      have h2B_le : (2 : ℝ) ^ B ≤ Real.log Y := by linarith
      calc L ^ B ≤ (2 * Real.log Y) ^ B := pow_le_pow_left₀ hLpos.le (by linarith) B
        _ = (2 : ℝ) ^ B * (Real.log Y) ^ B := mul_pow 2 (Real.log Y) B
        _ ≤ Real.log Y * (Real.log Y) ^ B :=
            mul_le_mul_of_nonneg_right h2B_le (pow_nonneg hlogY_pos.le B)
        _ = (Real.log Y) ^ (B + 1) := by rw [pow_succ, mul_comm]
    have hMainY := hMain Y hY_ge_X0m q hq (hqB.trans hLB_le) χ m k1 k2
      (hmB.trans hLB_le) (hk1B.trans hLB_le) (hk2B.trans hLB_le)
    calc ‖(∑ x ∈ cPrimaryBall ⌊Y⌋₊, (cLambda x : ℂ) * hecke_grossen q χ m k1 k2 x) -
            (if χ = 1 ∧ m = 0 ∧ k1 = 0 ∧ k2 = 0 then (Y : ℂ) else 0)‖
        ≤ C_main * Y / (Real.log Y) ^ A := hMainY
      _ ≤ C_main * X / (L / 2) ^ A :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hYX hCmain.le)
            (pow_pos (by linarith) A) (pow_le_pow_left₀ (by linarith) hlogY_ge A)
      _ = ((2 : ℝ) ^ A * C_main) * X / L ^ A := by
          rw [div_pow]; field_simp [hLpos.ne']
      _ ≤ C * X / L ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
            (pow_nonneg hLpos.le A)

end Cyc5Mitsui
