import Mathlib
import Conjectures.TwinPrimes.GouQualitativeRatiosSquareIntervals.ZetaBounds

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GouQualitativeRatiosSquareIntervals

open AnalyticNumberTheory.DirichletSeries
open AnalyticNumberTheory.RiemannZeta

/-- Second-difference trapezoid weight supported on `[a, d]` with plateau `[b, c]`. -/
def trapW (a b c d u : ℝ) : ℝ :=
  (max (d - u) 0 - max (c - u) 0 - max (b - u) 0 + max (a - u) 0) / (d - c)

/-- Mellin transform of one linear ramp edge `[p, q]`. -/
def mellinEdge (p q : ℝ) (s : ℂ) : ℂ :=
  ((q : ℂ) ^ (s + 1) - (p : ℂ) ^ (s + 1)) / (((q - p : ℝ) : ℂ) * s * (s + 1))

/-- Mellin transform of the symmetric trapezoid `trapW a b c d`. -/
def mellinTrap (a b c d : ℝ) (s : ℂ) : ℂ :=
  mellinEdge c d s - mellinEdge a b s

theorem trapW_nonneg {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (heq : b - a = d - c) (u : ℝ) : 0 ≤ trapW a b c d u := by
  unfold trapW
  apply div_nonneg _ (sub_pos.mpr hcd).le
  by_cases ha : u ≤ a
  · have hb : u ≤ b := by linarith
    have hc : u ≤ c := by linarith
    have hd : u ≤ d := by linarith
    rw [max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · push Not at ha
    rw [max_eq_right (by linarith : a - u ≤ 0), add_zero]
    by_cases hb : u ≤ b
    · have hc : u ≤ c := by linarith
      have hd : u ≤ d := by linarith
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · push Not at hb
      rw [max_eq_right (by linarith : b - u ≤ 0), sub_zero]
      by_cases hc : u ≤ c
      · have hd : u ≤ d := by linarith
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        linarith
      · push Not at hc
        rw [max_eq_right (by linarith : c - u ≤ 0), sub_zero]
        exact le_max_right _ _

theorem trapW_le_one {a b c d : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (heq : b - a = d - c) (u : ℝ) : trapW a b c d u ≤ 1 := by
  unfold trapW
  rw [div_le_one (sub_pos.mpr hcd)]
  by_cases ha : u ≤ a
  · have hb : u ≤ b := by linarith
    have hc : u ≤ c := by linarith
    have hd : u ≤ d := by linarith
    rw [max_eq_left (by linarith), max_eq_left (by linarith),
      max_eq_left (by linarith), max_eq_left (by linarith)]
    linarith
  · push Not at ha
    rw [max_eq_right (by linarith : a - u ≤ 0), add_zero]
    by_cases hb : u ≤ b
    · have hc : u ≤ c := by linarith
      have hd : u ≤ d := by linarith
      rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
      linarith
    · push Not at hb
      rw [max_eq_right (by linarith : b - u ≤ 0), sub_zero]
      by_cases hc : u ≤ c
      · have hd : u ≤ d := by linarith
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        linarith
      · push Not at hc
        rw [max_eq_right (by linarith : c - u ≤ 0), sub_zero]
        by_cases hd : u ≤ d
        · rw [max_eq_left (by linarith)]; linarith
        · rw [max_eq_right (by linarith)]; linarith

theorem trapW_eq_one_of_mem {a b c d u : ℝ} (hab : a < b) (hcd : c < d)
    (hbu : b ≤ u) (huc : u ≤ c) : trapW a b c d u = 1 := by
  unfold trapW
  rw [max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]
  have hpos : d - c ≠ 0 := (sub_pos.mpr hcd).ne'
  field_simp [hpos]
  ring

theorem trapW_eq_zero_of_le {a b c d u : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (heq : b - a = d - c) (hua : u ≤ a) : trapW a b c d u = 0 := by
  unfold trapW
  rw [max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith), max_eq_left (by linarith)]
  have h0 : (d - u) - (c - u) - (b - u) + (a - u) = 0 := by linarith
  rw [h0, zero_div]

theorem trapW_eq_zero_of_ge {a b c d u : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hdu : d ≤ u) : trapW a b c d u = 0 := by
  unfold trapW
  rw [max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]
  simp

theorem trapW_on_left {a b c d u : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (heq : b - a = d - c) (hau : a ≤ u) (hub : u ≤ b) :
    trapW a b c d u = (u - a) / (d - c) := by
  unfold trapW
  rw [max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_left (by linarith), max_eq_right (by linarith)]
  congr 1; linarith

theorem trapW_on_right {a b c d u : ℝ} (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (hcu : c ≤ u) (hud : u ≤ d) :
    trapW a b c d u = (d - u) / (d - c) := by
  unfold trapW
  rw [max_eq_left (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

theorem trapW_continuous (a b c d : ℝ) : Continuous (trapW a b c d) := by
  unfold trapW
  fun_prop

theorem mellinEdge_one {p q : ℝ} (hpq : p < q) :
    mellinEdge p q 1 = (((q + p) / 2 : ℝ) : ℂ) := by
  unfold mellinEdge
  have hne : ((q - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hpq).ne'
  have h2 : (1 : ℂ) + 1 = 2 := by norm_num
  rw [h2, Complex.cpow_two, Complex.cpow_two]
  push_cast
  have hne' : (q : ℂ) - (p : ℂ) ≠ 0 := by simpa using hne
  field_simp [hne']
  ring

theorem mellinTrap_one {a b c d : ℝ} (hab : a < b) (hcd : c < d) (heq : b - a = d - c) :
    mellinTrap a b c d 1 = ((c - b + (d - c) : ℝ) : ℂ) := by
  unfold mellinTrap
  rw [mellinEdge_one hcd, mellinEdge_one hab]
  have h : (d + c) / 2 - (b + a) / 2 = c - b + (d - c) := by linarith
  rw [← h]
  push_cast
  ring

/-- Upper trapezoid sandwich for `∑_{k ∈ Ioc (n^2) ((n+1)^2)} Λ(k)`. -/
theorem sum_vonMangoldt_Ioc_le_trapW {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hΔn : Δ < (n : ℝ) ^ 2) :
    ∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), (ArithmeticFunction.vonMangoldt k : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 ⌊((n + 1 : ℕ) : ℝ) ^ 2 + Δ⌋₊,
        (ArithmeticFunction.vonMangoldt k : ℝ) *
          trapW ((n : ℝ) ^ 2 - Δ) ((n : ℝ) ^ 2) (((n + 1 : ℕ) : ℝ) ^ 2)
            (((n + 1 : ℕ) : ℝ) ^ 2 + Δ) (k : ℝ) := by
  set x : ℝ := (n : ℝ) ^ 2
  set y : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  have hxy : x < y := by
    dsimp [x, y]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hab : x - Δ < x := by linarith
  have hcd : y < y + Δ := by linarith
  have heq : x - (x - Δ) = (y + Δ) - y := by ring
  have hsub : Finset.Ioc (n ^ 2) ((n + 1) ^ 2) ⊆ Finset.Icc 1 ⌊y + Δ⌋₊ := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    rw [Finset.mem_Icc]
    refine ⟨by omega, Nat.le_floor ?_⟩
    have hk' : (k : ℝ) ≤ y := by
      dsimp [y]
      exact_mod_cast hk.2
    linarith
  calc ∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), (ArithmeticFunction.vonMangoldt k : ℝ)
      = ∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2),
          (ArithmeticFunction.vonMangoldt k : ℝ) * trapW (x - Δ) x y (y + Δ) (k : ℝ) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Ioc] at hk
        have h1 : x ≤ (k : ℝ) := by dsimp [x]; exact_mod_cast hk.1.le
        have h2 : (k : ℝ) ≤ y := by dsimp [y]; exact_mod_cast hk.2
        rw [trapW_eq_one_of_mem hab hcd h1 h2, mul_one]
    _ ≤ ∑ k ∈ Finset.Icc 1 ⌊y + Δ⌋₊,
          (ArithmeticFunction.vonMangoldt k : ℝ) * trapW (x - Δ) x y (y + Δ) (k : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ ?_
        exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
          (trapW_nonneg hab hxy.le hcd heq _)

/-- Lower trapezoid sandwich for `∑_{k ∈ Ioc (n^2) ((n+1)^2)} Λ(k)`. -/
theorem trapW_le_sum_vonMangoldt_Ioc {n : ℕ} {Δ : ℝ} (hΔ : 0 < Δ) (hΔ2 : 2 * Δ < 2 * (n : ℝ) + 1) :
    ∑ k ∈ Finset.Icc 1 ⌊((n + 1 : ℕ) : ℝ) ^ 2⌋₊,
      (ArithmeticFunction.vonMangoldt k : ℝ) *
        trapW ((n : ℝ) ^ 2) ((n : ℝ) ^ 2 + Δ) (((n + 1 : ℕ) : ℝ) ^ 2 - Δ)
          (((n + 1 : ℕ) : ℝ) ^ 2) (k : ℝ) ≤
      ∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), (ArithmeticFunction.vonMangoldt k : ℝ) := by
  set x : ℝ := (n : ℝ) ^ 2
  set y : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  have hyx : y - x = 2 * (n : ℝ) + 1 := by dsimp [x, y]; push_cast; ring
  have hab : x < x + Δ := by linarith
  have hbc : x + Δ ≤ y - Δ := by linarith
  have hcd : y - Δ < y := by linarith
  have heq : (x + Δ) - x = y - (y - Δ) := by ring
  have hsub : Finset.Ioc (n ^ 2) ((n + 1) ^ 2) ⊆ Finset.Icc 1 ⌊y⌋₊ := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    rw [Finset.mem_Icc]
    refine ⟨by omega, Nat.le_floor ?_⟩
    dsimp [y]; exact_mod_cast hk.2
  have hsplit : ∑ k ∈ Finset.Icc 1 ⌊y⌋₊,
      (ArithmeticFunction.vonMangoldt k : ℝ) * trapW x (x + Δ) (y - Δ) y (k : ℝ) =
      ∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2),
        (ArithmeticFunction.vonMangoldt k : ℝ) * trapW x (x + Δ) (y - Δ) y (k : ℝ) := by
    symm
    refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hnot
    rcases hnot with hle | hgt
    · have hle' : (k : ℝ) ≤ x := by dsimp [x]; exact_mod_cast hle
      rw [trapW_eq_zero_of_le hab hbc hcd heq hle', mul_zero]
    · have hk_le : (k : ℝ) ≤ y := (Nat.le_floor_iff (by positivity)).mp hk.2
      have hgt' : y < (k : ℝ) := by dsimp [y]; exact_mod_cast hgt
      linarith
  rw [hsplit]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  calc (ArithmeticFunction.vonMangoldt k : ℝ) * trapW x (x + Δ) (y - Δ) y (k : ℝ)
      ≤ (ArithmeticFunction.vonMangoldt k : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (trapW_le_one hab hbc hcd heq _)
          ArithmeticFunction.vonMangoldt_nonneg
    _ = ArithmeticFunction.vonMangoldt k := mul_one _

/-- Riesz Perron formula for `trapW` on the vertical line `Re(s) = 2`. -/
theorem trapW_perron_line_two {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) (heq : b - a = d - c) :
    (∑ k ∈ Finset.Icc 1 ⌊d⌋₊,
      ((ArithmeticFunction.vonMangoldt k : ℝ) * trapW a b c d (k : ℝ) : ℂ)) =
    (1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) *
        mellinTrap a b c d ((2 : ℂ) + (t : ℂ) * I) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans_le hbc
  have hd : 0 < d := hc.trans hcd
  have hsum2 : LSeriesSummable (fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) := by
    rw [LSeriesSummable_vonMangoldt_iff]
    norm_num
  have hperron (x : ℝ) (hx : 0 < x) :
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)) =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt k : ℂ) * ((x - k : ℝ) : ℂ) := by
    have h := riesz_perron_formula (a := fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
      (k := 1) le_rfl hx (by norm_num : (0 : ℝ) < 2) hsum2
    have hcongr :
        (∫ t : ℝ, LSeries (fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℂ))
            ((2 : ℂ) + (t : ℂ) * I) * (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + (1 : ℕ)) /
              rieszDenom 1 ((2 : ℂ) + (t : ℂ) * I)) =
        ∫ t : ℝ, negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) *
          (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)) := by
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      have hre : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
      dsimp only
      rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]
      simp [negLogDerivZeta, rieszDenom, Finset.prod_range_succ]
    rw [← hcongr]
    simpa using h
  have hint_x (x : ℝ) (hx : 0 < x) :
      Integrable (fun t : ℝ ↦ negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
          (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) volume := by
    have hcont : Continuous (fun t : ℝ ↦ negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) *
        (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
          (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) := by
      have hc1 : Continuous (fun t : ℝ ↦ negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I)) := by
        apply continuous_iff_continuousAt.mpr
        intro t
        have hre : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
        have hne1 : (2 : ℂ) + (t : ℂ) * I ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp at this
        have han : AnalyticAt ℂ riemannZeta ((2 : ℂ) + (t : ℂ) * I) :=
          (DifferentiableOn.analyticOnNhd
            (fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt) isOpen_ne) _ hne1
        have hd : DifferentiableAt ℂ negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) :=
          han.deriv.differentiableAt.neg.div (differentiableAt_riemannZeta hne1)
            (AnalyticNumberTheory.RiemannZeta.riemannZeta_ne_zero_of_one_lt_re hre)
        have hline : Continuous (fun u : ℝ ↦ (2 : ℂ) + (u : ℂ) * I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact ContinuousAt.comp (g := negLogDerivZeta) hd.continuousAt (hline.continuousAt (x := t))
      have hc2 : Continuous (fun t : ℝ ↦ (x : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      refine (hc1.mul hc2).div (by fun_prop) fun t h ↦ ?_
      rcases mul_eq_zero.mp h with h1 | h2
      · have := congrArg Complex.re h1; simp at this
      · have := congrArg Complex.re h2; simp at this; norm_num at this
    have hLbd : ∀ t : ℝ, ‖negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I)‖ ≤
        ∑' k : ℕ, ‖LSeries.term (fun m : ℕ ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) (2 : ℂ) k‖ := by
      intro t
      have hre : 1 < ((2 : ℂ) + (t : ℂ) * I).re := by simp
      rw [show negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) =
        LSeries (fun m : ℕ ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) ((2 : ℂ) + (t : ℂ) * I) by
          rw [ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre]; rfl]
      refine (norm_tsum_le_tsum_norm (hsum2.of_re_le_re (by simp)).norm).trans ?_
      refine Summable.tsum_le_tsum (fun k ↦ ?_) (hsum2.of_re_le_re (by simp)).norm hsum2.norm
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [LSeries.term_zero]
      · simp only [LSeries.term_of_ne_zero hk0, norm_div]
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk0),
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hk0)]
        simp
    set M : ℝ := ∑' k : ℕ, ‖LSeries.term (fun m : ℕ ↦ (ArithmeticFunction.vonMangoldt m : ℂ)) (2 : ℂ) k‖
    have hdom : Integrable (fun t : ℝ ↦ (M * x ^ (3 : ℝ)) * (4 + t ^ 2)⁻¹) volume := by
      have hi : Integrable (fun t : ℝ ↦ ((2 : ℝ) ^ 2 + t ^ 2)⁻¹) volume := by
        have h := integrable_inv_one_add_sq.comp_div (show (2 : ℝ) ≠ 0 by norm_num)
        refine (h.const_mul ((2 : ℝ) ^ 2)⁻¹).congr (ae_of_all _ fun t ↦ ?_)
        field_simp
      exact (hi.congr (ae_of_all _ fun t ↦ by norm_num)).const_mul _
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre3 : ((2 : ℂ) + (t : ℂ) * I + 1).re = 3 := by simp; norm_num
    rw [hre3]
    have hden_ge : 4 + t ^ 2 ≤ ‖((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)‖ := by
      rw [norm_mul]
      have h1 : Real.sqrt (4 + t ^ 2) ≤ ‖(2 : ℂ) + (t : ℂ) * I‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add]
        apply Real.sqrt_le_sqrt; nlinarith
      have h2 : Real.sqrt (4 + t ^ 2) ≤ ‖(2 : ℂ) + (t : ℂ) * I + 1‖ := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.one_re, Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, Complex.one_im]
        apply Real.sqrt_le_sqrt; nlinarith
      calc 4 + t ^ 2 = Real.sqrt (4 + t ^ 2) * Real.sqrt (4 + t ^ 2) :=
            (Real.mul_self_sqrt (by positivity)).symm
        _ ≤ ‖(2 : ℂ) + (t : ℂ) * I‖ * ‖(2 : ℂ) + (t : ℂ) * I + 1‖ :=
            mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)
    rw [div_eq_mul_inv]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (hLbd t) (Real.rpow_nonneg hx.le _))
      (inv_anti₀ (by positivity) hden_ge) (inv_nonneg.mpr (norm_nonneg _))
      (mul_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (Real.rpow_nonneg hx.le _))
  -- Combine the four Riesz Perron integrals
  have hcomb :
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) *
          mellinTrap a b c d ((2 : ℂ) + (t : ℂ) * I) =
      (((∑ k ∈ Finset.Icc 1 ⌊d⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ) * ((d - k : ℝ) : ℂ)) -
        (∑ k ∈ Finset.Icc 1 ⌊c⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ) * ((c - k : ℝ) : ℂ)) -
        (∑ k ∈ Finset.Icc 1 ⌊b⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ) * ((b - k : ℝ) : ℂ)) +
        (∑ k ∈ Finset.Icc 1 ⌊a⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ) * ((a - k : ℝ) : ℂ))) /
          ((d - c : ℝ) : ℂ)) := by
    have hΔne : ((d - c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hcd).ne'
    have hba : ((b - a : ℝ) : ℂ) = ((d - c : ℝ) : ℂ) := by exact_mod_cast heq
    have hpt (t : ℝ) :
        negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) * mellinTrap a b c d ((2 : ℂ) + (t : ℂ) * I) =
        ((d - c : ℝ) : ℂ)⁻¹ *
          ((negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) * (d : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
              (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) -
           (negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) * (c : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
              (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) -
           (negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) * (b : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
              (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) +
           (negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) * (a : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
              (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)))) := by
      unfold mellinTrap mellinEdge
      rw [hba]
      set s := (2 : ℂ) + (t : ℂ) * I
      have hs1 : s ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this
      have hs2 : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp [s] at this; norm_num at this
      field_simp [hΔne, hs1, hs2]
      ring
    have hint_dc : Integrable (fun t : ℝ ↦
        (negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) * (d : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) -
         (negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) * (c : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)))) volume :=
      (hint_x d hd).sub (hint_x c hc)
    have hint_dcb : Integrable (fun t : ℝ ↦
        ((negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) * (d : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1))) -
         (negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) * (c : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)))) -
         (negLogDerivZeta ((2 : ℂ) + (t : ℂ) * I) * (b : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I + 1) /
            (((2 : ℂ) + (t : ℂ) * I) * ((2 : ℂ) + (t : ℂ) * I + 1)))) volume :=
      hint_dc.sub (hint_x b hb)
    rw [integral_congr_ae (ae_of_all _ hpt), integral_const_mul,
      integral_add hint_dcb (hint_x a ha),
      integral_sub hint_dc (hint_x b hb),
      integral_sub (hint_x d hd) (hint_x c hc)]
    rw [← hperron d hd, ← hperron c hc, ← hperron b hb, ← hperron a ha]
    ring
  rw [hcomb]
  -- Rewrite each sum on `Icc 1 ⌊x⌋₊` as a sum on `Icc 1 ⌊d⌋₊` with `max (x - k) 0`
  have hsum_max (x : ℝ) (hx : 0 < x) (hxd : x ≤ d) :
      (∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ) * ((x - k : ℝ) : ℂ)) =
      ∑ k ∈ Finset.Icc 1 ⌊d⌋₊,
        (ArithmeticFunction.vonMangoldt k : ℂ) * ((max (x - k) 0 : ℝ) : ℂ) := by
    have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊d⌋₊ :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono hxd)
    calc ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt k : ℂ) * ((x - k : ℝ) : ℂ)
        = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊,
            (ArithmeticFunction.vonMangoldt k : ℂ) * ((max (x - k) 0 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkx : (k : ℝ) ≤ x := (Nat.le_floor_iff hx.le).mp (Finset.mem_Icc.mp hk).2
          rw [max_eq_left (by linarith)]
      _ = ∑ k ∈ Finset.Icc 1 ⌊d⌋₊,
            (ArithmeticFunction.vonMangoldt k : ℂ) * ((max (x - k) 0 : ℝ) : ℂ) := by
          refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hgt : x < (k : ℝ) := by
            by_contra hle; push Not at hle
            exact hnot (Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor hle⟩)
          rw [max_eq_right (by linarith), Complex.ofReal_zero, mul_zero]
  rw [hsum_max d hd le_rfl, hsum_max c hc hcd.le, hsum_max b hb (hbc.trans hcd.le),
    hsum_max a ha (hab.le.trans (hbc.trans hcd.le)), ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold trapW
  push_cast
  ring

/-- Rectangle boundary integral of `g` on `[x₁, x₂] × [y₁, y₂]`. -/
def rectBdry (g : ℂ → ℂ) (x₁ x₂ y₁ y₂ : ℝ) : ℂ :=
  (∫ x : ℝ in x₁..x₂, g ((x : ℂ) + (y₁ : ℂ) * I)) -
    (∫ x : ℝ in x₁..x₂, g ((x : ℂ) + (y₂ : ℂ) * I)) +
      I * (∫ t : ℝ in y₁..y₂, g ((x₂ : ℂ) + (t : ℂ) * I)) -
        I * (∫ t : ℝ in y₁..y₂, g ((x₁ : ℂ) + (t : ℂ) * I))

theorem rectBdry_eq_zero_of_diff {g : ℂ → ℂ} {x₁ x₂ y₁ y₂ : ℝ}
    (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂)
    (hg : DifferentiableOn ℂ g (Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂)) :
    rectBdry g x₁ x₂ y₁ y₂ = 0 := by
  have hu : Set.uIcc ((x₁ : ℂ) + (y₁ : ℂ) * I).re ((x₂ : ℂ) + (y₂ : ℂ) * I).re ×ℂ
      Set.uIcc ((x₁ : ℂ) + (y₁ : ℂ) * I).im ((x₂ : ℂ) + (y₂ : ℂ) * I).im =
      Set.Icc x₁ x₂ ×ℂ Set.Icc y₁ y₂ := by
    simp [Set.uIcc_of_le hx, Set.uIcc_of_le hy]
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    ((x₁ : ℂ) + (y₁ : ℂ) * I) ((x₂ : ℂ) + (y₂ : ℂ) * I) (hu ▸ hg)
  simpa [rectBdry, smul_eq_mul] using h

/-- Exact contour integral of `(s - 1)⁻¹` around `[x₁, x₂] × [-R, R]` when `x₁ < 1 < x₂` and `0 < R`. -/
theorem rectBdry_inv_sub_one {x₁ x₂ R : ℝ} (hx₁ : x₁ < 1) (hx₂ : 1 < x₂) (hR : 0 < R) :
    rectBdry (fun s : ℂ ↦ (s - 1)⁻¹) x₁ x₂ (-R) R = 2 * Real.pi * I := by
  set a : ℝ := 1 - x₁
  set b : ℝ := x₂ - 1
  have ha : 0 < a := sub_pos.mpr hx₁
  have hb : 0 < b := sub_pos.mpr hx₂
  have hhoriz :
      (∫ x : ℝ in x₁..x₂, ((x : ℂ) + ((-R : ℝ) : ℂ) * I - 1)⁻¹) -
      (∫ x : ℝ in x₁..x₂, ((x : ℂ) + (R : ℂ) * I - 1)⁻¹) =
      ((2 * (Real.arctan (b / R) + Real.arctan (a / R)) : ℝ) : ℂ) * I := by
    have hc1 : Continuous fun x : ℝ ↦ ((x : ℂ) + ((-R : ℝ) : ℂ) * I - 1)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun x h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
    have hc2 : Continuous fun x : ℝ ↦ ((x : ℂ) + (R : ℂ) * I - 1)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun x h ↦ by
        have := congrArg Complex.im h; simp at this; linarith
    rw [← intervalIntegral.integral_sub (hc1.intervalIntegrable x₁ x₂) (hc2.intervalIntegrable x₁ x₂)]
    have hpt : ∀ x : ℝ,
        ((x : ℂ) + ((-R : ℝ) : ℂ) * I - 1)⁻¹ - ((x : ℂ) + (R : ℂ) * I - 1)⁻¹ =
        (2 * I) * (((R / ((x - 1) ^ 2 + R ^ 2) : ℝ) : ℂ)) := by
      intro x
      have hz1 : (x : ℂ) + ((-R : ℝ) : ℂ) * I - 1 ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have hz2 : (x : ℂ) + (R : ℂ) * I - 1 ≠ 0 := by
        intro h; have := congrArg Complex.im h; simp at this; linarith
      have hsq : ((x - 1) ^ 2 + R ^ 2 : ℝ) ≠ 0 := by positivity
      rw [inv_sub_inv hz1 hz2]
      have hden : ((x : ℂ) + ((-R : ℝ) : ℂ) * I - 1) * ((x : ℂ) + (R : ℂ) * I - 1) =
          (((x - 1) ^ 2 + R ^ 2 : ℝ) : ℂ) := by
        push_cast; ring_nf; simp [Complex.I_sq]
      rw [hden]
      push_cast; field_simp [hsq]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    have hint_real : (∫ x : ℝ in x₁..x₂, R / ((x - 1) ^ 2 + R ^ 2)) =
        Real.arctan (b / R) + Real.arctan (a / R) := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun u : ℝ ↦ R / (u ^ 2 + R ^ 2)) (1 : ℝ) (a := x₁) (b := x₂)
      have hshift : (∫ x : ℝ in x₁..x₂, R / ((x - 1) ^ 2 + R ^ 2)) =
          ∫ u : ℝ in (-a)..b, R / (u ^ 2 + R ^ 2) := by
        have h1 : x₁ - 1 = -a := by dsimp [a]; ring
        have h2 : x₂ - 1 = b := rfl
        rw [← h1, ← h2]
        exact hsub
      rw [hshift]
      have hderiv : ∀ u ∈ Set.uIcc (-a) b,
          HasDerivAt (fun u : ℝ ↦ Real.arctan (u / R)) (R / (u ^ 2 + R ^ 2)) u := by
        intro u _
        have h1 := ((hasDerivAt_id u).div_const R).arctan
        have hval : 1 / (1 + (id u / R) ^ 2) * (1 / R) = R / (u ^ 2 + R ^ 2) := by
          have hR0 : R ≠ 0 := hR.ne'
          have hden : u ^ 2 + R ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hR)).ne'
          dsimp [id]
          field_simp [hR0, hden]
          ring
        exact h1.congr_deriv hval
      have hcont_r : Continuous (fun u : ℝ ↦ R / (u ^ 2 + R ^ 2)) :=
        continuous_const.div ((continuous_pow 2).add continuous_const) fun u ↦
          (add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_pos hR)).ne'
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_r.intervalIntegrable _ _)]
      rw [neg_div, Real.arctan_neg, sub_neg_eq_add]
    rw [hint_real]
    push_cast; ring
  have hvert :
      I * (∫ t : ℝ in (-R)..R, ((x₂ : ℂ) + (t : ℂ) * I - 1)⁻¹) -
      I * (∫ t : ℝ in (-R)..R, ((x₁ : ℂ) + (t : ℂ) * I - 1)⁻¹) =
      ((2 * (Real.arctan (R / b) + Real.arctan (R / a)) : ℝ) : ℂ) * I := by
    have hc1 : Continuous fun t : ℝ ↦ ((x₂ : ℂ) + (t : ℂ) * I - 1)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun t h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
    have hc2 : Continuous fun t : ℝ ↦ ((x₁ : ℂ) + (t : ℂ) * I - 1)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun t h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
    rw [← mul_sub, ← intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R)
      (hc2.intervalIntegrable (-R) R)]
    have hpt1 (t : ℝ) : ((x₂ : ℂ) + (t : ℂ) * I - 1)⁻¹ =
        (((b / (t ^ 2 + b ^ 2) : ℝ) : ℂ)) + ((-t / (t ^ 2 + b ^ 2) : ℝ) : ℂ) * I := by
      have hsq : ((t ^ 2 + b ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hb)).ne'
      symm
      apply eq_inv_of_mul_eq_one_left
      have hx2b : (x₂ : ℂ) - 1 = (b : ℂ) := by dsimp [b]; push_cast; ring
      have heq : (x₂ : ℂ) + (t : ℂ) * I - 1 = (b : ℂ) + (t : ℂ) * I := by rw [← hx2b]; ring
      rw [heq]
      push_cast at hsq ⊢
      field_simp [hsq]
      linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
    have hpt2 (t : ℝ) : ((x₁ : ℂ) + (t : ℂ) * I - 1)⁻¹ =
        (((-a / (t ^ 2 + a ^ 2) : ℝ) : ℂ)) + ((-t / (t ^ 2 + a ^ 2) : ℝ) : ℂ) * I := by
      have hsq : ((t ^ 2 + a ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos ha)).ne'
      symm
      apply eq_inv_of_mul_eq_one_left
      have hx1a : (x₁ : ℂ) - 1 = -(a : ℂ) := by dsimp [a]; push_cast; ring
      have heq : (x₁ : ℂ) + (t : ℂ) * I - 1 = -(a : ℂ) + (t : ℂ) * I := by rw [← hx1a]; ring
      rw [heq]
      push_cast at hsq ⊢
      field_simp [hsq]
      linear_combination -(t : ℂ) ^ 2 * Complex.I_sq
    have heval (c : ℝ) (hc : 0 < c) :
        (∫ t : ℝ in (-R)..R, (((c / (t ^ 2 + c ^ 2) : ℝ) : ℂ)) + ((-t / (t ^ 2 + c ^ 2) : ℝ) : ℂ) * I) =
        ((2 * Real.arctan (R / c) : ℝ) : ℂ) := by
      have hc_re : Continuous fun t : ℝ ↦ c / (t ^ 2 + c ^ 2) :=
        continuous_const.div ((continuous_pow 2).add continuous_const) fun t ↦
          (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hc)).ne'
      have hc_im : Continuous fun t : ℝ ↦ -t / (t ^ 2 + c ^ 2) :=
        continuous_neg.div ((continuous_pow 2).add continuous_const) fun t ↦
          (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hc)).ne'
      have hi_re : IntervalIntegrable (fun t : ℝ ↦ ((c / (t ^ 2 + c ^ 2) : ℝ) : ℂ)) volume (-R) R :=
        (Complex.continuous_ofReal.comp hc_re).intervalIntegrable _ _
      have hi_im : IntervalIntegrable (fun t : ℝ ↦ ((-t / (t ^ 2 + c ^ 2) : ℝ) : ℂ) * I) volume (-R) R :=
        ((Complex.continuous_ofReal.comp hc_im).mul continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi_re hi_im,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal]
      have hodd : (∫ t : ℝ in (-R)..R, -t / (t ^ 2 + c ^ 2)) = 0 := by
        have h := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ -t / (t ^ 2 + c ^ 2)) (a := -R) (b := R)
        have hneg : ∀ t : ℝ, -(-t) / ((-t) ^ 2 + c ^ 2) = -(-t / (t ^ 2 + c ^ 2)) := by intro t; ring
        simp_rw [hneg] at h
        rw [intervalIntegral.integral_neg, neg_neg] at h
        linarith
      have hderiv : ∀ t ∈ Set.uIcc (-R) R,
          HasDerivAt (fun t : ℝ ↦ Real.arctan (t / c)) (c / (t ^ 2 + c ^ 2)) t := by
        intro t _
        have h1 := ((hasDerivAt_id t).div_const c).arctan
        have hval : 1 / (1 + (id t / c) ^ 2) * (1 / c) = c / (t ^ 2 + c ^ 2) := by
          have hc0 : c ≠ 0 := hc.ne'
          have hden : t ^ 2 + c ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hc)).ne'
          dsimp [id]
          field_simp [hc0, hden]
          ring
        exact h1.congr_deriv hval
      rw [hodd, Complex.ofReal_zero, zero_mul, add_zero,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc_re.intervalIntegrable _ _),
        neg_div, Real.arctan_neg]
      push_cast; ring
    have heval_neg (c : ℝ) (hc : 0 < c) :
        (∫ t : ℝ in (-R)..R, (((-c / (t ^ 2 + c ^ 2) : ℝ) : ℂ)) + ((-t / (t ^ 2 + c ^ 2) : ℝ) : ℂ) * I) =
        -(((2 * Real.arctan (R / c) : ℝ) : ℂ)) := by
      have hc_re : Continuous fun t : ℝ ↦ -c / (t ^ 2 + c ^ 2) :=
        continuous_const.div ((continuous_pow 2).add continuous_const) fun t ↦
          (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hc)).ne'
      have hc_im : Continuous fun t : ℝ ↦ -t / (t ^ 2 + c ^ 2) :=
        continuous_neg.div ((continuous_pow 2).add continuous_const) fun t ↦
          (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hc)).ne'
      have hi_re : IntervalIntegrable (fun t : ℝ ↦ ((-c / (t ^ 2 + c ^ 2) : ℝ) : ℂ)) volume (-R) R :=
        (Complex.continuous_ofReal.comp hc_re).intervalIntegrable _ _
      have hi_im : IntervalIntegrable (fun t : ℝ ↦ ((-t / (t ^ 2 + c ^ 2) : ℝ) : ℂ) * I) volume (-R) R :=
        ((Complex.continuous_ofReal.comp hc_im).mul continuous_const).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi_re hi_im,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal]
      have hodd : (∫ t : ℝ in (-R)..R, -t / (t ^ 2 + c ^ 2)) = 0 := by
        have h := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ -t / (t ^ 2 + c ^ 2)) (a := -R) (b := R)
        have hneg : ∀ t : ℝ, -(-t) / ((-t) ^ 2 + c ^ 2) = -(-t / (t ^ 2 + c ^ 2)) := by intro t; ring
        simp_rw [hneg] at h
        rw [intervalIntegral.integral_neg, neg_neg] at h
        linarith
      have hderiv : ∀ t ∈ Set.uIcc (-R) R,
          HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / c)) (-c / (t ^ 2 + c ^ 2)) t := by
        intro t _
        have h1 := ((hasDerivAt_id t).div_const c).arctan.fun_neg
        have hval : -(1 / (1 + (id t / c) ^ 2) * (1 / c)) = -c / (t ^ 2 + c ^ 2) := by
          have hc0 : c ≠ 0 := hc.ne'
          have hden : t ^ 2 + c ^ 2 ≠ 0 := (add_pos_of_nonneg_of_pos (sq_nonneg t) (sq_pos_of_pos hc)).ne'
          dsimp [id]
          field_simp [hc0, hden]
          ring
        exact h1.congr_deriv hval
      rw [hodd, Complex.ofReal_zero, zero_mul, add_zero,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc_re.intervalIntegrable _ _),
        neg_div, Real.arctan_neg]
      push_cast; ring
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R)]
    simp_rw [hpt1, hpt2]
    rw [heval b hb, heval_neg a ha]
    push_cast; ring
  have harctan (y : ℝ) (hy : 0 < y) : Real.arctan y + Real.arctan y⁻¹ = Real.pi / 2 := by
    rw [Real.arctan_inv_of_pos hy]; ring
  have hsum_pi :
      2 * (Real.arctan (b / R) + Real.arctan (a / R)) +
      2 * (Real.arctan (R / b) + Real.arctan (R / a)) = 2 * Real.pi := by
    have h1 := harctan (b / R) (div_pos hb hR)
    have h2 := harctan (a / R) (div_pos ha hR)
    rw [inv_div] at h1 h2
    linarith
  unfold rectBdry
  calc (∫ x in x₁..x₂, ((x : ℂ) + ((-R : ℝ) : ℂ) * I - 1)⁻¹) -
        (∫ x in x₁..x₂, ((x : ℂ) + (R : ℂ) * I - 1)⁻¹) +
        I * (∫ t in (-R)..R, ((x₂ : ℂ) + (t : ℂ) * I - 1)⁻¹) -
        I * (∫ t in (-R)..R, ((x₁ : ℂ) + (t : ℂ) * I - 1)⁻¹)
      = ((∫ x in x₁..x₂, ((x : ℂ) + ((-R : ℝ) : ℂ) * I - 1)⁻¹) -
          (∫ x in x₁..x₂, ((x : ℂ) + (R : ℂ) * I - 1)⁻¹)) +
        (I * (∫ t in (-R)..R, ((x₂ : ℂ) + (t : ℂ) * I - 1)⁻¹) -
          I * (∫ t in (-R)..R, ((x₁ : ℂ) + (t : ℂ) * I - 1)⁻¹)) := by ring
    _ = ((2 * (Real.arctan (b / R) + Real.arctan (a / R)) +
          2 * (Real.arctan (R / b) + Real.arctan (R / a)) : ℝ) : ℂ) * I := by
        rw [hhoriz, hvert]; push_cast; ring
    _ = 2 * Real.pi * I := by rw [hsum_pi]; push_cast; ring

theorem differentiableOn_mellinEdge {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p < q) :
    DifferentiableOn ℂ (mellinEdge p q) {s : ℂ | 0 < s.re} := by
  intro s hs
  have hs0 : s ≠ 0 := by intro h; subst h; simp at hs
  have hs1 : s + 1 ≠ 0 := by
    intro h; have hre := congrArg Complex.re h
    change (0 : ℝ) < s.re at hs; simp at hre; linarith
  have hqp : ((q - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_pos.mpr hpq).ne'
  have hd_q : DifferentiableAt ℂ (fun z : ℂ ↦ (q : ℂ) ^ (z + 1)) s :=
    (differentiableAt_id.add_const (1 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hq.ne'))
  have hd_p : DifferentiableAt ℂ (fun z : ℂ ↦ (p : ℂ) ^ (z + 1)) s :=
    (differentiableAt_id.add_const (1 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hp.ne'))
  have hd_den : DifferentiableAt ℂ (fun z : ℂ ↦ ((q - p : ℝ) : ℂ) * z * (z + 1)) s := by fun_prop
  have hden_ne : ((q - p : ℝ) : ℂ) * s * (s + 1) ≠ 0 := mul_ne_zero (mul_ne_zero hqp hs0) hs1
  exact ((hd_q.sub hd_p).div hd_den hden_ne).differentiableWithinAt

theorem differentiableOn_mellinTrap {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) : DifferentiableOn ℂ (mellinTrap a b c d) {s : ℂ | 0 < s.re} :=
  (differentiableOn_mellinEdge (ha.trans hab |>.trans_le hbc) (ha.trans hab |>.trans_le hbc |>.trans hcd) hcd).sub
    (differentiableOn_mellinEdge ha (ha.trans hab) hab)

theorem norm_mellinEdge_le {p q : ℝ} (hp : 0 < p) (hpq : p < q) {σ t : ℝ} (hσ : 0 < σ) (ht : t ≠ 0) :
    ‖mellinEdge p q ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      2 * q ^ (σ + 1) / ((q - p) * t ^ 2) := by
  have hq : 0 < q := hp.trans hpq
  unfold mellinEdge
  rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hpq).le]
  have hnum : ‖(q : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I + 1) - (p : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I + 1)‖ ≤
      2 * q ^ (σ + 1) := by
    calc ‖(q : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I + 1) - (p : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I + 1)‖
        ≤ ‖(q : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I + 1)‖ + ‖(p : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I + 1)‖ :=
          norm_sub_le _ _
      _ = q ^ (σ + 1) + p ^ (σ + 1) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.norm_cpow_eq_rpow_re_of_pos hp]
          have hre : ((σ : ℂ) + (t : ℂ) * I + 1).re = σ + 1 := by simp
          rw [hre]
      _ ≤ q ^ (σ + 1) + q ^ (σ + 1) :=
          (add_le_add le_rfl (Real.rpow_le_rpow hp.le hpq.le (by linarith)))
      _ = 2 * q ^ (σ + 1) := by ring
  have hden1 : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
    have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I); simpa using this
  have hden2 : |t| ≤ ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
    have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I + 1); simpa using this
  have hden : (q - p) * t ^ 2 ≤ (q - p) * ‖(σ : ℂ) + (t : ℂ) * I‖ * ‖(σ : ℂ) + (t : ℂ) * I + 1‖ := by
    rw [mul_assoc, ← sq_abs t, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hden1 hden2 (abs_nonneg t) (norm_nonneg _))
      (sub_pos.mpr hpq).le
  exact div_le_div₀ (by positivity) hnum (by positivity) hden

theorem norm_mellinTrap_le {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) (heq : b - a = d - c) {σ t : ℝ} (hσ : 0 < σ) (ht : t ≠ 0) :
    ‖mellinTrap a b c d ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      4 * d ^ (σ + 1) / ((d - c) * t ^ 2) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans_le hbc
  have hd : 0 < d := hc.trans hcd
  unfold mellinTrap
  calc ‖mellinEdge c d ((σ : ℂ) + (t : ℂ) * I) - mellinEdge a b ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ ‖mellinEdge c d ((σ : ℂ) + (t : ℂ) * I)‖ + ‖mellinEdge a b ((σ : ℂ) + (t : ℂ) * I)‖ :=
        norm_sub_le _ _
    _ ≤ 2 * d ^ (σ + 1) / ((d - c) * t ^ 2) + 2 * b ^ (σ + 1) / ((b - a) * t ^ 2) :=
        (add_le_add (norm_mellinEdge_le hc hcd hσ ht) (norm_mellinEdge_le ha hab hσ ht))
    _ ≤ 2 * d ^ (σ + 1) / ((d - c) * t ^ 2) + 2 * d ^ (σ + 1) / ((d - c) * t ^ 2) := by
        rw [heq]
        have hdc : 0 < d - c := sub_pos.mpr hcd
        exact add_le_add le_rfl (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb.le (hbc.trans hcd.le) (by linarith))
            (by norm_num)) (mul_nonneg hdc.le (sq_nonneg t)))
    _ = 4 * d ^ (σ + 1) / ((d - c) * t ^ 2) := by ring

/-- Contour shift of `trapW` Perron integral from `Re(s) = 2` to `Re(s) = 1/2 + δ` under RH. -/
theorem trapW_contour_shift (hRH : RiemannHypothesis)
    {a b c d δ : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (heq : b - a = d - c) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) :
    (∑ k ∈ Finset.Icc 1 ⌊d⌋₊,
      ((ArithmeticFunction.vonMangoldt k : ℝ) * trapW a b c d (k : ℝ) : ℂ)) -
      ((c - b + (d - c) : ℝ) : ℂ) =
    (1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
        mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) := by
  rw [trapW_perron_line_two ha hab hbc hcd heq, ← mellinTrap_one hab hcd heq]
  set σ : ℝ := 1 / 2 + δ
  have hσ_gt : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ_lt1 : σ < 1 := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  set F : ℂ → ℂ := fun s ↦ negLogDerivZeta s * mellinTrap a b c d s
  set M₁ : ℂ := mellinTrap a b c d 1
  set G_reg : ℂ → ℂ := fun s ↦ negLogDerivZetaReg s * mellinTrap a b c d s +
    dslope (mellinTrap a b c d) 1 s
  have hG_diff : DifferentiableOn ℂ G_reg {s : ℂ | 1 / 2 < s.re} := by
    have hm_diff : DifferentiableOn ℂ (mellinTrap a b c d) {s : ℂ | 1 / 2 < s.re} :=
      (differentiableOn_mellinTrap ha hab hbc hcd).mono fun s hs ↦ by
        change (0 : ℝ) < s.re; change (1 / 2 : ℝ) < s.re at hs; linarith
    have hopen : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hdslope : DifferentiableOn ℂ (dslope (mellinTrap a b c d) 1) {s : ℂ | 1 / 2 < s.re} :=
      (Complex.differentiableOn_dslope (hopen.mem_nhds (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re))).mpr hm_diff
    exact ((differentiableOn_negLogDerivZetaReg hRH).mul hm_diff).add hdslope
  have hG_eq : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → G_reg s = F s - M₁ * (s - 1)⁻¹ := by
    intro s hs hs1
    dsimp [G_reg, F, M₁]
    rw [dslope_of_ne _ hs1, slope_def_field,
      ← negLogDerivZeta_sub_inv_eq_reg hs1 (riemannZeta_ne_zero_of_RH hRH hs)]
    ring
  -- Obtain RH bound on negLogDerivZeta on Re(s) ≥ σ, |t| ≥ 2
  obtain ⟨Cz, hCz, hbdz⟩ := norm_negLogDerivZeta_bound_of_RH hRH hσ_gt (by norm_num : (0 : ℝ) < 1 / 4)
  -- Integrability on Re(s) = 2 and Re(s) = σ
  have hint_vert (x : ℝ) (hx : σ ≤ x) (hx1 : x ≤ 1 - (σ - 1 / 2) / 2 ∨ 1 + (σ - 1 / 2) / 2 ≤ x) :
      Integrable (fun t : ℝ ↦ F ((x : ℂ) + (t : ℂ) * I)) volume := by
    have hxpos : 0 < x := by linarith
    have hxne1 : ∀ t : ℝ, (x : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro t h; have := congrArg Complex.re h; simp at this
      rcases hx1 with hle | hge <;> linarith
    have hcont : Continuous fun t : ℝ ↦ F ((x : ℂ) + (t : ℂ) * I) := by
      apply continuous_iff_continuousAt.mpr
      intro t
      have hre : 1 / 2 < ((x : ℂ) + (t : ℂ) * I).re := by simp; linarith
      have hd1 := differentiableAt_negLogDerivZeta hRH hre (hxne1 t)
      have hd2 : DifferentiableAt ℂ (mellinTrap a b c d) ((x : ℂ) + (t : ℂ) * I) :=
        (differentiableOn_mellinTrap ha hab hbc hcd).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; linarith))
      have hline : Continuous (fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      exact ContinuousAt.comp (g := F) (f := fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * I)
        (hd1.fun_mul hd2).continuousAt (hline.continuousAt (x := t))
    -- Bound on |t| ≤ 2 by compactness, and on |t| ≥ 2 by O((1+|t|)^(-7/4))
    obtain ⟨K0, hK0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hcont.continuousOn (s := Set.Icc (-2 : ℝ) 2))
    let B : ℝ := max (max K0 1 * (3 : ℝ) ^ (7 / 4 : ℝ))
      (Cz * (4 * d ^ (x + 1) / (d - c)) * 4)
    have hB_pos : 0 < B := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have hdom : Integrable (fun t : ℝ ↦ B * (1 + |t|) ^ (-(7 / 4 : ℝ))) volume := by
      have hi : Integrable (fun t : ℝ ↦ (1 + |t|) ^ (-(7 / 4 : ℝ))) volume := by
        have hcont_i : Continuous fun t : ℝ ↦ (1 + |t|) ^ (-(7 / 4 : ℝ)) :=
          Continuous.rpow_const (continuous_const.add continuous_abs) fun t ↦
            Or.inl (by positivity : (1 + |t| : ℝ) ≠ 0)
        have hIoi : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-(7 / 4 : ℝ))) (Set.Ioi 1) volume := by
          have hpow := integrableOn_Ioi_rpow_of_lt (by norm_num : -(7 / 4 : ℝ) < -1)
            (by norm_num : (0 : ℝ) < 1)
          refine hpow.mono' hcont_i.aestronglyMeasurable
            ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : 1 < t) ↦ ?_))
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
          exact Real.rpow_le_rpow_of_nonpos (by linarith) (by rw [abs_of_pos (by linarith)]; linarith) (by norm_num)
        have hIio : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-(7 / 4 : ℝ))) (Set.Iio (-1)) volume := by
          have h1 : Integrable (Set.indicator (Set.Ioi (1 : ℝ)) fun t : ℝ ↦ (1 + |t|) ^ (-(7 / 4 : ℝ))) volume :=
            (integrable_indicator_iff measurableSet_Ioi).mpr hIoi
          refine (integrable_indicator_iff measurableSet_Iio).mp (h1.comp_neg.congr (ae_of_all _ fun t ↦ ?_))
          by_cases ht : t < -1
          · simp [Set.indicator, ht, show (1 : ℝ) < -t by linarith, abs_neg]
          · simp [Set.indicator, ht, show ¬ (1 : ℝ) < -t by linarith]
        have hIcc : IntegrableOn (fun t : ℝ ↦ (1 + |t|) ^ (-(7 / 4 : ℝ))) (Set.Icc (-1) 1) volume :=
          hcont_i.continuousOn.integrableOn_Icc
        rw [← integrableOn_univ]
        have huniv : (Set.univ : Set ℝ) = (Set.Iio (-1) ∪ Set.Icc (-1) 1) ∪ Set.Ioi 1 := by
          ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
          by_cases h1 : t < -1
          · exact Or.inl (Or.inl h1)
          · by_cases h2 : t ≤ 1
            · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
            · exact Or.inr (by linarith)
        rw [huniv]
        exact (hIio.union hIcc).union hIoi
      exact hi.const_mul B
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    by_cases ht2 : 2 ≤ |t|
    · have ht0 : t ≠ 0 := by intro h; subst h; simp at ht2; linarith
      have htpos : 0 < |t| := abs_pos.mpr ht0
      have h1 := hbdz hx (Or.inl ht2)
      have h2 := norm_mellinTrap_le ha hab hbc hcd heq hxpos ht0
      have hpow2 : (|t| + 2) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * |t| ^ (1 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      have hinv_t : (2 * |t|) ^ (-(7 / 4 : ℝ)) ≤ (1 + |t|) ^ (-(7 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      have hmain : |t| ^ (1 / 4 : ℝ) / t ^ 2 ≤ (1 + |t|) ^ (-(7 / 4 : ℝ)) * (2 : ℝ) ^ (7 / 4 : ℝ) := by
        have hsq : t ^ 2 = |t| ^ (2 : ℝ) := by rw [← sq_abs t]; norm_cast
        rw [hsq, ← Real.rpow_sub htpos]
        have hexp : (1 / 4 : ℝ) - 2 = -(7 / 4 : ℝ) := by norm_num
        rw [hexp]
        have h2mul : (2 * |t|) ^ (-(7 / 4 : ℝ)) * (2 : ℝ) ^ (7 / 4 : ℝ) = |t| ^ (-(7 / 4 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) htpos.le, mul_comm ((2 : ℝ) ^ _), mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          simp
        rw [← h2mul]
        exact mul_le_mul_of_nonneg_right hinv_t (by positivity)
      have h2_le : (|t| + 2) ^ (1 / 4 : ℝ) / t ^ 2 ≤ 4 * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by
        have hle1 : (|t| + 2) ^ (1 / 4 : ℝ) / t ^ 2 ≤
            (2 : ℝ) ^ (1 / 4 : ℝ) * (|t| ^ (1 / 4 : ℝ) / t ^ 2) := by
          rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right hpow2 (by positivity)
        have hpow_add : (2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (7 / 4 : ℝ) = 4 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
        calc (|t| + 2) ^ (1 / 4 : ℝ) / t ^ 2
            ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * ((1 + |t|) ^ (-(7 / 4 : ℝ)) * (2 : ℝ) ^ (7 / 4 : ℝ)) :=
              hle1.trans (mul_le_mul_of_nonneg_left hmain (by positivity))
          _ = ((2 : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (7 / 4 : ℝ)) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by ring
          _ = 4 * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by rw [hpow_add]
      have hF : ‖F ((x : ℂ) + (t : ℂ) * I)‖ ≤
          Cz * (4 * d ^ (x + 1) / (d - c)) * ((|t| + 2) ^ (1 / 4 : ℝ) / t ^ 2) := by
        dsimp [F]
        rw [norm_mul]
        calc ‖negLogDerivZeta ((x : ℂ) + (t : ℂ) * I)‖ * ‖mellinTrap a b c d ((x : ℂ) + (t : ℂ) * I)‖
            ≤ (Cz * (|t| + 2) ^ (1 / 4 : ℝ)) * (4 * d ^ (x + 1) / ((d - c) * t ^ 2)) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = Cz * (4 * d ^ (x + 1) / (d - c)) * ((|t| + 2) ^ (1 / 4 : ℝ) / t ^ 2) := by
              rw [div_mul_eq_div_div]; ring
      have hd_pos : 0 < d := ha.trans hab |>.trans_le hbc |>.trans hcd
      have hcoeff_nn : 0 ≤ Cz * (4 * d ^ (x + 1) / (d - c)) := by
        have h1' : 0 ≤ d ^ (x + 1) := Real.rpow_nonneg hd_pos.le _
        have h2' : 0 < d - c := sub_pos.mpr hcd
        positivity
      calc ‖F ((x : ℂ) + (t : ℂ) * I)‖
          ≤ Cz * (4 * d ^ (x + 1) / (d - c)) * (4 * (1 + |t|) ^ (-(7 / 4 : ℝ))) :=
            hF.trans (mul_le_mul_of_nonneg_left h2_le hcoeff_nn)
        _ = (Cz * (4 * d ^ (x + 1) / (d - c)) * 4) * (1 + |t|) ^ (-(7 / 4 : ℝ)) := by ring
        _ ≤ B * (1 + |t|) ^ (-(7 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    · push Not at ht2
      have hmem : t ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp ht2.le
      have hbd0 : ‖F ((x : ℂ) + (t : ℂ) * I)‖ ≤ max K0 1 :=
        (hK0 t hmem).trans (le_max_left _ _)
      have h1t : 1 + |t| ≤ 3 := by linarith
      have hrp : (3 : ℝ) ^ (-(7 / 4 : ℝ)) ≤ (1 + |t|) ^ (-(7 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) h1t (by norm_num)
      have hmul3 : (3 : ℝ) ^ (7 / 4 : ℝ) * (3 : ℝ) ^ (-(7 / 4 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; simp
      calc ‖F ((x : ℂ) + (t : ℂ) * I)‖ ≤ max K0 1 := hbd0
        _ = max K0 1 * ((3 : ℝ) ^ (7 / 4 : ℝ) * (3 : ℝ) ^ (-(7 / 4 : ℝ))) := by rw [hmul3, mul_one]
        _ = (max K0 1 * (3 : ℝ) ^ (7 / 4 : ℝ)) * (3 : ℝ) ^ (-(7 / 4 : ℝ)) := by ring
        _ ≤ B * (1 + |t|) ^ (-(7 / 4 : ℝ)) :=
            mul_le_mul (le_max_left _ _) hrp (by positivity) hB_pos.le
  have hint2 : Integrable (fun t : ℝ ↦ F ((2 : ℂ) + (t : ℂ) * I)) volume := by
    have h := hint_vert 2 (by linarith) (Or.inr (by dsimp [σ]; linarith))
    simpa using h
  have hintσ : Integrable (fun t : ℝ ↦ F ((σ : ℂ) + (t : ℂ) * I)) volume :=
    hint_vert σ le_rfl (Or.inl (by dsimp [σ]; linarith))
  -- For every R ≥ 2, rectangle identity gives the exact difference of truncated vertical integrals
  have hrect (R : ℝ) (hR : 2 ≤ R) :
      (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-R)..R, F ((2 : ℂ) + (t : ℂ) * I)) -
      (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-R)..R, F ((σ : ℂ) + (t : ℂ) * I)) - M₁ =
      (I / (2 * Real.pi : ℂ)) *
        ((∫ x : ℝ in σ..2, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
         (∫ x : ℝ in σ..2, F ((x : ℂ) + (R : ℂ) * I))) := by
    have hRpos : 0 < R := by linarith
    have hsub_rect : Set.Icc σ 2 ×ℂ Set.Icc (-R) R ⊆ {s : ℂ | 1 / 2 < s.re} := fun s hs ↦ by
      have : σ ≤ s.re := hs.1.1; change (1 / 2 : ℝ) < s.re; linarith
    have hG0 : rectBdry G_reg σ 2 (-R) R = 0 :=
      rectBdry_eq_zero_of_diff (by linarith) (by linarith) (hG_diff.mono hsub_rect)
    have hinv0 : rectBdry (fun s : ℂ ↦ (s - 1)⁻¹) σ 2 (-R) R = 2 * Real.pi * I :=
      rectBdry_inv_sub_one hσ_lt1 (by norm_num) hRpos
    have hbdry_F : rectBdry F σ 2 (-R) R = 2 * Real.pi * I * M₁ := by
      have hcongr_b : ∀ x ∈ Set.uIcc σ 2, G_reg ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
          F ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - M₁ * (((x : ℂ) + ((-R : ℝ) : ℂ) * I) - 1)⁻¹ := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith : σ ≤ 2)] at hx
        exact hG_eq _ (by simp; linarith [hx.1]) (fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith)
      have hcongr_t : ∀ x ∈ Set.uIcc σ 2, G_reg ((x : ℂ) + (R : ℂ) * I) =
          F ((x : ℂ) + (R : ℂ) * I) - M₁ * (((x : ℂ) + (R : ℂ) * I) - 1)⁻¹ := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith : σ ≤ 2)] at hx
        exact hG_eq _ (by simp; linarith [hx.1]) (fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith)
      have hcongr_r : ∀ t ∈ Set.uIcc (-R) R, G_reg (((2 : ℝ) : ℂ) + (t : ℂ) * I) =
          F (((2 : ℝ) : ℂ) + (t : ℂ) * I) - M₁ * ((((2 : ℝ) : ℂ) + (t : ℂ) * I) - 1)⁻¹ := by
        intro t _
        exact hG_eq _ (by norm_num) (fun h ↦ by
          have := congrArg Complex.re h; simp at this)
      have hcongr_l : ∀ t ∈ Set.uIcc (-R) R, G_reg ((σ : ℂ) + (t : ℂ) * I) =
          F ((σ : ℂ) + (t : ℂ) * I) - M₁ * (((σ : ℂ) + (t : ℂ) * I) - 1)⁻¹ := by
        intro t _
        exact hG_eq _ (by simp; linarith) (fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith)
      have hc_F_h (y : ℝ) (hy : y ≠ 0) :
          ContinuousOn (fun x : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc σ 2) := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith : σ ≤ 2)] at hx
        have hre : 1 / 2 < ((x : ℂ) + (y : ℂ) * I).re := by simp; linarith [hx.1]
        have hne1 : (x : ℂ) + (y : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; exact hy this
        have hd1 := differentiableAt_negLogDerivZeta hRH hre hne1
        have hd2 : DifferentiableAt ℂ (mellinTrap a b c d) ((x : ℂ) + (y : ℂ) * I) :=
          (differentiableOn_mellinTrap ha hab hbc hcd).differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; linarith [hx.1]))
        have hline : Continuous (fun u : ℝ ↦ (u : ℂ) + (y : ℂ) * I) :=
          Complex.continuous_ofReal.add continuous_const
        exact (ContinuousAt.comp (g := F) (f := fun u : ℝ ↦ (u : ℂ) + (y : ℂ) * I)
          (hd1.fun_mul hd2).continuousAt (hline.continuousAt (x := x))).continuousWithinAt
      have hc_inv_h (y : ℝ) (hy : y ≠ 0) :
          ContinuousOn (fun x : ℝ ↦ M₁ * (((x : ℂ) + (y : ℂ) * I) - 1)⁻¹) (Set.uIcc σ 2) := by
        refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun x h ↦ ?_)).continuousOn
        have := congrArg Complex.im h; simp at this; exact hy this
      have hc_F_v (x : ℝ) (hx : 1 / 2 < x) (hx1 : x ≠ 1) :
          ContinuousOn (fun t : ℝ ↦ F ((x : ℂ) + (t : ℂ) * I)) (Set.uIcc (-R) R) := by
        intro t _
        have hre : 1 / 2 < ((x : ℂ) + (t : ℂ) * I).re := by simp; linarith
        have hne1 : (x : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; exact hx1 this
        have hd1 := differentiableAt_negLogDerivZeta hRH hre hne1
        have hd2 : DifferentiableAt ℂ (mellinTrap a b c d) ((x : ℂ) + (t : ℂ) * I) :=
          (differentiableOn_mellinTrap ha hab hbc hcd).differentiableAt
            ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp; linarith))
        have hline : Continuous (fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * I) :=
          continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
        exact (ContinuousAt.comp (g := F) (f := fun u : ℝ ↦ (x : ℂ) + (u : ℂ) * I)
          (hd1.fun_mul hd2).continuousAt (hline.continuousAt (x := t))).continuousWithinAt
      have hc_inv_v (x : ℝ) (hx1 : x ≠ 1) :
          ContinuousOn (fun t : ℝ ↦ M₁ * (((x : ℂ) + (t : ℂ) * I) - 1)⁻¹) (Set.uIcc (-R) R) := by
        refine (continuous_const.mul (Continuous.inv₀ (by fun_prop) fun t h ↦ ?_)).continuousOn
        have := congrArg Complex.re h; simp at this; exact hx1 (sub_eq_zero.mp this)
      unfold rectBdry at hG0 hinv0 ⊢
      rw [intervalIntegral.integral_congr hcongr_b, intervalIntegral.integral_congr hcongr_t,
        intervalIntegral.integral_congr hcongr_r,
        intervalIntegral.integral_congr hcongr_l] at hG0
      rw [intervalIntegral.integral_sub ((hc_F_h (-R) (by linarith)).intervalIntegrable)
            ((hc_inv_h (-R) (by linarith)).intervalIntegrable),
          intervalIntegral.integral_sub ((hc_F_h R (by linarith)).intervalIntegrable)
            ((hc_inv_h R (by linarith)).intervalIntegrable),
          intervalIntegral.integral_sub ((hc_F_v 2 (by norm_num) (by norm_num)).intervalIntegrable)
            ((hc_inv_v 2 (by norm_num)).intervalIntegrable),
          intervalIntegral.integral_sub ((hc_F_v σ hσ_gt hσ_lt1.ne).intervalIntegrable)
            ((hc_inv_v σ hσ_lt1.ne).intervalIntegrable),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hG0
      have hrearr : rectBdry F σ 2 (-R) R - M₁ * rectBdry (fun s : ℂ ↦ (s - 1)⁻¹) σ 2 (-R) R = 0 := by
        unfold rectBdry
        linear_combination hG0
      unfold rectBdry at hrearr
      rw [hinv0] at hrearr
      linear_combination hrearr
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    have h2piI : (2 * Real.pi : ℂ) * I ≠ 0 := mul_ne_zero h2pi Complex.I_ne_zero
    unfold rectBdry at hbdry_F
    apply mul_left_cancel₀ h2piI
    set Ib : ℂ := ∫ x : ℝ in σ..2, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)
    set It : ℂ := ∫ x : ℝ in σ..2, F ((x : ℂ) + (R : ℂ) * I)
    set I2 : ℂ := ∫ t : ℝ in (-R)..R, F ((2 : ℂ) + (t : ℂ) * I)
    set Iσ : ℂ := ∫ t : ℝ in (-R)..R, F ((σ : ℂ) + (t : ℂ) * I)
    have hbdry_F' : Ib - It + I * I2 - I * Iσ = 2 * Real.pi * I * M₁ := by
      simpa [Ib, It, I2, Iσ] using hbdry_F
    have hLHS : ((2 * Real.pi : ℂ) * I) *
        ((1 / (2 * Real.pi : ℂ)) * I2 - (1 / (2 * Real.pi : ℂ)) * Iσ - M₁) =
        I * I2 - I * Iσ - 2 * Real.pi * I * M₁ := by
      field_simp [h2pi]
    have hRHS : ((2 * Real.pi : ℂ) * I) * ((I / (2 * Real.pi : ℂ)) * (Ib - It)) = -(Ib - It) := by
      have h1 : ((2 * Real.pi : ℂ) * I) * ((I / (2 * Real.pi : ℂ)) * (Ib - It)) =
          (I * I) * (Ib - It) := by
        field_simp [h2pi]
      rw [h1, Complex.I_mul_I]
      ring
    rw [hLHS, hRHS]
    linear_combination hbdry_F'
  -- Show horizontal terms tend to 0 as R → ∞
  have hhoriz_zero :
      Tendsto (fun R : ℝ ↦ (I / (2 * Real.pi : ℂ)) *
        ((∫ x : ℝ in σ..2, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
         (∫ x : ℝ in σ..2, F ((x : ℂ) + (R : ℂ) * I)))) atTop (𝓝 0) := by
    have hd_pos : 0 < d := ha.trans hab |>.trans_le hbc |>.trans hcd
    let D0 : ℝ := max (d ^ (3 : ℝ)) (d ^ (1 : ℝ))
    have hD0_nn : 0 ≤ D0 := le_trans (Real.rpow_nonneg hd_pos.le _) (le_max_left _ _)
    have hbound_R : ∀ R : ℝ, 2 ≤ R →
        ‖(I / (2 * Real.pi : ℂ)) *
          ((∫ x : ℝ in σ..2, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
           (∫ x : ℝ in σ..2, F ((x : ℂ) + (R : ℂ) * I)))‖ ≤
        (1 / (2 * Real.pi)) * (2 * (2 - σ) * (Cz * (2 * R) ^ (1 / 4 : ℝ) * (4 * D0 / ((d - c) * R ^ 2)))) := by
      intro R hR
      have hseg (y : ℝ) (hy : |y| = R) :
          ‖∫ x : ℝ in σ..2, F ((x : ℂ) + (y : ℂ) * I)‖ ≤
          (2 - σ) * (Cz * (2 * R) ^ (1 / 4 : ℝ) * (4 * D0 / ((d - c) * R ^ 2))) := by
        have hy0 : y ≠ 0 := by intro h; subst h; simp at hy; linarith
        have hpt : ∀ x ∈ Set.uIoc σ 2,
            ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤
            Cz * (2 * R) ^ (1 / 4 : ℝ) * (4 * D0 / ((d - c) * R ^ 2)) := by
          intro x hx
          rw [Set.uIoc_of_le (by linarith : σ ≤ 2)] at hx
          have hx_ge : σ ≤ x := hx.1.le
          have hx_pos : 0 < x := by linarith
          have h1 := hbdz hx_ge (Or.inl (by linarith))
          have h2 := norm_mellinTrap_le ha hab hbc hcd heq hx_pos hy0
          have hd_le : d ^ (x + 1) ≤ D0 := by
            rcases le_or_gt 1 d with hd1 | hd1
            · exact (Real.rpow_le_rpow_of_exponent_le hd1 (by linarith [hx.2] : x + 1 ≤ 3)).trans
                (le_max_left _ _)
            · exact (Real.rpow_le_rpow_of_exponent_ge hd_pos hd1.le (by linarith [hx.1] : 1 ≤ x + 1)).trans
                (le_max_right _ _)
          have hpowR : (|y| + 2) ^ (1 / 4 : ℝ) ≤ (2 * R) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          have hysq : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
          rw [hysq] at h2
          dsimp [F]
          rw [norm_mul]
          calc ‖negLogDerivZeta ((x : ℂ) + (y : ℂ) * I)‖ * ‖mellinTrap a b c d ((x : ℂ) + (y : ℂ) * I)‖
              ≤ (Cz * (|y| + 2) ^ (1 / 4 : ℝ)) * (4 * d ^ (x + 1) / ((d - c) * R ^ 2)) :=
                mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
            _ ≤ (Cz * (2 * R) ^ (1 / 4 : ℝ)) * (4 * D0 / ((d - c) * R ^ 2)) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hpowR hCz.le)
                  (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le (by norm_num))
                    (by positivity)) (by positivity) (by positivity)
        have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
        simpa [abs_of_nonneg (by linarith : 0 ≤ 2 - σ), mul_comm] using hni
      rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_mul, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hsub_le : ‖(∫ x : ℝ in σ..2, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in σ..2, F ((x : ℂ) + (R : ℂ) * I))‖ ≤
          2 * (2 - σ) * (Cz * (2 * R) ^ (1 / 4 : ℝ) * (4 * D0 / ((d - c) * R ^ 2))) := by
        calc ‖(∫ x : ℝ in σ..2, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in σ..2, F ((x : ℂ) + (R : ℂ) * I))‖
            ≤ ‖∫ x : ℝ in σ..2, F ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
              ‖∫ x : ℝ in σ..2, F ((x : ℂ) + (R : ℂ) * I)‖ := norm_sub_le _ _
          _ ≤ (2 - σ) * (Cz * (2 * R) ^ (1 / 4 : ℝ) * (4 * D0 / ((d - c) * R ^ 2))) +
              (2 - σ) * (Cz * (2 * R) ^ (1 / 4 : ℝ) * (4 * D0 / ((d - c) * R ^ 2))) :=
            (add_le_add (hseg (-R) (by rw [abs_neg, abs_of_pos (by linarith)]))
              (hseg R (abs_of_pos (by linarith))))
          _ = 2 * (2 - σ) * (Cz * (2 * R) ^ (1 / 4 : ℝ) * (4 * D0 / ((d - c) * R ^ 2))) := by ring
      exact mul_le_mul_of_nonneg_left hsub_le (by positivity)
    -- Bound tends to 0 since R^(1/4) / R^2 = R^(-7/4) → 0
    have hcoeff_tendsto :
        Tendsto (fun R : ℝ ↦ (1 / (2 * Real.pi)) *
          (2 * (2 - σ) * (Cz * (2 * R) ^ (1 / 4 : ℝ) * (4 * D0 / ((d - c) * R ^ 2)))))
          atTop (𝓝 0) := by
      have hpow : Tendsto (fun R : ℝ ↦ R ^ (-(7 / 4 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 4)
      let K : ℝ := (1 / (2 * Real.pi)) * (2 * (2 - σ) * (Cz * (2 : ℝ) ^ (1 / 4 : ℝ) * (4 * D0 / (d - c))))
      have hK : Tendsto (fun R : ℝ ↦ K * R ^ (-(7 / 4 : ℝ))) atTop (𝓝 0) := by
        simpa using hpow.const_mul K
      refine hK.congr' ?_
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
      have hRpos : 0 < R := by linarith
      rw [Real.mul_rpow (by positivity) hRpos.le]
      have hRsq : R ^ (1 / 4 : ℝ) / R ^ 2 = R ^ (-(7 / 4 : ℝ)) := by
        rw [show (R ^ 2 : ℝ) = R ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hRpos]
        congr 1; norm_num
      have hdiv : 4 * D0 / ((d - c) * R ^ 2) = (4 * D0 / (d - c)) / R ^ 2 := div_mul_eq_div_div _ _ _
      dsimp [K]
      rw [hdiv, ← hRsq]
      ring
    refine squeeze_zero_norm' ?_ hcoeff_tendsto
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
    exact hbound_R R hR
  -- Pass to the limit R → ∞ on the left-hand side of hrect
  have ht2 : Tendsto (fun R : ℝ ↦ ∫ t : ℝ in (-R)..R, F ((2 : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, F ((2 : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hint2 tendsto_neg_atTop_atBot tendsto_id
  have htσ : Tendsto (fun R : ℝ ↦ ∫ t : ℝ in (-R)..R, F ((σ : ℂ) + (t : ℂ) * I))
      atTop (𝓝 (∫ t : ℝ, F ((σ : ℂ) + (t : ℂ) * I))) :=
    intervalIntegral_tendsto_integral hintσ tendsto_neg_atTop_atBot tendsto_id
  have hlhs : Tendsto (fun R : ℝ ↦
      (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-R)..R, F ((2 : ℂ) + (t : ℂ) * I)) -
      (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ in (-R)..R, F ((σ : ℂ) + (t : ℂ) * I)) - M₁)
      atTop (𝓝 ((1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, F ((2 : ℂ) + (t : ℂ) * I)) -
        (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, F ((σ : ℂ) + (t : ℂ) * I)) - M₁)) :=
    ((ht2.const_mul _).sub (htσ.const_mul _)).sub_const M₁
  have hzero : (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, F ((2 : ℂ) + (t : ℂ) * I)) -
      (1 / (2 * Real.pi : ℂ)) * (∫ t : ℝ, F ((σ : ℂ) + (t : ℂ) * I)) - M₁ = 0 :=
    tendsto_nhds_unique hlhs (hhoriz_zero.congr' (by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with R hR
      exact (hrect R hR).symm))
  linear_combination hzero

/-- Complex conjugation symmetry of `mellinEdge`. -/
theorem mellinEdge_conj {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (s : ℂ) :
    mellinEdge p q (starRingEnd ℂ s) = starRingEnd ℂ (mellinEdge p q s) := by
  unfold mellinEdge
  have hcp (x : ℝ) (hx : 0 < x) :
      (x : ℂ) ^ (starRingEnd ℂ s + 1) = starRingEnd ℂ ((x : ℂ) ^ (s + 1)) := by
    rw [← map_one (starRingEnd ℂ), ← map_add, Complex.cpow_conj]
    · simp
    · simp [Complex.arg_ofReal_of_nonneg hx.le, Real.pi_ne_zero.symm]
  rw [hcp q hq, hcp p hp, map_div₀, map_sub, map_mul, map_mul, map_add, map_one,
    Complex.conj_ofReal]

/-- Complex conjugation symmetry of `mellinTrap`. -/
theorem mellinTrap_conj {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (s : ℂ) : mellinTrap a b c d (starRingEnd ℂ s) = starRingEnd ℂ (mellinTrap a b c d s) := by
  have hb := ha.trans hab
  have hc := hb.trans_le hbc
  have hd := hc.trans hcd
  unfold mellinTrap
  rw [mellinEdge_conj hc hd, mellinEdge_conj ha hb, map_sub]

private lemma integrable_trapW_half_line (hRH : RiemannHypothesis)
    {a b c d δ η Cz : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (heq : b - a = d - c) (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη0 : 0 < η) (hη2 : η ≤ 1 / 2)
    (hCz : 0 < Cz)
    (hbdz : ∀ t : ℝ, 2 ≤ |t| →
      ‖negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Cz * (|t| + 2) ^ η) :
    let σ : ℝ := 1 / 2 + δ
    let f : ℝ → ℂ := fun t ↦
      negLogDerivZeta ((σ : ℂ) + (t : ℂ) * I) * mellinTrap a b c d ((σ : ℂ) + (t : ℂ) * I)
    let M : ℝ := Cz * (2 : ℝ) ^ η * (4 * d ^ (3 / 2 + δ) / (d - c))
    (∀ t : ℝ, 2 ≤ |t| → ‖f t‖ ≤ M * |t| ^ (η - 2)) ∧ Integrable f volume := by
  intro σ f M
  have hσ_gt : 1 / 2 < σ := by dsimp [σ]; linarith
  have hσ_lt1 : σ < 1 := by dsimp [σ]; linarith
  have hσ_pos : 0 < σ := by linarith
  have hd : 0 < d := ha.trans hab |>.trans_le hbc |>.trans hcd
  have hf_cont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hre : 1 / 2 < ((σ : ℂ) + (t : ℂ) * I).re := by simp [σ]; linarith
    have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [σ] at this; linarith
    have hd1 := differentiableAt_negLogDerivZeta hRH hre hne1
    have hd2 : DifferentiableAt ℂ (mellinTrap a b c d) ((σ : ℂ) + (t : ℂ) * I) :=
      (differentiableOn_mellinTrap ha hab hbc hcd).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [σ]; linarith))
    have hline : Continuous (fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I) :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact ContinuousAt.comp (g := fun s ↦ negLogDerivZeta s * mellinTrap a b c d s)
      (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I)
      (hd1.fun_mul hd2).continuousAt (hline.continuousAt (x := t))
  have hpt_tail : ∀ t : ℝ, 2 ≤ |t| → ‖f t‖ ≤ M * |t| ^ (η - 2) := by
    intro t ht2
    have ht0 : t ≠ 0 := by intro h; subst h; simp at ht2; linarith
    have htpos : 0 < |t| := abs_pos.mpr ht0
    have h1 := hbdz t ht2
    have h2 := norm_mellinTrap_le ha hab hbc hcd heq hσ_pos ht0
    have hpow2 : (|t| + 2) ^ η ≤ (2 : ℝ) ^ η * |t| ^ η := by
      rw [← Real.mul_rpow (by positivity) htpos.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hη0.le
    have hexp_d : σ + 1 = 3 / 2 + δ := by dsimp [σ]; ring
    rw [hexp_d] at h2
    have hrpow_div : |t| ^ η / t ^ 2 = |t| ^ (η - 2) := by
      rw [show t ^ 2 = |t| ^ (2 : ℝ) by rw [← sq_abs t]; norm_cast, ← Real.rpow_sub htpos]
    dsimp [f]
    rw [norm_mul]
    calc ‖negLogDerivZeta ((σ : ℂ) + (t : ℂ) * I)‖ * ‖mellinTrap a b c d ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ (Cz * (|t| + 2) ^ η) * (4 * d ^ (3 / 2 + δ) / ((d - c) * t ^ 2)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ (Cz * ((2 : ℝ) ^ η * |t| ^ η)) * (4 * d ^ (3 / 2 + δ) / ((d - c) * t ^ 2)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hCz.le) ?_
          have h1' : 0 ≤ d ^ (3 / 2 + δ) := Real.rpow_nonneg hd.le _
          have h2' : 0 < d - c := sub_pos.mpr hcd
          positivity
      _ = M * (|t| ^ η / t ^ 2) := by dsimp [M]; rw [div_mul_eq_div_div]; ring
      _ = M * |t| ^ (η - 2) := by rw [hrpow_div]
  refine ⟨hpt_tail, ?_⟩
  have hIoi2 : IntegrableOn f (Set.Ioi 2) volume := by
    have hdom := (integrableOn_Ioi_rpow_of_lt (by linarith : η - 2 < -1)
      (by norm_num : (0 : ℝ) < 2)).const_mul M
    refine hdom.mono' hf_cont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun t (ht : 2 < t) ↦ ?_))
    have habs : |t| = t := abs_of_pos (by linarith)
    simpa [habs] using hpt_tail t (by rw [habs]; linarith)
  have hIio2 : IntegrableOn f (Set.Iio (-2)) volume := by
    have hdom0 := (integrableOn_Ioi_rpow_of_lt (by linarith : η - 2 < -1)
      (by norm_num : (0 : ℝ) < 2)).const_mul M
    have hdom1 : IntegrableOn (fun t : ℝ ↦ M * (-t) ^ (η - 2)) (Set.Iio (-2)) volume := by
      have h1 : Integrable (Set.indicator (Set.Ioi (2 : ℝ)) fun t : ℝ ↦ M * t ^ (η - 2)) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr hdom0
      refine (integrable_indicator_iff measurableSet_Iio).mp (h1.comp_neg.congr (ae_of_all _ fun t ↦ ?_))
      by_cases ht : t < -2
      · simp [Set.indicator, ht, show (2 : ℝ) < -t by linarith]
      · simp [Set.indicator, ht, show ¬ (2 : ℝ) < -t by linarith]
    refine hdom1.mono' hf_cont.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iio).mpr (ae_of_all _ fun t (ht : t < -2) ↦ ?_))
    have habs : |t| = -t := abs_of_neg (by linarith)
    simpa [habs] using hpt_tail t (by rw [habs]; linarith)
  have hIcc2 : IntegrableOn f (Set.Icc (-2) 2) volume := hf_cont.continuousOn.integrableOn_Icc
  rw [← integrableOn_univ]
  have huniv : (Set.univ : Set ℝ) = (Set.Iio (-2) ∪ Set.Icc (-2) 2) ∪ Set.Ioi 2 := by
    ext t; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, true_iff]
    by_cases h1 : t < -2
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : t ≤ 2
      · exact Or.inl (Or.inr ⟨by linarith, h2⟩)
      · exact Or.inr (by linarith)
  rw [huniv]
  exact (hIio2.union hIcc2).union hIoi2

private theorem trapW_error_le_half_line_of_bound (hRH : RiemannHypothesis)
    {δ η Cz a b c d T : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη0 : 0 < η) (hη2 : η ≤ 1 / 2)
    (hCz : 0 < Cz)
    (hbdz : ∀ t : ℝ, 2 ≤ |t| →
      ‖negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ Cz * (|t| + 2) ^ η)
    (ha : 0 < a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d) (heq : b - a = d - c) (hT : 2 ≤ T) :
    |(∑ k ∈ Finset.Icc 1 ⌊d⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c d (k : ℝ)) -
      (c - b + (d - c))| ≤
    (1 / Real.pi) * ‖∫ t : ℝ in (0 : ℝ)..T,
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
          mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ +
    ((1 / Real.pi) * (Cz * (2 : ℝ) ^ η * 8)) * (d ^ (3 / 2 + δ) / ((d - c) * T ^ (1 - η))) := by
  set σ : ℝ := 1 / 2 + δ
  have hd : 0 < d := ha.trans hab |>.trans_le hbc |>.trans hcd
  set f : ℝ → ℂ := fun t ↦
    negLogDerivZeta ((σ : ℂ) + (t : ℂ) * I) * mellinTrap a b c d ((σ : ℂ) + (t : ℂ) * I)
  have hshift := trapW_contour_shift hRH ha hab hbc hcd heq hδ0 hδ4
  have hreal_eq : |(∑ k ∈ Finset.Icc 1 ⌊d⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c d (k : ℝ)) -
        (c - b + (d - c))| =
      (1 / (2 * Real.pi)) * ‖∫ t : ℝ, f t‖ := by
    have hcast : (((∑ k ∈ Finset.Icc 1 ⌊d⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c d (k : ℝ)) -
          (c - b + (d - c)) : ℝ) : ℂ) =
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, f t := by
      push_cast
      simpa [f, σ] using hshift
    calc |(∑ k ∈ Finset.Icc 1 ⌊d⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c d (k : ℝ)) -
            (c - b + (d - c))|
        = ‖(((∑ k ∈ Finset.Icc 1 ⌊d⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c d (k : ℝ)) -
            (c - b + (d - c)) : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = ‖(1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, f t‖ := by rw [hcast]
      _ = (1 / (2 * Real.pi)) * ‖∫ t : ℝ, f t‖ := by
          rw [norm_mul, norm_div, norm_one, Complex.norm_mul, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  set M : ℝ := Cz * (2 : ℝ) ^ η * (4 * d ^ (3 / 2 + δ) / (d - c))
  have hM_nn : 0 ≤ M := by
    have h1 : 0 ≤ d ^ (3 / 2 + δ) := Real.rpow_nonneg hd.le _
    have h2 : 0 < d - c := sub_pos.mpr hcd
    positivity
  obtain ⟨hpt_tail, hf_int⟩ :=
    integrable_trapW_half_line hRH ha hab hbc hcd heq hδ0 hδ4 hη0 hη2 hCz hbdz
  have hf_neg : ∀ t : ℝ, f (-t) = starRingEnd ℂ (f t) := by
    intro t
    have hconj : starRingEnd ℂ ((σ : ℂ) + (t : ℂ) * I) = (σ : ℂ) + ((-t : ℝ) : ℂ) * I := by
      simp [Complex.conj_ofReal]
    have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp [σ] at this; linarith
    dsimp [f]
    rw [← hconj, negLogDerivZeta_conj hne1, mellinTrap_conj ha hab hbc hcd, map_mul]
  have hfull_eq : ∫ t : ℝ, f t =
      starRingEnd ℂ (∫ t : ℝ in Set.Ioi 0, f t) + ∫ t : ℝ in Set.Ioi 0, f t := by
    have h_univ : ∫ t : ℝ, f t = ∫ t : ℝ in Set.Iic (0 : ℝ) ∪ Set.Ioi (0 : ℝ), f t := by
      rw [Set.Iic_union_Ioi, setIntegral_univ]
    rw [h_univ, setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn, integral_Iic_eq_integral_Iio]
    congr 1
    have hneg_eq : ∫ t : ℝ in Set.Iio (0 : ℝ), f t = ∫ t : ℝ in Set.Ioi (0 : ℝ), f (-t) := by
      rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
        ← integral_neg_eq_self (fun t : ℝ ↦ Set.indicator (Set.Iio 0) f t)]
      congr 1; ext t
      by_cases ht : 0 < t
      · simp [Set.indicator, ht, neg_lt_zero.mpr ht]
      · have hle : 0 ≤ -t := neg_nonneg.mpr (not_lt.mp ht)
        simp [Set.indicator, ht, not_lt.mpr hle]
    rw [hneg_eq]
    have hcongr : ∫ t : ℝ in Set.Ioi (0 : ℝ), f (-t) =
        ∫ t : ℝ in Set.Ioi (0 : ℝ), Complex.conjCLE (f t) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hf_neg t
    rw [hcongr]
    exact Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hf_int.integrableOn
  have hsplit_T : ∫ t : ℝ in Set.Ioi (0 : ℝ), f t =
      (∫ t : ℝ in (0 : ℝ)..T, f t) + ∫ t : ℝ in Set.Ioi T, f t := by
    have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) T ∪ Set.Ioi T :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hunion, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hf_int.integrableOn hf_int.integrableOn, ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ T)]
  have htail_bound : ‖∫ t : ℝ in Set.Ioi T, f t‖ ≤
      (Cz * (2 : ℝ) ^ η * 8) * (d ^ (3 / 2 + δ) / ((d - c) * T ^ (1 - η))) := by
    have hdom_T : IntegrableOn (fun t : ℝ ↦ M * t ^ (η - 2)) (Set.Ioi T) volume :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : η - 2 < -1) (by linarith : (0 : ℝ) < T)).const_mul M
    have hle1 : ‖∫ t : ℝ in Set.Ioi T, f t‖ ≤ ∫ t : ℝ in Set.Ioi T, M * t ^ (η - 2) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on hf_int.norm.integrableOn hdom_T measurableSet_Ioi fun t ht ↦ ?_
      change T < t at ht
      have hpos : 0 < t := lt_trans (by linarith) ht
      have habs : |t| = t := abs_of_pos hpos
      have h := hpt_tail t (by rw [habs]; linarith)
      rwa [habs] at h
    have heval : ∫ t : ℝ in Set.Ioi T, M * t ^ (η - 2) = M * (T ^ (η - 1) / (1 - η)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : η - 2 < -1) (by linarith : (0 : ℝ) < T)]
      have h1 : η - 2 + 1 = η - 1 := by ring
      rw [h1]
      have hne : 1 - η ≠ 0 := by linarith
      have hne2 : η - 1 ≠ 0 := by linarith
      field_simp [hne, hne2]
      ring
    have hT_inv : T ^ (η - 1) = 1 / T ^ (1 - η) := by
      rw [show η - 1 = -(1 - η) by ring, Real.rpow_neg (by linarith : (0 : ℝ) ≤ T), one_div]
    have hdiv_le : T ^ (η - 1) / (1 - η) ≤ 2 / T ^ (1 - η) := by
      have hdiv_eq : (1 : ℝ) / (T ^ (1 - η) * (1 - η)) = (1 / (1 - η)) / T ^ (1 - η) := by
        rw [div_div, mul_comm]
      rw [hT_inv, div_div, hdiv_eq]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith) _)
      rw [div_le_iff₀ (by linarith : 0 < 1 - η)]
      linarith
    calc ‖∫ t : ℝ in Set.Ioi T, f t‖
        ≤ M * (T ^ (η - 1) / (1 - η)) := heval ▸ hle1
      _ ≤ M * (2 / T ^ (1 - η)) := mul_le_mul_of_nonneg_left hdiv_le hM_nn
      _ = (Cz * (2 : ℝ) ^ η * 8) * (d ^ (3 / 2 + δ) / ((d - c) * T ^ (1 - η))) := by
          dsimp [M]; rw [div_mul_eq_div_div]; ring
  rw [hreal_eq]
  have hnorm_full : ‖∫ t : ℝ, f t‖ ≤
      2 * (‖∫ t : ℝ in (0 : ℝ)..T, f t‖ + ‖∫ t : ℝ in Set.Ioi T, f t‖) := by
    calc ‖∫ t : ℝ, f t‖
        = ‖starRingEnd ℂ (∫ t : ℝ in Set.Ioi 0, f t) + ∫ t : ℝ in Set.Ioi 0, f t‖ := by
          rw [hfull_eq]
      _ ≤ ‖starRingEnd ℂ (∫ t : ℝ in Set.Ioi 0, f t)‖ + ‖∫ t : ℝ in Set.Ioi 0, f t‖ :=
          norm_add_le _ _
      _ = 2 * ‖∫ t : ℝ in Set.Ioi 0, f t‖ := by rw [RCLike.norm_conj]; ring
      _ = 2 * ‖(∫ t : ℝ in (0 : ℝ)..T, f t) + ∫ t : ℝ in Set.Ioi T, f t‖ := by rw [hsplit_T]
      _ ≤ 2 * (‖∫ t : ℝ in (0 : ℝ)..T, f t‖ + ‖∫ t : ℝ in Set.Ioi T, f t‖) :=
          mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
  calc (1 / (2 * Real.pi)) * ‖∫ t : ℝ, f t‖
      ≤ (1 / (2 * Real.pi)) * (2 * (‖∫ t : ℝ in (0 : ℝ)..T, f t‖ + ‖∫ t : ℝ in Set.Ioi T, f t‖)) :=
        mul_le_mul_of_nonneg_left hnorm_full (by positivity)
    _ = (1 / Real.pi) * ‖∫ t : ℝ in (0 : ℝ)..T, f t‖ + (1 / Real.pi) * ‖∫ t : ℝ in Set.Ioi T, f t‖ := by
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]
    _ ≤ (1 / Real.pi) * ‖∫ t : ℝ in (0 : ℝ)..T, f t‖ +
        (1 / Real.pi) * ((Cz * (2 : ℝ) ^ η * 8) * (d ^ (3 / 2 + δ) / ((d - c) * T ^ (1 - η)))) :=
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left htail_bound (by positivity)))
    _ = (1 / Real.pi) * ‖∫ t : ℝ in (0 : ℝ)..T, f t‖ +
        ((1 / Real.pi) * (Cz * (2 : ℝ) ^ η * 8)) * (d ^ (3 / 2 + δ) / ((d - c) * T ^ (1 - η))) := by
        ring

/-- Half-line truncated error bound for `trapW` on `Re(s) = 1/2 + δ` under RH,
combining contour shift, conjugation symmetry, and tail truncation at `T ≥ 2`. -/
theorem trapW_error_le_half_line (hRH : RiemannHypothesis)
    {δ η : ℝ} (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4) (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∃ C > 0, ∀ {a b c d T : ℝ}, 0 < a → a < b → b ≤ c → c < d → b - a = d - c → 2 ≤ T →
      |(∑ k ∈ Finset.Icc 1 ⌊d⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c d (k : ℝ)) -
        (c - b + (d - c))| ≤
      (1 / Real.pi) * ‖∫ t : ℝ in (0 : ℝ)..T,
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
            mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ +
      C * (d ^ (3 / 2 + δ) / ((d - c) * T ^ (1 - η))) := by
  obtain ⟨Cz, hCz, hbdz⟩ := norm_negLogDerivZeta_bound_of_RH hRH (σ₀ := 1 / 2 + δ) (by linarith) hη0
  refine ⟨(1 / Real.pi) * (Cz * (2 : ℝ) ^ η * 8), by positivity, ?_⟩
  intro a b c d T ha hab hbc hcd heq hT
  exact trapW_error_le_half_line_of_bound hRH hδ0 hδ4 hη0 hη2 hCz
    (fun t ht2 ↦ hbdz le_rfl (Or.inl ht2)) ha hab hbc hcd heq hT

/-- Uniform-in-`δ` half-line Perron bound for `0 < δ ≤ 1/4` using `norm_negLogDerivZeta_uniform_RH`. -/
theorem trapW_error_le_half_line_uniform (hRH : RiemannHypothesis)
    {η : ℝ} (hη0 : 0 < η) (hη2 : η ≤ 1 / 2) :
    ∃ C > 0, ∀ {δ a b c d T : ℝ}, 0 < δ → δ ≤ 1 / 4 →
      0 < a → a < b → b ≤ c → c < d → b - a = d - c → 2 ≤ T →
      |(∑ k ∈ Finset.Icc 1 ⌊d⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c d (k : ℝ)) -
        (c - b + (d - c))| ≤
      (1 / Real.pi) * ‖∫ t : ℝ in (0 : ℝ)..T,
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
            mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ +
      (C / δ) * (d ^ (3 / 2 + δ) / ((d - c) * T ^ (1 - η))) := by
  obtain ⟨Cu, hCu, hbdu⟩ := norm_negLogDerivZeta_uniform_RH hRH
  set C0 : ℝ := Cu * (1 / η + 1)
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  refine ⟨(1 / Real.pi) * (C0 * (2 : ℝ) ^ η * 8), by positivity, ?_⟩
  intro δ a b c d T hδ0 hδ4 ha hab hbc hcd heq hT
  have hbdz : ∀ t : ℝ, 2 ≤ |t| →
      ‖negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ (C0 / δ) * (|t| + 2) ^ η := by
    intro t ht2
    have hs1 : ((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this; rw [this, abs_zero] at ht2; linarith
    have hu := hbdu (σ := 1 / 2 + δ) (t := t) (by linarith) (by linarith) hs1
    have hlog_le : Real.log (|t| + 2) ≤ (|t| + 2) ^ η / η := by
      have hpos : 0 < |t| + 2 := by linarith [abs_nonneg t]
      have h1 : Real.log ((|t| + 2) ^ η) ≤ (|t| + 2) ^ η - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos η)
      rw [Real.log_rpow hpos] at h1
      rw [le_div_iff₀ hη0]; linarith
    have hdist_ge : (2 : ℝ) ≤ ‖(((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
      have him := Complex.abs_im_le_norm (((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I)
      have him_eq : (((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I).im = t := by simp
      rw [him_eq] at him
      exact ht2.trans him
    have hinv_le : 1 / ‖(((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ (1 / δ) * (|t| + 2) ^ η := by
      have h1 : 1 / ‖(((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos hdist_ge
      have h2 : (1 / 2 : ℝ) ≤ 1 / δ := one_div_le_one_div_of_le hδ0 (by linarith)
      have h3 : (1 : ℝ) ≤ (|t| + 2) ^ η := Real.one_le_rpow (by linarith [abs_nonneg t]) hη0.le
      calc 1 / ‖(((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 1 / δ := h1.trans h2
        _ = (1 / δ) * 1 := (mul_one _).symm
        _ ≤ (1 / δ) * (|t| + 2) ^ η := mul_le_mul_of_nonneg_left h3 (by positivity)
    have hterm1 : Real.log (|t| + 2) / (1 / 2 + δ - 1 / 2) ≤ (1 / (η * δ)) * (|t| + 2) ^ η := by
      rw [show (1 / 2 : ℝ) + δ - 1 / 2 = δ by ring]
      calc Real.log (|t| + 2) / δ ≤ ((|t| + 2) ^ η / η) / δ := div_le_div_of_nonneg_right hlog_le hδ0.le
        _ = (1 / (η * δ)) * (|t| + 2) ^ η := by ring
    calc ‖negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖
        ≤ Cu * (Real.log (|t| + 2) / (1 / 2 + δ - 1 / 2) +
            1 / ‖(((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖) := hu
      _ ≤ Cu * ((1 / (η * δ)) * (|t| + 2) ^ η + (1 / δ) * (|t| + 2) ^ η) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hinv_le) hCu.le
      _ = (C0 / δ) * (|t| + 2) ^ η := by dsimp [C0]; field_simp [hη0.ne', hδ0.ne']
  have hmain := trapW_error_le_half_line_of_bound hRH hδ0 hδ4 hη0 hη2 (by positivity : 0 < C0 / δ)
    hbdz ha hab hbc hcd heq hT
  have hcoeff : (1 / Real.pi) * ((C0 / δ) * (2 : ℝ) ^ η * 8) =
      (1 / Real.pi) * (C0 * (2 : ℝ) ^ η * 8) / δ := by ring
  rwa [hcoeff] at hmain

end GouQualitativeRatiosSquareIntervals
