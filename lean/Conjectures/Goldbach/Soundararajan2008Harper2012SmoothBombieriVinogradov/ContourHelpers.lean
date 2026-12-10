import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError
import Conjectures.Goldbach.KcShiftLem142LargeSieveShortFrequency.Core

namespace SoundararajanHarperBV

open Complex Finset MeasureTheory Set Filter
open scoped BigOperators Classical Topology Interval

/-- Sharp-vs-cutoff error requiring the coefficient bound only on `X < n ≤ X + h`. -/
theorem norm_cutoff_sub_sharp_Ico (a : ℕ → ℂ) (X : ℕ) {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, X < n → (n : ℝ) ≤ (X : ℝ) + h → ‖a n‖ ≤ M) :
    ‖(∑' n, a n * GoldbachSmoothing.cutoff (X : ℝ) h n) - ∑ n ∈ Finset.range (X + 1), a n‖ ≤
      h * M := by
  let B := ⌊(X : ℝ) + h⌋₊
  have hXB : X ≤ B := Nat.le_floor (le_add_of_nonneg_right hh.le)
  have hB : (B : ℝ) ≤ (X : ℝ) + h := Nat.floor_le (by positivity)
  have hfinite : (∑' n, a n * GoldbachSmoothing.cutoff (X : ℝ) h n) =
      ∑ n ∈ Finset.range (B + 1), a n * GoldbachSmoothing.cutoff (X : ℝ) h n := by
    apply tsum_eq_sum
    intro n hn
    have hnB : B + 1 ≤ n := by
      rw [Finset.mem_range] at hn
      omega
    have hnBR : (B : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hnB
    have htop : (X : ℝ) + h < (B : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [GoldbachSmoothing.cutoff_eq_zero hh.le (htop.le.trans hnBR), mul_zero]
  have hbelow : (∑ n ∈ Finset.range (X + 1), a n * GoldbachSmoothing.cutoff (X : ℝ) h n) =
      ∑ n ∈ Finset.range (X + 1), a n := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnX : n ≤ X := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    rw [GoldbachSmoothing.cutoff_eq_one hh (by exact_mod_cast hnX), mul_one]
  have hcount : ((Finset.Ico (X + 1) (B + 1)).card : ℝ) ≤ h := by
    rw [Nat.card_Ico, Nat.add_sub_add_right, Nat.cast_sub hXB]
    linarith
  rw [hfinite, ← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hXB 1),
    hbelow, add_sub_cancel_left]
  calc
    _ ≤ ∑ n ∈ Finset.Ico (X + 1) (B + 1), ‖a n * GoldbachSmoothing.cutoff (X : ℝ) h n‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Ico (X + 1) (B + 1), M := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hnX : X < n := Nat.lt_of_succ_le (Finset.mem_Ico.mp hn).1
      have hnB : n ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hn).2
      have hnBR : (n : ℝ) ≤ (B : ℝ) := by exact_mod_cast hnB
      rw [norm_mul]
      calc
        _ ≤ ‖a n‖ * 1 :=
          mul_le_mul_of_nonneg_left (GoldbachSmoothing.norm_cutoff_le_one X hh n) (norm_nonneg _)
        _ ≤ M := by simpa only [mul_one] using ha n hnX (hnBR.trans hB)
    _ = ((Finset.Ico (X + 1) (B + 1)).card : ℝ) * M := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcount hM

/-- Kernel interval bound when `-1 < s.re ≤ 0` and `s ≠ 0`. -/
theorem norm_kernel_le_neg {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ}
    (hs1 : -1 < s.re) (hs0 : s.re ≤ 0) (hne : s ≠ 0) :
    ‖GoldbachSmoothing.kernel x h s‖ ≤ x ^ s.re / ‖s‖ := by
  have hker : GoldbachSmoothing.kernel x h s = (∫ y in x..x + h, (y : ℂ) ^ s) / ((h : ℂ) * s) := by
    rw [integral_cpow (Or.inl hs1), div_div, GoldbachSmoothing.kernel]
    congr 1
    ring
  have hb : ∀ y ∈ uIoc x (x + h), ‖(y : ℂ) ^ s‖ ≤ x ^ s.re := by
    intro y hy
    rw [uIoc_of_le (le_add_of_nonneg_right hh.le)] at hy
    have hy0 : 0 < y := hx.trans hy.1
    rw [norm_cpow_eq_rpow_re_of_pos hy0]
    exact Real.rpow_le_rpow_of_nonpos hx hy.1.le hs0
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [show x + h - x = h by ring, abs_of_pos hh] at hi
  rw [hker, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
  calc
    _ ≤ x ^ s.re * h / (h * ‖s‖) :=
      div_le_div_of_nonneg_right hi (mul_nonneg hh.le (norm_nonneg s))
    _ = x ^ s.re / ‖s‖ := by field_simp [hh.ne', norm_ne_zero_iff.mpr hne]

private noncomputable def kRem (x h : ℝ) (w : ℂ) : ℂ :=
  (((x + h : ℝ) : ℂ) * dslope (fun u : ℂ => ((x + h : ℝ) : ℂ) ^ u) 0 w -
    (x : ℂ) * dslope (fun u : ℂ => (x : ℂ) ^ u) 0 w - (h : ℂ)) / ((h : ℂ) * (w + 1))

private theorem kRem_add_inv_eq_kernel {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {w : ℂ}
    (hw0 : w ≠ 0) (hw1 : w + 1 ≠ 0) :
    kRem x h w + 1 / w = GoldbachSmoothing.kernel x h w := by
  have hxC : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hxhC : ((x + h : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (add_pos hx hh).ne'
  have hd1 : dslope (fun u : ℂ => ((x + h : ℝ) : ℂ) ^ u) 0 w =
      (((x + h : ℝ) : ℂ) ^ w - 1) / w := by
    rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, cpow_zero]
  have hd2 : dslope (fun u : ℂ => (x : ℂ) ^ u) 0 w = ((x : ℂ) ^ w - 1) / w := by
    rw [dslope_of_ne _ hw0, slope_def_field, sub_zero, cpow_zero]
  have hp1 : ((x + h : ℝ) : ℂ) ^ (w + 1) = ((x + h : ℝ) : ℂ) ^ w * ((x + h : ℝ) : ℂ) := by
    rw [cpow_add _ _ hxhC, cpow_one]
  have hp2 : (x : ℂ) ^ (w + 1) = (x : ℂ) ^ w * (x : ℂ) := by
    rw [cpow_add _ _ hxC, cpow_one]
  unfold kRem GoldbachSmoothing.kernel
  rw [hd1, hd2, hp1, hp2]
  push_cast
  field_simp [hhC, hw0, hw1]
  ring

private theorem differentiable_dslope_cpow {a : ℝ} (ha : 0 < a) :
    Differentiable ℂ (dslope (fun u : ℂ => (a : ℂ) ^ u) 0) := by
  have haC : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hbase : DifferentiableOn ℂ (fun u : ℂ => (a : ℂ) ^ u) Set.univ := by
    have heq : (fun u : ℂ => (a : ℂ) ^ u) = fun u : ℂ => Complex.exp (Complex.log (a : ℂ) * u) := by
      funext u
      rw [cpow_def_of_ne_zero haC]
    rw [heq]
    exact (by fun_prop : Differentiable ℂ (fun u : ℂ => Complex.exp (Complex.log (a : ℂ) * u))).differentiableOn
  have hd : DifferentiableOn ℂ (dslope (fun u : ℂ => (a : ℂ) ^ u) 0) Set.univ :=
    (Complex.differentiableOn_dslope (isOpen_univ.mem_nhds (mem_univ (0 : ℂ)))).mpr hbase
  exact differentiableOn_univ.mp hd

private theorem differentiableAt_kRem {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {w : ℂ}
    (hw : -1 < w.re) : DifferentiableAt ℂ (kRem x h) w := by
  have hhC : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hw1 : w + 1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith
  have hd1 := (differentiable_dslope_cpow (add_pos hx hh) w).const_mul ((x + h : ℝ) : ℂ)
  have hd2 := (differentiable_dslope_cpow hx w).const_mul (x : ℂ)
  have hnum : DifferentiableAt ℂ
      (fun u : ℂ => ((x + h : ℝ) : ℂ) * dslope (fun t : ℂ => ((x + h : ℝ) : ℂ) ^ t) 0 u -
        (x : ℂ) * dslope (fun t : ℂ => (x : ℂ) ^ t) 0 u - (h : ℂ)) w :=
    (hd1.sub hd2).sub (differentiableAt_const _)
  have hden : DifferentiableAt ℂ (fun u : ℂ => (h : ℂ) * (u + 1)) w :=
    (differentiableAt_id.add_const (1 : ℂ)).const_mul (h : ℂ)
  exact hnum.div hden (mul_ne_zero hhC hw1)

private theorem LSeries_term_twisted_shift {q : ℕ} (χ : DirichletCharacter ℂ q) (z w : ℂ) (n : ℕ) :
    LSeries.term (fun k => GoldbachSmoothing.twistedCoefficient χ k * ((k : ℂ) ^ (-z))) w n =
      LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (z + w) n := by
  by_cases hn : n = 0
  · subst hn
    simp
  · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, cpow_neg, cpow_add _ _ hnC]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_assoc]

private theorem log_q_two_add_abs_add_le {q : ℝ} (hq : 1 ≤ q) (t u : ℝ) :
    Real.log (q * (2 + |t + u|)) ≤ Real.log (q * (2 + |t|)) + Real.log (1 + |u|) := by
  have hle : q * (2 + |t + u|) ≤ (q * (2 + |t|)) * (1 + |u|) := by
    have habs : |t + u| ≤ |t| + |u| := abs_add_le t u
    have h3 : 2 + |t + u| ≤ (2 + |t|) * (1 + |u|) := by
      nlinarith [abs_nonneg t, abs_nonneg u, mul_nonneg (abs_nonneg t) (abs_nonneg u)]
    calc
      q * (2 + |t + u|) ≤ q * ((2 + |t|) * (1 + |u|)) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      _ = (q * (2 + |t|)) * (1 + |u|) := by ring
  have hpos1 : 0 < q * (2 + |t + u|) := by
    have := KcKer.one_le_qt q hq _ (abs_nonneg (t + u))
    linarith
  have hpos2 : 0 < q * (2 + |t|) := by
    have := KcKer.one_le_qt q hq _ (abs_nonneg t)
    linarith
  have hpos3 : 0 < 1 + |u| := by linarith [abs_nonneg u]
  calc
    Real.log (q * (2 + |t + u|)) ≤ Real.log ((q * (2 + |t|)) * (1 + |u|)) :=
      Real.log_le_log hpos1 hle
    _ = Real.log (q * (2 + |t|)) + Real.log (1 + |u|) :=
      Real.log_mul hpos2.ne' hpos3.ne'

private theorem integral_inv_sq_le {U T : ℝ} (hU : 0 < U) (hUT : U ≤ T) :
    (∫ u : ℝ in U..T, (1 : ℝ) / u ^ 2) ≤ 1 / U := by
  have hT : 0 < T := hU.trans_le hUT
  have hint : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u ^ 2) volume U T := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    rw [uIcc_of_le hUT] at hu
    have hu0 : u ≠ 0 := (hU.trans_le hu.1).ne'
    exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
  have hderiv : ∀ u ∈ Set.uIcc U T,
      HasDerivAt (fun t : ℝ => -(t⁻¹)) ((1 : ℝ) / u ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hUT] at hu
    have hu0 : u ≠ 0 := (hU.trans_le hu.1).ne'
    have h1 : HasDerivAt (fun t : ℝ => t⁻¹) (-(u ^ 2)⁻¹) u := hasDerivAt_inv hu0
    simpa only [neg_neg, one_div] using h1.fun_neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpos : 0 ≤ T⁻¹ := inv_nonneg.mpr hT.le
  rw [one_div]
  linarith

private theorem integral_log_two_mul_div_sq_le {U T : ℝ} (hU : 1 ≤ U) (hUT : U ≤ T) :
    (∫ u : ℝ in U..T, Real.log (2 * u) / u ^ 2) ≤ (Real.log (2 * U) + 1) / U := by
  have hU0 : 0 < U := by linarith
  have hT0 : 0 < T := hU0.trans_le hUT
  have hint : IntervalIntegrable (fun u : ℝ => Real.log (2 * u) / u ^ 2) volume U T := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    rw [uIcc_of_le hUT] at hu
    have hu0 : u ≠ 0 := (hU0.trans_le hu.1).ne'
    have h2u : 2 * u ≠ 0 := mul_ne_zero two_ne_zero hu0
    have hlog : ContinuousAt (fun t : ℝ => Real.log (2 * t)) u :=
      (Real.continuousAt_log h2u).comp (continuousAt_const.mul continuousAt_id)
    exact (hlog.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
  have hderiv : ∀ u ∈ Set.uIcc U T,
      HasDerivAt (fun t : ℝ => -(Real.log (2 * t) + 1) / t) (Real.log (2 * u) / u ^ 2) u := by
    intro u hu
    rw [uIcc_of_le hUT] at hu
    have hu0 : u ≠ 0 := (hU0.trans_le hu.1).ne'
    have h2u : 2 * u ≠ 0 := mul_ne_zero two_ne_zero hu0
    have hlin : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
      simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (2 * t)) ((2 * u)⁻¹ * 2) u :=
      (Real.hasDerivAt_log h2u).comp u hlin
    have hnum : HasDerivAt (fun t : ℝ => -(Real.log (2 * t) + 1)) (-((2 * u)⁻¹ * 2)) u :=
      (hlog.add_const (1 : ℝ)).fun_neg
    have hid : HasDerivAt (fun t : ℝ => t) 1 u := hasDerivAt_id u
    have hq := hnum.fun_div hid hu0
    convert hq using 1
    field_simp [hu0]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hlogT : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hnonneg : 0 ≤ (Real.log (2 * T) + 1) / T := div_nonneg (by linarith) hT0.le
  rw [neg_div, neg_div, sub_neg_eq_add]
  linarith

private theorem shifted_half_integral_le {f : ℝ → ℝ} {η yR U T Lz LY K : ℝ}
    (hη : 0 < η) (hU : 1 ≤ U) (hUT : U ≤ T) (hUyR : U ≤ yR) (hLY : 0 ≤ LY) (hLz : 0 ≤ Lz)
    (hK : 0 ≤ K) (hLYeq : LY = Real.log yR) (hf : Continuous f)
    (hf1 : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u ≤ (K / η) * yR ^ (-η) * (Lz + 1))
    (hf2 : ∀ u ∈ Set.Icc (1 : ℝ) U, f u ≤ K * yR ^ (-η) * (Lz + LY + 1) * u⁻¹)
    (hf3 : ∀ u ∈ Set.Icc U T,
      f u ≤ (4 * K * yR ^ (-η) * U) * (Lz * ((1 : ℝ) / u ^ 2) + Real.log (2 * u) / u ^ 2)) :
    (∫ u : ℝ in (0 : ℝ)..T, f u) ≤
      (K / η + 9 * K) * yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by
  have hU0 : 0 < U := by linarith
  have hyR0 : 0 < yR := hU0.trans_le hUyR
  have hyRn : 0 ≤ yR ^ (-η) := Real.rpow_nonneg hyR0.le _
  have hsplit : (∫ u : ℝ in (0 : ℝ)..T, f u) =
      (∫ u : ℝ in (0 : ℝ)..1, f u) + (∫ u : ℝ in (1 : ℝ)..U, f u) +
        (∫ u : ℝ in U..T, f u) := by
    have h01 := hf.intervalIntegrable (μ := volume) 0 1
    have h1U := hf.intervalIntegrable (μ := volume) 1 U
    have hUTi := hf.intervalIntegrable (μ := volume) U T
    have h0U := hf.intervalIntegrable (μ := volume) 0 U
    rw [intervalIntegral.integral_add_adjacent_intervals h01 h1U,
      intervalIntegral.integral_add_adjacent_intervals h0U hUTi]
  rw [hsplit]
  have hI1 : (∫ u : ℝ in (0 : ℝ)..1, f u) ≤
      (K / η) * yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hf.intervalIntegrable (μ := volume) 0 1) intervalIntegrable_const hf1
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at hmono
    have hfac : Lz + 1 ≤ (Lz + LY + 1) * (LY + 1) := by nlinarith
    calc
      (∫ u : ℝ in (0 : ℝ)..1, f u) ≤ (K / η) * yR ^ (-η) * (Lz + 1) := hmono
      _ ≤ (K / η) * yR ^ (-η) * ((Lz + LY + 1) * (LY + 1)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (K / η) * yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by ring
  have hI2 : (∫ u : ℝ in (1 : ℝ)..U, f u) ≤
      K * yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by
    have hint_inv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 1 U := by
      refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [uIcc_of_le hU] at hu
      exact (continuousAt_inv₀ (by linarith [hu.1])).continuousWithinAt
    have hmono := intervalIntegral.integral_mono_on hU (hf.intervalIntegrable (μ := volume) 1 U)
      (hint_inv.const_mul (K * yR ^ (-η) * (Lz + LY + 1))) hf2
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hU0, div_one] at hmono
    have hlogU : Real.log U ≤ LY + 1 := by
      rw [hLYeq]
      have := Real.log_le_log hU0 hUyR
      linarith
    exact hmono.trans (mul_le_mul_of_nonneg_left hlogU (by positivity))
  have hI3 : (∫ u : ℝ in U..T, f u) ≤
      (8 * K) * yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by
    have hint1 : IntervalIntegrable (fun u : ℝ => (1 : ℝ) / u ^ 2) volume U T := by
      refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [uIcc_of_le hUT] at hu
      have hu0 : u ≠ 0 := (hU0.trans_le hu.1).ne'
      exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
    have hint2 : IntervalIntegrable (fun u : ℝ => Real.log (2 * u) / u ^ 2) volume U T := by
      refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [uIcc_of_le hUT] at hu
      have hu0 : u ≠ 0 := (hU0.trans_le hu.1).ne'
      have h2u : 2 * u ≠ 0 := mul_ne_zero two_ne_zero hu0
      exact (((Real.continuousAt_log h2u).comp (continuousAt_const.mul continuousAt_id)).div
        (continuousAt_id.pow 2) (pow_ne_zero 2 hu0)).continuousWithinAt
    have hmaj := ((hint1.const_mul Lz).add hint2).const_mul (4 * K * yR ^ (-η) * U)
    have hmono := intervalIntegral.integral_mono_on hUT (hf.intervalIntegrable (μ := volume) U T)
      hmaj hf3
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hint1.const_mul Lz) hint2,
      intervalIntegral.integral_const_mul] at hmono
    have h1 := integral_inv_sq_le hU0 hUT
    have h2 := integral_log_two_mul_div_sq_le hU hUT
    have hsum : Lz * (∫ u : ℝ in U..T, (1 : ℝ) / u ^ 2) +
        (∫ u : ℝ in U..T, Real.log (2 * u) / u ^ 2) ≤
        (Lz + Real.log (2 * U) + 1) / U := by
      have h1' := mul_le_mul_of_nonneg_left h1 hLz
      have hcomb : Lz * (1 / U) + (Real.log (2 * U) + 1) / U =
          (Lz + Real.log (2 * U) + 1) / U := by
        field_simp [hU0.ne']
        ring
      linarith
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hlog2U : Real.log (2 * U) ≤ LY + 1 := by
      rw [Real.log_mul two_ne_zero hU0.ne', hLYeq]
      have := Real.log_le_log hU0 hUyR
      linarith
    have hfac : Lz + Real.log (2 * U) + 1 ≤ 2 * (Lz + LY + 1) * (LY + 1) := by
      nlinarith
    calc
      (∫ u : ℝ in U..T, f u)
          ≤ (4 * K * yR ^ (-η) * U) * ((Lz + Real.log (2 * U) + 1) / U) :=
        hmono.trans (mul_le_mul_of_nonneg_left hsum (by positivity))
      _ = 4 * K * yR ^ (-η) * (Lz + Real.log (2 * U) + 1) := by field_simp [hU0.ne']
      _ ≤ 4 * K * yR ^ (-η) * (2 * (Lz + LY + 1) * (LY + 1)) :=
        mul_le_mul_of_nonneg_left hfac (by positivity)
      _ = (8 * K) * yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by ring
  linarith

private theorem shifted_left_vertical_le {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {Y : ℕ} (hY : 2 ≤ Y) {z : ℂ} (hz1 : 1 / 2 + 2 * η ≤ z.re) (hz2 : z.re ≤ 3 / 2)
    {T : ℝ} (hTU : (Y : ℝ) / ((Y : ℝ) ^ ((1 : ℝ) / 2 + η)) ≤ T) :
    ‖∫ u : ℝ in (-T)..T,
        (-logDeriv χ.LFunction (z + (((-η : ℝ) : ℂ) + (u : ℂ) * I))) *
          GoldbachSmoothing.kernel (Y : ℝ) ((Y : ℝ) ^ ((1 : ℝ) / 2 + η))
            (((-η : ℝ) : ℂ) + (u : ℂ) * I)‖ ≤
      2 * (KcKer.ldK η / η + 9 * KcKer.ldK η) * (Y : ℝ) ^ (-η) *
        (Real.log ((q : ℝ) * (2 + |z.im|)) + Real.log (Y : ℝ) + 1) *
        (Real.log (Y : ℝ) + 1) := by
  let yR : ℝ := (Y : ℝ)
  let h : ℝ := yR ^ ((1 : ℝ) / 2 + η)
  let U : ℝ := yR / h
  let Lz : ℝ := Real.log ((q : ℝ) * (2 + |z.im|))
  let LY : ℝ := Real.log yR
  let K : ℝ := KcKer.ldK η
  let w (u : ℝ) : ℂ := ((-η : ℝ) : ℂ) + (u : ℂ) * I
  let F (u : ℝ) : ℂ := (-logDeriv χ.LFunction (z + w u)) * GoldbachSmoothing.kernel yR h (w u)
  have hyR2 : 2 ≤ yR := by dsimp [yR]; exact_mod_cast hY
  have hyR0 : 0 < yR := by linarith
  have hyR1 : 1 ≤ yR := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hh1 : 1 ≤ h := Real.one_le_rpow hyR1 (by linarith)
  have hh0 : 0 < h := by linarith
  have hhyR : h ≤ yR :=
    (Real.rpow_le_rpow_of_exponent_le hyR1 (by linarith)).trans_eq (Real.rpow_one yR)
  have hUeq : U = yR ^ ((1 : ℝ) / 2 - η) := by
    dsimp [U, h]
    rw [show (1 : ℝ) / 2 - η = 1 - ((1 : ℝ) / 2 + η) by ring, Real.rpow_sub hyR0, Real.rpow_one]
  have hU1 : 1 ≤ U := by
    rw [hUeq]
    exact Real.one_le_rpow hyR1 (by linarith)
  have hU0 : 0 < U := by linarith
  have hUyR : U ≤ yR := div_le_self hyR0.le hh1
  have hT0 : 0 ≤ T := (by linarith : (0 : ℝ) ≤ U).trans hTU
  have hLY : 0 ≤ LY := Real.log_nonneg hyR1
  have hLz : 0 ≤ Lz := Real.log_nonneg (KcKer.one_le_qt _ hq1 _ (abs_nonneg _))
  have hK : 0 ≤ K := (KcKer.ldK_pos hη).le
  have hw_ne0 (u : ℝ) : w u ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [w] at this
    linarith
  have hw_ne1 (u : ℝ) : w u + 1 ≠ 0 := by
    intro he
    have := congrArg Complex.re he
    simp [w] at this
    linarith
  have hFcont : Continuous F := by
    have hwcont : Continuous w := continuous_const.add (continuous_ofReal.mul continuous_const)
    have hzwcont : Continuous (fun u : ℝ => z + w u) := continuous_const.add hwcont
    have hphi : Continuous (fun u : ℝ => -logDeriv χ.LFunction (z + w u)) := by
      refine continuous_iff_continuousAt.mpr fun u => ?_
      have hre : 1 / 2 < (z + w u).re := by
        simp only [w, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
        linarith
      have hld := (KcKer.logDeriv_differentiableAt q χ hχ (z + w u) hre).continuousAt
      exact (ContinuousAt.comp (f := fun t : ℝ => z + w t) hld hzwcont.continuousAt).neg
    have hker : Continuous (fun u : ℝ => GoldbachSmoothing.kernel yR h (w u)) := by
      have hshift : Continuous (fun u : ℝ => w u + 1) := hwcont.add continuous_const
      have hp (b : ℝ) (hb : 0 < b) : Continuous (fun u : ℝ => (b : ℂ) ^ (w u + 1)) := by
        simp_rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hb.ne')]
        exact Complex.continuous_exp.comp (continuous_const.mul hshift)
      unfold GoldbachSmoothing.kernel
      refine ((hp (yR + h) (add_pos hyR0 hh0)).sub (hp yR hyR0)).div
        ((continuous_const.mul hwcont).mul hshift) fun u => ?_
      exact mul_ne_zero (mul_ne_zero (ofReal_ne_zero.mpr hh0.ne') (hw_ne0 u)) (hw_ne1 u)
    exact hphi.mul hker
  have hphi_bd (v : ℝ) : ‖-logDeriv χ.LFunction (z + w v)‖ ≤ K * (Lz + Real.log (1 + |v|)) := by
    rw [norm_neg]
    have hre1 : 1 / 2 + η ≤ (z + w v).re := by
      simp only [w, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      linarith
    have hre2 : (z + w v).re ≤ 2 := by
      simp only [w, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero]
      linarith
    have hld := KcKer.ld_nonprincipal η hη q χ hχ (z + w v) hre1 hre2
    have him : (z + w v).im = z.im + v := by
      simp [w]
    rw [him] at hld
    exact hld.trans (mul_le_mul_of_nonneg_left (log_q_two_add_abs_add_le hq1 z.im v) hK)
  have hker_neg (v : ℝ) : ‖GoldbachSmoothing.kernel yR h (w v)‖ ≤ yR ^ (-η) / ‖w v‖ := by
    have hre : (w v).re = -η := by simp [w]
    simpa only [hre] using
      norm_kernel_le_neg hyR0 hh0 (s := w v) (by rw [hre]; linarith) (by rw [hre]; linarith)
        (hw_ne0 v)
  have hker_tail (v : ℝ) (hv : v ≠ 0) :
      ‖GoldbachSmoothing.kernel yR h (w v)‖ ≤ 4 * yR ^ (-η) * U / |v| ^ 2 := by
    have hre : (w v).re = -η := by simp [w]
    have him : (w v).im = v := by simp [w]
    have h1 : |v| ≤ ‖w v‖ := by simpa only [him] using Complex.abs_im_le_norm (w v)
    have h2 : |v| ≤ ‖w v + 1‖ := by
      have : (w v + 1).im = v := by simp [w]
      simpa only [this] using Complex.abs_im_le_norm (w v + 1)
    have hnum : (yR + h) ^ (-η + 1) + yR ^ (-η + 1) ≤ 4 * yR ^ (-η + 1) := by
      have h2p : (2 : ℝ) ^ (-η + 1) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq (Real.rpow_one 2)
      have hxh : (yR + h) ^ (-η + 1) ≤ 2 * yR ^ (-η + 1) := by
        calc
          (yR + h) ^ (-η + 1) ≤ (2 * yR) ^ (-η + 1) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
          _ = (2 : ℝ) ^ (-η + 1) * yR ^ (-η + 1) := Real.mul_rpow (by norm_num) hyR0.le
          _ ≤ 2 * yR ^ (-η + 1) :=
            mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hyR0.le _)
      have hypos : 0 ≤ yR ^ (-η + 1) := Real.rpow_nonneg hyR0.le _
      linarith
    have hden : h * |v| ^ 2 ≤ h * ‖w v‖ * ‖w v + 1‖ := by
      calc
        h * |v| ^ 2 = h * (|v| * |v|) := by rw [pow_two]
        _ ≤ h * (‖w v‖ * ‖w v + 1‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)) hh0.le
        _ = h * ‖w v‖ * ‖w v + 1‖ := by ring
    have hvpos : 0 < |v| := abs_pos.mpr hv
    have hrpow : yR ^ (-η + 1) = yR ^ (-η) * yR := Real.rpow_add_one hyR0.ne' (-η)
    calc
      ‖GoldbachSmoothing.kernel yR h (w v)‖
          ≤ ((yR + h) ^ (-η + 1) + yR ^ (-η + 1)) / (h * ‖w v‖ * ‖w v + 1‖) := by
        simpa only [hre] using GoldbachSmoothing.norm_kernel_le_tail hyR0 hh0 (s := w v)
      _ ≤ (4 * yR ^ (-η + 1)) / (h * |v| ^ 2) :=
        (div_le_div_of_nonneg_right hnum (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      _ = 4 * yR ^ (-η) * U / |v| ^ 2 := by
        rw [hrpow]
        dsimp [U]
        field_simp [hh0.ne', hvpos.ne']
  have hpoint (v : ℝ) :
      (|v| ≤ 1 → ‖F v‖ ≤ (K / η) * yR ^ (-η) * (Lz + 1)) ∧
      (1 ≤ |v| → |v| ≤ U → ‖F v‖ ≤ K * yR ^ (-η) * (Lz + LY + 1) * |v|⁻¹) ∧
      (U ≤ |v| → ‖F v‖ ≤
        (4 * K * yR ^ (-η) * U) * (Lz * ((1 : ℝ) / |v| ^ 2) + Real.log (2 * |v|) / |v| ^ 2)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro hv1
      have hlog : Real.log (1 + |v|) ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show 0 < 1 + |v| by linarith [abs_nonneg v])
        linarith
      have hnorm : η ≤ ‖w v‖ := by
        have := Complex.abs_re_le_norm (w v)
        simp only [w, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_neg,
          abs_of_pos hη] at this
        exact this
      have hk : ‖GoldbachSmoothing.kernel yR h (w v)‖ ≤ yR ^ (-η) / η :=
        (hker_neg v).trans (div_le_div_of_nonneg_left (Real.rpow_nonneg hyR0.le _) hη hnorm)
      have hp : ‖-logDeriv χ.LFunction (z + w v)‖ ≤ K * (Lz + 1) :=
        (hphi_bd v).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
      change ‖(-logDeriv χ.LFunction (z + w v)) * GoldbachSmoothing.kernel yR h (w v)‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ (K * (Lz + 1)) * (yR ^ (-η) / η) := mul_le_mul hp hk (norm_nonneg _) (by positivity)
        _ = (K / η) * yR ^ (-η) * (Lz + 1) := by ring
    · intro hv1 hvU
      have hvpos : 0 < |v| := by linarith
      have hlog2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      have hlog : Real.log (1 + |v|) ≤ LY + 1 := by
        have hle : 1 + |v| ≤ 2 * U := by linarith
        calc
          Real.log (1 + |v|) ≤ Real.log (2 * U) := Real.log_le_log (by linarith) hle
          _ = Real.log 2 + Real.log U := Real.log_mul two_ne_zero hU0.ne'
          _ ≤ 1 + LY := by linarith [Real.log_le_log hU0 hUyR]
          _ = LY + 1 := by ring
      have hnorm : |v| ≤ ‖w v‖ := by
        have : (w v).im = v := by simp [w]
        simpa only [this] using Complex.abs_im_le_norm (w v)
      have hk : ‖GoldbachSmoothing.kernel yR h (w v)‖ ≤ yR ^ (-η) / |v| :=
        (hker_neg v).trans (div_le_div_of_nonneg_left (Real.rpow_nonneg hyR0.le _) hvpos hnorm)
      have hp : ‖-logDeriv χ.LFunction (z + w v)‖ ≤ K * (Lz + LY + 1) :=
        (hphi_bd v).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
      change ‖(-logDeriv χ.LFunction (z + w v)) * GoldbachSmoothing.kernel yR h (w v)‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ (K * (Lz + LY + 1)) * (yR ^ (-η) / |v|) :=
          mul_le_mul hp hk (norm_nonneg _) (by positivity)
        _ = K * yR ^ (-η) * (Lz + LY + 1) * |v|⁻¹ := by rw [div_eq_mul_inv]; ring
    · intro hvU
      have hv1 : 1 ≤ |v| := hU1.trans hvU
      have hvne : v ≠ 0 := abs_pos.mp (by linarith)
      have hlog : Real.log (1 + |v|) ≤ Real.log (2 * |v|) :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog0 : 0 ≤ Real.log (2 * |v|) := Real.log_nonneg (by linarith)
      have hp : ‖-logDeriv χ.LFunction (z + w v)‖ ≤ K * (Lz + Real.log (2 * |v|)) :=
        (hphi_bd v).trans (mul_le_mul_of_nonneg_left (by linarith) hK)
      have hk := hker_tail v hvne
      change ‖(-logDeriv χ.LFunction (z + w v)) * GoldbachSmoothing.kernel yR h (w v)‖ ≤ _
      rw [norm_mul]
      calc
        _ ≤ (K * (Lz + Real.log (2 * |v|))) * (4 * yR ^ (-η) * U / |v| ^ 2) :=
          mul_le_mul hp hk (norm_nonneg _) (by positivity)
        _ = (4 * K * yR ^ (-η) * U) *
            (Lz * ((1 : ℝ) / |v| ^ 2) + Real.log (2 * |v|) / |v| ^ 2) := by ring
  have hpos_half : (∫ u : ℝ in (0 : ℝ)..T, ‖F u‖) ≤
      (K / η + 9 * K) * yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by
    refine shifted_half_integral_le hη hU1 hTU hUyR hLY hLz hK rfl hFcont.norm ?_ ?_ ?_
    · intro u hu
      simpa only [abs_of_nonneg hu.1] using (hpoint u).1 (by rw [abs_of_nonneg hu.1]; exact hu.2)
    · intro u hu
      have hu0 : 0 ≤ u := by linarith [hu.1]
      simpa only [abs_of_nonneg hu0] using
        (hpoint u).2.1 (by rw [abs_of_nonneg hu0]; exact hu.1)
          (by rw [abs_of_nonneg hu0]; exact hu.2)
    · intro u hu
      have hu0 : 0 ≤ u := by linarith [hu.1]
      simpa only [abs_of_nonneg hu0] using
        (hpoint u).2.2 (by rw [abs_of_nonneg hu0]; exact hu.1)
  have hneg_half : (∫ u : ℝ in (0 : ℝ)..T, ‖F (-u)‖) ≤
      (K / η + 9 * K) * yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by
    refine shifted_half_integral_le hη hU1 hTU hUyR hLY hLz hK rfl
      (hFcont.norm.comp continuous_neg) ?_ ?_ ?_
    · intro u hu
      simpa only [abs_neg, abs_of_nonneg hu.1] using
        (hpoint (-u)).1 (by rw [abs_neg, abs_of_nonneg hu.1]; exact hu.2)
    · intro u hu
      have hu0 : 0 ≤ u := by linarith [hu.1]
      simpa only [abs_neg, abs_of_nonneg hu0] using
        (hpoint (-u)).2.1 (by rw [abs_neg, abs_of_nonneg hu0]; exact hu.1)
          (by rw [abs_neg, abs_of_nonneg hu0]; exact hu.2)
    · intro u hu
      have hu0 : 0 ≤ u := by linarith [hu.1]
      simpa only [abs_neg, abs_of_nonneg hu0] using
        (hpoint (-u)).2.2 (by rw [abs_neg, abs_of_nonneg hu0]; exact hu.1)
  have hcomp : (∫ u : ℝ in (-T)..(0 : ℝ), ‖F u‖) = ∫ u : ℝ in (0 : ℝ)..T, ‖F (-u)‖ := by
    simpa only [neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (f := fun u : ℝ => ‖F u‖) (a := (0 : ℝ)) (b := T)).symm
  change ‖∫ u : ℝ in (-T)..T, F u‖ ≤ _
  calc
    ‖∫ u : ℝ in (-T)..T, F u‖ ≤ ∫ u : ℝ in (-T)..T, ‖F u‖ :=
      intervalIntegral.norm_integral_le_integral_norm (by linarith)
    _ = (∫ u : ℝ in (-T)..(0 : ℝ), ‖F u‖) + ∫ u : ℝ in (0 : ℝ)..T, ‖F u‖ :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hFcont.norm.intervalIntegrable (μ := volume) (-T) 0)
        (hFcont.norm.intervalIntegrable (μ := volume) 0 T)).symm
    _ = (∫ u : ℝ in (0 : ℝ)..T, ‖F (-u)‖) + ∫ u : ℝ in (0 : ℝ)..T, ‖F u‖ := by rw [hcomp]
    _ ≤ 2 * (K / η + 9 * K) * yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by linarith

private theorem tendsto_shifted_horizontal_zero {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {Y : ℕ} (hY : 2 ≤ Y) {z : ℂ} (hz1 : 1 / 2 + 2 * η ≤ z.re)
    (u : ℝ → ℝ) (hu : Tendsto (fun T : ℝ => |u T|) atTop atTop) :
    Tendsto (fun T : ℝ => ∫ x : ℝ in (-η)..2,
      (-logDeriv χ.LFunction (z + ((x : ℂ) + (u T : ℂ) * I))) *
        GoldbachSmoothing.kernel (Y : ℝ) ((Y : ℝ) ^ ((1 : ℝ) / 2 + η))
          ((x : ℂ) + (u T : ℂ) * I)) atTop (𝓝 0) := by
  obtain ⟨c, hc1, hc⟩ := KcKer.right_bounds
  have hK := KcKer.ldK_pos hη
  have hyR2 : 2 ≤ (Y : ℝ) := by exact_mod_cast hY
  have hyR0 : 0 < (Y : ℝ) := by linarith
  have hh0 : 0 < (Y : ℝ) ^ ((1 : ℝ) / 2 + η) := Real.rpow_pos_of_pos hyR0 _
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  refine Goldbach.tendsto_horizontal_kernel_integral_zero hyR2 hh0 (by linarith) hq1
    (by linarith : 0 ≤ KcKer.ldK η + c) (fun w : ℂ => -logDeriv χ.LFunction (z + w)) u hu ?_
  filter_upwards [hu.eventually_ge_atTop (|z.im| + 1)] with T hT σ hσ
  have hu1 : 1 ≤ |u T| := by linarith [abs_nonneg z.im]
  have harg4 : (4 : ℝ) ≤ 2 * (q : ℝ) * (2 + |u T|) := by nlinarith
  have hL1 : 1 ≤ Real.log (2 * (q : ℝ) * (2 + |u T|)) := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) harg4)
  have hLsq : Real.log (2 * (q : ℝ) * (2 + |u T|)) ≤ Real.log (2 * (q : ℝ) * (2 + |u T|)) ^ 2 := by
    nlinarith [mul_nonneg (zero_le_one.trans hL1) (sub_nonneg.mpr hL1)]
  have h1sq : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (2 + |u T|)) ^ 2 := hL1.trans hLsq
  let s : ℂ := z + ((σ : ℂ) + (u T : ℂ) * I)
  have hsre : s.re = z.re + σ := by simp [s]
  have hsim : s.im = z.im + u T := by simp [s]
  change ‖-logDeriv χ.LFunction s‖ ≤ _
  rw [norm_neg]
  by_cases hle2 : s.re ≤ 2
  · have hld := KcKer.ld_nonprincipal η hη q χ hχ s (by rw [hsre]; linarith [hσ.1]) hle2
    rw [hsim] at hld
    have habs : |z.im + u T| ≤ 2 * |u T| := by
      have := abs_add_le z.im (u T)
      linarith
    have harg : (q : ℝ) * (2 + |z.im + u T|) ≤ 2 * (q : ℝ) * (2 + |u T|) := by nlinarith
    have hpos : 0 < (q : ℝ) * (2 + |z.im + u T|) := by
      have := KcKer.one_le_qt _ hq1 _ (abs_nonneg (z.im + u T))
      linarith
    have hlog_le := (Real.log_le_log hpos harg).trans hLsq
    calc
      ‖logDeriv χ.LFunction s‖ ≤ KcKer.ldK η * Real.log ((q : ℝ) * (2 + |z.im + u T|)) := hld
      _ ≤ KcKer.ldK η * Real.log (2 * (q : ℝ) * (2 + |u T|)) ^ 2 :=
        mul_le_mul_of_nonneg_left hlog_le hK.le
      _ ≤ (KcKer.ldK η + c) * Real.log (2 * (q : ℝ) * (2 + |u T|)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · have h32 : 3 / 2 ≤ s.re := by linarith
    have hrb := (hc q χ s h32).2
    calc
      ‖logDeriv χ.LFunction s‖ ≤ c := hrb
      _ ≤ c * Real.log (2 * (q : ℝ) * (2 + |u T|)) ^ 2 :=
        le_mul_of_one_le_right (by linarith) h1sq
      _ ≤ (KcKer.ldK η + c) * Real.log (2 * (q : ℝ) * (2 + |u T|)) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

private theorem shifted_rect_identity {η : ℝ} (hη : 0 < η) (hη8 : η ≤ 1 / 8)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {Y : ℕ} (hY : 2 ≤ Y) {z : ℂ} (hz1 : 1 / 2 + 2 * η ≤ z.re)
    {T : ℝ} (hT : 0 < T) :
    (∫ u : ℝ in (-T)..T,
        (-logDeriv χ.LFunction (z + (2 + (u : ℂ) * I))) *
          GoldbachSmoothing.kernel (Y : ℝ) ((Y : ℝ) ^ ((1 : ℝ) / 2 + η)) (2 + (u : ℂ) * I)) =
      (∫ u : ℝ in (-T)..T,
        (-logDeriv χ.LFunction (z + (((-η : ℝ) : ℂ) + (u : ℂ) * I))) *
          GoldbachSmoothing.kernel (Y : ℝ) ((Y : ℝ) ^ ((1 : ℝ) / 2 + η))
            (((-η : ℝ) : ℂ) + (u : ℂ) * I)) +
        (2 * Real.pi) • ((-logDeriv χ.LFunction z) - (0 : ℂ)) +
        I * ((∫ x : ℝ in (-η)..2,
            (-logDeriv χ.LFunction (z + ((x : ℂ) + ((-T : ℝ) : ℂ) * I))) *
              GoldbachSmoothing.kernel (Y : ℝ) ((Y : ℝ) ^ ((1 : ℝ) / 2 + η))
                ((x : ℂ) + ((-T : ℝ) : ℂ) * I)) -
          ∫ x : ℝ in (-η)..2,
            (-logDeriv χ.LFunction (z + ((x : ℂ) + (T : ℂ) * I))) *
              GoldbachSmoothing.kernel (Y : ℝ) ((Y : ℝ) ^ ((1 : ℝ) / 2 + η))
                ((x : ℂ) + (T : ℂ) * I)) := by
  let yR : ℝ := (Y : ℝ)
  let h : ℝ := yR ^ ((1 : ℝ) / 2 + η)
  let φ (w : ℂ) : ℂ := -logDeriv χ.LFunction (z + w)
  let F (w : ℂ) : ℂ := φ w * GoldbachSmoothing.kernel yR h w
  let G (w : ℂ) : ℂ := φ w * kRem yR h w + dslope φ 0 w
  let U : Set ℂ := {w : ℂ | 1 / 2 - z.re < w.re}
  have hyR0 : 0 < yR := by dsimp [yR]; exact_mod_cast (by omega : 0 < Y)
  have hh0 : 0 < h := Real.rpow_pos_of_pos hyR0 _
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h0U : (0 : ℂ) ∈ U := by
    change 1 / 2 - z.re < (0 : ℂ).re
    simp only [zero_re]
    linarith
  have hphi_diff : ∀ w ∈ U, DifferentiableAt ℂ φ w := by
    intro w hw
    have hre : 1 / 2 < (z + w).re := by
      have : 1 / 2 - z.re < w.re := hw
      simp only [add_re]
      linarith
    exact ((KcKer.logDeriv_differentiableAt q χ hχ (z + w) hre).comp w
      (differentiableAt_id.const_add z)).neg
  have hphi_dslope : DifferentiableOn ℂ (dslope φ 0) U :=
    (Complex.differentiableOn_dslope (hUopen.mem_nhds h0U)).mpr
      (fun w hw => (hphi_diff w hw).differentiableWithinAt)
  have hG_diff : ∀ w : ℂ, -η ≤ w.re → DifferentiableAt ℂ G w := by
    intro w hw
    have hwU : w ∈ U := by
      change 1 / 2 - z.re < w.re
      linarith
    have h1 := hphi_diff w hwU
    have h2 := differentiableAt_kRem hyR0 hh0 (by linarith : -1 < w.re)
    have h3 := hphi_dslope.differentiableAt (hUopen.mem_nhds hwU)
    exact (h1.mul h2).add h3
  let S : Finset ℂ := {0}
  have hpoles : ∀ p ∈ S,
      -η < p.re ∧ p.re < 2 ∧ -T < p.im ∧ p.im < T := by
    intro p hp
    rw [Finset.mem_singleton.mp hp]
    simp only [zero_re, zero_im]
    exact ⟨by linarith, by norm_num, by linarith, hT⟩
  have hGc : ContinuousOn G (Icc (-η) 2 ×ℂ Icc (-T) T) := by
    intro w hw
    exact (hG_diff w (mem_reProdIm.mp hw).1.1).continuousAt.continuousWithinAt
  have hGd : ∀ w ∈ (Ioo (-η) 2 ×ℂ Ioo (-T) T) \ (S : Set ℂ), DifferentiableAt ℂ G w := by
    intro w hw
    exact hG_diff w (mem_reProdIm.mp hw.1).1.1.le
  have hFG : EqOn F (fun w => G w + ∑ p ∈ S, φ 0 / (w - p))
      ((Icc (-η) 2 ×ℂ Icc (-T) T) \ (S : Set ℂ)) := by
    intro w hw
    have hwre : -η ≤ w.re := (mem_reProdIm.mp hw.1).1.1
    have hw0 : w ≠ 0 := by simpa [S] using hw.2
    have hw1 : w + 1 ≠ 0 := by
      intro he
      have := congrArg Complex.re he
      simp at this
      linarith
    have hk := kRem_add_inv_eq_kernel hyR0 hh0 hw0 hw1
    have hd : dslope φ 0 w = (φ w - φ 0) / w := by
      rw [dslope_of_ne _ hw0, slope_def_field, sub_zero]
    change φ w * GoldbachSmoothing.kernel yR h w =
      (φ w * kRem yR h w + dslope φ 0 w) + ∑ p ∈ S, φ 0 / (w - p)
    rw [Finset.sum_singleton, sub_zero, ← hk, hd]
    ring
  have hrect := Goldbach.rectBoundaryIntegral_eq_sum_residues (by linarith : -η ≤ 2)
    (by linarith : -T ≤ T) F G S (fun _ => φ 0) hpoles hGc hGd hFG
  rw [Finset.sum_singleton] at hrect
  have hr := Goldbach.right_vertical_integral_of_rect hrect
  have hphi0 : φ 0 = -logDeriv χ.LFunction z := by simp [φ]
  simpa only [F, φ, yR, h, hphi0, Complex.real_smul, ofReal_mul, ofReal_ofNat, sub_zero] using hr

/-- Main contour-shift bound comparing `∑_{n ≤ Y} χ(n) Λ(n) n^{-z}` with `-logDeriv χ.LFunction z`. -/
theorem norm_shifted_vonMangoldt_sub_neg_logDeriv_le (η : ℝ) (hη : 0 < η) (hη8 : η ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (Y : ℕ), 2 ≤ Y →
      ∀ z : ℂ, 1 / 2 + 2 * η ≤ z.re → z.re ≤ 3 / 2 →
        ‖(∑ n ∈ Finset.range (Y + 1),
            GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-z))) -
          (-logDeriv χ.LFunction z)‖ ≤
          C * (Y : ℝ) ^ (-η) * (Real.log ((q : ℝ) * (2 + |z.im|)) + Real.log (Y : ℝ) + 1) *
            (Real.log (Y : ℝ) + 1) := by
  have hK := KcKer.ldK_pos hη
  let Lconst : ℝ := 2 * (KcKer.ldK η / η + 9 * KcKer.ldK η)
  let C : ℝ := 1 + (1 / (2 * Real.pi)) * Lconst
  refine ⟨C, by dsimp [C, Lconst]; positivity, ?_⟩
  intro q _ χ hχ Y hY z hz1 hz2
  let yR : ℝ := (Y : ℝ)
  let h : ℝ := yR ^ ((1 : ℝ) / 2 + η)
  let U : ℝ := yR / h
  let Lz : ℝ := Real.log ((q : ℝ) * (2 + |z.im|))
  let LY : ℝ := Real.log yR
  let a : ℕ → ℂ := fun n => GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-z))
  let Ssharp : ℂ := ∑ n ∈ Finset.range (Y + 1), a n
  let Ssmooth : ℂ := ∑' n, a n * GoldbachSmoothing.cutoff yR h n
  let main : ℂ := -logDeriv χ.LFunction z
  have hyR2 : 2 ≤ yR := by dsimp [yR]; exact_mod_cast hY
  have hyR0 : 0 < yR := by linarith
  have hyR1 : 1 ≤ yR := by linarith
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hh1 : 1 ≤ h := Real.one_le_rpow hyR1 (by linarith)
  have hh0 : 0 < h := by linarith
  have hhyR : h ≤ yR :=
    (Real.rpow_le_rpow_of_exponent_le hyR1 (by linarith)).trans_eq (Real.rpow_one yR)
  have hLY : 0 ≤ LY := Real.log_nonneg hyR1
  have hLz : 0 ≤ Lz := Real.log_nonneg (KcKer.one_le_qt _ hq1 _ (abs_nonneg _))
  have hU0 : 0 < U := div_pos hyR0 hh0
  -- Step 1: sharp vs smoothed cutoff error
  have hsharp_smooth :
      ‖Ssmooth - Ssharp‖ ≤ yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by
    have hM0 : 0 ≤ Real.log (2 * yR) * yR ^ (-(1 / 2 + 2 * η)) :=
      mul_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg hyR0.le _)
    have hha : ∀ n : ℕ, Y < n → (n : ℝ) ≤ yR + h →
        ‖a n‖ ≤ Real.log (2 * yR) * yR ^ (-(1 / 2 + 2 * η)) := by
      intro n hnY hnh
      have hnR_gt : yR < (n : ℝ) := by dsimp [yR]; exact_mod_cast hnY
      have hnR0 : 0 < (n : ℝ) := hyR0.trans hnR_gt
      have htw : ‖GoldbachSmoothing.twistedCoefficient χ n‖ ≤ Real.log (2 * yR) := by
        change ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ Real.log (2 * yR)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc
          _ ≤ 1 * ArithmeticFunction.vonMangoldt n :=
            mul_le_mul_of_nonneg_right (χ.norm_le_one _) ArithmeticFunction.vonMangoldt_nonneg
          _ ≤ Real.log (n : ℝ) := by simpa only [one_mul] using ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (2 * yR) := Real.log_le_log hnR0 (by linarith)
      have hpow : ‖(n : ℂ) ^ (-z)‖ ≤ yR ^ (-(1 / 2 + 2 * η)) := by
        rw [← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hnR0, neg_re]
        calc
          (n : ℝ) ^ (-z.re) ≤ yR ^ (-z.re) :=
            Real.rpow_le_rpow_of_nonpos hyR0 hnR_gt.le (by linarith)
          _ ≤ yR ^ (-(1 / 2 + 2 * η)) :=
            Real.rpow_le_rpow_of_exponent_le hyR1 (by linarith)
      change ‖GoldbachSmoothing.twistedCoefficient χ n * ((n : ℂ) ^ (-z))‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul htw hpow (norm_nonneg _) (Real.log_nonneg (by linarith))
    have hcut := norm_cutoff_sub_sharp_Ico a Y hh0 hM0 hha
    have hpow_mul : h * yR ^ (-(1 / 2 + 2 * η)) = yR ^ (-η) := by
      dsimp [h]
      rw [← Real.rpow_add hyR0]
      congr 1
      ring
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hlog2Y : Real.log (2 * yR) ≤ LY + 1 := by
      rw [Real.log_mul two_ne_zero hyR0.ne']
      linarith
    have hfac : Real.log (2 * yR) ≤ (Lz + LY + 1) * (LY + 1) := by nlinarith
    calc
      ‖Ssmooth - Ssharp‖ ≤ h * (Real.log (2 * yR) * yR ^ (-(1 / 2 + 2 * η))) := hcut
      _ = yR ^ (-η) * Real.log (2 * yR) := by rw [← hpow_mul]; ring
      _ ≤ yR ^ (-η) * ((Lz + LY + 1) * (LY + 1)) :=
        mul_le_mul_of_nonneg_left hfac (Real.rpow_nonneg hyR0.le _)
      _ = yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by ring
  -- Step 2: Mellin inversion + contour shift for Ssmooth - main
  have ha0 : a 0 = 0 := by simp [a, GoldbachSmoothing.twistedCoefficient_zero]
  have hAbs : Summable fun n => ‖LSeries.term a (2 : ℂ) n‖ := by
    have hre : 1 < (z + (2 : ℂ)).re := by
      simp only [add_re, re_ofNat]
      linarith
    have hs : Summable fun n => ‖LSeries.term (GoldbachSmoothing.twistedCoefficient χ) (z + 2) n‖ :=
      summable_norm_iff.mpr (χ.LSeriesSummable_twist_vonMangoldt hre)
    exact hs.congr fun n => by rw [LSeries_term_twisted_shift]
  have hL_eq (u : ℝ) :
      LSeries a ((2 : ℂ) + (u : ℂ) * I) = -logDeriv χ.LFunction (z + (2 + (u : ℂ) * I)) := by
    have hre : 1 < (z + (2 + (u : ℂ) * I)).re := by
      simp only [add_re, re_ofNat, mul_I_re, ofReal_im, neg_zero, add_zero]
      linarith
    rw [LSeries, ← GoldbachSmoothing.LSeries_twistedCoefficient_eq χ hre, LSeries]
    exact tsum_congr fun n => LSeries_term_twisted_shift χ z (2 + (u : ℂ) * I) n
  let rightFun (u : ℝ) : ℂ :=
    (-logDeriv χ.LFunction (z + (2 + (u : ℂ) * I))) *
      GoldbachSmoothing.kernel yR h (2 + (u : ℂ) * I)
  have hSmooth_eq : Ssmooth = (1 / (2 * Real.pi)) • ∫ u : ℝ, rightFun u := by
    simpa only [Ssmooth, rightFun, ofReal_ofNat, hL_eq] using
      GoldbachSmoothing.cutoff_tsum_eq_vertical a ha0 hyR0 hh0 (σ := 2) (by norm_num) hAbs
  have hRight_int : Integrable rightFun := by
    simpa only [rightFun, ofReal_ofNat, hL_eq] using
      GoldbachSmoothing.integrable_LSeries_mul_kernel a hyR0 hh0 (σ := 2) (by norm_num) hAbs
  let leftInt (T : ℝ) : ℂ :=
    ∫ u : ℝ in (-T)..T,
      (-logDeriv χ.LFunction (z + (((-η : ℝ) : ℂ) + (u : ℂ) * I))) *
        GoldbachSmoothing.kernel yR h (((-η : ℝ) : ℂ) + (u : ℂ) * I)
  let horizLo (T : ℝ) : ℂ :=
    ∫ x : ℝ in (-η)..2,
      (-logDeriv χ.LFunction (z + ((x : ℂ) + ((-T : ℝ) : ℂ) * I))) *
        GoldbachSmoothing.kernel yR h ((x : ℂ) + ((-T : ℝ) : ℂ) * I)
  let horizHi (T : ℝ) : ℂ :=
    ∫ x : ℝ in (-η)..2,
      (-logDeriv χ.LFunction (z + ((x : ℂ) + (T : ℂ) * I))) *
        GoldbachSmoothing.kernel yR h ((x : ℂ) + (T : ℂ) * I)
  let err (T : ℝ) : ℂ := I * (horizLo T - horizHi T)
  have hAbsTop : Tendsto (fun T : ℝ => |T|) atTop atTop :=
    tendsto_abs_atTop_atTop
  have hAbsNegTop : Tendsto (fun T : ℝ => |-T|) atTop atTop := by
    simpa only [abs_neg] using hAbsTop
  have hHorizLo : Tendsto horizLo atTop (𝓝 0) :=
    tendsto_shifted_horizontal_zero hη hη8 χ hχ hY hz1 (fun T => -T) hAbsNegTop
  have hHorizHi : Tendsto horizHi atTop (𝓝 0) :=
    tendsto_shifted_horizontal_zero hη hη8 χ hχ hY hz1 id hAbsTop
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, sub_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => I) atTop (𝓝 I)).mul (hHorizLo.sub hHorizHi)
  have hRect : ∀ᶠ T : ℝ in atTop,
      (∫ u : ℝ in (-T)..T, rightFun u) =
        leftInt T + (2 * Real.pi) • (main - (0 : ℂ)) + err T := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact shifted_rect_identity hη hη8 χ hχ hY hz1 hT
  have hLeft : ∀ᶠ T : ℝ in atTop,
      ‖leftInt T‖ ≤ Lconst * yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by
    filter_upwards [eventually_ge_atTop U] with T hTU
    exact shifted_left_vertical_le hη hη8 χ hχ hY hz1 hz2 hTU
  have hcontour := Goldbach.vertical_contour_error_le hRight_int
    tendsto_neg_atTop_atBot tendsto_id hErr hRect hLeft
    (Eventually.of_forall fun _ => by simp : ∀ᶠ _ : ℝ in atTop, ‖(0 : ℂ)‖ ≤ 0)
  rw [← hSmooth_eq, add_zero] at hcontour
  -- Step 3: combine via triangle inequality
  change ‖Ssharp - main‖ ≤ C * yR ^ (-η) * (Lz + LY + 1) * (LY + 1)
  calc
    ‖Ssharp - main‖ ≤ ‖Ssharp - Ssmooth‖ + ‖Ssmooth - main‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖Ssmooth - Ssharp‖ + ‖Ssmooth - main‖ := by rw [norm_sub_rev]
    _ ≤ yR ^ (-η) * (Lz + LY + 1) * (LY + 1) +
        (1 / (2 * Real.pi)) * (Lconst * yR ^ (-η) * (Lz + LY + 1) * (LY + 1)) :=
      (add_le_add hsharp_smooth hcontour)
    _ = C * yR ^ (-η) * (Lz + LY + 1) * (LY + 1) := by dsimp [C]; ring

end SoundararajanHarperBV
