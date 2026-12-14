import Mathlib
import Conjectures.Goldbach.GrhProgressionError

/-!
# Abstract ERH Explicit Formula via Smoothed Mellin Contour Shift to Re s = 9/20

Generalizes the contour-shift-to-9/20 machinery in `Conjectures.Goldbach.GrhProgressionError`
from Dirichlet L-functions to any family of regularized L-functions `F q χ : ℂ → ℂ` with
polynomial growth `A * q ^ d1 * (1 + ‖z‖) ^ d2` on `1 / 8 ≤ z.re ≤ 4`, a uniform anchor
lower bound `b ≤ ‖F q χ ⟨2, t⟩‖`, and critical-line zeros on `0 < z.re`.
-/

namespace CubicTracePrefix

open Complex Filter MeasureTheory Metric Set MeromorphicOn
open scoped BigOperators Interval Topology

noncomputable section

/-- Jensen divisor bound on `closedBall ⟨2, t⟩ (29 / 16)` for polynomial growth
`A * q ^ d1 * (1 + ‖z‖) ^ d2` on the strip `1 / 8 ≤ z.re ≤ 4`. -/
theorem jensen_diskDivisor_bound_poly {A b : ℝ} {d1 d2 : ℕ}
    (hA : 0 < A) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) (f : ℂ → ℂ) (t : ℝ), 0 < q →
      AnalyticOnNhd ℂ f {z | 0 < z.re} →
      (∀ z : ℂ, 1 / 8 ≤ z.re → z.re ≤ 4 →
        ‖f z‖ ≤ A * (q : ℝ) ^ d1 * (1 + ‖z‖) ^ d2) →
      b ≤ ‖f (⟨2, t⟩ : ℂ)‖ →
      ((∑ᶠ z : ℂ, divisor f (closedBall (⟨2, t⟩ : ℂ) (29 / 16)) z : ℤ) : ℝ) ≤
        K * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
  classical
  let r : ℝ := 29 / 16
  let R : ℝ := 15 / 8
  have hr : 0 < r := by norm_num [r]
  have hR : 0 < R := by norm_num [R]
  have hrR : r < R := by norm_num [r, R]
  let d : ℕ := max 1 (max d1 d2)
  have hd1 : d1 ≤ d := (le_max_left d1 d2).trans (le_max_right 1 _)
  have hd2 : d2 ≤ d := (le_max_right d1 d2).trans (le_max_right 1 _)
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let B : ℝ := 1 + A * (3 : ℝ) ^ d2
  let bMin : ℝ := min 1 b
  let D : ℝ := B / bMin
  let logRatio : ℝ := Real.log (R / r)
  let logFactor : ℝ := (2 * (d : ℝ)) + Real.log D / Real.log 2
  have hB : 1 ≤ B := by
    have : 0 ≤ A * (3 : ℝ) ^ d2 := by positivity
    dsimp [B]; linarith
  have hbMin : 0 < bMin := lt_min zero_lt_one hb
  have hD : 1 ≤ D := by
    apply (le_div_iff₀ hbMin).mpr
    simpa only [one_mul] using (min_le_left (1 : ℝ) b).trans hB
  have hlogD : 0 ≤ Real.log D := Real.log_nonneg hD
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogRatio : 0 < logRatio := Real.log_pos ((one_lt_div hr).mpr hrR)
  have hlogCoeff : 0 ≤ Real.log D / Real.log 2 := div_nonneg hlogD hlog2.le
  have hlogFactor : 0 < logFactor := by
    have : (0 : ℝ) < 2 * (d : ℝ) := by positivity
    dsimp [logFactor]; linarith
  refine ⟨logFactor / logRatio, div_pos hlogFactor hlogRatio, ?_⟩
  intro q f t hq hAnalytic hGrowth hAnchor
  let c : ℂ := ⟨2, t⟩
  let v : ℝ := 2 + |t|
  let w : ℝ := 2 * (q : ℝ) * v
  let M : ℝ := B * w ^ (2 * d)
  have hq₁ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
  have hq₀ : (0 : ℝ) ≤ q := by positivity
  have hv : 2 ≤ v := by dsimp [v]; linarith only [abs_nonneg t]
  have hw : 2 ≤ w := by
    have hq₂ : (1 : ℝ) ≤ 2 * (q : ℝ) := by linarith only [hq₁]
    exact hv.trans (le_mul_of_one_le_left (by linarith only [hv]) hq₂)
  have hw₀ : 0 < w := by linarith only [hw]
  have hM : 1 ≤ M := by
    have hWs : 1 ≤ w ^ (2 * d) := one_le_pow₀ (by linarith)
    exact one_le_mul_of_one_le_of_one_le hB hWs
  have hAnchorMin : bMin ≤ ‖f c‖ := (min_le_right 1 b).trans hAnchor
  have hFpos : 0 < ‖f c‖ := hbMin.trans_le hAnchorMin
  have hFc : f c ≠ 0 := norm_pos_iff.mp hFpos
  have hReBounds : ∀ z ∈ closedBall c R, 1 / 8 ≤ z.re ∧ z.re ≤ 4 := by
    intro z hz
    have hDist := mem_closedBall_iff_norm.mp hz
    have hRe := abs_re_le_norm (z - c)
    rw [sub_re, show c.re = 2 from rfl] at hRe
    have hAbs := abs_le.mp (hRe.trans hDist)
    dsimp only [R] at hAbs
    exact ⟨by linarith [hAbs.1], by linarith [hAbs.2]⟩
  have hOuter : AnalyticOnNhd ℂ f (closedBall c R) :=
    fun z hz => hAnalytic z (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (hReBounds z hz).1)
  have hcform : c = (2 : ℂ) + (t : ℂ) * I := by
    apply Complex.ext <;> simp [c, Complex.mul_re, Complex.mul_im]
  have hcnorm : ‖c‖ ≤ v := by
    rw [hcform]
    calc
      ‖(2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = v := by simp [v, Complex.norm_real, Real.norm_eq_abs]
  have hBound : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M := by
    intro z hz
    have hDist := mem_closedBall_iff_norm.mp hz
    have hnorm : 1 + ‖z‖ ≤ 3 * v := by
      dsimp only [R] at hDist
      linarith only [norm_le_norm_sub_add z c, hDist, hcnorm, hv]
    have hnormPow : (1 + ‖z‖) ^ d2 ≤ (3 * v) ^ d2 :=
      pow_le_pow_left₀ (by positivity) hnorm d2
    have hqPow : (q : ℝ) ^ d1 ≤ w ^ d := by
      have hqw : (q : ℝ) ≤ w := by
        dsimp [w]
        nlinarith [hv, hq₀]
      exact (pow_le_pow_left₀ hq₀ hqw d1).trans (pow_le_pow_right₀ (by linarith) hd1)
    have hvPow : v ^ d2 ≤ w ^ d := by
      have hvw : v ≤ w := by
        dsimp [w]
        nlinarith [hq₁, hv]
      exact (pow_le_pow_left₀ (by linarith) hvw d2).trans (pow_le_pow_right₀ (by linarith) hd2)
    have hqvPow : (q : ℝ) ^ d1 * v ^ d2 ≤ w ^ (2 * d) := by
      rw [two_mul, pow_add]
      exact mul_le_mul hqPow hvPow (by positivity) (by positivity)
    have hRe := hReBounds z hz
    calc
      ‖f z‖ ≤ A * (q : ℝ) ^ d1 * (1 + ‖z‖) ^ d2 := hGrowth z hRe.1 hRe.2
      _ ≤ A * (q : ℝ) ^ d1 * (3 * v) ^ d2 :=
        mul_le_mul_of_nonneg_left hnormPow (by positivity)
      _ = A * (3 : ℝ) ^ d2 * ((q : ℝ) ^ d1 * v ^ d2) := by rw [mul_pow]; ring
      _ ≤ A * (3 : ℝ) ^ d2 * w ^ (2 * d) :=
        mul_le_mul_of_nonneg_left hqvPow (by positivity)
      _ ≤ M := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
  have hJensen : ((∑ᶠ z : ℂ, divisor f (closedBall c |r|) z : ℤ) : ℝ) ≤
      Real.log (M / ‖f c‖) / logRatio := by
    have hOuterAbs : AnalyticOnNhd ℂ f (closedBall c |R|) := by simpa [abs_of_pos hR] using hOuter
    have hCircle : ∀ z ∈ sphere c |R|, ‖f z‖ ≤ M := fun z hz =>
      hBound z (by simpa only [abs_of_pos hR] using sphere_subset_closedBall hz)
    exact AnalyticOnNhd.sum_divisor_le (r := r) (R := R) (M := M)
      (by simpa only [abs_of_pos hr] using hr)
      (by simpa only [abs_of_pos hr, abs_of_pos hR] using hrR)
      hM hOuterAbs hFc hCircle
  have hLogW : Real.log 2 ≤ Real.log w := Real.log_le_log (by norm_num) hw
  have hLogBound : Real.log (M / ‖f c‖) ≤ logFactor * Real.log w := by
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one hM
    have hDivBound : M / ‖f c‖ ≤ D * w ^ (2 * d) := calc
      M / ‖f c‖ ≤ M / bMin := div_le_div_of_nonneg_left hMpos.le hbMin hAnchorMin
      _ = D * w ^ (2 * d) := by dsimp [M, D]; ring
    calc
      Real.log (M / ‖f c‖) ≤ Real.log (D * w ^ (2 * d)) :=
        Real.log_le_log (div_pos hMpos hFpos) hDivBound
      _ = (2 * (d : ℝ)) * Real.log w + Real.log D := by
        rw [Real.log_mul (by linarith only [hD]) (pow_ne_zero _ hw₀.ne'), Real.log_pow]
        push_cast; ring
      _ = (2 * (d : ℝ)) * Real.log w + (Real.log D / Real.log 2) * Real.log 2 := by
        rw [div_mul_cancel₀ _ hlog2.ne']
      _ ≤ (2 * (d : ℝ)) * Real.log w + (Real.log D / Real.log 2) * Real.log w :=
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hLogW hlogCoeff))
      _ = logFactor * Real.log w := by dsimp [logFactor]; ring
  change ((∑ᶠ z : ℂ, divisor f (closedBall c r) z : ℤ) : ℝ) ≤
    (logFactor / logRatio) * Real.log w
  calc
    _ = ((∑ᶠ z : ℂ, divisor f (closedBall c |r|) z : ℤ) : ℝ) :=
      congrArg (fun U : Set ℂ ↦ ((∑ᶠ z : ℂ, divisor f U z : ℤ) : ℝ))
        (congrArg (closedBall c) (abs_of_pos hr).symm)
    _ ≤ Real.log (M / ‖f c‖) / logRatio := hJensen
    _ ≤ (logFactor * Real.log w) / logRatio :=
      div_le_div_of_nonneg_right hLogBound hlogRatio.le
    _ = _ := by ring

/-- Critical-strip zero slice bound from polynomial growth + anchor + ERH. -/
theorem jensen_criticalZeroSlice_bound_poly {A b : ℝ} {d1 d2 : ℕ}
    (hA : 0 < A) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) (f : ℂ → ℂ) (t : ℝ), 0 < q →
      AnalyticOnNhd ℂ f {z | 0 < z.re} →
      (∀ z : ℂ, 1 / 8 ≤ z.re → z.re ≤ 4 →
        ‖f z‖ ≤ A * (q : ℝ) ^ d1 * (1 + ‖z‖) ^ d2) →
      b ≤ ‖f (⟨2, t⟩ : ℂ)‖ →
      (∀ z : ℂ, 0 < z.re → z.re < 1 → f z = 0 → z.re = 1 / 2) →
      (Goldbach.criticalZeroSlice f t).Finite ∧
        (∑ᶠ z : ℂ, (Goldbach.criticalZeroSlice f t).indicator
          (fun z ↦ (analyticOrderNatAt f z : ℝ)) z) ≤
          K * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
  classical
  obtain ⟨K, hK, hDiskBound⟩ := jensen_diskDivisor_bound_poly (d1 := d1) (d2 := d2) hA hb
  refine ⟨K, hK, ?_⟩
  intro q f t hq hAnalytic hGrowth hAnchor hLine
  let c : ℂ := ⟨2, t⟩
  let r : ℝ := 29 / 16
  let R : ℝ := 15 / 8
  have hFc : f c ≠ 0 := norm_pos_iff.mp (hb.trans_le hAnchor)
  have hCenter : c ∈ closedBall c R := mem_closedBall_self (by norm_num [R])
  have hOuter : AnalyticOnNhd ℂ f (closedBall c R) := by
    intro z hz
    have hDist := mem_closedBall_iff_norm.mp hz
    have hRe := abs_re_le_norm (z - c)
    rw [sub_re, show c.re = 2 from rfl] at hRe
    have hAbs := abs_le.mp (hRe.trans hDist)
    dsimp only [R] at hAbs
    exact hAnalytic z (show (0 : ℝ) < z.re by linarith [hAbs.1])
  have hInnerSubset : closedBall c r ⊆ closedBall c R :=
    closedBall_subset_closedBall (by norm_num [r, R])
  have hInner : AnalyticOnNhd ℂ f (closedBall c r) := hOuter.mono hInnerSubset
  have hOrderCenter : analyticOrderAt f c ≠ ⊤ := by
    rw [(hOuter c hCenter).analyticOrderAt_eq_zero.mpr hFc]
    exact ENat.zero_ne_top
  let countDivisor : ℂ → ℤ := fun z ↦ divisor f (closedBall c r) z
  let countSlice : ℂ → ℝ := (Goldbach.criticalZeroSlice f t).indicator
    (fun z ↦ (analyticOrderNatAt f z : ℝ))
  have hMemInner : ∀ {z : ℂ}, z.re = 1 / 2 → |z.im - t| ≤ 1 → z ∈ closedBall c r := by
    intro z hre him
    rw [mem_closedBall_iff_norm]
    have hsq : ‖z - c‖ ^ 2 ≤ r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : (z - c).re = -(3 / 2 : ℝ) := by simp [c, hre]; norm_num
      have h2 : |(z - c).im| ≤ 1 := by simpa [c] using him
      have h2sq : (z - c).im ^ 2 ≤ 1 := by
        rw [← sq_abs (z - c).im]
        nlinarith [abs_nonneg (z - c).im]
      rw [h1]
      dsimp only [r]
      nlinarith
    exact le_of_sq_le_sq hsq (by norm_num [r])
  have hSliceOrder (z : ℂ) (hz : z ∈ Goldbach.criticalZeroSlice f t) :
      countDivisor z = (analyticOrderNatAt f z : ℤ) ∧ 0 < analyticOrderNatAt f z := by
    have hre := hLine z hz.1 hz.2.1 hz.2.2.2
    have hzInner : z ∈ closedBall c r := hMemInner hre hz.2.2.1
    have hzOuter : z ∈ closedBall c R := hInnerSubset hzInner
    have hOrder : analyticOrderAt f z ≠ ⊤ := hOuter.analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_closedBall hCenter hzOuter hOrderCenter
    constructor
    · change divisor f (closedBall c r) z = _
      rw [hInner.divisor_apply hzInner, ← Nat.cast_analyticOrderNatAt hOrder,
        ENat.map_natCast, WithTop.untop₀_coe]
    · apply Nat.pos_of_ne_zero
      intro hZero
      apply (hInner z hzInner).analyticOrderAt_ne_zero.mpr hz.2.2.2
      rw [← Nat.cast_analyticOrderNatAt hOrder, hZero, Nat.cast_zero]
  have hDivFinite : (Function.support countDivisor).Finite :=
    (divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  have hSliceFinite : (Goldbach.criticalZeroSlice f t).Finite := by
    apply hDivFinite.subset
    intro z hz
    change countDivisor z ≠ 0
    rw [(hSliceOrder z hz).1]
    exact_mod_cast (hSliceOrder z hz).2.ne'
  refine ⟨hSliceFinite, ?_⟩
  have hSliceCountFinite : (Function.support countSlice).Finite := by
    apply hSliceFinite.subset
    intro z hz
    by_contra hNot
    exact hz (Set.indicator_of_notMem hNot _)
  let divisorOverReal : ℂ → ℝ := fun z ↦ (countDivisor z : ℝ)
  have hDivCountFinite : (Function.support divisorOverReal).Finite := by
    apply hDivFinite.subset
    intro z hz
    simpa [Function.mem_support, divisorOverReal] using hz
  change (∑ᶠ z : ℂ, countSlice z) ≤ K * Real.log (2 * (q : ℝ) * (2 + |t|))
  calc
    _ ≤ ∑ᶠ z : ℂ, divisorOverReal z := by
      apply finsum_le_finsum hSliceCountFinite hDivCountFinite
      intro z
      by_cases hz : z ∈ Goldbach.criticalZeroSlice f t
      · simp [countSlice, divisorOverReal, Set.indicator_of_mem hz, (hSliceOrder z hz).1]
      · rw [show countSlice z = 0 from Set.indicator_of_notMem hz _]
        have hNonnegative : (0 : ℤ) ≤ countDivisor z := hInner.divisor_nonneg z
        change (0 : ℝ) ≤ (countDivisor z : ℝ)
        exact_mod_cast hNonnegative
    _ = ((∑ᶠ z : ℂ, countDivisor z : ℤ) : ℝ) :=
      (map_finsum (Int.castRingHom ℝ) hDivFinite).symm
    _ ≤ _ := hDiskBound q f t hq hAnalytic hGrowth hAnchor

/-- Local logarithmic-derivative bound on `9/20 ≤ σ ≤ 2` from polynomial growth + anchor,
using `GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk`. -/
theorem norm_logDeriv_poly_le {A b : ℝ} {d1 d2 : ℕ} (hA : 0 < A) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (f : ℂ → ℂ) (t σ d : ℝ),
      AnalyticOnNhd ℂ f {z | 0 < z.re} →
      (∀ z : ℂ, 1 / 8 ≤ z.re → z.re ≤ 4 →
        ‖f z‖ ≤ A * (q : ℝ) ^ d1 * (1 + ‖z‖) ^ d2) →
      b ≤ ‖f (⟨2, t⟩ : ℂ)‖ →
      9 / 20 ≤ σ → σ ≤ 2 → 0 < d →
      (∀ ρ : ℂ, 0 < ρ.re → f ρ = 0 → d ≤ ‖(⟨σ, t⟩ : ℂ) - ρ‖) →
      ‖logDeriv f (⟨σ, t⟩ : ℂ)‖ ≤
        C * Real.log (2 * (q : ℝ) * (2 + |t|)) * (1 + d⁻¹) := by
  let R : ℝ := 15 / 8
  let C1 : ℝ := 130200 / R
  let C2 : ℝ := (Real.log (12 / 11 : ℝ))⁻¹
  have hR : 0 < R := by norm_num [R]
  have hC1 : 0 < C1 := div_pos (by norm_num) hR
  have hC2 : 0 < C2 := inv_pos.mpr (Real.log_pos (by norm_num))
  let deg : ℕ := max 1 (max d1 d2)
  have hd1 : d1 ≤ deg := (le_max_left d1 d2).trans (le_max_right 1 _)
  have hd2 : d2 ≤ deg := (le_max_right d1 d2).trans (le_max_right 1 _)
  let M0 : ℝ := max 2 (A * (3 : ℝ) ^ d2 / b)
  have hM0 : 2 ≤ M0 := le_max_left _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let logMult : ℝ := Real.log M0 / Real.log 2 + 2 * (deg : ℝ)
  have hlogMult : 0 < logMult := by
    have : 0 ≤ Real.log M0 / Real.log 2 := div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
    have : (0 : ℝ) < 2 * (deg : ℝ) := by
      have : 0 < deg := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
      positivity
    dsimp [logMult]; linarith
  refine ⟨logMult * (C1 + C2), mul_pos hlogMult (add_pos hC1 hC2), ?_⟩
  intro q _ f t σ d hAnalytic hGrowth hAnchor hσlo hσhi hd hSep
  let c : ℂ := ⟨2, t⟩
  let s : ℂ := ⟨σ, t⟩
  let K : ℝ := 2 + |t|
  let w0 : ℝ := 2 * (q : ℝ) * K
  let B : ℝ := M0 * w0 ^ (2 * deg)
  let L : ℝ := Real.log w0
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos q)
  have hK2 : 2 ≤ K := le_add_of_nonneg_right (abs_nonneg t)
  have hw0_ge2 : 2 ≤ w0 := by dsimp [w0]; nlinarith
  have hw0_pos : 0 < w0 := by linarith
  have hB2 : 2 ≤ B := by
    have h1 : 1 ≤ w0 ^ (2 * deg) := one_le_pow₀ (by linarith)
    dsimp [B]; nlinarith
  have hReBounds (w : ℂ) (hw : w ∈ closedBall c R) : 1 / 8 ≤ w.re ∧ w.re ≤ 4 := by
    have hDist := mem_closedBall_iff_norm.mp hw
    have hRe := abs_re_le_norm (w - c)
    rw [sub_re, show c.re = 2 from rfl] at hRe
    have hAbs := abs_le.mp (hRe.trans hDist)
    dsimp only [R] at hAbs
    exact ⟨by linarith [hAbs.1], by linarith [hAbs.2]⟩
  have hcform : c = (2 : ℂ) + (t : ℂ) * I := by
    apply Complex.ext <;> simp [c, Complex.mul_re, Complex.mul_im]
  have hcnorm : ‖c‖ ≤ K := by
    rw [hcform]
    calc
      ‖(2 : ℂ) + (t : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t : ℂ) * I‖ := norm_add_le _ _
      _ = K := by simp [K, Complex.norm_real, Real.norm_eq_abs]
  have hf0 : f c ≠ 0 := norm_pos_iff.mp (hb.trans_le hAnchor)
  have hf : AnalyticOnNhd ℂ f (closedBall c R) :=
    fun w hw => hAnalytic w (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (hReBounds w hw).1)
  have hfB (w : ℂ) (hw : w ∈ closedBall c (24 / 25 * R)) : ‖f w‖ ≤ B * ‖f c‖ := by
    have hwBig := closedBall_subset_closedBall (show (24 / 25 : ℝ) * R ≤ R by norm_num [R]) hw
    have hDist := mem_closedBall_iff_norm.mp hwBig
    have hwNorm : 1 + ‖w‖ ≤ 3 * K := by
      dsimp only [R] at hDist
      linarith only [norm_le_norm_sub_add w c, hDist, hcnorm, hK2]
    have hRe := hReBounds w hwBig
    have hqPow : (q : ℝ) ^ d1 ≤ w0 ^ deg := by
      have : (q : ℝ) ≤ w0 := by dsimp [w0]; nlinarith
      exact (pow_le_pow_left₀ (by positivity) this d1).trans (pow_le_pow_right₀ (by linarith) hd1)
    have hKPow : K ^ d2 ≤ w0 ^ deg := by
      have : K ≤ w0 := by dsimp [w0]; nlinarith
      exact (pow_le_pow_left₀ (by linarith) this d2).trans (pow_le_pow_right₀ (by linarith) hd2)
    have hprod : (q : ℝ) ^ d1 * K ^ d2 ≤ w0 ^ (2 * deg) := by
      rw [two_mul, pow_add]
      exact mul_le_mul hqPow hKPow (by positivity) (by positivity)
    have h1 : A * (3 : ℝ) ^ d2 ≤ M0 * b := by
      have : A * (3 : ℝ) ^ d2 / b ≤ M0 := le_max_right _ _
      exact (div_le_iff₀ hb).mp this
    calc
      ‖f w‖ ≤ A * (q : ℝ) ^ d1 * (1 + ‖w‖) ^ d2 := hGrowth w hRe.1 hRe.2
      _ ≤ A * (q : ℝ) ^ d1 * (3 * K) ^ d2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hwNorm d2) (by positivity)
      _ = A * (3 : ℝ) ^ d2 * ((q : ℝ) ^ d1 * K ^ d2) := by rw [mul_pow]; ring
      _ ≤ (M0 * b) * w0 ^ (2 * deg) :=
        mul_le_mul h1 hprod (by positivity) (by positivity)
      _ = B * b := by dsimp [B]; ring
      _ ≤ B * ‖f c‖ := mul_le_mul_of_nonneg_left hAnchor (by positivity)
  obtain ⟨Z, hZ, hCount, hApprox⟩ :=
    GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk hR hf hf0 hB2 hfB
  have hsMem : s ∈ closedBall c (83 / 100 * R) := by
    rw [mem_closedBall_iff_norm]
    have hdiff : s - c = ((σ - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [s, c]
    rw [hdiff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    dsimp only [R]; linarith
  have hfs : f s ≠ 0 := by
    intro h0
    have := hSep s (by simp [s]; linarith) h0
    rw [sub_self, norm_zero] at this
    linarith
  have hApprox_s := hApprox s hsMem hfs
  have hlogB : Real.log B ≤ logMult * L := by
    have hlogW : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hw0_ge2
    dsimp [B, L, logMult]
    rw [Real.log_mul (by linarith) (pow_ne_zero _ hw0_pos.ne'), Real.log_pow]
    have hM0_le : Real.log M0 ≤ Real.log M0 / Real.log 2 * Real.log w0 := by
      calc
        Real.log M0 = Real.log M0 / Real.log 2 * Real.log 2 := (div_mul_cancel₀ _ hlog2.ne').symm
        _ ≤ Real.log M0 / Real.log 2 * Real.log w0 :=
          mul_le_mul_of_nonneg_left hlogW (div_nonneg (Real.log_nonneg (by linarith)) hlog2.le)
    push_cast; linarith
  have hSumBound : ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ ≤
      C2 * Real.log B * d⁻¹ := by
    calc
      ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖
          ≤ ∑ ρ ∈ Z, ‖(analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ := norm_sum_le _ _
      _ ≤ ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ) * d⁻¹ := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have hρMem : ρ ∈ closedBall c (22 / 25 * R) ∧ f ρ = 0 := by
          have : ρ ∈ (Z : Set ℂ) := hρ
          rwa [hZ] at this
        have hρBig : ρ ∈ closedBall c R :=
          closedBall_subset_closedBall (show (22 / 25 : ℝ) * R ≤ R by norm_num [R]) hρMem.1
        have hρPos : 0 < ρ.re := lt_of_lt_of_le (by norm_num) (hReBounds ρ hρBig).1
        have hdist : d ≤ ‖s - ρ‖ := hSep ρ hρPos hρMem.2
        rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hd hdist) (Nat.cast_nonneg _)
      _ = (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℝ)) * d⁻¹ := (Finset.sum_mul _ _ _).symm
      _ ≤ (Real.log B / Real.log (12 / 11 : ℝ)) * d⁻¹ :=
        mul_le_mul_of_nonneg_right hCount (inv_nonneg.mpr hd.le)
      _ = C2 * Real.log B * d⁻¹ := by dsimp [C2]; ring
  have hlogB_nn : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hL_nn : 0 ≤ L := Real.log_nonneg (by linarith)
  have htri : ‖logDeriv f s‖ ≤
      ‖logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ +
      ‖∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ)‖ := by
    have := norm_add_le (logDeriv f s - ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ))
      (∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) / (s - ρ))
    simpa [sub_add_cancel] using this
  calc
    ‖logDeriv f s‖ ≤ C1 * Real.log B + C2 * Real.log B * d⁻¹ :=
      htri.trans (add_le_add hApprox_s hSumBound)
    _ ≤ (C1 + C2) * Real.log B * (1 + d⁻¹) := by
      have hdinv : 0 ≤ d⁻¹ := inv_nonneg.mpr hd.le
      nlinarith [mul_nonneg hC1.le hlogB_nn, mul_nonneg hC2.le hlogB_nn]
    _ ≤ (C1 + C2) * (logMult * L) * (1 + d⁻¹) := by
      have h1 : (C1 + C2) * Real.log B ≤ (C1 + C2) * (logMult * L) :=
        mul_le_mul_of_nonneg_left hlogB (by positivity)
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = logMult * (C1 + C2) * L * (1 + d⁻¹) := by ring

set_option maxHeartbeats 3000000 in
/-- **Main Abstract Explicit Contour Theorem**:
For any sequence `c : ℕ → ℝ` with `0 ≤ c n ≤ M * Λ n` and any family of regularized
L-functions `F q χ` satisfying holomorphy on `Re > 0`, polynomial growth on `1/8 ≤ Re ≤ 4`,
anchor lower bound at `Re = 2`, ERH on `Re > 0`, and logarithmic derivative identity on `Re > 1`,
the sharp twisted initial sums satisfy the uniform `O(√y * (log(2 q y))^2)` error bound. -/
theorem explicit_contour_sharp_bound
    {c : ℕ → ℝ} {M A b : ℝ} {d1 d2 : ℕ}
    (hM : 0 < M) (hA : 0 < A) (hb : 0 < b)
    (hc_nonneg : ∀ n, 0 ≤ c n)
    (hc_le : ∀ n, c n ≤ M * ArithmeticFunction.vonMangoldt n)
    (F : ∀ (q : ℕ) [NeZero q], DirichletCharacter ℂ q → ℂ → ℂ)
    (hAnalytic : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      AnalyticOnNhd ℂ (F q χ) {z | 0 < z.re})
    (hGrowth : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      1 / 8 ≤ z.re → z.re ≤ 4 → ‖F q χ z‖ ≤ A * (q : ℝ) ^ d1 * (1 + ‖z‖) ^ d2)
    (hAnchor : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ),
      b ≤ ‖F q χ (⟨2, t⟩ : ℂ)‖)
    (hERH : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → F q χ z = 0 → z.re = 1 / 2)
    (hLogDeriv : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
      1 < s.re →
      -logDeriv (F q χ) s + Goldbach.principalFlag χ / (s - 1) =
        LSeries (fun n => (c n : ℂ) * χ (n : ZMod q)) s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℕ), 2 ≤ y →
      ‖(∑ n ∈ Finset.Icc 1 y, (c n : ℂ) * χ (n : ZMod q)) -
        Goldbach.principalFlag χ * (y : ℂ)‖ ≤
        C * Real.sqrt (y : ℝ) * Real.log (2 * (q : ℝ) * (y : ℝ)) ^ 2 := by
  classical
  obtain ⟨K_slice, hK_slice, hSlice⟩ :=
    jensen_criticalZeroSlice_bound_poly (d1 := d1) (d2 := d2) hA hb
  obtain ⟨C_ld, hC_ld, hLD⟩ :=
    norm_logDeriv_poly_le (d1 := d1) (d2 := d2) hA hb
  obtain ⟨L_vert, hL_vert, hVertical⟩ := GoldbachSmoothing.norm_left_vertical_integral_le
  -- Derived constants for left vertical, horizontal, and zero sums
  let A_left : ℝ := 21 * C_ld + 2
  let B_horiz : ℝ := C_ld * (3 + 4 * K_slice) + 1
  let Z_res : ℝ := 1024 * K_slice
  let c2pi : ℝ := 1 / (2 * Real.pi)
  let D_smooth : ℝ := c2pi * (L_vert * A_left) + Z_res
  let C_total : ℝ := D_smooth + M + 1
  have hA_left : 0 < A_left := by dsimp [A_left]; positivity
  have hB_horiz : 0 < B_horiz := by dsimp [B_horiz]; positivity
  have hZ_res : 0 < Z_res := by dsimp [Z_res]; positivity
  have hC_total : 0 < C_total := by dsimp [C_total, D_smooth, c2pi]; positivity
  refine ⟨C_total, hC_total, fun q _ χ y hy => ?_⟩
  let x : ℝ := (y : ℝ)
  let h : ℝ := Real.sqrt x
  let coeff : ℕ → ℂ := fun n => (c n : ℂ) * χ (n : ZMod q)
  let Fq : ℂ → ℂ := F q χ
  let δ : ℂ := Goldbach.principalFlag χ
  let clog : ℂ → ℂ := fun z => -logDeriv Fq z + δ / (z - 1)
  let K : ℂ → ℂ := GoldbachSmoothing.kernel x h
  let G : ℂ → ℂ := fun z => clog z * K z
  have hx : 2 ≤ x := by dsimp [x]; exact_mod_cast hy
  have hx0 : 0 < x := by linarith
  have hh : 0 < h := Real.sqrt_pos.2 hx0
  have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hq_pos : 0 < q := NeZero.pos q
  have hF_an : AnalyticOnNhd ℂ Fq {z | 0 < z.re} := hAnalytic q χ
  have hF_gr : ∀ z : ℂ, 1 / 8 ≤ z.re → z.re ≤ 4 →
      ‖Fq z‖ ≤ A * (q : ℝ) ^ d1 * (1 + ‖z‖) ^ d2 := hGrowth q χ
  have hF_anc : ∀ t : ℝ, b ≤ ‖Fq (⟨2, t⟩ : ℂ)‖ := hAnchor q χ
  have hF_erh : ∀ z : ℂ, 0 < z.re → Fq z = 0 → z.re = 1 / 2 := hERH q χ
  have hF_ord_ne_top : ∀ z : ℂ, 0 < z.re → analyticOrderAt Fq z ≠ ⊤ := by
    intro z hz
    let c0 : ℂ := ⟨2, 0⟩
    have hC : Fq c0 ≠ 0 := norm_pos_iff.mp (hb.trans_le (hF_anc 0))
    have hOrdC : analyticOrderAt Fq c0 ≠ ⊤ := by
      rw [(hF_an c0 (by simp [c0])).analyticOrderAt_eq_zero.mpr hC]
      exact ENat.zero_ne_top
    have hconn : IsPreconnected {w : ℂ | 0 < w.re} :=
      (convex_halfSpace_re_gt 0).isPreconnected
    exact hF_an.analyticOrderAt_ne_top_of_isPreconnected hconn (by simp [c0]) hz hOrdC
  have hF_ord_pos_iff : ∀ z : ℂ, 0 < z.re →
      (0 < analyticOrderNatAt Fq z ↔ Fq z = 0) := by
    intro z hz
    constructor
    · intro hpos; exact apply_eq_zero_of_analyticOrderNatAt_ne_zero hpos.ne'
    · intro hzero
      apply Nat.pos_of_ne_zero
      intro h0
      apply (hF_an z hz).analyticOrderAt_ne_zero.mpr hzero
      rw [← Nat.cast_analyticOrderNatAt (hF_ord_ne_top z hz), h0, Nat.cast_zero]
  have hF1_ne : Fq 1 ≠ 0 := by
    intro h0
    have := hF_erh 1 (by simp) h0
    norm_num at this
  have hδ_norm : ‖δ‖ ≤ 1 := by
    by_cases hχ : χ = 1 <;> simp [δ, Goldbach.principalFlag, hχ]
  -- Absolute summability of coeff at Re = 2
  have hAbs : Summable fun n => ‖LSeries.term coeff ((2 : ℝ) : ℂ) n‖ := by
    have hΛ : Summable fun n => M * ‖LSeries.term (fun k => (ArithmeticFunction.vonMangoldt k : ℂ)) (2 : ℂ) n‖ :=
      (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (2 : ℂ)) (by norm_num)).norm.mul_left M
    refine hΛ.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · dsimp only [coeff]
      simp only [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hc_nonneg n),
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg, ofReal_ofNat]
      have h1 : c n * ‖χ (n : ZMod q)‖ ≤ M * ArithmeticFunction.vonMangoldt n := by
        calc
          c n * ‖χ (n : ZMod q)‖ ≤ c n * 1 :=
            mul_le_mul_of_nonneg_left (χ.norm_le_one _) (hc_nonneg n)
          _ = c n := mul_one _
          _ ≤ M * ArithmeticFunction.vonMangoldt n := hc_le n
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right h1 (norm_nonneg _)
  have hcoeff0 : coeff 0 = 0 := by
    have h0 : c 0 = 0 := le_antisymm (by simpa using hc_le 0) (hc_nonneg 0)
    simp [coeff, h0]
  -- Smoothed sum equals vertical integral at Re = 2
  have hSmoothEq : (∑' n, coeff n * GoldbachSmoothing.cutoff x h n) =
      c2pi • ∫ t : ℝ, G (2 + (t : ℂ) * I) := by
    have h1 := GoldbachSmoothing.cutoff_tsum_eq_vertical coeff hcoeff0 hx0 hh (σ := 2) (by norm_num) hAbs
    rw [h1]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hre : 1 < (2 + (t : ℂ) * I).re := by simp
    have hld := hLogDeriv q χ (2 + (t : ℂ) * I) hre
    dsimp only [G, clog, coeff, K, Fq, δ]
    rw [ofReal_ofNat, hld]
  have hRint : Integrable (fun t : ℝ => G (2 + (t : ℂ) * I)) := by
    have h1 := GoldbachSmoothing.integrable_LSeries_mul_kernel coeff hx0 hh (σ := 2) (by norm_num) hAbs
    refine h1.congr (Eventually.of_forall fun t => ?_)
    have hre : 1 < (2 + (t : ℂ) * I).re := by simp
    have hld := hLogDeriv q χ (2 + (t : ℂ) * I) hre
    dsimp only [G, clog, coeff, K, Fq, δ]
    rw [ofReal_ofNat, hld]
  -- Left vertical bound & continuity on Re = 9/20
  have hLeftBound_pt : ∀ t : ℝ, ‖clog (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      A_left * Goldbach.logHeight q t := by
    intro t
    let z : ℂ := ((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I
    have hzr : z.re = 9 / 20 := by simp [z]
    have hzt : z = ⟨9 / 20, t⟩ := by apply Complex.ext <;> simp [z]
    have hDist (ρ : ℂ) (hρ : 0 < ρ.re) (hz : Fq ρ = 0) : (1 / 20 : ℝ) ≤ ‖⟨9 / 20, t⟩ - ρ‖ := by
      rw [← hzt]
      have h1 := Complex.re_le_norm (ρ - z)
      rw [sub_re, hF_erh ρ hρ hz, hzr, norm_sub_rev] at h1
      linarith
    have hPole : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have h1 := Complex.re_le_norm (1 - z)
      rw [sub_re, one_re, hzr, norm_sub_rev] at h1
      linarith
    have hld := hLD q Fq t (9 / 20) (1 / 20) hF_an hF_gr (hF_anc t)
      (by norm_num) (by norm_num) (by norm_num) hDist
    rw [← hzt] at hld
    have hpd : ‖δ / (z - 1)‖ ≤ 2 := by
      rw [norm_div]
      exact (div_le_div₀ zero_le_one hδ_norm (by norm_num) hPole).trans (by norm_num)
    have hl := Goldbach.logHeight_ge_one q t
    calc
      ‖clog z‖ ≤ ‖logDeriv Fq z‖ + ‖δ / (z - 1)‖ := by
        simpa only [clog, norm_neg] using norm_add_le (-logDeriv Fq z) (δ / (z - 1))
      _ ≤ C_ld * Goldbach.logHeight q t * (1 + (1 / 20 : ℝ)⁻¹) + 2 := add_le_add hld hpd
      _ ≤ A_left * Goldbach.logHeight q t := by dsimp [A_left]; norm_num; nlinarith
  have hLeftCont : Continuous (fun t : ℝ => clog (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) := by
    let z : ℝ → ℂ := fun t => ((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I
    have hcz : Continuous z := by fun_prop
    refine continuous_iff_continuousAt.mpr fun t => ?_
    have hzPos : 0 < (z t).re := by simp [z]
    have hFne : Fq (z t) ≠ 0 := by
      intro h0
      have := hF_erh (z t) hzPos h0
      simp [z] at this
      norm_num at this
    have hz1 : z t - 1 ≠ 0 := by
      intro h0
      have := congrArg Complex.re h0
      simp [z] at this
      norm_num at this
    have hAn : AnalyticAt ℂ clog (z t) :=
      (((hF_an (z t) hzPos).deriv.div (hF_an (z t) hzPos) hFne).neg).add
        (analyticAt_const.div (analyticAt_id.sub analyticAt_const) hz1)
    exact hAn.continuousAt.comp hcz.continuousAt
  -- Good horizontal heights avoiding zeros
  have hGoodExists : ∀ T : ℝ, (1 ≤ T ∨ T + 1 ≤ -1) → ∃ u ∈ Icc T (T + 1),
      (∀ ρ : ℂ, 0 < ρ.re → Fq ρ = 0 → ρ.im ≠ u) ∧
      (∀ σ ∈ Icc (9 / 20 : ℝ) 2, ‖clog ((σ : ℂ) + (u : ℂ) * I)‖ ≤
        B_horiz * Goldbach.logHeight q u ^ 2) := by
    intro T hT
    let middle := T + 1 / 2
    let Cnt := K_slice * Goldbach.logHeight q middle
    have hCnt : 0 ≤ Cnt := mul_nonneg hK_slice.le (zero_le_one.trans (Goldbach.logHeight_ge_one q middle))
    obtain ⟨hFinit, hN⟩ := hSlice q Fq middle hq_pos hF_an hF_gr (hF_anc middle)
      (fun z hz _ h0 => hF_erh z hz h0)
    have hAnMid : Fq (⟨2, middle⟩ : ℂ) ≠ 0 := norm_pos_iff.mp (hb.trans_le (hF_anc middle))
    obtain ⟨u, hu, hGap⟩ := Goldbach.exists_goodHeight_of_stripCount T Cnt hF_an hAnMid hFinit hN
    let d : ℝ := 1 / (2 * (1 + Cnt))
    have hd : 0 < d := by dsimp [d]; positivity
    have sep (ρ : ℂ) (hρ : 0 < ρ.re) (hZ : Fq ρ = 0) : d ≤ |u - ρ.im| :=
      hGap ρ hρ (by rw [hF_erh ρ hρ hZ]; norm_num) hZ
    refine ⟨u, hu, ?_, ?_⟩
    · intro ρ hρ hZ hEq
      have e := sep ρ hρ hZ
      rw [hEq, sub_self, abs_zero] at e
      exact (not_le_of_gt hd) e
    · intro σ hσ
      let z : ℂ := (σ : ℂ) + (u : ℂ) * I
      have hzu : z = ⟨σ, u⟩ := by apply Complex.ext <;> simp [z]
      have huAbs : 1 ≤ |u| := by
        rcases hT with ht | ht
        · have hu1 := ht.trans hu.1
          rwa [abs_of_nonneg (by linarith)]
        · have hu1 := hu.2.trans ht
          rw [abs_of_nonpos (by linarith)]
          linarith
      have hdist (ρ : ℂ) (hρ : 0 < ρ.re) (hZ : Fq ρ = 0) : d ≤ ‖⟨σ, u⟩ - ρ‖ := by
        rw [← hzu]
        exact (sep ρ hρ hZ).trans (by simpa [z] using Complex.abs_im_le_norm (z - ρ))
      have hPole : 1 ≤ ‖z - 1‖ := huAbs.trans (by simpa [z] using Complex.abs_im_le_norm (z - 1))
      have hdiff : |middle - u| ≤ 1 / 2 :=
        abs_le.mpr ⟨by dsimp [middle]; linarith [hu.2], by dsimp [middle]; linarith [hu.1]⟩
      have hmabs : |middle| ≤ |u| + 1 := by
        calc
          |middle| = |(middle - u) + u| := by rw [sub_add_cancel]
          _ ≤ |middle - u| + |u| := abs_add_le _ _
          _ ≤ |u| + 1 := by linarith
      have hlogCmp : Goldbach.logHeight q middle ≤ 2 * Goldbach.logHeight q u := by
        unfold Goldbach.logHeight
        have harg : 2 * (q : ℝ) * (2 + |middle|) ≤ (2 * (q : ℝ) * (2 + |u|)) ^ 2 := by
          have hu2 : 2 ≤ 2 + |u| := by linarith [abs_nonneg u]
          have h1 : 2 + |middle| ≤ 2 * (2 + |u|) := by linarith
          have h2 : 2 * (q : ℝ) * (2 + |u|) ≥ 4 := by nlinarith
          nlinarith [mul_nonneg (show 0 ≤ (q : ℝ) by positivity) (show 0 ≤ 2 + |u| by linarith)]
        have hlog := Real.log_le_log (by positivity) harg
        rw [Real.log_pow] at hlog
        simpa using hlog
      have hB_cnt : Cnt ≤ 2 * K_slice * Goldbach.logHeight q u := by
        dsimp [Cnt]; nlinarith [hK_slice]
      have hInv : 1 + d⁻¹ = 3 + 2 * Cnt := by dsimp [d]; rw [one_div, inv_inv]; ring
      have hl := Goldbach.logHeight_ge_one q u
      have hFactor : 1 + d⁻¹ ≤ (3 + 4 * K_slice) * Goldbach.logHeight q u := by
        rw [hInv]; nlinarith
      have hSq : 1 ≤ Goldbach.logHeight q u ^ 2 := by nlinarith
      have hld := hLD q Fq u σ d hF_an hF_gr (hF_anc u) hσ.1 hσ.2 hd hdist
      rw [← hzu] at hld
      have hpd : ‖δ / (z - 1)‖ ≤ 1 := by
        rw [norm_div]
        exact (div_le_div₀ zero_le_one hδ_norm zero_lt_one hPole).trans (by norm_num)
      calc
        ‖clog z‖ ≤ ‖logDeriv Fq z‖ + ‖δ / (z - 1)‖ := by
          simpa only [clog, norm_neg] using norm_add_le (-logDeriv Fq z) (δ / (z - 1))
        _ ≤ C_ld * Goldbach.logHeight q u * (1 + d⁻¹) + 1 := add_le_add hld hpd
        _ ≤ C_ld * Goldbach.logHeight q u * ((3 + 4 * K_slice) * Goldbach.logHeight q u) + 1 :=
          (add_le_add (mul_le_mul_of_nonneg_left hFactor (by positivity)) le_rfl)
        _ ≤ B_horiz * Goldbach.logHeight q u ^ 2 := by dsimp [B_horiz]; nlinarith
  -- Construct height sequences
  let good (u : ℝ) : Prop :=
    (∀ ρ : ℂ, 0 < ρ.re → Fq ρ = 0 → ρ.im ≠ u) ∧
      ∀ σ ∈ Icc (9 / 20 : ℝ) 2, ‖clog ((σ : ℂ) + (u : ℂ) * I)‖ ≤
        B_horiz * Goldbach.logHeight q u ^ 2
  obtain ⟨lo, up, _, hSign, hGood, hLoLimit, hUpLimit, hLoAbs, hUpAbs⟩ :=
    Goldbach.exists_height_sequences good hGoodExists
  -- Finite zero sets in each rectangle
  have hRectZeros : ∀ n : ℕ, ∃ S : Finset ℂ,
      (∀ z : ℂ, z ∈ S ↔ z ∈ (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) ∧ Fq z = 0) ∧
      (∀ z ∈ S, z ∈ (Ioo (9 / 20 : ℝ) 2 ×ℂ Ioo (lo n) (up n))) ∧
      (∀ z ∈ S, 0 < z.re ∧ Fq z = 0) := by
    intro n
    let rect : Set ℂ := Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)
    let zeros : Set ℂ := {z | z ∈ rect ∧ Fq z = 0}
    have hRectPos : rect ⊆ {z : ℂ | 0 < z.re} := fun z hz =>
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9 / 20) (mem_reProdIm.mp hz).1.1
    have hCompact : IsCompact rect := isCompact_Icc.reProdIm isCompact_Icc
    have hSupportFinite := (divisor Fq rect).finiteSupport hCompact
    have hFinite : zeros.Finite := by
      apply hSupportFinite.subset
      intro z hz
      change divisor Fq rect z ≠ 0
      have hzPos := hRectPos hz.1
      rw [(hF_an.mono hRectPos).divisor_apply hz.1,
        ← Nat.cast_analyticOrderNatAt (hF_ord_ne_top z hzPos),
        ENat.map_natCast, WithTop.untop₀_coe]
      exact_mod_cast ((hF_ord_pos_iff z hzPos).mpr hz.2).ne'
    let S := hFinite.toFinset
    have hPos (z : ℂ) (hz : z ∈ S) : 0 < z.re ∧ Fq z = 0 := by
      have hmem := hFinite.mem_toFinset.mp hz
      exact ⟨hRectPos hmem.1, hmem.2⟩
    refine ⟨S, fun z => hFinite.mem_toFinset, ?_, hPos⟩
    intro z hz
    have hmem := hFinite.mem_toFinset.mp hz
    have him := (mem_reProdIm.mp hmem.1).2
    have hzPos := hPos z hz
    have hre := hF_erh z hzPos.1 hzPos.2
    exact mem_reProdIm.mpr ⟨⟨by linarith, by linarith⟩,
      ⟨lt_of_le_of_ne him.1 ((hGood n).1.1 z hzPos.1 hzPos.2).symm,
       lt_of_le_of_ne him.2 ((hGood n).2.1 z hzPos.1 hzPos.2)⟩⟩
  choose S hZeros hInside hReal using hRectZeros
  let zeros (n : ℕ) : ℂ := ∑ ρ ∈ S n, (analyticOrderNatAt Fq ρ : ℂ) * K ρ
  let leftInt (n : ℕ) := ∫ t : ℝ in lo n..up n, G (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)
  let horizontal (u : ℝ) := ∫ σ : ℝ in (9 / 20 : ℝ)..2, G ((σ : ℂ) + (u : ℂ) * I)
  let err (n : ℕ) := I * (horizontal (lo n) - horizontal (up n))
  have hLeftBound (n : ℕ) : ‖leftInt n‖ ≤
      L_vert * A_left * Real.sqrt x * Real.log (2 * (q : ℝ) * x) ^ 2 :=
    hVertical (fun t => clog (((9 / 20 : ℝ) : ℂ) + (t : ℂ) * I)) x q A_left (lo n) (up n)
      hx hq hA_left.le hLeftCont hLeftBound_pt
  -- Residue zero-sum bound using Goldbach.smoothed_zero_sum_le
  have hZeroBound (n : ℕ) : ‖zeros n‖ ≤
      Z_res * Real.sqrt x * Real.log (2 * (q : ℝ) * x) ^ 2 := by
    let m (z : ℂ) : ℝ := analyticOrderNatAt Fq z
    have hm (z : ℂ) : 0 ≤ m z := Nat.cast_nonneg _
    have hLine : ∀ ρ ∈ S n, ρ.re = 1 / 2 := fun ρ hρ =>
      hF_erh ρ (hReal n ρ hρ).1 (hReal n ρ hρ).2
    have hCount' (t : ℝ) :
        (∑ ρ ∈ (S n).filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice Fq t), m ρ) ≤
          K_slice * Real.log (2 * (q : ℝ) * (2 + |t|)) := by
      obtain ⟨hfin, hbound⟩ := hSlice q Fq t hq_pos hF_an hF_gr (hF_anc t)
        (fun z hz _ h0 => hF_erh z hz h0)
      let zf := hfin.toFinset
      have hSub : (S n).filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice Fq t) ⊆ zf :=
        fun ρ hρ => hfin.mem_toFinset.mpr (Finset.mem_filter.mp hρ).2
      have hSupp : Function.support ((Goldbach.criticalZeroSlice Fq t).indicator m) ⊆ (zf : Set ℂ) := by
        intro ρ hρ
        apply hfin.mem_toFinset.mpr
        by_contra hnot
        exact hρ (indicator_of_notMem hnot _)
      have hEq : (∑ᶠ ρ : ℂ, (Goldbach.criticalZeroSlice Fq t).indicator m ρ) = ∑ ρ ∈ zf, m ρ := by
        rw [finsum_eq_sum_of_support_subset _ hSupp]
        exact Finset.sum_congr rfl fun ρ hρ => indicator_of_mem (hfin.mem_toFinset.mp hρ) _
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun ρ _ _ => hm ρ)).trans
        (hEq.symm.le.trans hbound)
    have hBucket (k : ℕ) :
        (∑ ρ ∈ (S n).filter (fun ρ => Nat.floor |ρ.im| = k), m ρ) ≤
          (4 * K_slice) * Real.log (2 * (q : ℝ) * ((k : ℝ) + 2)) := by
      let t : ℝ := (k : ℝ) + 1 / 2
      have ht : 0 ≤ t := by dsimp [t]; positivity
      have hincl (ρ : ℂ) (hρ : ρ ∈ S n) (hk : Nat.floor |ρ.im| = k) :
          ρ ∈ Goldbach.criticalZeroSlice Fq t ∨ ρ ∈ Goldbach.criticalZeroSlice Fq (-t) := by
        have hlo := Nat.floor_le (abs_nonneg ρ.im)
        have hhi := Nat.lt_floor_add_one |ρ.im|
        rw [hk] at hlo hhi
        have hre := hLine ρ hρ
        have hpos := (hReal n ρ hρ).1
        have hlt : ρ.re < 1 := by linarith
        have hz := (hReal n ρ hρ).2
        by_cases hsign : 0 ≤ ρ.im
        · left; rw [abs_of_nonneg hsign] at hlo hhi
          exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
        · right; rw [abs_of_neg (lt_of_not_ge hsign)] at hlo hhi
          exact ⟨hpos, hlt, abs_le.mpr ⟨by dsimp [t]; linarith, by dsimp [t]; linarith⟩, hz⟩
      have hsplit : (∑ ρ ∈ (S n).filter (fun ρ => Nat.floor |ρ.im| = k), m ρ) ≤
          (∑ ρ ∈ (S n).filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice Fq t), m ρ) +
          (∑ ρ ∈ (S n).filter (fun ρ => ρ ∈ Goldbach.criticalZeroSlice Fq (-t)), m ρ) := by
        simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have hnneg (p : Prop) [Decidable p] : 0 ≤ (if p then m ρ else 0) := by
          split <;> [exact hm ρ; exact le_rfl]
        by_cases hk : Nat.floor |ρ.im| = k
        · rcases hincl ρ hρ hk with hp | hng
          · simp only [hk, ite_true, hp]; exact le_add_of_nonneg_right (hnneg _)
          · simp only [hk, ite_true, hng]; exact le_add_of_nonneg_left (hnneg _)
        · simp only [hk, ite_false]; exact add_nonneg (hnneg _) (hnneg _)
      let U : ℝ := 2 * (q : ℝ) * ((k : ℝ) + 2)
      have hU : 2 ≤ U := by dsimp [U]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hArg : 2 * (q : ℝ) * (2 + |t|) ≤ U ^ 2 := by
        rw [abs_of_nonneg ht]
        have h0 : 2 + t ≤ 2 * ((k : ℝ) + 2) := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have h1 : 2 * (q : ℝ) * (2 + t) ≤ 2 * U := by dsimp [U]; nlinarith
        nlinarith [sq_nonneg (U - 2)]
      have hlog := Real.log_le_log (show 0 < 2 * (q : ℝ) * (2 + |t|) by positivity) hArg
      rw [Real.log_pow] at hlog; norm_num at hlog
      have hs := hsplit.trans (add_le_add (hCount' t) (hCount' (-t)))
      rw [abs_neg] at hs
      have htBound := mul_le_mul_of_nonneg_left hlog hK_slice.le
      exact hs.trans ((add_le_add htBound htBound).trans_eq (by dsimp [U]; ring))
    calc
      ‖zeros n‖ ≤ ∑ ρ ∈ S n, ‖(analyticOrderNatAt Fq ρ : ℂ) * K ρ‖ := norm_sum_le _ _
      _ = ∑ ρ ∈ S n, m ρ * ‖K ρ‖ := Finset.sum_congr rfl fun ρ _ => by simp [m]
      _ ≤ 256 * (4 * K_slice) * Real.sqrt x * Real.log (2 * (q : ℝ) * x) ^ 2 :=
        Goldbach.smoothed_zero_sum_le hq hx (by positivity) (S n) m (fun ρ _ => hm ρ) hLine hBucket
      _ = Z_res * Real.sqrt x * Real.log (2 * (q : ℝ) * x) ^ 2 := by dsimp [Z_res]; ring
  have hHorizLo : Tendsto (fun n => horizontal (lo n)) atTop (𝓝 0) :=
    Goldbach.tendsto_horizontal_kernel_integral_zero hx hh (by norm_num) hq hB_horiz.le clog lo
      hLoAbs (Eventually.of_forall fun n => (hGood n).1.2)
  have hHorizUp : Tendsto (fun n => horizontal (up n)) atTop (𝓝 0) :=
    Goldbach.tendsto_horizontal_kernel_integral_zero hx hh (by norm_num) hq hB_horiz.le clog up
      hUpAbs (Eventually.of_forall fun n => (hGood n).2.2)
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, sub_zero, mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => I) atTop (𝓝 I)).mul (hHorizLo.sub hHorizUp)
  have hRect (n : ℕ) : (∫ t : ℝ in lo n..up n, G (2 + (t : ℂ) * I)) =
      leftInt n + (2 * Real.pi) • (δ * K 1 - zeros n) + err n := by
    have hRectPos : (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) ⊆ {z : ℂ | 0 < z.re} :=
      fun z hz => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 9 / 20) (mem_reProdIm.mp hz).1.1
    have hKanalytic : AnalyticOnNhd ℂ K (Icc (9 / 20 : ℝ) 2 ×ℂ Icc (lo n) (up n)) :=
      (GoldbachSmoothing.kernel_analytic hx0 hh).mono hRectPos
    have hr := Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul Fq K (S n) δ
      (by norm_num) (by norm_num) (hSign n).1 (hSign n).2
      (hF_an.mono hRectPos) hKanalytic
      (fun z hz => ⟨fun h => (hZeros n z).2 ⟨hz, h⟩, fun h => ((hZeros n z).1 h).2⟩)
      (fun z hz => ⟨(hInside n z hz).1.1, (hInside n z hz).1.2,
        (hInside n z hz).2.1, (hInside n z hz).2.2⟩)
      (fun z hz => hF_ord_ne_top z (hReal n z hz).1) hF1_ne
    have hr' := Goldbach.right_vertical_integral_of_rect hr
    simpa only [Complex.real_smul, ofReal_mul, ofReal_ofNat, leftInt, horizontal, err, zeros,
      G, clog] using hr'
  have hSmoothedBound : ‖(∑' n, coeff n * GoldbachSmoothing.cutoff x h n) - δ * K 1‖ ≤
      D_smooth * Real.sqrt x * Real.log (2 * (q : ℝ) * x) ^ 2 := by
    have hf := Goldbach.vertical_contour_error_le hRint hLoLimit hUpLimit hErr
      (Eventually.of_forall hRect) (Eventually.of_forall hLeftBound) (Eventually.of_forall hZeroBound)
    rw [hSmoothEq]
    exact hf.trans_eq (by dsimp [D_smooth, c2pi]; ring)
  -- Un-smooth from cutoff(x, h) to ∑_{n ∈ Icc 1 y} coeff n and replace K 1 with y
  let L_log := Real.log (2 * (q : ℝ) * x)
  have hArg : 2 * x ≤ 2 * (q : ℝ) * x := mul_le_mul_of_nonneg_right (by linarith) hx0.le
  have hL_ge1 : 1 ≤ L_log := by
    have hlog2 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at hlog2
    have hlog4 : 1 ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith
    exact hlog4.trans (Real.log_le_log (by norm_num) ((by linarith : (4 : ℝ) ≤ 2 * x).trans hArg))
  have hLsq : L_log ≤ L_log ^ 2 := by nlinarith
  have hsqrt_le : h ≤ x := by
    dsimp [h]
    calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = x := Real.sqrt_sq hx0.le
  have hUnsmooth : ‖(∑' n, coeff n * GoldbachSmoothing.cutoff x h n) -
      ∑ n ∈ Finset.range (y + 1), coeff n‖ ≤ M * h * Real.log (2 * x) := by
    have hbd := GoldbachSmoothing.norm_cutoff_sub_sharp coeff y (h := h) (M := M * Real.log (2 * x))
      hh (mul_nonneg hM.le (Real.log_nonneg (by linarith))) (fun n hn => ?_)
    · simpa only [x, mul_assoc, mul_left_comm] using hbd
    by_cases hn0 : n = 0
    · subst hn0; rw [hcoeff0, norm_zero]; exact mul_nonneg hM.le (Real.log_nonneg (by linarith))
    have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hn_le : (n : ℝ) ≤ 2 * x := by
      have : (n : ℝ) ≤ (y : ℝ) + h := by linarith
      dsimp [x]; linarith
    dsimp [coeff]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nonneg n)]
    calc
      c n * ‖χ (n : ZMod q)‖ ≤ c n * 1 := mul_le_mul_of_nonneg_left (χ.norm_le_one _) (hc_nonneg n)
      _ = c n := mul_one _
      _ ≤ M * ArithmeticFunction.vonMangoldt n := hc_le n
      _ ≤ M * Real.log (n : ℝ) := mul_le_mul_of_nonneg_left ArithmeticFunction.vonMangoldt_le_log hM.le
      _ ≤ M * Real.log (2 * x) := mul_le_mul_of_nonneg_left (Real.log_le_log hnR hn_le) hM.le
  have hRange_eq_Icc : (∑ n ∈ Finset.range (y + 1), coeff n) = ∑ n ∈ Finset.Icc 1 y, coeff n := by
    rw [show Finset.range (y + 1) = insert 0 (Finset.Icc 1 y) by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega]
    rw [Finset.sum_insert (by simp), hcoeff0, zero_add]
  have hErr1 : ‖(∑ n ∈ Finset.Icc 1 y, coeff n) - (∑' n, coeff n * GoldbachSmoothing.cutoff x h n)‖ ≤
      M * h * L_log ^ 2 := by
    rw [← hRange_eq_Icc, norm_sub_rev]
    calc
      _ ≤ M * h * Real.log (2 * x) := hUnsmooth
      _ ≤ M * h * L_log ^ 2 :=
        mul_le_mul_of_nonneg_left ((Real.log_le_log (by linarith) hArg).trans hLsq) (by positivity)
  have hKernel : K 1 - (y : ℂ) = ((h / 2 : ℝ) : ℂ) := by
    dsimp [K, x]
    simp only [GoldbachSmoothing.kernel_at_one hh, Complex.ofReal_add, Complex.ofReal_natCast, add_sub_cancel_left]
  have hErr2 : ‖δ * K 1 - δ * (y : ℂ)‖ ≤ h * L_log ^ 2 := by
    rw [← mul_sub, hKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hh.le (by norm_num))]
    calc
      ‖δ‖ * (h / 2) ≤ 1 * (h / 2) := mul_le_mul_of_nonneg_right hδ_norm (by positivity)
      _ ≤ h := by linarith
      _ = h * 1 := (mul_one _).symm
      _ ≤ h * L_log ^ 2 := mul_le_mul_of_nonneg_left (hL_ge1.trans hLsq) hh.le
  calc
    ‖(∑ n ∈ Finset.Icc 1 y, coeff n) - δ * (y : ℂ)‖
        ≤ ‖(∑ n ∈ Finset.Icc 1 y, coeff n) - (∑' n, coeff n * GoldbachSmoothing.cutoff x h n)‖ +
          (‖(∑' n, coeff n * GoldbachSmoothing.cutoff x h n) - δ * K 1‖ + ‖δ * K 1 - δ * (y : ℂ)‖) := by
            calc
              _ ≤ ‖(∑ n ∈ Finset.Icc 1 y, coeff n) - (∑' n, coeff n * GoldbachSmoothing.cutoff x h n)‖ +
                  ‖(∑' n, coeff n * GoldbachSmoothing.cutoff x h n) - δ * (y : ℂ)‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
              _ ≤ _ := add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ _ _)
    _ ≤ M * h * L_log ^ 2 + (D_smooth * h * L_log ^ 2 + h * L_log ^ 2) :=
      (add_le_add hErr1 (add_le_add hSmoothedBound hErr2))
    _ = C_total * h * L_log ^ 2 := by dsimp [C_total]; ring

end

end CubicTracePrefix
