import Mathlib
open MeasureTheory
namespace CircleSeries
noncomputable section
local instance twoPositive : Fact (0 < (2:ℝ)) := ⟨by norm_num⟩
private def make (L : ℝ) : C(AddCircle (2:ℝ), ℂ) :=
  ⟨fun z => ((‖z‖ + Real.exp (-2*L*‖z‖)*L:ℝ):ℂ), by fun_prop⟩

private def coef (L : ℝ) (n : ℤ) :=
  ∫ x in (0:ℝ)..1, Real.cos (Real.pi * n * x) * (x + Real.exp (-2*L*x) * L)

private lemma atSmall (L x : ℝ) (hx : |x| ≤ 1) :
    make L (x : AddCircle (2:ℝ)) = ((|x| + Real.exp (-2*L*|x|)*L:ℝ):ℂ) := by
  have he := (AddCircle.norm_coe_eq_abs_iff (2:ℝ) (by norm_num) (x := x)).mpr
    (by norm_num; exact hx)
  change ((‖(x : AddCircle (2:ℝ))‖ + _ : ℝ) : ℂ) = _
  simp only [he]

private lemma fourier_eq (L : ℝ) (n : ℤ) : fourierCoeff (make L) n = (coef L n:ℂ) := by
  let f : ℝ → ℂ := fun x => fourier (-n) (x : AddCircle (2:ℝ)) * make L x
  have hf : Continuous f := by
    exact ((fourier (-n)).continuous.comp (AddCircle.continuous_mk' 2)).mul
      ((make L).continuous.comp (AddCircle.continuous_mk' 2))
  have ha (x : ℝ) (hx : x ∈ Set.uIcc (0:ℝ) 1) :
      f (-x) + f x = (2:ℂ) * ((Real.cos (Real.pi * n * x) *
        (x + Real.exp (-2*L*x) * L):ℝ):ℂ) := by
    rw [Set.uIcc_of_le zero_le_one] at hx
    have hx' : |x| ≤ 1 := by rw [abs_of_nonneg hx.1]; exact hx.2
    unfold f
    rw [atSmall _ _ (by rwa [abs_neg]), atSmall _ _ hx', abs_neg, abs_of_nonneg hx.1]
    rw [fourier_coe_apply, fourier_coe_apply]
    rw [Complex.ofReal_mul, Complex.ofReal_cos]
    push_cast
    rw [show 2*(Real.pi:ℂ)*Complex.I*(-(n:ℂ))*(-(x:ℂ))/2 =
          (Real.pi:ℂ)*n*x*Complex.I by ring,
        show 2*(Real.pi:ℂ)*Complex.I*(-(n:ℂ))*(x:ℂ)/2 =
          -((Real.pi:ℂ)*n*x)*Complex.I by ring]
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    ring
  rw [fourierCoeff_eq_intervalIntegral (make L) n (-1), show (-1:ℝ)+2 = 1 by norm_num]
  change (1/(2:ℝ)) • (∫ x in (-1:ℝ)..1, f x) = _
  have hi : (∫ x in (0:ℝ)..1, f (-x)) = ∫ x in (-1:ℝ)..0, f x := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-1) 0) (hf.intervalIntegrable 0 1), ← hi,
    ← intervalIntegral.integral_add ((show Continuous (fun x : ℝ => f (-x)) from hf.comp continuous_neg).intervalIntegrable 0 1)
      (hf.intervalIntegrable _ _), intervalIntegral.integral_congr (f := fun x => f (-x) + f x) (g := fun x : ℝ => (2:ℂ) * ((Real.cos (Real.pi * n * x) * (x + Real.exp (-2*L*x) * L):ℝ):ℂ)) ha,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, Complex.real_smul]
  unfold coef
  push_cast
  ring
private lemma zero (L : ℝ) : coef L 0 = 1 - Real.exp (-2*L) / 2 := by
  let P := fun x : ℝ => x^2/2 - Real.exp (-2*L*x)/2
  have hd (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) :
      HasDerivAt P (x + Real.exp (-2*L*x)*L) x := by
    have d := hasDerivAt_id' x
    refine (((d.pow 2).div_const 2).sub (((d.const_mul (-2*L)).exp).div_const 2)).congr_deriv ?_
    ring
  have hc : Continuous (fun x : ℝ => x + Real.exp (-2*L*x)*L) := by fun_prop
  simp only [coef, Int.cast_zero, mul_zero, zero_mul, Real.cos_zero, one_mul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  simp only [P, mul_one, mul_zero, Real.exp_zero]
  ring
private lemma moment (L : ℝ) (hL : 0 < L) (n : ℤ) (hn : n ≠ 0) :
    (∫ x in (0:ℝ)..1, Real.cos (Real.pi * n * x) * (x + Real.exp (-2*L*x) * L)) =
      2*L^2/(4*L^2+Real.pi^2*(n:ℝ)^2)*(1-(-1:ℝ)^n * Real.exp (-2*L)) +
      (((-1:ℝ)^n-1)/(Real.pi^2*(n:ℝ)^2)) := by
  let b := Real.pi * (n:ℝ)
  have hb : b ≠ 0 := mul_ne_zero Real.pi_ne_zero (by exact_mod_cast hn)
  have hd : 4*L^2 + b^2 ≠ 0 := by positivity
  let U := fun x : ℝ => (b*x*Real.sin (b*x) + Real.cos (b*x)) / b^2
  let V := fun x : ℝ => Real.exp (-2*L*x) * L *
    (-2*L*Real.cos (b*x) + b*Real.sin (b*x)) / (4*L^2 + b^2)
  have du (x : ℝ) : HasDerivAt U (Real.cos (b*x) * x) x := by
    have db := (hasDerivAt_id' x).const_mul b
    refine (((db.mul db.sin).add db.cos).div_const (b^2)).congr_deriv ?_
    apply (div_eq_iff (pow_ne_zero 2 hb)).2
    ring
  have dv (x : ℝ) : HasDerivAt V (Real.cos (b*x) * (Real.exp (-2*L*x)*L)) x := by
    have db := (hasDerivAt_id' x).const_mul b
    have de := (((hasDerivAt_id' x).const_mul (-2*L)).exp).mul_const L
    have dt := (db.cos.const_mul (-2*L)).add (db.sin.const_mul b)
    refine ((de.mul dt).div_const (4*L^2 + b^2)).congr_deriv ?_
    apply (div_eq_iff hd).2
    simp only [Pi.add_apply]
    ring
  have d (x : ℝ) (_ : x ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt (fun y => U y + V y)
      (Real.cos (Real.pi * n * x) * (x + Real.exp (-2*L*x) * L)) x := by
    rw [mul_add]
    exact (du x).add (dv x)
  have hc : Continuous (fun x : ℝ => Real.cos (Real.pi * n * x) *
      (x + Real.exp (-2*L*x) * L)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d (hc.intervalIntegrable _ _)]
  have hs : Real.sin b = 0 := by rw [show b = (n:ℝ)*Real.pi from mul_comm _ _, Real.sin_int_mul_pi]
  have ht : Real.cos b = (-1:ℝ)^n := by rw [show b = (n:ℝ)*Real.pi from mul_comm _ _, Real.cos_int_mul_pi]
  simp only [U, V, mul_one, mul_zero, Real.sin_zero, Real.cos_zero,
    Real.exp_zero, hs, ht, zero_add, add_zero]
  rw [show b^2 = Real.pi^2 * (n:ℝ)^2 from mul_pow _ _ _]
  ring
private lemma posBound (L : ℝ) (hL : 27/20 ≤ L) (n : ℤ) (hn : n ≠ 0) :
    let a := 2*L^2/(4*L^2+Real.pi^2*(n:ℝ)^2)*(1-(-1:ℝ)^n * Real.exp (-2*L)) +
      (((-1:ℝ)^n-1)/(Real.pi^2*(n:ℝ)^2))
    0 < a ∧ a ≤ (4*L^2)/(n:ℝ)^2 := by
  dsimp only
  have hx : 181/100 ≤ L^2 := by nlinarith [sq_nonneg (L - 27/20)]
  have hy : 1 ≤ (n:ℝ)^2 := by
    have hi : (1:ℤ) ≤ n^2 := by
      rcases lt_or_gt_of_ne hn with hn' | hn'
      · nlinarith [show n ≤ -1 by omega, sq_nonneg (n+1)]
      · nlinarith [show 1 ≤ n by omega, sq_nonneg (n-1)]
    exact_mod_cast hi
  set z := Real.pi^2*(n:ℝ)^2
  have hz : 9*(n:ℝ)^2 ≤ z := by
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three]) (sq_nonneg _)
  have hz9 : 9 ≤ z := by linarith
  have hz0 : 0 < z := by linarith
  have hd : 0 < 4*L^2+z := by positivity
  have hm : 4*L^2+z < L^2*z := by
    nlinarith only [hx, hz9, mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hz9)]
  set b := 2*L^2/(4*L^2+z)
  have hb : 2/z < b := by
    apply (div_lt_div_iff₀ hz0 hd).2
    linarith only [hm]
  have hb0 : 0 < b := lt_trans (by positivity) hb
  have hu : b*2 ≤ 4*L^2/(n:ℝ)^2 := by
    have hy0 : 0 < (n:ℝ)^2 := by linarith
    unfold b
    rw [div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hd hy0).2
    nlinarith only [mul_le_mul_of_nonneg_left
      (show (n:ℝ)^2 ≤ 4*L^2+z by linarith) (sq_nonneg L)]
  have ht := Real.exp_pos (-2*L)
  have ht1 : Real.exp (-2*L) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [neg_one_zpow_eq_ite]
  split
  · simp only [one_mul, sub_self, zero_div, add_zero]
    exact ⟨mul_pos hb0 (by linarith), by nlinarith only [hu, mul_pos hb0 ht, hb0]⟩
  · rw [neg_one_mul, sub_neg_eq_add, show (-1:ℝ)-1 = -2 by norm_num, neg_div]
    have hp : 0 < 2/z := by positivity
    constructor <;> nlinarith only [hb, hu, hp, hb0, mul_pos hb0 ht,
      mul_lt_mul_of_pos_left ht1 hb0]
private lemma recover (f : C(AddCircle (2:ℝ), ℂ)) (c : ℤ → ℝ)
    (hc : ∀ n, fourierCoeff f n = (c n:ℂ)) (B : ℝ)
    (hb : ∀ n : ℤ, n ≠ 0 → 0 < c n ∧ c n ≤ B/(n:ℝ)^2) (α : ℝ) :
    (f (α : AddCircle (2:ℝ))).re = (∑' n : ℤ,
      (c n:ℂ) * Complex.exp (Real.pi * Complex.I * (n:ℂ) * (α:ℂ))).re := by
  have hp : Summable (fun n : ℤ => 1 / (n:ℝ)^2) :=
    Real.summable_one_div_int_pow.mpr (by decide)
  have hs : Summable (fourierCoeff f) := by
    refine Summable.of_norm_bounded_eventually (hp.mul_left B) ?_
    filter_upwards [Filter.eventually_cofinite_ne (0:ℤ)] with n hn
    obtain ⟨hpos, hle⟩ := hb n hn
    rw [hc n, Complex.norm_of_nonneg hpos.le, ← mul_div_assoc, mul_one]
    exact hle
  apply congrArg Complex.re
  refine (has_pointwise_sum_fourier_series_of_summable (f := f) hs
    (α : AddCircle (2:ℝ))).tsum_eq.symm.trans ?_
  apply tsum_congr
  intro n
  rw [hc n, smul_eq_mul, fourier_coe_apply, Complex.ofReal_ofNat]
  apply congrArg (fun z : ℂ => (c n : ℂ) * Complex.exp z)
  ring
end
end CircleSeries

theorem Conjectures.TriangleLogSaving.Fa05 : (∀ (T : ℝ), 4 ≤ T →
  let L : ℝ := Real.log T
  let G : ℝ → ℝ := fun α => |α| + Real.rpow T (-2 * |α|) * L
  ∃ (Gt : ℝ → ℝ) (c : ℤ → ℝ),
    Function.Periodic Gt 2 ∧ Continuous Gt ∧
    (∀ α : ℝ, -1 ≤ α → α ≤ 1 → Gt α = G α) ∧
    (∀ α : ℝ, 0 ≤ Gt α) ∧
    (∀ α : ℝ,
      Gt α = (∑' n : ℤ,
        (c n : ℂ) *
          Complex.exp (Real.pi * Complex.I * (n : ℂ) * (α : ℂ))).re) ∧
    c 0 = 1 - Real.rpow T (-2) / 2 ∧
    (∀ n : ℤ, n ≠ 0 →
      c n = (2 * L ^ 2 / (4 * L ^ 2 + Real.pi ^ 2 * (n : ℝ) ^ 2)) *
          (1 - (-1 : ℝ) ^ (n : ℤ) * Real.rpow T (-2)) +
        (((-1 : ℝ) ^ (n : ℤ) - 1) / (Real.pi ^ 2 * (n : ℝ) ^ 2))) ∧
    (∀ n : ℤ, 0 < c n) ∧
    (∀ α : ℝ, 1 ≤ α → α ≤ 3 / 2 → 2 - α ≤ Gt α) ∧
    Gt 2 = Real.log T) := by
  intro T hT L G
  have ht : 0 < T := by linarith
  have hl : 27/20 ≤ L := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 4) hT
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h
    unfold L
    linarith [Real.log_two_gt_d9]
  have hl0 : 0 < L := by linarith
  have he (x : ℝ) : Real.rpow T (-2*x) = Real.exp (-2*L*x) := by
    change T ^ (-2*x) = _
    rw [Real.rpow_def_of_pos ht]
    unfold L
    congr 1
    ring
  have h2 : Real.rpow T (-2) = Real.exp (-2*L) := by simpa using he 1
  let F := CircleSeries.make L
  let c := CircleSeries.coef L
  have hb (n : ℤ) (hn : n ≠ 0) : 0 < c n ∧ c n ≤ 4*L^2/(n:ℝ)^2 := by
    unfold c CircleSeries.coef
    rw [CircleSeries.moment L hl0 n hn]
    exact CircleSeries.posBound L hl n hn
  refine ⟨fun x : ℝ => (F x).re, c, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    rw [AddCircle.coe_add_period]
  · exact Complex.continuous_re.comp (F.continuous.comp (AddCircle.continuous_mk' 2))
  · intro x hx hy
    dsimp only [F,G]
    rw [CircleSeries.atSmall _ _ (abs_le.mpr ⟨hx,hy⟩), Complex.ofReal_re, he]
  · intro x
    change 0 ≤ ((‖(x:AddCircle (2:ℝ))‖ + Real.exp (-2*L*‖(x:AddCircle (2:ℝ))‖)*L:ℝ):ℂ).re
    rw [Complex.ofReal_re]
    positivity
  · exact CircleSeries.recover F c (CircleSeries.fourier_eq L) _ hb
  · rw [h2]
    exact CircleSeries.zero L
  · intro n hn
    rw [h2]
    exact CircleSeries.moment L hl0 n hn
  · intro n
    rcases eq_or_ne n 0 with rfl|hn
    · unfold c
      rw [CircleSeries.zero]
      linarith [Real.exp_lt_one_iff.mpr (show -2*L < 0 by linarith)]
    · exact (hb n hn).1
  · intro x hx hy
    have hx' : |x-2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hcast : (x : AddCircle (2:ℝ)) = ((x-2:ℝ) : AddCircle (2:ℝ)) := by
      simpa using (AddCircle.coe_add_period 2 (x-2))
    dsimp only [F]
    rw [hcast, CircleSeries.atSmall _ _ hx', Complex.ofReal_re,
      abs_of_nonpos (show x-2 ≤ 0 by linarith), neg_sub]
    exact le_add_of_nonneg_right (by positivity)
  · unfold F
    change (CircleSeries.make L (((2:ℝ)) : AddCircle (2:ℝ))).re = _
    rw [AddCircle.coe_period]
    change ((‖(0:AddCircle (2:ℝ))‖ + Real.exp (-2*L*‖(0:AddCircle (2:ℝ))‖)*L:ℝ):ℂ).re = _
    simp [L]
