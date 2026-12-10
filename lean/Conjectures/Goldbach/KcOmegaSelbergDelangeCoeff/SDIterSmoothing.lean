import Mathlib
import Conjectures.Goldbach.GrhProgressionError

/-!
# Iterated Cesàro Smoothing Kernel and Mellin Inversion

Builds an `k`-fold iterated Cesàro smoothing cutoff `iterCutoffR k x h t` and its
closed-form Mellin transform `iterKernel k x h s` with arbitrary polynomial vertical
decay `O_k(x^{Re s} / (δ^{k+1} * (1 + |Im s|)^{k+2}))` on `{Re s > 0}`, directly by
iterating `GoldbachSmoothing.cutoff_tsum_eq_vertical`.
-/

namespace KcOmegaSD

open Complex Real Filter MeasureTheory Set Topology
open scoped BigOperators Interval

noncomputable section

/-- `m`-fold forward difference with step `h`. -/
def fwdDiff (h : ℝ) : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, g, x => g x
  | m + 1, g, x => fwdDiff h m g (x + h) - fwdDiff h m g x

/-- Real-valued `k`-fold iterated Cesàro cutoff supported on `(-∞, x + (k + 1) * h]`. -/
def iterCutoffR : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, x, h, t => (max (x + h - t) 0 - max (x - t) 0) / h
  | k + 1, x, h, t => (1 / h) * ∫ u in (0 : ℝ)..h, iterCutoffR k (x + u) h t

/-- Closed-form Mellin transform of `iterCutoffR k x h`. -/
def iterKernel (k : ℕ) (x h : ℝ) (s : ℂ) : ℂ :=
  fwdDiff h (k + 1) (fun y : ℝ => (y : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ))) x /
    (((h : ℂ) ^ (k + 1)) * ∏ j ∈ Finset.range (k + 2), (s + (j : ℂ)))

lemma iterCutoffR_zero_eq_cutoff (x h t : ℝ) :
    ((iterCutoffR 0 x h t : ℝ) : ℂ) = GoldbachSmoothing.cutoff x h t := by
  unfold iterCutoffR GoldbachSmoothing.cutoff GoldbachSmoothing.triangle
  push_cast
  rfl

lemma iterKernel_zero_eq_kernel (x h : ℝ) (s : ℂ) :
    iterKernel 0 x h s = GoldbachSmoothing.kernel x h s := by
  unfold iterKernel fwdDiff GoldbachSmoothing.kernel
  simp only [Nat.cast_one, pow_one, Finset.prod_range_succ, Finset.range_one, Finset.prod_singleton,
    Nat.cast_zero, add_zero]
  congr 1
  ring

/-! ### Part 1: Properties of `iterCutoffR` -/

lemma iterCutoffR_lipschitz (k : ℕ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    ∀ x₁ x₂ : ℝ, |iterCutoffR k x₁ h t - iterCutoffR k x₂ h t| ≤ (2 / h) * |x₁ - x₂| := by
  induction k with
  | zero =>
    intro x₁ x₂
    unfold iterCutoffR
    rw [← sub_div, abs_div, abs_of_pos hh]
    have hmax_lip : ∀ a b : ℝ, |max a 0 - max b 0| ≤ |a - b| := fun a b => by
      rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
      · simp [max_eq_right ha, max_eq_right hb]
      · simp only [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb]
        rw [abs_of_nonpos (by linarith)]; linarith
      · simp only [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha]
        rw [abs_of_nonneg (by linarith)]; linarith
      · simp [max_eq_left ha, max_eq_left hb]
    have h1 : |(max (x₁ + h - t) 0 - max (x₁ - t) 0) - (max (x₂ + h - t) 0 - max (x₂ - t) 0)| ≤
        2 * |x₁ - x₂| := by
      have hre : (max (x₁ + h - t) 0 - max (x₁ - t) 0) - (max (x₂ + h - t) 0 - max (x₂ - t) 0) =
          (max (x₁ + h - t) 0 - max (x₂ + h - t) 0) - (max (x₁ - t) 0 - max (x₂ - t) 0) := by ring
      rw [hre]
      calc _ ≤ |max (x₁ + h - t) 0 - max (x₂ + h - t) 0| + |max (x₁ - t) 0 - max (x₂ - t) 0| :=
            abs_sub _ _
        _ ≤ |(x₁ + h - t) - (x₂ + h - t)| + |(x₁ - t) - (x₂ - t)| := by
            exact add_le_add (hmax_lip _ _) (hmax_lip _ _)
        _ = 2 * |x₁ - x₂| := by
            rw [show (x₁ + h - t) - (x₂ + h - t) = x₁ - x₂ by ring,
              show (x₁ - t) - (x₂ - t) = x₁ - x₂ by ring]; ring
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h1 hh.le
  | succ k ih =>
    intro x₁ x₂
    unfold iterCutoffR
    rw [← mul_sub, abs_mul, abs_of_pos (one_div_pos.mpr hh)]
    have hcont1 : Continuous (fun u : ℝ => iterCutoffR k (x₁ + u) h t) := by
      refine continuous_iff_continuousAt.mpr fun u₀ => Metric.continuousAt_iff.mpr fun ε hε => ?_
      refine ⟨ε / (2 / h + 1), by positivity, fun u hu => ?_⟩
      rw [Real.dist_eq] at hu ⊢
      have h1 := ih (x₁ + u) (x₁ + u₀)
      rw [show (x₁ + u) - (x₁ + u₀) = u - u₀ by ring] at h1
      have hpos : 0 < 2 / h + 1 := by positivity
      calc |iterCutoffR k (x₁ + u) h t - iterCutoffR k (x₁ + u₀) h t|
          ≤ (2 / h) * |u - u₀| := h1
        _ ≤ (2 / h + 1) * |u - u₀| := by nlinarith [abs_nonneg (u - u₀)]
        _ < (2 / h + 1) * (ε / (2 / h + 1)) := mul_lt_mul_of_pos_left hu hpos
        _ = ε := mul_div_cancel₀ ε hpos.ne'
    have hcont2 : Continuous (fun u : ℝ => iterCutoffR k (x₂ + u) h t) := by
      refine continuous_iff_continuousAt.mpr fun u₀ => Metric.continuousAt_iff.mpr fun ε hε => ?_
      refine ⟨ε / (2 / h + 1), by positivity, fun u hu => ?_⟩
      rw [Real.dist_eq] at hu ⊢
      have h1 := ih (x₂ + u) (x₂ + u₀)
      rw [show (x₂ + u) - (x₂ + u₀) = u - u₀ by ring] at h1
      have hpos : 0 < 2 / h + 1 := by positivity
      calc |iterCutoffR k (x₂ + u) h t - iterCutoffR k (x₂ + u₀) h t|
          ≤ (2 / h) * |u - u₀| := h1
        _ ≤ (2 / h + 1) * |u - u₀| := by nlinarith [abs_nonneg (u - u₀)]
        _ < (2 / h + 1) * (ε / (2 / h + 1)) := mul_lt_mul_of_pos_left hu hpos
        _ = ε := mul_div_cancel₀ ε hpos.ne'
    rw [← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (2 / h) * |x₁ - x₂|) (a := 0) (b := h) fun u _ => by
        rw [Real.norm_eq_abs]
        simpa [show (x₁ + u) - (x₂ + u) = x₁ - x₂ by ring] using ih (x₁ + u) (x₂ + u)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hh] at hbd
    calc (1 / h) * |∫ u in (0 : ℝ)..h, (iterCutoffR k (x₁ + u) h t - iterCutoffR k (x₂ + u) h t)|
        ≤ (1 / h) * ((2 / h) * |x₁ - x₂| * h) :=
          mul_le_mul_of_nonneg_left hbd (one_div_pos.mpr hh).le
      _ = (2 / h) * |x₁ - x₂| := by field_simp [hh.ne']

lemma continuous_iterCutoffR (k : ℕ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    Continuous (fun x : ℝ => iterCutoffR k x h t) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => Metric.continuousAt_iff.mpr fun ε hε => ?_
  have hpos : 0 < 2 / h + 1 := by positivity
  refine ⟨ε / (2 / h + 1), by positivity, fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  calc |iterCutoffR k x h t - iterCutoffR k x₀ h t|
      ≤ (2 / h) * |x - x₀| := iterCutoffR_lipschitz k hh t x x₀
    _ ≤ (2 / h + 1) * |x - x₀| := by nlinarith [abs_nonneg (x - x₀)]
    _ < (2 / h + 1) * (ε / (2 / h + 1)) := mul_lt_mul_of_pos_left hx hpos
    _ = ε := mul_div_cancel₀ ε hpos.ne'

lemma iterCutoffR_bounds (k : ℕ) {h : ℝ} (hh : 0 < h) (t : ℝ) :
    (∀ x : ℝ, 0 ≤ iterCutoffR k x h t ∧ iterCutoffR k x h t ≤ 1) ∧
    (∀ x₁ x₂ : ℝ, x₁ ≤ x₂ → iterCutoffR k x₁ h t ≤ iterCutoffR k x₂ h t) ∧
    (∀ x : ℝ, t ≤ x → iterCutoffR k x h t = 1) ∧
    (∀ x : ℝ, x + ((k + 1 : ℕ) : ℝ) * h ≤ t → iterCutoffR k x h t = 0) := by
  induction k with
  | zero =>
    refine ⟨fun x => ?_, fun x₁ x₂ hle => ?_, fun x htx => ?_, fun x hxt => ?_⟩
    · unfold iterCutoffR
      constructor
      · exact div_nonneg (sub_nonneg.mpr (max_le_max_right 0 (by linarith))) hh.le
      · rw [div_le_one hh]
        rcases le_total (x - t) 0 with h1 | h1 <;> rcases le_total (x + h - t) 0 with h2 | h2
        · simp [max_eq_right h1, max_eq_right h2, hh.le]
        · simp only [max_eq_right h1, max_eq_left h2, sub_zero]; linarith
        · linarith
        · simp only [max_eq_left h1, max_eq_left h2]; linarith
    · unfold iterCutoffR
      apply div_le_div_of_nonneg_right _ hh.le
      -- `x ↦ max (x + h - t) 0 - max (x - t) 0` is nondecreasing
      rcases le_total (x₁ - t) 0 with h1 | h1 <;> rcases le_total (x₂ - t) 0 with h2 | h2
      · rw [max_eq_right h1, max_eq_right h2, sub_zero, sub_zero]
        exact max_le_max_right 0 (by linarith)
      · rw [max_eq_right h1, max_eq_left h2, sub_zero, max_eq_left (by linarith : 0 ≤ x₂ + h - t)]
        exact max_le (by linarith) (by linarith)
      · rw [show x₁ = t by linarith, show x₂ = t by linarith]
      · rw [max_eq_left h1, max_eq_left h2, max_eq_left (by linarith : 0 ≤ x₁ + h - t),
          max_eq_left (by linarith : 0 ≤ x₂ + h - t)]
        linarith
    · unfold iterCutoffR
      rw [max_eq_left (by linarith : 0 ≤ x + h - t), max_eq_left (by linarith : 0 ≤ x - t)]
      field_simp [hh.ne']
      ring
    · unfold iterCutoffR
      simp only [zero_add, Nat.cast_one, one_mul] at hxt
      rw [max_eq_right (by linarith : x + h - t ≤ 0), max_eq_right (by linarith : x - t ≤ 0)]
      simp
  | succ k ih =>
    obtain ⟨h01, hmono, hone, hzero⟩ := ih
    have hint : ∀ x : ℝ, IntervalIntegrable (fun u : ℝ => iterCutoffR k (x + u) h t) volume 0 h :=
      fun x => ((continuous_iterCutoffR k hh t).comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    refine ⟨fun x => ?_, fun x₁ x₂ hle => ?_, fun x htx => ?_, fun x hxt => ?_⟩
    · unfold iterCutoffR
      constructor
      · refine mul_nonneg (one_div_pos.mpr hh).le ?_
        exact intervalIntegral.integral_nonneg hh.le fun u _ => (h01 (x + u)).1
      · have hle1 : (∫ u in (0 : ℝ)..h, iterCutoffR k (x + u) h t) ≤ ∫ _ in (0 : ℝ)..h, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hh.le (hint x) intervalIntegrable_const fun u _ => (h01 (x + u)).2
        simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero] at hle1
        calc (1 / h) * (∫ u in (0 : ℝ)..h, iterCutoffR k (x + u) h t)
            ≤ (1 / h) * h := mul_le_mul_of_nonneg_left hle1 (one_div_pos.mpr hh).le
          _ = 1 := one_div_mul_cancel hh.ne'
    · unfold iterCutoffR
      refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hh).le
      exact intervalIntegral.integral_mono_on hh.le (hint x₁) (hint x₂) fun u _ =>
        hmono (x₁ + u) (x₂ + u) (by linarith)
    · unfold iterCutoffR
      have hcongr : (∫ u in (0 : ℝ)..h, iterCutoffR k (x + u) h t) = ∫ _ in (0 : ℝ)..h, (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hh.le] at hu
        exact hone (x + u) (by linarith [hu.1])
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero,
        one_div_mul_cancel hh.ne']
    · unfold iterCutoffR
      have hcongr : (∫ u in (0 : ℝ)..h, iterCutoffR k (x + u) h t) = ∫ _ in (0 : ℝ)..h, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hh.le] at hu
        apply hzero (x + u)
        push_cast at hxt ⊢
        nlinarith [hu.2]
      rw [hcongr, intervalIntegral.integral_zero, mul_zero]

/-! ### Part 2: Algebraic & Analytic Properties of `fwdDiff` and `iterKernel` -/

lemma fwdDiff_linear_sub (h : ℝ) (m : ℕ) (g₁ g₂ : ℝ → ℂ) (x : ℝ) :
    fwdDiff h m (fun y => g₁ y - g₂ y) x = fwdDiff h m g₁ x - fwdDiff h m g₂ x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [fwdDiff, ih]
    ring

lemma fwdDiff_const_mul (h : ℝ) (m : ℕ) (c : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    fwdDiff h m (fun y => c * g y) x = c * fwdDiff h m g x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [fwdDiff, ih]
    ring

lemma fwdDiff_div_const (h : ℝ) (m : ℕ) (c : ℂ) (g : ℝ → ℂ) (x : ℝ) :
    fwdDiff h m (fun y => g y / c) x = fwdDiff h m g x / c := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    simp only [fwdDiff, ih]
    ring

lemma norm_fwdDiff_le (h : ℝ) (m : ℕ) (g : ℝ → ℂ) (x : ℝ) {B : ℝ}
    (hB : ∀ j ≤ m, ‖g (x + (j : ℝ) * h)‖ ≤ B) :
    ‖fwdDiff h m g x‖ ≤ (2 : ℝ) ^ m * B := by
  induction m generalizing x with
  | zero =>
    simpa [fwdDiff] using hB 0 le_rfl
  | succ m ih =>
    unfold fwdDiff
    have h1 : ‖fwdDiff h m g (x + h)‖ ≤ (2 : ℝ) ^ m * B := by
      refine ih (x + h) fun j hj => ?_
      have hjeq : x + h + (j : ℝ) * h = x + ((j + 1 : ℕ) : ℝ) * h := by push_cast; ring
      rw [hjeq]
      exact hB (j + 1) (by omega)
    have h2 : ‖fwdDiff h m g x‖ ≤ (2 : ℝ) ^ m * B :=
      ih x fun j hj => hB j (by omega)
    calc ‖fwdDiff h m g (x + h) - fwdDiff h m g x‖
        ≤ ‖fwdDiff h m g (x + h)‖ + ‖fwdDiff h m g x‖ := norm_sub_le _ _
      _ ≤ (2 : ℝ) ^ m * B + (2 : ℝ) ^ m * B := add_le_add h1 h2
      _ = (2 : ℝ) ^ (m + 1) * B := by rw [pow_succ]; ring

lemma fwdDiff_zero (h : ℝ) (g : ℝ → ℂ) (x : ℝ) : fwdDiff h 0 g x = g x := rfl

lemma fwdDiff_succ (h : ℝ) (m : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    fwdDiff h (m + 1) g x = fwdDiff h m g (x + h) - fwdDiff h m g x := rfl

lemma iterCutoffR_succ (k : ℕ) (x h t : ℝ) :
    iterCutoffR (k + 1) x h t = (1 / h) * ∫ u in (0 : ℝ)..h, iterCutoffR k (x + u) h t := rfl

private lemma hasDerivAt_ofReal_cpow (s : ℂ) {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (v : ℂ) ^ (s - 1)) v := by
  have hvC : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 v := isOpen_Ioi.mem_nhds hv
  have heq : (fun t : ℝ => (t : ℂ) ^ s) =ᶠ[𝓝 v] fun t : ℝ => Complex.exp (s * (Real.log t : ℂ)) := by
    filter_upwards [hmem] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht_pos.ne'), ← Complex.ofReal_log ht_pos.le, mul_comm]
  have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) ((v : ℂ)⁻¹) v := by
    simpa [ofReal_inv] using (Real.hasDerivAt_log hv.ne').ofReal_comp
  have hexp := (hlog.const_mul s).cexp
  refine (hexp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [Complex.cpow_def_of_ne_zero hvC, ← Complex.ofReal_log hv.le, mul_sub, mul_one,
    Complex.exp_sub, ← Complex.ofReal_exp, Real.exp_log hv]
  field_simp [hvC]

private lemma continuousOn_fwdDiff_cpow {h : ℝ} (hh : 0 < h) (m : ℕ) (w : ℂ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ContinuousOn (fun u : ℝ => fwdDiff h m (fun z : ℝ => (z : ℂ) ^ w) (y₀ + u)) (Set.uIcc 0 h) := by
  induction m generalizing y₀ with
  | zero =>
    intro u hu
    rw [Set.uIcc_of_le hh.le] at hu
    have hpos : 0 < y₀ + u := by linarith [hu.1]
    have h1 := (hasDerivAt_ofReal_cpow w hpos).continuousAt
    have h2 : ContinuousAt (fun t : ℝ => y₀ + t) u := (continuous_const.add continuous_id).continuousAt
    exact (h1.comp h2).continuousWithinAt
  | succ m ih =>
    have h1 := ih (y₀ := y₀ + h) (by linarith)
    have h2 := ih (y₀ := y₀) hy₀
    have hsub := h1.sub h2
    refine hsub.congr fun u _ => ?_
    simp only [fwdDiff_succ, add_right_comm, Pi.sub_apply]

lemma integral_fwdDiff_cpow {h x : ℝ} (hx : 0 < x) (hh : 0 < h) (m : ℕ) {s : ℂ} (hs : 0 < s.re) :
    (∫ u in (0 : ℝ)..h, fwdDiff h m (fun y : ℝ => (y : ℂ) ^ (s + (m : ℂ))) (x + u)) =
      fwdDiff h (m + 1) (fun y : ℝ => (y : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ))) x / (s + ((m + 1 : ℕ) : ℂ)) := by
  have hgen : ∀ (k : ℕ) (w : ℂ), 0 < w.re → ∀ y : ℝ, 0 < y →
      (∫ u in (0 : ℝ)..h, fwdDiff h k (fun z : ℝ => (z : ℂ) ^ w) (y + u)) =
        fwdDiff h (k + 1) (fun z : ℝ => (z : ℂ) ^ (w + 1)) y / (w + 1) := by
    intro k
    induction k with
    | zero =>
      intro w hw y hy
      simp only [fwdDiff_zero, fwdDiff_succ]
      have hshift := intervalIntegral.integral_comp_add_left (f := fun z : ℝ => (z : ℂ) ^ w) y (a := 0) (b := h)
      simp only [add_zero] at hshift
      rw [hshift, integral_cpow (Or.inl (by linarith))]
    | succ k ih =>
      intro w hw y hy
      have hrew : (fun u : ℝ => fwdDiff h (k + 1) (fun z : ℝ => (z : ℂ) ^ w) (y + u)) =
          fun u : ℝ => fwdDiff h k (fun z : ℝ => (z : ℂ) ^ w) ((y + h) + u) -
            fwdDiff h k (fun z : ℝ => (z : ℂ) ^ w) (y + u) := by
        funext u; rw [fwdDiff_succ, add_right_comm]
      rw [hrew, intervalIntegral.integral_sub (continuousOn_fwdDiff_cpow hh k w (by linarith)).intervalIntegrable
        (continuousOn_fwdDiff_cpow hh k w hy).intervalIntegrable,
        ih w hw (y + h) (by linarith), ih w hw y hy, ← sub_div]
      rfl
  have hres := hgen m (s + (m : ℂ)) (by simp; positivity) x hx
  have hexp : s + (m : ℂ) + 1 = s + ((m + 1 : ℕ) : ℂ) := by push_cast; ring
  simpa only [hexp] using hres

/-- Recursive averaging identity for `iterKernel`: averaging `iterKernel k (x + u) h s` over `u ∈ [0, h]`
produces `iterKernel (k + 1) x h s`. -/
theorem iterKernel_succ (k : ℕ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ((1 / h : ℝ) : ℂ) * (∫ u in (0 : ℝ)..h, iterKernel k (x + u) h s) = iterKernel (k + 1) x h s := by
  unfold iterKernel
  have hpull : (∫ u in (0 : ℝ)..h,
      fwdDiff h (k + 1) (fun y : ℝ => (y : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ))) (x + u) /
        (((h : ℂ) ^ (k + 1)) * ∏ j ∈ Finset.range (k + 2), (s + (j : ℂ)))) =
      (∫ u in (0 : ℝ)..h,
        fwdDiff h (k + 1) (fun y : ℝ => (y : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ))) (x + u)) /
        (((h : ℂ) ^ (k + 1)) * ∏ j ∈ Finset.range (k + 2), (s + (j : ℂ))) :=
    intervalIntegral.integral_div _ _
  rw [hpull, integral_fwdDiff_cpow hx hh (k + 1) hs]
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hprod_ne : (∏ j ∈ Finset.range (k + 2), (s + (j : ℂ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_
    have hre := congrArg Complex.re h0
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) j]
  have hs_ne : s + ((k + 2 : ℕ) : ℂ) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
    linarith
  have hprod_succ : (∏ j ∈ Finset.range (k + 1 + 2), (s + (j : ℂ))) =
      (∏ j ∈ Finset.range (k + 2), (s + (j : ℂ))) * (s + ((k + 2 : ℕ) : ℂ)) := by
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.prod_range_succ]
  rw [hprod_succ, pow_succ]
  push_cast
  field_simp [hhC, hprod_ne, hs_ne]
  ring

/-- Holomorphy of `iterKernel k x h` on `{Re s > 0}`. -/
theorem differentiableOn_iterKernel (k : ℕ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    DifferentiableOn ℂ (iterKernel k x h) {s : ℂ | 0 < s.re} := by
  have hnum_diff : ∀ (m : ℕ) (c : ℂ) (y : ℝ), 0 < y →
      DifferentiableOn ℂ (fun s : ℂ => fwdDiff h m (fun z : ℝ => (z : ℂ) ^ (s + c)) y) {s : ℂ | 0 < s.re} := by
    intro m c
    induction m with
    | zero =>
      intro y hy
      unfold fwdDiff
      intro s _
      have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
      have h1 : DifferentiableAt ℂ (fun z : ℂ => (y : ℂ) ^ (z + c)) s := by
        have hcp : (fun z : ℂ => (y : ℂ) ^ (z + c)) = fun z : ℂ => Complex.exp (Complex.log (y : ℂ) * (z + c)) := by
          funext z; exact Complex.cpow_def_of_ne_zero hyC _
        rw [hcp]
        exact ((differentiableAt_id.add (differentiableAt_const c)).const_mul _).cexp
      exact h1.differentiableWithinAt
    | succ m ih =>
      intro y hy
      unfold fwdDiff
      exact (ih (y + h) (by linarith)).sub (ih y hy)
  have hden_diff : DifferentiableOn ℂ (fun s : ℂ =>
      ((h : ℂ) ^ (k + 1)) * ∏ j ∈ Finset.range (k + 2), (s + (j : ℂ))) {s : ℂ | 0 < s.re} := by
    refine differentiableOn_const _ |>.mul ?_
    have hprod_d : ∀ n : ℕ, DifferentiableOn ℂ (fun s : ℂ => ∏ j ∈ Finset.range n, (s + (j : ℂ))) {s : ℂ | 0 < s.re} := by
      intro n
      induction n with
      | zero => simpa using differentiableOn_const (1 : ℂ)
      | succ n ih =>
        have heq : (fun s : ℂ => ∏ j ∈ Finset.range (n + 1), (s + (j : ℂ))) =
            fun s : ℂ => (∏ j ∈ Finset.range n, (s + (j : ℂ))) * (s + (n : ℂ)) := by
          funext s; exact Finset.prod_range_succ _ n
        rw [heq]
        exact ih.mul (differentiableOn_id.add (differentiableOn_const _))
    exact hprod_d (k + 2)
  unfold iterKernel
  refine (hnum_diff (k + 1) ((k + 1 : ℕ) : ℂ) x hx).div hden_diff fun s hs => ?_
  have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  refine mul_ne_zero (pow_ne_zero _ hhC) (Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_)
  have hre := congrArg Complex.re h0
  simp at hre
  have hs0 : 0 < s.re := hs
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- Norm lower bound on the denominator product `∏_{j=0}^{k+1} (s + j)` for `0 < s.re`. -/
lemma norm_prod_shift_ge (k : ℕ) {s : ℂ} (hs : 0 < s.re) :
    ‖s‖ ^ (k + 2) ≤ ‖∏ j ∈ Finset.range (k + 2), (s + (j : ℂ))‖ := by
  rw [norm_prod]
  have hstep : ∀ j : ℕ, ‖s‖ ≤ ‖s + (j : ℂ)‖ := fun j => by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, natCast_re, add_im, natCast_im, add_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have hind : ∀ n : ℕ, ‖s‖ ^ n ≤ ∏ j ∈ Finset.range n, ‖s + (j : ℂ)‖ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (hstep n) (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  exact hind (k + 2)

/-- Vertical decay bound for `iterKernel k x h s` on `{Re s > 0}`. -/
theorem norm_iterKernel_le (k : ℕ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) {s : ℂ} (hs : 0 < s.re) :
    ‖iterKernel k x h s‖ ≤
      (2 : ℝ) ^ (k + 1) * (x + ((k + 1 : ℕ) : ℝ) * h) ^ (s.re + ((k + 1 : ℕ) : ℝ)) /
        (h ^ (k + 1) * ‖s‖ ^ (k + 2)) := by
  unfold iterKernel
  rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hh.le]
  have hnum : ‖fwdDiff h (k + 1) (fun y : ℝ => (y : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ))) x‖ ≤
      (2 : ℝ) ^ (k + 1) * (x + ((k + 1 : ℕ) : ℝ) * h) ^ (s.re + ((k + 1 : ℕ) : ℝ)) := by
    refine norm_fwdDiff_le h (k + 1) _ x fun j hj => ?_
    have hj_pos : 0 < x + (j : ℝ) * h := by positivity
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hj_pos]
    simp only [add_re, natCast_re]
    refine Real.rpow_le_rpow hj_pos.le ?_ (by positivity)
    have hjR : (j : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hj
    nlinarith
  have hden_ge := norm_prod_shift_ge k hs
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr fun h0 => by simp [h0] at hs
  have hden_pos : 0 < h ^ (k + 1) * ‖s‖ ^ (k + 2) := by positivity
  have hden_le : h ^ (k + 1) * ‖s‖ ^ (k + 2) ≤
      h ^ (k + 1) * ‖∏ j ∈ Finset.range (k + 2), (s + (j : ℂ))‖ :=
    mul_le_mul_of_nonneg_left hden_ge (by positivity)
  calc ‖fwdDiff h (k + 1) (fun y : ℝ => (y : ℂ) ^ (s + ((k + 1 : ℕ) : ℂ))) x‖ /
        (h ^ (k + 1) * ‖∏ j ∈ Finset.range (k + 2), (s + (j : ℂ))‖)
      ≤ ((2 : ℝ) ^ (k + 1) * (x + ((k + 1 : ℕ) : ℝ) * h) ^ (s.re + ((k + 1 : ℕ) : ℝ))) /
        (h ^ (k + 1) * ‖∏ j ∈ Finset.range (k + 2), (s + (j : ℂ))‖) :=
        div_le_div_of_nonneg_right hnum (hden_pos.trans_le hden_le).le
    _ ≤ ((2 : ℝ) ^ (k + 1) * (x + ((k + 1 : ℕ) : ℝ) * h) ^ (s.re + ((k + 1 : ℕ) : ℝ))) /
        (h ^ (k + 1) * ‖s‖ ^ (k + 2)) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos hden_le

/-- Convenience bound on `‖iterKernel k x h s - (x : ℂ) ^ s / s‖` for `1/2 ≤ s.re ≤ 2`.
Because `iterKernel k x h s` is a `(k + 1)`-fold average of `(x + u)^s / s`, the `s` cancels
in the difference `((x + u)^s - x^s) / s = ∫ v in x..(x + u), v^{s - 1} dv`! -/
theorem norm_iterKernel_sub_main_le (k : ℕ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hhx : ((k + 1 : ℕ) : ℝ) * h ≤ x) {s : ℂ} (hs1 : 1 / 2 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖iterKernel k x h s - (x : ℂ) ^ s / s‖ ≤
      2 * ((k + 1 : ℕ) : ℝ) * h * x ^ (s.re - 1) := by
  have hs0 : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := fun h0 => by simp [h0] at hs0
  -- Helper: `‖(y : ℂ)^s / s - (x : ℂ)^s / s‖ ≤ 2 * (y - x) * x^{s.re - 1}` for `x ≤ y ≤ 2 x`
  have hstep_ftc : ∀ y₁ y₂ : ℝ, x ≤ y₁ → y₁ ≤ y₂ → y₂ ≤ 2 * x →
      ‖(y₂ : ℂ) ^ s / s - (y₁ : ℂ) ^ s / s‖ ≤ 2 * (y₂ - y₁) * x ^ (s.re - 1) := by
    intro y₁ y₂ hxy₁ hy₁₂ hy₂
    have hderiv : ∀ v ∈ Set.uIcc y₁ y₂,
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ s / s) ((v : ℂ) ^ (s - 1)) v := by
      intro v hv
      rw [Set.uIcc_of_le hy₁₂] at hv
      have hv_pos : 0 < v := by linarith [hv.1]
      exact ((hasDerivAt_ofReal_cpow s hv_pos).div_const s).congr_deriv (by field_simp [hs_ne])
    have hcont : ContinuousOn (fun v : ℝ => (v : ℂ) ^ (s - 1)) (Set.uIcc y₁ y₂) := by
      intro v hv
      rw [Set.uIcc_of_le hy₁₂] at hv
      exact (hasDerivAt_ofReal_cpow (s - 1) (by linarith [hv.1])).continuousAt.continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [← hftc]
    have hpt : ∀ v ∈ Set.uIoc y₁ y₂, ‖(v : ℂ) ^ (s - 1)‖ ≤ 2 * x ^ (s.re - 1) := by
      intro v hv
      rw [Set.uIoc_of_le hy₁₂] at hv
      have hv_pos : 0 < v := by linarith [hv.1]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, sub_re, one_re]
      by_cases hre1 : s.re - 1 ≤ 0
      · calc v ^ (s.re - 1) ≤ x ^ (s.re - 1) :=
              Real.rpow_le_rpow_of_nonpos hx (by linarith [hv.1]) hre1
          _ ≤ 2 * x ^ (s.re - 1) := by linarith [Real.rpow_pos_of_pos hx (s.re - 1)]
      · push_neg at hre1
        calc v ^ (s.re - 1) ≤ (2 * x) ^ (s.re - 1) :=
              Real.rpow_le_rpow hv_pos.le (by linarith [hv.2]) hre1.le
          _ = 2 ^ (s.re - 1) * x ^ (s.re - 1) := Real.mul_rpow (by norm_num) hx.le
          _ ≤ 2 ^ (1 : ℝ) * x ^ (s.re - 1) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
                (Real.rpow_pos_of_pos hx _).le
          _ = 2 * x ^ (s.re - 1) := by rw [Real.rpow_one]
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [abs_of_nonneg (by linarith)] at h1
    linarith
  -- Induction on `m ≤ k`: for any `y ∈ [x, x + (k - m) h]`, `‖iterKernel m y h s - (y : ℂ)^s / s‖ ≤ 2 (m + 1) h x^{s.re - 1}`
  have hind : ∀ (m : ℕ) (y : ℝ), x ≤ y → y + ((m + 1 : ℕ) : ℝ) * h ≤ 2 * x →
      ‖iterKernel m y h s - (y : ℂ) ^ s / s‖ ≤ 2 * ((m + 1 : ℕ) : ℝ) * h * x ^ (s.re - 1) := by
    intro m
    induction m with
    | zero =>
      intro y hxy hyh
      simp only [zero_add, Nat.cast_one, one_mul] at hyh ⊢
      have hy_pos : 0 < y := by linarith
      rw [iterKernel_zero_eq_kernel, GoldbachSmoothing.kernel_eq_interval hs0]
      have hrew : (∫ v in y..(y + h), (v : ℂ) ^ s) / ((h : ℂ) * s) - (y : ℂ) ^ s / s =
          ((1 / h : ℝ) : ℂ) * ∫ v in y..(y + h), ((v : ℂ) ^ s / s - (y : ℂ) ^ s / s) := by
        have hcont : ContinuousOn (fun v : ℝ => (v : ℂ) ^ s / s) (Set.uIcc y (y + h)) := by
          intro v hv
          rw [Set.uIcc_of_le (by linarith)] at hv
          exact ((hasDerivAt_ofReal_cpow s (by linarith [hv.1])).continuousAt.div_const s).continuousWithinAt
        rw [intervalIntegral.integral_sub hcont.intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_div, intervalIntegral.integral_const,
          show y + h - y = h by ring, Complex.real_smul]
        have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
        push_cast
        field_simp [hhC, hs_ne]
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_pos.mpr hh).le]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun v : ℝ => (v : ℂ) ^ s / s - (y : ℂ) ^ s / s)
        (C := 2 * h * x ^ (s.re - 1)) (a := y) (b := y + h) fun v hv => by
          rw [Set.uIoc_of_le (by linarith)] at hv
          calc ‖(v : ℂ) ^ s / s - (y : ℂ) ^ s / s‖
              ≤ 2 * (v - y) * x ^ (s.re - 1) := hstep_ftc y v hxy hv.1.le (by linarith [hv.2])
            _ ≤ 2 * h * x ^ (s.re - 1) := by
                have hxp : 0 ≤ x ^ (s.re - 1) := (Real.rpow_pos_of_pos hx _).le
                nlinarith [hv.2]
      rw [show y + h - y = h by ring, abs_of_pos hh] at hbd
      calc (1 / h) * ‖∫ v in y..(y + h), ((v : ℂ) ^ s / s - (y : ℂ) ^ s / s)‖
          ≤ (1 / h) * (2 * h * x ^ (s.re - 1) * h) :=
            mul_le_mul_of_nonneg_left hbd (one_div_pos.mpr hh).le
        _ = 2 * 1 * h * x ^ (s.re - 1) := by field_simp [hh.ne']
    | succ m ih =>
      intro y hxy hyh
      have hy_pos : 0 < y := by linarith
      rw [← iterKernel_succ m hy_pos hh hs0]
      have hcont_k : ContinuousOn (fun u : ℝ => iterKernel m (y + u) h s) (Set.uIcc 0 h) := by
        have hnum : ContinuousOn (fun u : ℝ =>
            fwdDiff h (m + 1) (fun z : ℝ => (z : ℂ) ^ (s + ((m + 1 : ℕ) : ℂ))) (y + u)) (Set.uIcc 0 h) :=
          continuousOn_fwdDiff_cpow hh (m + 1) (s + ((m + 1 : ℕ) : ℂ)) hy_pos
        exact hnum.div continuousOn_const fun _ _ => by
          have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
          refine mul_ne_zero (pow_ne_zero _ hhC) (Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_)
          have hre := congrArg Complex.re h0
          simp at hre
          linarith [Nat.cast_nonneg (α := ℝ) j]
      have hrew : ((1 / h : ℝ) : ℂ) * (∫ u in (0 : ℝ)..h, iterKernel m (y + u) h s) - (y : ℂ) ^ s / s =
          ((1 / h : ℝ) : ℂ) * ∫ u in (0 : ℝ)..h, (iterKernel m (y + u) h s - (y : ℂ) ^ s / s) := by
        rw [intervalIntegral.integral_sub hcont_k.intervalIntegrable intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, Complex.real_smul]
        have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
        push_cast
        field_simp [hhC]
      rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (one_div_pos.mpr hh).le]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun u : ℝ => iterKernel m (y + u) h s - (y : ℂ) ^ s / s)
        (C := 2 * ((m + 2 : ℕ) : ℝ) * h * x ^ (s.re - 1)) (a := 0) (b := h) fun u hu => by
          rw [Set.uIoc_of_le hh.le] at hu
          have h1 : ‖iterKernel m (y + u) h s - ((y + u : ℝ) : ℂ) ^ s / s‖ ≤
              2 * ((m + 1 : ℕ) : ℝ) * h * x ^ (s.re - 1) := by
            refine ih (y + u) (by linarith [hu.1]) ?_
            push_cast at hyh ⊢
            linarith [hu.2]
          have h2 : ‖((y + u : ℝ) : ℂ) ^ s / s - (y : ℂ) ^ s / s‖ ≤ 2 * h * x ^ (s.re - 1) := by
            have hyu_le : y + u ≤ 2 * x := by push_cast at hyh; nlinarith [hu.2]
            calc ‖((y + u : ℝ) : ℂ) ^ s / s - (y : ℂ) ^ s / s‖
                ≤ 2 * ((y + u) - y) * x ^ (s.re - 1) := hstep_ftc y (y + u) hxy (by linarith [hu.1]) hyu_le
              _ ≤ 2 * h * x ^ (s.re - 1) := by
                  have hxp : 0 ≤ x ^ (s.re - 1) := (Real.rpow_pos_of_pos hx _).le
                  nlinarith [hu.2]
          calc ‖iterKernel m (y + u) h s - (y : ℂ) ^ s / s‖
              = ‖(iterKernel m (y + u) h s - ((y + u : ℝ) : ℂ) ^ s / s) +
                  (((y + u : ℝ) : ℂ) ^ s / s - (y : ℂ) ^ s / s)‖ := by ring_nf
            _ ≤ ‖iterKernel m (y + u) h s - ((y + u : ℝ) : ℂ) ^ s / s‖ +
                  ‖((y + u : ℝ) : ℂ) ^ s / s - (y : ℂ) ^ s / s‖ := norm_add_le _ _
            _ ≤ 2 * ((m + 1 : ℕ) : ℝ) * h * x ^ (s.re - 1) + 2 * h * x ^ (s.re - 1) := add_le_add h1 h2
            _ = 2 * ((m + 2 : ℕ) : ℝ) * h * x ^ (s.re - 1) := by push_cast; ring
      rw [sub_zero, abs_of_pos hh] at hbd
      calc (1 / h) * ‖∫ u in (0 : ℝ)..h, (iterKernel m (y + u) h s - (y : ℂ) ^ s / s)‖
          ≤ (1 / h) * (2 * ((m + 2 : ℕ) : ℝ) * h * x ^ (s.re - 1) * h) :=
            mul_le_mul_of_nonneg_left hbd (one_div_pos.mpr hh).le
        _ = 2 * ((m + 2 : ℕ) : ℝ) * h * x ^ (s.re - 1) := by field_simp [hh.ne']
  exact hind k x le_rfl (by linarith)

/-- Short-interval difference kernel bound on `1/2 ≤ s.re ≤ 2`: the entire difference has factor `h`! -/
theorem norm_iterKernel_diff_le (k : ℕ) {x h : ℝ} (hx : 0 < x) (hh : 0 < h)
    (hhx : 4 * ((k + 1 : ℕ) : ℝ) * h ≤ x) {s : ℂ} (hs1 : 1 / 2 ≤ s.re) (hs2 : s.re ≤ 2) :
    ‖iterKernel k (x + ((k + 1 : ℕ) : ℝ) * h) h s - iterKernel k (x - ((k + 1 : ℕ) : ℝ) * h) h s‖ ≤
      16 * ((k + 1 : ℕ) : ℝ) * h * x ^ (s.re - 1) := by
  set Δ : ℝ := ((k + 1 : ℕ) : ℝ) * h
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; positivity
  have hx1_pos : 0 < x + Δ := by linarith
  have hx2_pos : 0 < x - Δ := by linarith
  have hx2_ge : x / 2 ≤ x - Δ := by linarith
  have hx1_le : x + Δ ≤ 2 * x := by linarith
  have h1 := norm_iterKernel_sub_main_le k hx1_pos hh (by linarith) hs1 hs2
  have h2 := norm_iterKernel_sub_main_le k hx2_pos hh (by linarith) hs1 hs2
  have hpow_le : ∀ y : ℝ, x / 2 ≤ y → y ≤ 2 * x → y ^ (s.re - 1) ≤ 2 * x ^ (s.re - 1) := by
    intro y hy1 hy2
    have hy_pos : 0 < y := by linarith
    by_cases hre1 : s.re - 1 ≤ 0
    · calc y ^ (s.re - 1) ≤ (x / 2) ^ (s.re - 1) := Real.rpow_le_rpow_of_nonpos (by linarith) hy1 hre1
        _ = (1 / 2 : ℝ) ^ (s.re - 1) * x ^ (s.re - 1) := by
            rw [show x / 2 = (1 / 2 : ℝ) * x by ring, Real.mul_rpow (by norm_num) hx.le]
        _ ≤ (1 / 2 : ℝ) ^ (-1 : ℝ) * x ^ (s.re - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_pos_of_pos hx _).le
            rw [Real.rpow_le_rpow_left_iff_of_base_lt_one (by norm_num) (by norm_num)]
            linarith
        _ = 2 * x ^ (s.re - 1) := by norm_num
    · push_neg at hre1
      calc y ^ (s.re - 1) ≤ (2 * x) ^ (s.re - 1) := Real.rpow_le_rpow hy_pos.le hy2 hre1.le
        _ = 2 ^ (s.re - 1) * x ^ (s.re - 1) := Real.mul_rpow (by norm_num) hx.le
        _ ≤ 2 ^ (1 : ℝ) * x ^ (s.re - 1) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
              (Real.rpow_pos_of_pos hx _).le
        _ = 2 * x ^ (s.re - 1) := by rw [Real.rpow_one]
  -- Also bound `‖(x + Δ)^s / s - (x - Δ)^s / s‖` by FTC!
  have hs0 : 0 < s.re := by linarith
  have hs_ne : s ≠ 0 := fun h0 => by simp [h0] at hs0
  have hmain_diff : ‖((x + Δ : ℝ) : ℂ) ^ s / s - ((x - Δ : ℝ) : ℂ) ^ s / s‖ ≤
      4 * Δ * x ^ (s.re - 1) := by
    have hderiv : ∀ v ∈ Set.uIcc (x - Δ) (x + Δ),
        HasDerivAt (fun t : ℝ => (t : ℂ) ^ s / s) ((v : ℂ) ^ (s - 1)) v := by
      intro v hv
      rw [Set.uIcc_of_le (by linarith)] at hv
      exact ((hasDerivAt_ofReal_cpow s (by linarith [hv.1])).div_const s).congr_deriv (by field_simp [hs_ne])
    have hcont : ContinuousOn (fun v : ℝ => (v : ℂ) ^ (s - 1)) (Set.uIcc (x - Δ) (x + Δ)) := by
      intro v hv
      rw [Set.uIcc_of_le (by linarith)] at hv
      exact (hasDerivAt_ofReal_cpow (s - 1) (by linarith [hv.1])).continuousAt.continuousWithinAt
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun v : ℝ => (v : ℂ) ^ (s - 1)) (a := x - Δ) (b := x + Δ)
      (C := 2 * x ^ (s.re - 1)) fun v hv => by
        rw [Set.uIoc_of_le (by linarith)] at hv
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hv.1]), sub_re, one_re]
        exact hpow_le v (by linarith [hv.1]) (by linarith [hv.2])
    rw [show x + Δ - (x - Δ) = 2 * Δ by ring, abs_of_pos (by linarith)] at hbd
    linarith
  have hxp1 := hpow_le (x + Δ) (by linarith) hx1_le
  have hxp2 := hpow_le (x - Δ) hx2_ge (by linarith)
  set A : ℂ := iterKernel k (x + Δ) h s - ((x + Δ : ℝ) : ℂ) ^ s / s
  set B : ℂ := ((x + Δ : ℝ) : ℂ) ^ s / s - ((x - Δ : ℝ) : ℂ) ^ s / s
  set C : ℂ := iterKernel k (x - Δ) h s - ((x - Δ : ℝ) : ℂ) ^ s / s
  have hsplit : iterKernel k (x + Δ) h s - iterKernel k (x - Δ) h s = (A + B) - C := by
    dsimp only [A, B, C]; ring
  have htri : ‖(A + B) - C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ := by
    have h1' : ‖(A + B) - C‖ ≤ ‖A + B‖ + ‖C‖ := norm_sub_le (A + B) C
    have h2' : ‖A + B‖ ≤ ‖A‖ + ‖B‖ := norm_add_le A B
    linarith
  rw [hsplit]
  calc ‖(A + B) - C‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ := htri
    _ ≤ 2 * Δ * (x + Δ) ^ (s.re - 1) + 4 * Δ * x ^ (s.re - 1) + 2 * Δ * (x - Δ) ^ (s.re - 1) := by
          dsimp only [A, B, C, Δ]; linarith
    _ ≤ 2 * Δ * (2 * x ^ (s.re - 1)) + 4 * Δ * x ^ (s.re - 1) + 2 * Δ * (2 * x ^ (s.re - 1)) := by
          have h1' := mul_le_mul_of_nonneg_left hxp1 (by linarith : 0 ≤ 2 * Δ)
          have h2' := mul_le_mul_of_nonneg_left hxp2 (by linarith : 0 ≤ 2 * Δ)
          linarith
    _ = 12 * Δ * x ^ (s.re - 1) := by ring
    _ ≤ 16 * Δ * x ^ (s.re - 1) := by
          have : 0 ≤ Δ * x ^ (s.re - 1) := mul_nonneg hΔ_pos.le (Real.rpow_pos_of_pos hx _).le
          linarith
    _ = 16 * ((k + 1 : ℕ) : ℝ) * h * x ^ (s.re - 1) := by dsimp only [Δ]; ring

/-! ### Part 3: Iterated Mellin Inversion Formula -/

private lemma continuousOn_fwdDiff_prod {h σ : ℝ} (hh : 0 < h) (m : ℕ) (c : ℂ) {y₀ : ℝ} (hy₀ : 0 < y₀) :
    ContinuousOn (fun p : ℝ × ℝ =>
      fwdDiff h m (fun z : ℝ => (z : ℂ) ^ (((σ : ℂ) + (p.2 : ℂ) * Complex.I) + c)) (y₀ + p.1))
      (Set.Ioc 0 h ×ˢ Set.univ) := by
  induction m generalizing y₀ with
  | zero =>
    intro p hp
    have hpos : 0 < y₀ + p.1 := by linarith [hp.1.1]
    have hrew : (fun q : ℝ × ℝ =>
        fwdDiff h 0 (fun z : ℝ => (z : ℂ) ^ (((σ : ℂ) + (q.2 : ℂ) * Complex.I) + c)) (y₀ + q.1)) =ᶠ[𝓝 p]
        fun q : ℝ × ℝ => Complex.exp ((((σ : ℂ) + (q.2 : ℂ) * Complex.I) + c) * (Real.log (y₀ + q.1) : ℂ)) := by
      have hopen : IsOpen {q : ℝ × ℝ | 0 < y₀ + q.1} :=
        isOpen_lt continuous_const (continuous_const.add continuous_fst)
      filter_upwards [hopen.mem_nhds hpos] with q hq
      have hq_pos : 0 < y₀ + q.1 := hq
      simp only [fwdDiff_zero]
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq_pos.ne'),
        ← Complex.ofReal_log hq_pos.le, mul_comm]
    have hcont_exp : ContinuousAt (fun q : ℝ × ℝ =>
        Complex.exp ((((σ : ℂ) + (q.2 : ℂ) * Complex.I) + c) * (Real.log (y₀ + q.1) : ℂ))) p := by
      have h1 : ContinuousAt (fun q : ℝ × ℝ => ((σ : ℂ) + (q.2 : ℂ) * Complex.I) + c) p :=
        ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).add
          continuous_const).continuousAt
      have h2_r : ContinuousAt (fun q : ℝ × ℝ => Real.log (y₀ + q.1)) p :=
        (Real.continuousAt_log hpos.ne').comp (f := fun q : ℝ × ℝ => y₀ + q.1)
          (continuous_const.add continuous_fst).continuousAt
      have h2 : ContinuousAt (fun q : ℝ × ℝ => (Real.log (y₀ + q.1) : ℂ)) p :=
        Complex.continuous_ofReal.continuousAt.comp h2_r
      exact (h1.mul h2).cexp
    exact (hcont_exp.congr hrew.symm).continuousWithinAt
  | succ m ih =>
    have h1 := ih (y₀ := y₀ + h) (by linarith)
    have h2 := ih (y₀ := y₀) hy₀
    exact (h1.sub h2).congr fun p _ => by simp only [fwdDiff_succ, add_right_comm, Pi.sub_apply]

private lemma integrable_inv_sq_add (σ : ℝ) (hσ : 0 < σ) :
    Integrable (fun t : ℝ => (σ ^ 2 + t ^ 2)⁻¹) volume := by
  have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have h2 := h1.comp_mul_left' (inv_ne_zero hσ.ne')
  refine (h2.const_mul (σ ^ 2)⁻¹).congr (Filter.Eventually.of_forall fun t => ?_)
  field_simp [hσ.ne']

/-- Iterated Mellin inversion for any `k : ℕ` and absolutely convergent Dirichlet series at `σ > 0`. -/
theorem iterCutoff_tsum_eq_vertical (k : ℕ) (a : ℕ → ℂ) (ha0 : a 0 = 0)
    {x h σ : ℝ} (hx : 0 < x) (hh : 0 < h) (hσ : 0 < σ)
    (hAbs : Summable fun n => ‖LSeries.term a (σ : ℂ) n‖) :
    (∑' n : ℕ, a n * ((iterCutoffR k x h n : ℝ) : ℂ)) =
      (1 / (2 * Real.pi)) • (∫ t : ℝ,
        LSeries a ((σ : ℂ) + (t : ℂ) * Complex.I) * iterKernel k x h ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  induction k generalizing x with
  | zero =>
    have h0 := GoldbachSmoothing.cutoff_tsum_eq_vertical a ha0 hx hh hσ hAbs
    simp_rw [iterCutoffR_zero_eq_cutoff, iterKernel_zero_eq_kernel]
    exact h0
  | succ k ih =>
    -- Step 1: Express LHS as finite sum and swap with `∫ u in 0..h`
    set Nmax : ℕ := Nat.floor (x + ((k + 2 : ℕ) : ℝ) * h) + 1
    have hzero_tail : ∀ n : ℕ, Nmax ≤ n →
        (∀ u ∈ Set.Icc (0 : ℝ) h, iterCutoffR k (x + u) h n = 0) ∧ iterCutoffR (k + 1) x h n = 0 := by
      intro n hn
      have hge : x + ((k + 2 : ℕ) : ℝ) * h ≤ (n : ℝ) := by
        have h1 : x + ((k + 2 : ℕ) : ℝ) * h < (Nmax : ℝ) := by
          dsimp only [Nmax]; push_cast; exact Nat.lt_floor_add_one _
        have h2 : (Nmax : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      constructor
      · intro u hu
        apply (iterCutoffR_bounds k hh n).2.2.2 (x + u)
        push_cast at hge ⊢; linarith [hu.2]
      · exact (iterCutoffR_bounds (k + 1) hh n).2.2.2 x hge
    have hlhs_fin : (∑' n : ℕ, a n * ((iterCutoffR (k + 1) x h n : ℝ) : ℂ)) =
        ∑ n ∈ Finset.range Nmax, a n * ((iterCutoffR (k + 1) x h n : ℝ) : ℂ) := by
      refine tsum_eq_sum fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [(hzero_tail n hn).2, ofReal_zero, mul_zero]
    have hinner_fin : ∀ u ∈ Set.Icc (0 : ℝ) h,
        (∑' n : ℕ, a n * ((iterCutoffR k (x + u) h n : ℝ) : ℂ)) =
          ∑ n ∈ Finset.range Nmax, a n * ((iterCutoffR k (x + u) h n : ℝ) : ℂ) := by
      intro u hu
      refine tsum_eq_sum fun n hn => ?_
      rw [Finset.mem_range, not_lt] at hn
      rw [(hzero_tail n hn).1 u hu, ofReal_zero, mul_zero]
    have hlhs_swap : (∑' n : ℕ, a n * ((iterCutoffR (k + 1) x h n : ℝ) : ℂ)) =
        ((1 / h : ℝ) : ℂ) * ∫ u in (0 : ℝ)..h, (∑' n : ℕ, a n * ((iterCutoffR k (x + u) h n : ℝ) : ℂ)) := by
      rw [hlhs_fin]
      have h1 : ∀ n ∈ Finset.range Nmax,
          a n * ((iterCutoffR (k + 1) x h n : ℝ) : ℂ) =
            ((1 / h : ℝ) : ℂ) * ∫ u in (0 : ℝ)..h, a n * ((iterCutoffR k (x + u) h n : ℝ) : ℂ) := by
        intro n _
        rw [iterCutoffR_succ, ofReal_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
        ring
      rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]
      congr 1
      have hsum_int : (∫ u in (0 : ℝ)..h, ∑ i ∈ Finset.range Nmax, a i * ((iterCutoffR k (x + u) h i : ℝ) : ℂ)) =
          ∑ i ∈ Finset.range Nmax, ∫ u in (0 : ℝ)..h, a i * ((iterCutoffR k (x + u) h i : ℝ) : ℂ) :=
        intervalIntegral.integral_finsetSum fun n _ =>
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_iterCutoffR k hh n).comp (continuous_const.add continuous_id)))).intervalIntegrable _ _
      rw [← hsum_int]
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hh.le] at hu
      exact (hinner_fin u hu).symm
    -- Step 2: Apply IH inside `∫ u in 0..h`
    have hrhs_eq : ((1 / h : ℝ) : ℂ) * ∫ u in (0 : ℝ)..h, (∑' n : ℕ, a n * ((iterCutoffR k (x + u) h n : ℝ) : ℂ)) =
        (1 / (2 * Real.pi)) • (((1 / h : ℝ) : ℂ) * ∫ u in (0 : ℝ)..h,
          ∫ t : ℝ, LSeries a ((σ : ℂ) + (t : ℂ) * Complex.I) *
            iterKernel k (x + u) h ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      have hcongr : (∫ u in (0 : ℝ)..h, ∑' n : ℕ, a n * ((iterCutoffR k (x + u) h n : ℝ) : ℂ)) =
          ∫ u in (0 : ℝ)..h, (1 / (2 * Real.pi)) • ∫ t : ℝ,
            LSeries a ((σ : ℂ) + (t : ℂ) * Complex.I) *
              iterKernel k (x + u) h ((σ : ℂ) + (t : ℂ) * Complex.I) := by
        refine intervalIntegral.integral_congr fun u hu => ?_
        rw [Set.uIcc_of_le hh.le] at hu
        exact ih (by linarith [hu.1])
      rw [hcongr, intervalIntegral.integral_smul, Complex.real_smul, Complex.real_smul]
      ring
    -- Step 3: Fubini swap of `∫ u in Ioc 0 h` and `∫ t : ℝ`
    let F : ℝ → ℝ → ℂ := fun u t =>
      LSeries a ((σ : ℂ) + (t : ℂ) * Complex.I) * iterKernel k (x + u) h ((σ : ℂ) + (t : ℂ) * Complex.I)
    have hL_cont : Continuous (fun t : ℝ => LSeries a ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
      refine continuous_tsum (fun n => ?_) hAbs fun n t => ?_
      · by_cases hn : n = 0
        · subst hn; simpa only [LSeries.term_zero] using continuous_const
        · have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
          simp_rw [LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero hnC]
          exact continuous_const.div
            ((continuous_const.mul (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).cexp)
            fun _ => Complex.exp_ne_zero _
      · by_cases hn : n = 0
        · subst hn; simp
        · simp only [LSeries.term_of_ne_zero hn, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_I_re,
            ofReal_im, neg_zero, add_zero, le_rfl]
    have hL_bd : ∀ t : ℝ, ‖LSeries a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ∑' n : ℕ, ‖LSeries.term a (σ : ℂ) n‖ := by
      intro t
      have hterm_eq : ∀ n : ℕ, ‖LSeries.term a ((σ : ℂ) + (t : ℂ) * Complex.I) n‖ = ‖LSeries.term a (σ : ℂ) n‖ := by
        intro n
        by_cases hn : n = 0
        · subst hn; simp
        · simp only [LSeries.term_of_ne_zero hn, norm_div,
            Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), add_re, ofReal_re, mul_I_re,
            ofReal_im, neg_zero, add_zero]
      exact (norm_tsum_le_tsum_norm (hAbs.congr fun n => (hterm_eq n).symm)).trans_eq (tsum_congr hterm_eq)
    have hK_cont : ContinuousOn (fun p : ℝ × ℝ => iterKernel k (x + p.1) h ((σ : ℂ) + (p.2 : ℂ) * Complex.I))
        (Set.Ioc 0 h ×ˢ Set.univ) := by
      have hnum : ContinuousOn (fun p : ℝ × ℝ =>
          fwdDiff h (k + 1) (fun y : ℝ => (y : ℂ) ^ (((σ : ℂ) + (p.2 : ℂ) * Complex.I) + ((k + 1 : ℕ) : ℂ))) (x + p.1))
          (Set.Ioc 0 h ×ˢ Set.univ) := continuousOn_fwdDiff_prod hh (k + 1) ((k + 1 : ℕ) : ℂ) hx
      have hden : ContinuousOn (fun p : ℝ × ℝ =>
          ((h : ℂ) ^ (k + 1)) * ∏ j ∈ Finset.range (k + 2), (((σ : ℂ) + (p.2 : ℂ) * Complex.I) + (j : ℂ)))
          (Set.Ioc 0 h ×ˢ Set.univ) := by
        have hprod_c : ∀ n : ℕ, Continuous (fun p : ℝ × ℝ =>
            ∏ j ∈ Finset.range n, (((σ : ℂ) + (p.2 : ℂ) * Complex.I) + (j : ℂ))) := by
          intro n
          induction n with
          | zero => simpa using continuous_const
          | succ n ih' =>
            have heq : (fun p : ℝ × ℝ => ∏ j ∈ Finset.range (n + 1), (((σ : ℂ) + (p.2 : ℂ) * Complex.I) + (j : ℂ))) =
                fun p : ℝ × ℝ => (∏ j ∈ Finset.range n, (((σ : ℂ) + (p.2 : ℂ) * Complex.I) + (j : ℂ))) *
                  (((σ : ℂ) + (p.2 : ℂ) * Complex.I) + (n : ℂ)) := by
              funext p; exact Finset.prod_range_succ _ n
            rw [heq]
            exact ih'.mul ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).add
              continuous_const)
        exact continuousOn_const.mul (hprod_c (k + 2)).continuousOn
      exact hnum.div hden fun p _ => by
        have hhC : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
        refine mul_ne_zero (pow_ne_zero _ hhC) (Finset.prod_ne_zero_iff.mpr fun j _ h0 => ?_)
        have hre := congrArg Complex.re h0
        simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) j]
    let A_sum : ℝ := ∑' n : ℕ, ‖LSeries.term a (σ : ℂ) n‖
    let C_bd : ℝ := A_sum * ((2 : ℝ) ^ (k + 1) * (x + ((k + 2 : ℕ) : ℝ) * h) ^ (σ + ((k + 1 : ℕ) : ℝ)) /
      (h ^ (k + 1) * σ ^ k))
    have hF_bd : ∀ u ∈ Set.Ioc 0 h, ∀ t : ℝ, ‖F u t‖ ≤ C_bd * (σ ^ 2 + t ^ 2)⁻¹ := by
      intro u hu t
      dsimp only [F, C_bd]
      rw [norm_mul]
      have hK := norm_iterKernel_le k (x := x + u) (h := h) (by linarith [hu.1]) hh
        (s := (σ : ℂ) + (t : ℂ) * Complex.I) (by simp [hσ])
      have hre : ((σ : ℂ) + (t : ℂ) * Complex.I).re = σ := by simp
      rw [hre] at hK
      have hnorm_sq : ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + t ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have hnorm_ge : σ ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ := by
        have := Complex.re_le_norm ((σ : ℂ) + (t : ℂ) * Complex.I); simpa using this
      have hpow_ge : σ ^ k * (σ ^ 2 + t ^ 2) ≤ ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 2) := by
        rw [pow_add, hnorm_sq]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hσ.le hnorm_ge k) (by positivity)
      have hx_le : x + u + ((k + 1 : ℕ) : ℝ) * h ≤ x + ((k + 2 : ℕ) : ℝ) * h := by
        push_cast; linarith [hu.2]
      have hK2 : ‖iterKernel k (x + u) h ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          ((2 : ℝ) ^ (k + 1) * (x + ((k + 2 : ℕ) : ℝ) * h) ^ (σ + ((k + 1 : ℕ) : ℝ)) /
            (h ^ (k + 1) * σ ^ k)) * (σ ^ 2 + t ^ 2)⁻¹ := by
        have hnum_le : (x + u + ((k + 1 : ℕ) : ℝ) * h) ^ (σ + ((k + 1 : ℕ) : ℝ)) ≤
            (x + ((k + 2 : ℕ) : ℝ) * h) ^ (σ + ((k + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by linarith [hu.1, show (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * h by positivity])
            hx_le (by positivity)
        have hden_le : h ^ (k + 1) * (σ ^ k * (σ ^ 2 + t ^ 2)) ≤
            h ^ (k + 1) * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 2) :=
          mul_le_mul_of_nonneg_left hpow_ge (by positivity)
        calc ‖iterKernel k (x + u) h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
            ≤ (2 : ℝ) ^ (k + 1) * (x + u + ((k + 1 : ℕ) : ℝ) * h) ^ (σ + ((k + 1 : ℕ) : ℝ)) /
                (h ^ (k + 1) * ‖(σ : ℂ) + (t : ℂ) * Complex.I‖ ^ (k + 2)) := hK
          _ ≤ (2 : ℝ) ^ (k + 1) * (x + ((k + 2 : ℕ) : ℝ) * h) ^ (σ + ((k + 1 : ℕ) : ℝ)) /
                (h ^ (k + 1) * (σ ^ k * (σ ^ 2 + t ^ 2))) := by
              refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_le (by positivity))
                (by positivity) hden_le
          _ = _ := by field_simp [hh.ne', hσ.ne', show σ ^ 2 + t ^ 2 ≠ 0 by positivity]
      calc ‖LSeries a ((σ : ℂ) + (t : ℂ) * Complex.I)‖ *
            ‖iterKernel k (x + u) h ((σ : ℂ) + (t : ℂ) * Complex.I)‖
          ≤ A_sum * (((2 : ℝ) ^ (k + 1) * (x + ((k + 2 : ℕ) : ℝ) * h) ^ (σ + ((k + 1 : ℕ) : ℝ)) /
              (h ^ (k + 1) * σ ^ k)) * (σ ^ 2 + t ^ 2)⁻¹) :=
            mul_le_mul (hL_bd t) hK2 (norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
        _ = _ := by ring
    have hdom_int : Integrable (fun p : ℝ × ℝ => C_bd * (σ ^ 2 + p.2 ^ 2)⁻¹)
        ((volume.restrict (Set.Ioc 0 h)).prod volume) := by
      have h1 : Integrable (fun _ : ℝ => C_bd) (volume.restrict (Set.Ioc 0 h)) := integrable_const C_bd
      have h2 : Integrable (fun t : ℝ => (σ ^ 2 + t ^ 2)⁻¹) volume := integrable_inv_sq_add σ hσ
      exact h1.mul_prod h2
    have hF_meas : AEStronglyMeasurable (Function.uncurry F)
        ((volume.restrict (Set.Ioc 0 h)).prod volume) := by
      have hF_cont : ContinuousOn (Function.uncurry F) (Set.Ioc 0 h ×ˢ Set.univ) :=
        (hL_cont.comp continuous_snd).continuousOn.mul hK_cont
      rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      exact hF_cont.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
    have hF_int : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioc 0 h)).prod volume) := by
      refine hdom_int.mono' hF_meas ?_
      rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with p hp
      exact hF_bd p.1 hp.1 p.2
    have hswap : (∫ u in (0 : ℝ)..h, ∫ t : ℝ, F u t) = ∫ t : ℝ, ∫ u in (0 : ℝ)..h, F u t := by
      rw [intervalIntegral.integral_of_le hh.le, MeasureTheory.integral_integral_swap hF_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      exact (intervalIntegral.integral_of_le hh.le).symm
    rw [hlhs_swap, hrhs_eq]
    congr 1
    change ((1 / h : ℝ) : ℂ) * (∫ u in (0 : ℝ)..h, ∫ t : ℝ, F u t) = _
    rw [hswap, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    dsimp only [F]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm ((1 / h : ℝ) : ℂ), mul_assoc,
      iterKernel_succ k hx hh (by simp [hσ])]

end
end KcOmegaSD
