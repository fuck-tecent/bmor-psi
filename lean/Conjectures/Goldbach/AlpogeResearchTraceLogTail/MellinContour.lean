import Mathlib
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.ThetaL
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.Algebra
import Conjectures.Goldbach.AlpogeResearchTraceLogTail.ZeroDensity
import Conjectures.Goldbach.GrhProgressionError

/-!
# Explicit formula, contour shift, and proof of `AlpogeResearchTraceLogTail`

We assemble:
1. The trapezoid cutoff `trapWeight a c Δ` (`GoldbachSmoothing.cutoff c Δ - GoldbachSmoothing.cutoff a Δ`)
   and its entire Mellin transform `mellinTrap a c Δ`, together with the sharp `1/|w|` bound on
   `Re(w) = -1/2`, quadratic `1/u^2` tail/left-line/horizontal bounds, and trivial-zero bound.
2. Horizontal-line `logDeriv LFun` bounds at good heights `H_k ∈ [k, k + 1]` by combining
   `GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk`, `zero_count_interval_bound`,
   and `digamma_norm_le`.
3. Mellin inversion on `Re(s) = 3` via `GoldbachSmoothing.cutoff_tsum_eq_vertical` and contour shift
   to `Re(s) = -1/2` via `Goldbach.rectBoundaryIntegral_neg_logDeriv_add_pole_mul` and
   `Goldbach.right_vertical_integral_of_rect`.
4. Elementary ramp and prime-power comparison, concluding the main theorem
   `alpoge_research_trace_log_tail` with leading constant `< 0.85 < 1`.
-/

noncomputable section

open Complex Filter Topology MeasureTheory Set
open scoped Real ComplexConjugate BigOperators

namespace TraceLogTail

/-! ## Section 1: Trapezoid weight and its entire Mellin transform -/

/-- Continuous piecewise-linear trapezoid weight supported on `[a, c + Δ]` and equal to `1` on `[a + Δ, c]`. -/
def trapWeight (a c Δ x : ℝ) : ℂ :=
  GoldbachSmoothing.cutoff c Δ x - GoldbachSmoothing.cutoff a Δ x

lemma trapWeight_eq_zero_of_le_left {a c Δ x : ℝ} (hΔ : 0 < Δ) (hac : a ≤ c) (hx : x ≤ a) :
    trapWeight a c Δ x = 0 := by
  unfold trapWeight
  rw [GoldbachSmoothing.cutoff_eq_one hΔ (hx.trans hac), GoldbachSmoothing.cutoff_eq_one hΔ hx, sub_self]

lemma trapWeight_eq_one_of_mem {a c Δ x : ℝ} (hΔ : 0 < Δ) (hlo : a + Δ ≤ x) (hhi : x ≤ c) :
    trapWeight a c Δ x = 1 := by
  unfold trapWeight
  rw [GoldbachSmoothing.cutoff_eq_one hΔ hhi, GoldbachSmoothing.cutoff_eq_zero hΔ.le hlo, sub_zero]

lemma trapWeight_eq_zero_of_ge_right {a c Δ x : ℝ} (hΔ : 0 < Δ) (hac : a ≤ c) (hx : c + Δ ≤ x) :
    trapWeight a c Δ x = 0 := by
  unfold trapWeight
  rw [GoldbachSmoothing.cutoff_eq_zero hΔ.le hx,
    GoldbachSmoothing.cutoff_eq_zero hΔ.le (by linarith), sub_self]

lemma cutoff_im_eq_zero (x h t : ℝ) : (GoldbachSmoothing.cutoff x h t).im = 0 := by
  unfold GoldbachSmoothing.cutoff GoldbachSmoothing.triangle
  rw [← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_im]

lemma trapWeight_im_eq_zero (a c Δ x : ℝ) : (trapWeight a c Δ x).im = 0 := by
  unfold trapWeight
  rw [Complex.sub_im, cutoff_im_eq_zero, cutoff_im_eq_zero, sub_self]

lemma trapWeight_re_mem_Icc {a c Δ x : ℝ} (hΔ : 0 < Δ) (hac : a + Δ ≤ c) :
    0 ≤ (trapWeight a c Δ x).re ∧ (trapWeight a c Δ x).re ≤ 1 := by
  have hcut (y : ℝ) : 0 ≤ (GoldbachSmoothing.cutoff y Δ x).re ∧
      (GoldbachSmoothing.cutoff y Δ x).re ≤ 1 := by
    by_cases h1 : x ≤ y
    · rw [GoldbachSmoothing.cutoff_eq_one hΔ h1]; norm_num
    · by_cases h2 : y + Δ ≤ x
      · rw [GoldbachSmoothing.cutoff_eq_zero hΔ.le h2]; norm_num
      · unfold GoldbachSmoothing.cutoff GoldbachSmoothing.triangle
        rw [← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.ofReal_re,
          max_eq_left (by linarith), max_eq_right (by linarith), sub_zero]
        exact ⟨div_nonneg (by linarith) hΔ.le, (div_le_one hΔ).mpr (by linarith)⟩
  by_cases h1 : x ≤ a
  · rw [trapWeight_eq_zero_of_le_left hΔ (by linarith) h1]; norm_num
  · by_cases h2 : a + Δ ≤ x
    · unfold trapWeight
      rw [GoldbachSmoothing.cutoff_eq_zero hΔ.le h2, sub_zero]
      exact hcut c
    · unfold trapWeight
      rw [GoldbachSmoothing.cutoff_eq_one hΔ (by linarith : x ≤ c), Complex.sub_re, Complex.one_re]
      obtain ⟨hlo, hhi⟩ := hcut a
      exact ⟨by linarith, by linarith⟩

lemma norm_trapWeight_le_one {a c Δ x : ℝ} (hΔ : 0 < Δ) (hac : a + Δ ≤ c) :
    ‖trapWeight a c Δ x‖ ≤ 1 := by
  obtain ⟨hlo, hhi⟩ := trapWeight_re_mem_Icc (x := x) hΔ hac
  have him : (trapWeight a c Δ x).im = 0 := trapWeight_im_eq_zero a c Δ x
  have heq : trapWeight a c Δ x = ((trapWeight a c Δ x).re : ℂ) := by
    apply Complex.ext <;> simp [him]
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlo]
  exact hhi

lemma trapWeight_continuous (a c Δ : ℝ) : Continuous (trapWeight a c Δ) :=
  (GoldbachSmoothing.cutoff_continuous c Δ).sub (GoldbachSmoothing.cutoff_continuous a Δ)

/-- Entire Mellin transform of `trapWeight a c Δ`, defined directly as a compactly supported integral. -/
def mellinTrap (a c Δ : ℝ) (w : ℂ) : ℂ :=
  ∫ x : ℝ in a..(c + Δ), trapWeight a c Δ x * (x : ℂ) ^ (w - 1)

/-- `mellinTrap a c Δ` is an entire function of `w : ℂ`. -/
lemma mellinTrap_differentiable {a c Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (hac : a + Δ ≤ c) :
    Differentiable ℂ (mellinTrap a c Δ) := by
  intro w₀
  let F : ℂ → ℝ → ℂ := fun w x => trapWeight a c Δ x * (x : ℂ) ^ (w - 1)
  let F' : ℂ → ℝ → ℂ := fun w x => trapWeight a c Δ x * ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ))
  have had : a ≤ c + Δ := by linarith
  have hM_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Set.uIoc a (c + Δ), ∀ w ∈ Metric.ball w₀ 1, ‖F' w x‖ ≤ M := by
    let M₁ : ℝ := max (a ^ (w₀.re - 2)) ((c + Δ) ^ (w₀.re - 2))
    let M₂ : ℝ := max (a ^ (w₀.re)) ((c + Δ) ^ (w₀.re))
    let Mlog : ℝ := max |Real.log a| |Real.log (c + Δ)|
    refine ⟨max M₁ M₂ * Mlog, by positivity, fun x hx w hw => ?_⟩
    rw [Set.uIoc_of_le had] at hx
    have hx_pos : 0 < x := ha.trans hx.1
    have hw_dist : ‖w - w₀‖ < 1 := by simpa [Complex.dist_eq] using Metric.mem_ball.mp hw
    have hw_re_lo : w₀.re - 2 ≤ w.re - 1 := by
      have := Complex.abs_re_le_norm (w - w₀)
      rw [Complex.sub_re] at this
      linarith [(abs_le.mp (this.trans hw_dist.le)).1]
    have hw_re_hi : w.re - 1 ≤ w₀.re := by
      have := Complex.abs_re_le_norm (w - w₀)
      rw [Complex.sub_re] at this
      linarith [(abs_le.mp (this.trans hw_dist.le)).2]
    have hpow_le : ‖(x : ℂ) ^ (w - 1)‖ ≤ max M₁ M₂ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.sub_re, Complex.one_re]
      by_cases hx1 : x ≤ 1
      · calc x ^ (w.re - 1) ≤ x ^ (w₀.re - 2) := Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 hw_re_lo
          _ ≤ max (a ^ (w₀.re - 2)) ((c + Δ) ^ (w₀.re - 2)) := by
              by_cases hexp : 0 ≤ w₀.re - 2
              · exact (Real.rpow_le_rpow hx_pos.le hx.2 hexp).trans (le_max_right _ _)
              · exact (Real.rpow_le_rpow_of_nonpos ha hx.1.le (le_of_not_ge hexp)).trans (le_max_left _ _)
          _ ≤ max M₁ M₂ := le_max_left _ _
      · push Not at hx1
        calc x ^ (w.re - 1) ≤ x ^ w₀.re := Real.rpow_le_rpow_of_exponent_le hx1.le hw_re_hi
          _ ≤ max (a ^ w₀.re) ((c + Δ) ^ w₀.re) := by
              by_cases hexp : 0 ≤ w₀.re
              · exact (Real.rpow_le_rpow hx_pos.le hx.2 hexp).trans (le_max_right _ _)
              · exact (Real.rpow_le_rpow_of_nonpos ha hx.1.le (le_of_not_ge hexp)).trans (le_max_left _ _)
          _ ≤ max M₁ M₂ := le_max_right _ _
    have hlog_le : ‖Complex.log (x : ℂ)‖ ≤ Mlog := by
      rw [← Complex.ofReal_log hx_pos.le, Complex.norm_real, Real.norm_eq_abs]
      have h1 : Real.log a ≤ Real.log x := Real.log_le_log ha hx.1.le
      have h2 : Real.log x ≤ Real.log (c + Δ) := Real.log_le_log hx_pos hx.2
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log a), le_max_left |Real.log a| |Real.log (c + Δ)|],
        by linarith [le_abs_self (Real.log (c + Δ)), le_max_right |Real.log a| |Real.log (c + Δ)|]⟩
    dsimp [F']
    rw [norm_mul, norm_mul]
    calc ‖trapWeight a c Δ x‖ * (‖(x : ℂ) ^ (w - 1)‖ * ‖Complex.log (x : ℂ)‖)
        ≤ 1 * (max M₁ M₂ * Mlog) :=
          mul_le_mul (norm_trapWeight_le_one hΔ hac) (mul_le_mul hpow_le hlog_le (norm_nonneg _) (by positivity))
            (by positivity) zero_le_one
      _ = max M₁ M₂ * Mlog := one_mul _
  obtain ⟨M, _, hM⟩ := hM_bound
  have hF_cont (w : ℂ) : ContinuousOn (F w) (Set.uIcc a (c + Δ)) := by
    intro x hx
    rw [Set.uIcc_of_le had] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 : ContinuousWithinAt (trapWeight a c Δ) (Set.uIcc a (c + Δ)) x :=
      (trapWeight_continuous a c Δ).continuousWithinAt
    have h2 : ContinuousWithinAt (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (w - 1))) (Set.uIcc a (c + Δ)) x :=
      (((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono (fun t ht => by
          rw [Set.uIcc_of_le had] at ht; exact ne_of_gt (lt_of_lt_of_le ha ht.1)))).mul
        continuousOn_const).cexp) x (by rwa [Set.uIcc_of_le had])
    have h2' : ContinuousWithinAt (fun t : ℝ => (t : ℂ) ^ (w - 1)) (Set.uIcc a (c + Δ)) x :=
      h2.congr (fun t ht => by
        rw [Set.uIcc_of_le had] at ht
        have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'), Complex.ofReal_log ht0.le])
        (by rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'), Complex.ofReal_log hx_pos.le])
    exact h1.mul h2'
  have hF'_cont : ContinuousOn (F' w₀) (Set.uIcc a (c + Δ)) := by
    intro x hx
    rw [Set.uIcc_of_le had] at hx
    have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
    have h1 := (trapWeight_continuous a c Δ).continuousWithinAt (s := Set.uIcc a (c + Δ)) (x := x)
    have h2 : ContinuousWithinAt (fun t : ℝ => Complex.exp ((Real.log t : ℂ) * (w₀ - 1))) (Set.uIcc a (c + Δ)) x :=
      (((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono (fun t ht => by
          rw [Set.uIcc_of_le had] at ht; exact ne_of_gt (lt_of_lt_of_le ha ht.1)))).mul
        continuousOn_const).cexp) x (by rwa [Set.uIcc_of_le had])
    have h2' : ContinuousWithinAt (fun t : ℝ => (t : ℂ) ^ (w₀ - 1)) (Set.uIcc a (c + Δ)) x :=
      h2.congr (fun t ht => by
        rw [Set.uIcc_of_le had] at ht
        have ht0 : 0 < t := lt_of_lt_of_le ha ht.1
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht0.ne'), Complex.ofReal_log ht0.le])
        (by rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'), Complex.ofReal_log hx_pos.le])
    have h3 : ContinuousWithinAt (fun t : ℝ => Complex.log (t : ℂ)) (Set.uIcc a (c + Δ)) x :=
      (Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono (fun t ht => by
          rw [Set.uIcc_of_le had] at ht; exact ne_of_gt (lt_of_lt_of_le ha ht.1))) x
        (by rwa [Set.uIcc_of_le had])).congr
        (fun t ht => by
          rw [Set.uIcc_of_le had] at ht
          exact (Complex.ofReal_log (lt_of_lt_of_le ha ht.1).le).symm)
        (Complex.ofReal_log hx_pos.le).symm
    exact h1.mul (h2'.mul h3)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => M) (x₀ := w₀) (s := Metric.ball w₀ 1)
    (Metric.ball_mem_nhds w₀ zero_lt_one)
    (Eventually.of_forall fun w => ((hF_cont w).aestronglyMeasurable_of_isCompact (μ := volume) isCompact_uIcc
      measurableSet_uIcc).mono_measure (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl))
    ((hF_cont w₀).intervalIntegrable)
    (((hF'_cont.aestronglyMeasurable_of_isCompact (μ := volume) isCompact_uIcc measurableSet_uIcc)).mono_measure
      (Measure.restrict_mono Set.uIoc_subset_uIcc le_rfl))
    (Eventually.of_forall fun x hx w hw => hM x hx w hw)
    (intervalIntegrable_const (μ := volume))
    (Eventually.of_forall fun x hx w _ => by
      rw [Set.uIoc_of_le had] at hx
      have hx_pos : 0 < x := ha.trans hx.1
      have hcp : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (z - 1)) ((x : ℂ) ^ (w - 1) * Complex.log (x : ℂ)) w := by
        have hd := ((hasDerivAt_id w).sub_const (1 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hx_pos.ne'))
        simpa using hd
      simpa [F, F'] using hcp.const_mul (trapWeight a c Δ x))
  exact hres.2.differentiableAt

/-- On `{w | 0 < w.re}`, `mellinTrap a c Δ w = GoldbachSmoothing.kernel c Δ w - GoldbachSmoothing.kernel a Δ w`. -/
lemma mellinTrap_eq_kernel_sub_of_pos_re {a c Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (hac : a + Δ ≤ c)
    {w : ℂ} (hw : 0 < w.re) :
    mellinTrap a c Δ w = GoldbachSmoothing.kernel c Δ w - GoldbachSmoothing.kernel a Δ w := by
  have hc : 0 < c := by linarith
  have hMc := GoldbachSmoothing.cutoff_hasMellin hc hΔ hw
  have hMa := GoldbachSmoothing.cutoff_hasMellin ha hΔ hw
  have hsub := hasMellin_sub hMc.1 hMa.1
  have hM_eq : mellin (trapWeight a c Δ) w =
      GoldbachSmoothing.kernel c Δ w - GoldbachSmoothing.kernel a Δ w := by
    change mellin (fun x => GoldbachSmoothing.cutoff c Δ x - GoldbachSmoothing.cutoff a Δ x) w = _
    rw [hsub.2, hMc.2, hMa.2]
  rw [← hM_eq, mellin]
  have heq_ind : (∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ (w - 1) • trapWeight a c Δ t) =
      ∫ t in Set.Ioi (0 : ℝ), Set.indicator (Set.Ioc a (c + Δ))
        (fun x : ℝ => trapWeight a c Δ x * (x : ℂ) ^ (w - 1)) t := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    by_cases hmem : x ∈ Set.Ioc a (c + Δ)
    · rw [Set.indicator_of_mem hmem, smul_eq_mul, mul_comm]
    · rw [Set.indicator_of_notMem hmem, smul_eq_mul]
      rcases le_or_gt x a with hle | hgt
      · rw [trapWeight_eq_zero_of_le_left hΔ (by linarith) hle, mul_zero]
      · have hge : c + Δ ≤ x := by
          by_contra hlt; push Not at hlt; exact hmem ⟨hgt, hlt.le⟩
        rw [trapWeight_eq_zero_of_ge_right hΔ (by linarith) hge, mul_zero]
  rw [heq_ind, MeasureTheory.integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (fun x (hx : x ∈ Set.Ioc a (c + Δ)) => ha.trans hx.1),
    ← intervalIntegral.integral_of_le (by linarith : a ≤ c + Δ)]
  rfl

/-- Exact closed-form identity for `mellinTrap` at all `w ≠ 0, -1` via the identity theorem. -/
lemma mellinTrap_eq_kernel_sub {a c Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (hac : a + Δ ≤ c)
    {w : ℂ} (hw0 : w ≠ 0) (hw1 : w ≠ -1) :
    mellinTrap a c Δ w = GoldbachSmoothing.kernel c Δ w - GoldbachSmoothing.kernel a Δ w := by
  have hc : 0 < c := by linarith
  have hΔC : (Δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔ.ne'
  let LHS : ℂ → ℂ := fun z => z * (z + 1) * mellinTrap a c Δ z
  let RHS : ℂ → ℂ := fun z =>
    ((((c + Δ : ℝ) : ℂ) ^ (z + 1) - (c : ℂ) ^ (z + 1)) -
      (((a + Δ : ℝ) : ℂ) ^ (z + 1) - (a : ℂ) ^ (z + 1))) / (Δ : ℂ)
  have hLHS_diff : Differentiable ℂ LHS := fun z =>
    (differentiableAt_id.mul (differentiableAt_id.add (differentiableAt_const _))).mul
      (mellinTrap_differentiable ha hΔ hac z)
  have hLHS_an : AnalyticOnNhd ℂ LHS Set.univ := fun z _ => hLHS_diff.analyticAt z
  have hpow_diff (r : ℝ) (hr : 0 < r) : Differentiable ℂ (fun z : ℂ => (r : ℂ) ^ (z + 1)) := fun z =>
    (((hasDerivAt_id z).add_const (1 : ℂ)).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hr.ne'))).differentiableAt
  have hRHS_diff : Differentiable ℂ RHS := fun z =>
    (((hpow_diff (c + Δ) (by linarith) z).sub (hpow_diff c hc z)).sub
      ((hpow_diff (a + Δ) (by linarith) z).sub (hpow_diff a ha z))).div_const (Δ : ℂ)
  have hRHS_an : AnalyticOnNhd ℂ RHS Set.univ := fun z _ => hRHS_diff.analyticAt z
  have hev : LHS =ᶠ[𝓝 (1 : ℂ)] RHS := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    have hz1 : z + 1 ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    dsimp [LHS, RHS]
    rw [mellinTrap_eq_kernel_sub_of_pos_re ha hΔ hac hz]
    unfold GoldbachSmoothing.kernel
    field_simp [hΔC, hz0, hz1]
  have hall : LHS w = RHS w :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hLHS_an hRHS_an
      isPreconnected_univ (Set.mem_univ (1 : ℂ)) hev (Set.mem_univ w)
  have hw1' : w + 1 ≠ 0 := fun h => hw1 (by linear_combination h)
  dsimp [LHS, RHS] at hall
  unfold GoldbachSmoothing.kernel
  have heq : w * (w + 1) * mellinTrap a c Δ w =
      w * (w + 1) * ((((c + Δ : ℝ) : ℂ) ^ (w + 1) - (c : ℂ) ^ (w + 1)) / ((Δ : ℂ) * w * (w + 1)) -
        (((a + Δ : ℝ) : ℂ) ^ (w + 1) - (a : ℂ) ^ (w + 1)) / ((Δ : ℂ) * w * (w + 1))) := by
    rw [hall]; field_simp [hΔC, hw0, hw1']
  exact mul_left_cancel₀ (mul_ne_zero hw0 hw1') heq

/-- Sharp `1/|w|` bound on `Re(w) = -1/2`: `‖mellinTrap a c Δ (-1/2 + I * u)‖ ≤ (c^(-1/2) + a^(-1/2)) / √(1/4 + u^2)`. -/
lemma norm_mellinTrap_neg_half_sharp {a c Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (hac : a + Δ ≤ c) (u : ℝ) :
    ‖mellinTrap a c Δ ((-1 / 2 : ℂ) + (u : ℂ) * I)‖ ≤
      (c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) / Real.sqrt (1 / 4 + u ^ 2) := by
  let w : ℂ := (-1 / 2 : ℂ) + (u : ℂ) * I
  have hw_re : w.re = -1 / 2 := by simp [w]
  have hw_im : w.im = u := by simp [w]
  have hw_norm : ‖w‖ = Real.sqrt (1 / 4 + u ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hw_re, hw_im]
    congr 1; ring
  have hw0 : w ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp [w] at this
  have hw1 : w ≠ -1 := fun h => by
    have := congrArg Complex.re h; simp [w] at this; norm_num at this
  have hker (r : ℝ) (hr : 0 < r) : ‖GoldbachSmoothing.kernel r Δ w‖ ≤ r ^ (-1 / 2 : ℝ) / ‖w‖ := by
    have hint : (∫ y : ℝ in r..(r + Δ), (y : ℂ) ^ w) =
        (((r + Δ : ℝ) : ℂ) ^ (w + 1) - (r : ℂ) ^ (w + 1)) / (w + 1) :=
      integral_cpow (Or.inl (by rw [hw_re]; norm_num))
    have hkeq : GoldbachSmoothing.kernel r Δ w = (∫ y : ℝ in r..(r + Δ), (y : ℂ) ^ w) / ((Δ : ℂ) * w) := by
      unfold GoldbachSmoothing.kernel
      rw [hint, div_div]; congr 1; ring
    have hbd : ∀ y ∈ Set.uIoc r (r + Δ), ‖(y : ℂ) ^ w‖ ≤ r ^ (-1 / 2 : ℝ) := fun y hy => by
      rw [Set.uIoc_of_le (by linarith)] at hy
      have hy_pos : 0 < y := hr.trans hy.1
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos, hw_re]
      exact Real.rpow_le_rpow_of_nonpos hr hy.1.le (by norm_num)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [show r + Δ - r = Δ by ring, abs_of_pos hΔ] at hi
    rw [hkeq, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hΔ]
    calc ‖∫ y : ℝ in r..(r + Δ), (y : ℂ) ^ w‖ / (Δ * ‖w‖)
        ≤ (r ^ (-1 / 2 : ℝ) * Δ) / (Δ * ‖w‖) := div_le_div_of_nonneg_right hi (by positivity)
      _ = r ^ (-1 / 2 : ℝ) / ‖w‖ := by field_simp [hΔ.ne', (norm_pos_iff.mpr hw0).ne']
  change ‖mellinTrap a c Δ w‖ ≤ _
  rw [mellinTrap_eq_kernel_sub ha hΔ hac hw0 hw1, ← hw_norm]
  calc ‖GoldbachSmoothing.kernel c Δ w - GoldbachSmoothing.kernel a Δ w‖
      ≤ ‖GoldbachSmoothing.kernel c Δ w‖ + ‖GoldbachSmoothing.kernel a Δ w‖ := norm_sub_le _ _
    _ ≤ c ^ (-1 / 2 : ℝ) / ‖w‖ + a ^ (-1 / 2 : ℝ) / ‖w‖ := add_le_add (hker c (by linarith)) (hker a ha)
    _ = (c ^ (-1 / 2 : ℝ) + a ^ (-1 / 2 : ℝ)) / ‖w‖ := by ring

/-- Integral norm bound on `mellinTrap a c Δ w` valid for ALL `w : ℂ` (including `w = 0, -1`). -/
lemma norm_mellinTrap_integral_bound {a c Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (hac : a + Δ ≤ c) (w : ℂ) :
    ‖mellinTrap a c Δ w‖ ≤ (c + Δ - a) * max (a ^ (w.re - 1)) ((c + Δ) ^ (w.re - 1)) := by
  unfold mellinTrap
  have had : a ≤ c + Δ := by linarith
  have hbd : ∀ x ∈ Set.uIoc a (c + Δ),
      ‖trapWeight a c Δ x * (x : ℂ) ^ (w - 1)‖ ≤ max (a ^ (w.re - 1)) ((c + Δ) ^ (w.re - 1)) := fun x hx => by
    rw [Set.uIoc_of_le had] at hx
    have hx_pos : 0 < x := ha.trans hx.1
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.sub_re, Complex.one_re]
    have hpow : x ^ (w.re - 1) ≤ max (a ^ (w.re - 1)) ((c + Δ) ^ (w.re - 1)) := by
      by_cases hexp : 0 ≤ w.re - 1
      · exact (Real.rpow_le_rpow hx_pos.le hx.2 hexp).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_nonpos ha hx.1.le (le_of_not_ge hexp)).trans (le_max_left _ _)
    calc ‖trapWeight a c Δ x‖ * x ^ (w.re - 1)
        ≤ 1 * max (a ^ (w.re - 1)) ((c + Δ) ^ (w.re - 1)) :=
          mul_le_mul (norm_trapWeight_le_one hΔ hac) hpow (Real.rpow_nonneg hx_pos.le _) zero_le_one
      _ = max (a ^ (w.re - 1)) ((c + Δ) ^ (w.re - 1)) := one_mul _
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [abs_of_nonneg (by linarith : 0 ≤ c + Δ - a), mul_comm] at hi
  exact hi

/-- Quadratic vertical decay bound on `mellinTrap a c Δ w` whenever `w.im ≠ 0`. -/
lemma norm_mellinTrap_closed_bound {a c Δ : ℝ} (ha : 0 < a) (hΔ : 0 < Δ) (hac : a + Δ ≤ c)
    {w : ℂ} (him : w.im ≠ 0) :
    ‖mellinTrap a c Δ w‖ ≤ 4 * max (a ^ (w.re + 1)) ((c + Δ) ^ (w.re + 1)) / (Δ * w.im ^ 2) := by
  have hw0 : w ≠ 0 := fun h => him (by simp [h])
  have hw1 : w ≠ -1 := fun h => him (by simp [h])
  have hc : 0 < c := by linarith
  have hw_im : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  have hw1_im : |w.im| ≤ ‖w + 1‖ := by
    have : (w + 1).im = w.im := by simp
    rw [← this]; exact Complex.abs_im_le_norm (w + 1)
  have him_pos : 0 < |w.im| := abs_pos.mpr him
  have hden : Δ * w.im ^ 2 ≤ Δ * ‖w‖ * ‖w + 1‖ := by
    have hsq : w.im ^ 2 ≤ ‖w‖ * ‖w + 1‖ := by
      rw [← sq_abs w.im, sq]
      exact mul_le_mul hw_im hw1_im him_pos.le (norm_nonneg w)
    calc Δ * w.im ^ 2 ≤ Δ * (‖w‖ * ‖w + 1‖) := mul_le_mul_of_nonneg_left hsq hΔ.le
      _ = Δ * ‖w‖ * ‖w + 1‖ := by ring
  have hrpow_le (r : ℝ) (hr1 : a ≤ r) (hr2 : r ≤ c + Δ) :
      r ^ (w.re + 1) ≤ max (a ^ (w.re + 1)) ((c + Δ) ^ (w.re + 1)) := by
    by_cases hexp : 0 ≤ w.re + 1
    · exact (Real.rpow_le_rpow (ha.le.trans hr1) hr2 hexp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos ha hr1 (le_of_not_ge hexp)).trans (le_max_left _ _)
  rw [mellinTrap_eq_kernel_sub ha hΔ hac hw0 hw1]
  have h1 := GoldbachSmoothing.norm_kernel_le_tail hc hΔ (s := w)
  have h2 := GoldbachSmoothing.norm_kernel_le_tail ha hΔ (s := w)
  have hnum : ((c + Δ) ^ (w.re + 1) + c ^ (w.re + 1)) + ((a + Δ) ^ (w.re + 1) + a ^ (w.re + 1)) ≤
      4 * max (a ^ (w.re + 1)) ((c + Δ) ^ (w.re + 1)) := by
    have ha1 := hrpow_le a le_rfl (by linarith)
    have ha2 := hrpow_le (a + Δ) (by linarith) (by linarith)
    have hc1 := hrpow_le c (by linarith) (by linarith)
    have hc2 := hrpow_le (c + Δ) (by linarith) le_rfl
    linarith
  calc ‖GoldbachSmoothing.kernel c Δ w - GoldbachSmoothing.kernel a Δ w‖
      ≤ ‖GoldbachSmoothing.kernel c Δ w‖ + ‖GoldbachSmoothing.kernel a Δ w‖ := norm_sub_le _ _
    _ ≤ ((c + Δ) ^ (w.re + 1) + c ^ (w.re + 1)) / (Δ * ‖w‖ * ‖w + 1‖) +
        ((a + Δ) ^ (w.re + 1) + a ^ (w.re + 1)) / (Δ * ‖w‖ * ‖w + 1‖) := add_le_add h1 h2
    _ = (((c + Δ) ^ (w.re + 1) + c ^ (w.re + 1)) + ((a + Δ) ^ (w.re + 1) + a ^ (w.re + 1))) /
        (Δ * ‖w‖ * ‖w + 1‖) := by ring
    _ ≤ (4 * max (a ^ (w.re + 1)) ((c + Δ) ^ (w.re + 1))) / (Δ * w.im ^ 2) :=
        div_le_div₀ (by positivity) hnum (mul_pos hΔ (sq_pos_of_ne_zero him)) hden

/-! ## Section 2: Strip digamma bound and good horizontal contour heights for `logDeriv LFun` -/

/-- Digamma norm bound across the strip `σ ∈ [-1/2, 3]` when `2 ≤ |y|`. -/
lemma digamma_strip_norm_le {σ y : ℝ} (hlo : -1 / 2 ≤ σ) (hhi : σ ≤ 3) (hy : 2 ≤ |y|) :
    ‖Complex.digamma ((σ : ℂ) + (y : ℂ) * I)‖ ≤ Real.log (|y| + 2) + 12 := by
  have hy_pos : 0 < |y| := by linarith
  have hne (x : ℝ) : ∀ m : ℕ, (x : ℂ) + (y : ℂ) * I ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.im h; simp at this; exact (abs_pos.mp hy_pos) this
  have hinv_le (x : ℝ) : ‖((x : ℂ) + (y : ℂ) * I)⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv]
    have hge : 2 ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
      calc (2 : ℝ) ≤ |y| := hy
        _ = |((x : ℂ) + (y : ℂ) * I).im| := by simp
        _ ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := Complex.abs_im_le_norm _
    exact (inv_anti₀ (by norm_num) hge).trans (by norm_num)
  by_cases h1 : 1 ≤ σ
  · by_cases h2 : σ ≤ 2
    · exact (digamma_norm_le h1 h2 y).trans (by linarith)
    · push Not at h2
      have hstep := Complex.digamma_apply_add_one (((σ - 1 : ℝ) : ℂ) + (y : ℂ) * I) (hne (σ - 1))
      have heq : ((σ - 1 : ℝ) : ℂ) + (y : ℂ) * I + 1 = (σ : ℂ) + (y : ℂ) * I := by push_cast; ring
      rw [heq] at hstep
      rw [hstep]
      have hbase := digamma_norm_le (σ := σ - 1) (by linarith) (by linarith) y
      calc ‖Complex.digamma (((σ - 1 : ℝ) : ℂ) + (y : ℂ) * I) + (((σ - 1 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹‖
          ≤ ‖Complex.digamma (((σ - 1 : ℝ) : ℂ) + (y : ℂ) * I)‖ + ‖(((σ - 1 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹‖ :=
            norm_add_le _ _
        _ ≤ (Real.log (|y| + 2) + 10) + 1 / 2 := add_le_add hbase (hinv_le (σ - 1))
        _ ≤ Real.log (|y| + 2) + 12 := by linarith
  · push Not at h1
    by_cases h0 : 0 ≤ σ
    · have hstep := Complex.digamma_apply_add_one ((σ : ℂ) + (y : ℂ) * I) (hne σ)
      have heq : (σ : ℂ) + (y : ℂ) * I + 1 = ((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I := by push_cast; ring
      rw [heq] at hstep
      have hsub : Complex.digamma ((σ : ℂ) + (y : ℂ) * I) =
          Complex.digamma (((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I) - ((σ : ℂ) + (y : ℂ) * I)⁻¹ := by
        linear_combination -hstep
      rw [hsub]
      have hbase := digamma_norm_le (σ := σ + 1) (by linarith) (by linarith) y
      calc ‖Complex.digamma (((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I) - ((σ : ℂ) + (y : ℂ) * I)⁻¹‖
          ≤ ‖Complex.digamma (((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I)‖ + ‖((σ : ℂ) + (y : ℂ) * I)⁻¹‖ := norm_sub_le _ _
        _ ≤ (Real.log (|y| + 2) + 10) + 1 / 2 := add_le_add hbase (hinv_le σ)
        _ ≤ Real.log (|y| + 2) + 12 := by linarith
    · push Not at h0
      have hstep1 := Complex.digamma_apply_add_one ((σ : ℂ) + (y : ℂ) * I) (hne σ)
      have hstep2 := Complex.digamma_apply_add_one (((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I) (hne (σ + 1))
      have heq1 : (σ : ℂ) + (y : ℂ) * I + 1 = ((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I := by push_cast; ring
      have heq2 : ((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I + 1 = ((σ + 2 : ℝ) : ℂ) + (y : ℂ) * I := by push_cast; ring
      rw [heq1] at hstep1; rw [heq2] at hstep2
      have hsub : Complex.digamma ((σ : ℂ) + (y : ℂ) * I) =
          Complex.digamma (((σ + 2 : ℝ) : ℂ) + (y : ℂ) * I) -
            ((σ : ℂ) + (y : ℂ) * I)⁻¹ - (((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := by
        linear_combination -hstep1 - hstep2
      rw [hsub]
      have hbase := digamma_norm_le (σ := σ + 2) (by linarith) (by linarith) y
      calc ‖Complex.digamma (((σ + 2 : ℝ) : ℂ) + (y : ℂ) * I) -
              ((σ : ℂ) + (y : ℂ) * I)⁻¹ - (((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹‖
          ≤ ‖Complex.digamma (((σ + 2 : ℝ) : ℂ) + (y : ℂ) * I) - ((σ : ℂ) + (y : ℂ) * I)⁻¹‖ +
              ‖(((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹‖ := norm_sub_le _ _
        _ ≤ ‖Complex.digamma (((σ + 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ +
              ‖((σ : ℂ) + (y : ℂ) * I)⁻¹‖ + ‖(((σ + 1 : ℝ) : ℂ) + (y : ℂ) * I)⁻¹‖ := by
            linarith [norm_sub_le (Complex.digamma (((σ + 2 : ℝ) : ℂ) + (y : ℂ) * I)) (((σ : ℂ) + (y : ℂ) * I)⁻¹)]
        _ ≤ (Real.log (|y| + 2) + 10) + 1 / 2 + 1 / 2 := by
            linarith [hinv_le σ, hinv_le (σ + 1)]
        _ ≤ Real.log (|y| + 2) + 12 := by linarith

/-- Helper: `analyticOrderNatAt Lambda ρ ≥ 1` whenever `Lambda ρ = 0`. -/
lemma one_le_analyticOrderNatAt_Lambda {ρ : ℂ} (hρ : Lambda ρ = 0) :
    1 ≤ analyticOrderNatAt Lambda ρ := by
  have han : AnalyticOnNhd ℂ Lambda Set.univ := fun z _ => Lambda_differentiable.analyticAt z
  have hne_top : analyticOrderAt Lambda ρ ≠ ⊤ := by
    intro htop
    exact Lambda_zero_ne_zero (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero han
      isPreconnected_univ (Set.mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (Set.mem_univ 0))
  have hpos : analyticOrderAt Lambda ρ ≠ 0 := by
    rw [ne_eq, (Lambda_differentiable.analyticAt ρ).analyticOrderAt_eq_zero]
    push Not; exact hρ
  rcases eq_or_ne (analyticOrderNatAt Lambda ρ) 0 with h0 | hne0
  · exfalso
    have hnat : analyticOrderAt Lambda ρ = ((analyticOrderNatAt Lambda ρ : ℕ) : ℕ∞) :=
      (ENat.natCast_toNat hne_top).symm
    rw [h0] at hnat
    exact hpos hnat
  · omega

/-- At any zero `ρ` of `Lambda` (so `ρ.re = 1/2`), `LFun` and `Lambda` have the same analytic order. -/
lemma analyticOrderNatAt_LFun_eq_Lambda {ρ : ℂ} (hρ : Lambda ρ = 0) :
    analyticOrderNatAt LFun ρ = analyticOrderNatAt Lambda ρ := by
  have hre : ρ.re = 1 / 2 := Lambda_zero_re hρ
  have hρG : ∀ m : ℕ, ρ ≠ -(m : ℂ) := fun m h => by
    have := congrArg Complex.re h; simp [hre] at this; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hfac : ∀ᶠ z in 𝓝 ρ, LFun z = Lambda z * ((c23 : ℂ) ^ z * (Complex.Gamma z)⁻¹) := by
    filter_upwards [hopen.mem_nhds (by simp [hre] : 0 < ρ.re)] with z hz
    have hzG : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m h => by
      have := congrArg Complex.re h; simp at this; linarith [show 0 < z.re from hz, Nat.cast_nonneg (α := ℝ) m]
    rw [LFun_eq_Gamma_inv hzG]; ring
  let g : ℂ → ℂ := fun z => (c23 : ℂ) ^ z * (Complex.Gamma z)⁻¹
  have hg_an : AnalyticAt ℂ g ρ := by
    have h1' : Differentiable ℂ (fun z : ℂ => (c23 : ℂ) ^ z) := fun z =>
      ((hasDerivAt_id z).const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr c23_pos.ne'))).differentiableAt
    have h2 : DifferentiableOn ℂ (fun z : ℂ => (Complex.Gamma z)⁻¹) {z : ℂ | 0 < z.re} := fun z hz => by
      have hzG : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m h => by
        have := congrArg Complex.re h; simp at this; linarith [show 0 < z.re from hz, Nat.cast_nonneg (α := ℝ) m]
      exact ((Complex.differentiableAt_Gamma z hzG).inv (Complex.Gamma_ne_zero hzG)).differentiableWithinAt
    exact (h1'.analyticAt ρ).mul (h2.analyticAt (hopen.mem_nhds (by simp [hre] : 0 < ρ.re)))
  have hg_ne : g ρ ≠ 0 := by
    dsimp [g]
    exact mul_ne_zero (by simp [Complex.cpow_eq_zero_iff, Complex.ofReal_ne_zero.mpr c23_pos.ne'])
      (inv_ne_zero (Complex.Gamma_ne_zero hρG))
  have hg0 : analyticOrderAt g ρ = 0 := hg_an.analyticOrderAt_eq_zero.mpr hg_ne
  have hord : analyticOrderAt LFun ρ = analyticOrderAt Lambda ρ := by
    have hfac' : LFun =ᶠ[𝓝 ρ] Lambda * g := hfac
    rw [analyticOrderAt_congr hfac', analyticOrderAt_mul (Lambda_differentiable.analyticAt ρ) hg_an, hg0, add_zero]
  rw [analyticOrderNatAt, analyticOrderNatAt, hord]

/-- Good horizontal contour heights `H ∈ [k, k + 1]` for `k ≥ 20` with `O(k * log(4k+2))` bound on `logDeriv LFun`. -/
theorem exists_good_contour_height :
    ∃ C_hor : ℝ, 0 ≤ C_hor ∧ ∀ k : ℕ, 20 ≤ k →
      ∃ H : ℝ, (k : ℝ) ≤ H ∧ H ≤ (k : ℝ) + 1 ∧
        (∃ Z_H : Finset ℂ,
          (∀ z ∈ Set.Icc (-1 / 2 : ℝ) 3 ×ℂ Set.Icc (-H) H,
            LFun z = 0 ↔ z ∈ insert (0 : ℂ) Z_H) ∧
          (∀ ρ ∈ Z_H, Lambda ρ = 0 ∧ ρ.re = 1 / 2 ∧ |ρ.im| < H)) ∧
        (∀ σ ∈ Set.Icc (-1 / 2 : ℝ) 3,
          ‖logDeriv LFun ((σ : ℂ) + (H : ℂ) * I)‖ ≤ C_hor * (k : ℝ) * Real.log (4 * (k : ℝ) + 2) ∧
          ‖logDeriv LFun ((σ : ℂ) + ((-H : ℝ) : ℂ) * I)‖ ≤ C_hor * (k : ℝ) * Real.log (4 * (k : ℝ) + 2)) := by
  obtain ⟨CΛ, hCΛ_pos, hCΛ⟩ := Lambda_growth
  obtain ⟨C₁, hC₁, hint_cnt⟩ := zero_count_interval_bound
  have hΛ2_ne : Lambda 2 ≠ 0 := fun h => by
    have := Lambda_zero_re h; simp at this; norm_num at this
  have hΛ2_pos : 0 < ‖Lambda 2‖ := norm_pos_iff.mpr hΛ2_ne
  let K₁ : ℝ := Real.log (max 2 (CΛ / ‖Lambda 2‖)) + 8
  have hK₁_pos : 0 < K₁ := by
    have h1 : 0 ≤ Real.log (max 2 (CΛ / ‖Lambda 2‖)) :=
      Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
    linarith only [h1]
  let A_strip : ℝ := 14 + 8 * C₁
  have hA_nn : 0 ≤ A_strip := by dsimp [A_strip]; linarith only [hC₁]
  let C_hor : ℝ :=
    130200 * K₁ + K₁ / Real.log (12 / 11) + 2 * (A_strip + 1) ^ 2 + Real.log c23 + 16
  have hlog12_pos : 0 < Real.log (12 / 11 : ℝ) := Real.log_pos (by norm_num)
  have hC_hor_nn : 0 ≤ C_hor := by
    dsimp [C_hor]
    have h1 : 0 ≤ K₁ / Real.log (12 / 11) := div_nonneg hK₁_pos.le hlog12_pos.le
    have h2 : 0 ≤ Real.log c23 := Real.log_nonneg c23_gt_one.le
    nlinarith [sq_nonneg (A_strip + 1)]
  refine ⟨C_hor, hC_hor_nn, fun k hk20 => ?_⟩
  let R : ℝ := (k : ℝ)
  have hR20 : 20 ≤ R := by dsimp [R]; exact_mod_cast hk20
  have hR_pos : 0 < R := by linarith only [hR20]
  have hlog4_ge1 : 1 ≤ Real.log (4 * R + 2) := by
    have h4 : Real.exp 1 ≤ 4 * R + 2 := by linarith only [Real.exp_one_lt_d9, hR20]
    simpa using Real.log_le_log (Real.exp_pos 1) h4
  -- Apply `logDeriv_partial_fraction_disk` to `Lambda` on `closedBall 2 (4 * R)`.
  let B : ℝ := max 2 (CΛ / ‖Lambda 2‖) * Real.exp (8 * R * Real.log (4 * R + 2))
  have hB_ge2 : 2 ≤ B := by
    have h1 : (2 : ℝ) ≤ max 2 (CΛ / ‖Lambda 2‖) := le_max_left _ _
    have h2 : 1 ≤ Real.exp (8 * R * Real.log (4 * R + 2)) := by
      rw [Real.one_le_exp_iff]; exact mul_nonneg (by linarith only [hR20]) (by linarith only [hlog4_ge1])
    nlinarith only [h1, h2]
  have hlogB_le : Real.log B ≤ K₁ * R * Real.log (4 * R + 2) := by
    have h1 : 0 < max 2 (CΛ / ‖Lambda 2‖) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    rw [Real.log_mul h1.ne' (Real.exp_pos _).ne', Real.log_exp]
    dsimp [K₁]
    have hlog_m : 0 ≤ Real.log (max 2 (CΛ / ‖Lambda 2‖)) :=
      Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))
    have hRlog : 1 ≤ R * Real.log (4 * R + 2) := by nlinarith only [hR20, hlog4_ge1]
    nlinarith only [hlog_m, hRlog]
  have hfB : ∀ w ∈ Metric.closedBall (2 : ℂ) (24 / 25 * (4 * R)), ‖Lambda w‖ ≤ B * ‖Lambda 2‖ := by
    intro w hw
    have hdist : ‖w - 2‖ ≤ 24 / 25 * (4 * R) := by simpa [Complex.dist_eq] using Metric.mem_closedBall.mp hw
    have hw_norm : ‖w‖ ≤ 4 * R := by
      have h1 : ‖w‖ ≤ ‖w - 2‖ + ‖(2 : ℂ)‖ := by simpa [sub_add_cancel] using norm_add_le (w - 2) 2
      have h2 : ‖(2 : ℂ)‖ = 2 := by simp
      linarith only [hdist, h1, h2, hR20]
    have hlogw_nn : 0 ≤ Real.log (‖w‖ + 2) := Real.log_nonneg (by linarith only [norm_nonneg w])
    have hlogw_le : Real.log (‖w‖ + 2) ≤ Real.log (4 * R + 2) :=
      Real.log_le_log (by linarith only [norm_nonneg w]) (by linarith only [hw_norm])
    have hexp_le : 2 * ‖w‖ * Real.log (‖w‖ + 2) ≤ 8 * R * Real.log (4 * R + 2) :=
      mul_le_mul (by linarith only [hw_norm]) hlogw_le hlogw_nn (by linarith only [hR_pos])
    calc ‖Lambda w‖
        ≤ CΛ * Real.exp (2 * ‖w‖ * Real.log (‖w‖ + 2)) := hCΛ w
      _ ≤ CΛ * Real.exp (8 * R * Real.log (4 * R + 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) hCΛ_pos.le
      _ = (CΛ / ‖Lambda 2‖) * Real.exp (8 * R * Real.log (4 * R + 2)) * ‖Lambda 2‖ := by
          field_simp [hΛ2_pos.ne']
      _ ≤ max 2 (CΛ / ‖Lambda 2‖) * Real.exp (8 * R * Real.log (4 * R + 2)) * ‖Lambda 2‖ := by
          gcongr; exact le_max_right _ _
      _ = B * ‖Lambda 2‖ := rfl
  obtain ⟨Z, hZ_eq, hZ_sum, hZ_pf⟩ := GoldbachGrhLogDerivative.logDeriv_partial_fraction_disk
    (f := Lambda) (c := (2 : ℂ)) (R := 4 * R) (B := B) (by linarith only [hR_pos])
    (fun w _ => Lambda_differentiable.analyticAt w) hΛ2_ne hB_ge2 hfB
  have hZ_zero (ρ : ℂ) (hρ : ρ ∈ Z) : Lambda ρ = 0 := by
    have hmem : ρ ∈ (Z : Set ℂ) := Finset.mem_coe.mpr hρ
    rw [hZ_eq] at hmem; exact hmem.2
  -- Filter `Z_strip` of zeros with `R - 1 ≤ |ρ.im| ≤ R + 2`, whose total multiplicity is `O(log(4 R + 2))`!
  let Z_strip : Finset ℂ := Z.filter (fun ρ => R - 1 ≤ |ρ.im| ∧ |ρ.im| ≤ R + 2)
  have hZ_strip_sum : (∑ ρ ∈ Z_strip, (analyticOrderNatAt Lambda ρ : ℝ)) ≤
      A_strip * Real.log (4 * R + 2) := by
    let Zp := Z_strip.filter (fun ρ => 0 ≤ ρ.im)
    let Zn := Z_strip.filter (fun ρ => ¬ 0 ≤ ρ.im)
    have hsplit : (∑ ρ ∈ Z_strip, (analyticOrderNatAt Lambda ρ : ℝ)) =
        (∑ ρ ∈ Zp, (analyticOrderNatAt Lambda ρ : ℝ)) + (∑ ρ ∈ Zn, (analyticOrderNatAt Lambda ρ : ℝ)) := by
      simpa [Zp, Zn] using (Finset.sum_filter_add_sum_filter_not Z_strip (fun ρ : ℂ => 0 ≤ ρ.im)
        (fun ρ => (analyticOrderNatAt Lambda ρ : ℝ))).symm
    have hpos_bd : ∑ ρ ∈ Zp, (analyticOrderNatAt Lambda ρ : ℝ) ≤
        4 * ((5 / 3) * Real.log (|R - 2| + 4 + 3) + C₁) := by
      simpa using hint_cnt (R - 2) 4 Zp
        (fun ρ hρ => hZ_zero ρ (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1)
        fun ρ hρ => by
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
          have h2 := (Finset.mem_filter.mp hρ).2
          rw [abs_of_nonneg h2] at h1
          push_cast; exact ⟨by linarith only [h1.1], by linarith only [h1.2]⟩
    have hneg_bd : ∑ ρ ∈ Zn, (analyticOrderNatAt Lambda ρ : ℝ) ≤
        4 * ((5 / 3) * Real.log (|-(R + 3)| + 4 + 3) + C₁) := by
      simpa using hint_cnt (-(R + 3)) 4 Zn
        (fun ρ hρ => hZ_zero ρ (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1)
        fun ρ hρ => by
          have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).2
          have h2 : ρ.im < 0 := not_le.mp (Finset.mem_filter.mp hρ).2
          rw [abs_of_neg h2] at h1
          push_cast; exact ⟨by linarith only [h1.2], by linarith only [h1.1]⟩
    have hlog1 : Real.log (|R - 2| + 4 + 3) ≤ Real.log (4 * R + 2) := by
      apply Real.log_le_log (by positivity)
      rw [abs_of_nonneg (by linarith only [hR20])]; linarith only [hR20]
    have hlog2 : Real.log (|-(R + 3)| + 4 + 3) ≤ Real.log (4 * R + 2) := by
      apply Real.log_le_log (by positivity)
      rw [abs_neg, abs_of_nonneg (by linarith only [hR20])]; linarith only [hR20]
    rw [hsplit]
    dsimp [A_strip]
    nlinarith only [hpos_bd, hneg_bd, hlog1, hlog2, hlog4_ge1, hC₁]
  have hZ_strip_card : (Z_strip.card : ℝ) ≤ A_strip * Real.log (4 * R + 2) := by
    have h1 : (Z_strip.card : ℝ) ≤ ∑ ρ ∈ Z_strip, (analyticOrderNatAt Lambda ρ : ℝ) := by
      calc (Z_strip.card : ℝ) = ∑ _ρ ∈ Z_strip, (1 : ℝ) := by simp
        _ ≤ ∑ ρ ∈ Z_strip, (analyticOrderNatAt Lambda ρ : ℝ) :=
            Finset.sum_le_sum fun ρ hρ => by
              exact_mod_cast one_le_analyticOrderNatAt_Lambda (hZ_zero ρ (Finset.mem_filter.mp hρ).1)
    exact h1.trans hZ_strip_sum
  -- Choose good height `H ∈ [R, R + 1]` avoiding `Z_strip`!
  obtain ⟨H, hH_mem, hH_gap⟩ := Goldbach.exists_goodHeight Z_strip (fun ρ => |ρ.im|) R
  have hHR : R ≤ H := hH_mem.1
  have hHR1 : H ≤ R + 1 := hH_mem.2
  have hH_ge20 : 20 ≤ H := by linarith only [hR20, hHR]
  have hH_gap_all (ρ : ℂ) (hρ : ρ ∈ Z) :
      1 / (2 * (1 + (Z_strip.card : ℝ))) ≤ |H - abs ρ.im| := by
    by_cases hst : ρ ∈ Z_strip
    · exact hH_gap ρ hst
    · have hnot : ¬ (R - 1 ≤ |ρ.im| ∧ |ρ.im| ≤ R + 2) := fun h => hst (Finset.mem_filter.mpr ⟨hρ, h⟩)
      have hge1 : 1 ≤ |H - abs ρ.im| := by
        by_cases h1 : R - 1 ≤ |ρ.im|
        · have h2 : R + 2 < |ρ.im| := not_le.mp fun h => hnot ⟨h1, h⟩
          rw [abs_of_neg (by linarith only [hHR1, h2])]; linarith only [hHR1, h2]
        · push Not at h1
          rw [abs_of_nonneg (by linarith only [hHR, h1])]; linarith only [hHR, h1]
      have hle1 : 1 / (2 * (1 + (Z_strip.card : ℝ))) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) Z_strip.card]
      exact hle1.trans hge1
  have hH_ne (ρ : ℂ) (hρ : ρ ∈ Z) : |ρ.im| ≠ H := fun heq => by
    have h := hH_gap_all ρ hρ
    rw [heq, sub_self, abs_zero] at h
    have hpos : (0 : ℝ) < 1 / (2 * (1 + (Z_strip.card : ℝ))) := by positivity
    linarith only [h, hpos]
  have hrect_in_ball : ∀ w ∈ Set.Icc (-1 / 2 : ℝ) 3 ×ℂ Set.Icc (-H) H,
      w ∈ Metric.closedBall (2 : ℂ) (83 / 100 * (4 * R)) := by
    intro w hw
    obtain ⟨hwr, hwi⟩ := Complex.mem_reProdIm.mp hw
    rw [Metric.mem_closedBall, Complex.dist_eq]
    have hre : |(w - 2).re| ≤ 5 / 2 := by
      rw [Complex.sub_re]; norm_num; rw [abs_le]; constructor <;> linarith only [hwr.1, hwr.2]
    have him : |(w - 2).im| ≤ R + 1 := by
      rw [Complex.sub_im]; norm_num; rw [abs_le]; constructor <;> linarith only [hwi.1, hwi.2, hHR1]
    calc ‖w - 2‖ ≤ |(w - 2).re| + |(w - 2).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ 5 / 2 + (R + 1) := add_le_add hre him
      _ ≤ 83 / 100 * (4 * R) := by linarith only [hR20]
  have hball_sub : Metric.closedBall (2 : ℂ) (83 / 100 * (4 * R)) ⊆
      Metric.closedBall (2 : ℂ) (22 / 25 * (4 * R)) :=
    Metric.closedBall_subset_closedBall (by linarith only [hR_pos])
  -- 1. Zero classification on `Icc (-1/2) 3 ×ℂ Icc (-H) H`:
  let Z_H : Finset ℂ := Z.filter (fun ρ => |ρ.im| < H)
  have hzeros : (∀ z ∈ Set.Icc (-1 / 2 : ℝ) 3 ×ℂ Set.Icc (-H) H, LFun z = 0 ↔ z ∈ insert (0 : ℂ) Z_H) ∧
      (∀ ρ ∈ Z_H, Lambda ρ = 0 ∧ ρ.re = 1 / 2 ∧ |ρ.im| < H) := by
    refine ⟨fun z hz => ?_, fun ρ hρ => ?_⟩
    · constructor
      · intro hLz
        by_cases hz0 : z = 0
        · rw [hz0]; exact Finset.mem_insert_self _ _
        · refine Finset.mem_insert_of_mem ?_
          have hΛz : Lambda z = 0 :=
            (LFun_zero_iff (by linarith [(Complex.mem_reProdIm.mp hz).1.1]) hz0).mp hLz
          have hmemZ : z ∈ Z := by
            rw [← Finset.mem_coe, hZ_eq]; exact ⟨hball_sub (hrect_in_ball z hz), hΛz⟩
          have him_le : |z.im| ≤ H := abs_le.mpr (Complex.mem_reProdIm.mp hz).2
          exact Finset.mem_filter.mpr ⟨hmemZ, lt_of_le_of_ne him_le (hH_ne z hmemZ)⟩
      · intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hρ
        · exact LFun_zero_eq
        · have hΛ0 : Lambda z = 0 := hZ_zero z (Finset.mem_filter.mp hρ).1
          have hre : z.re = 1 / 2 := Lambda_zero_re hΛ0
          have hz0 : z ≠ 0 := fun h => by rw [h] at hre; simp at hre
          exact (LFun_zero_iff (by linarith [hre]) hz0).mpr hΛ0
    · have hΛ0 := hZ_zero ρ (Finset.mem_filter.mp hρ).1
      exact ⟨hΛ0, Lambda_zero_re hΛ0, (Finset.mem_filter.mp hρ).2⟩
  -- 2. Horizontal-line bound for `s = σ + y * I` with `σ ∈ [-1/2, 3]` and `y = ±H`!
  have hline_bd (y : ℝ) (hy : y = H ∨ y = -H) (σ : ℝ) (hσ : σ ∈ Set.Icc (-1 / 2 : ℝ) 3) :
      ‖logDeriv LFun ((σ : ℂ) + (y : ℂ) * I)‖ ≤ C_hor * R * Real.log (4 * R + 2) := by
    let s : ℂ := (σ : ℂ) + (y : ℂ) * I
    have hH_pos : 0 < H := by linarith only [hH_ge20]
    have hy_abs : |y| = H := by
      rcases hy with rfl | rfl
      · exact abs_of_pos hH_pos
      · rw [abs_neg]; exact abs_of_pos hH_pos
    have hs_in_rect : s ∈ Set.Icc (-1 / 2 : ℝ) 3 ×ℂ Set.Icc (-H) H := by
      rw [Complex.mem_reProdIm]
      exact ⟨by simpa [s] using hσ, by simp [s]; rcases hy with rfl | rfl <;> constructor <;> linarith only [hH_ge20]⟩
    have hsG : ∀ m : ℕ, s ≠ -(m : ℂ) := fun m hm => by
      have := congrArg Complex.im hm; simp [s] at this; rw [this, abs_zero] at hy_abs; linarith only [hH_ge20, hy_abs]
    have hΛne : Lambda s ≠ 0 := fun h0 => by
      have hmemZ : s ∈ Z := by rw [← Finset.mem_coe, hZ_eq]; exact ⟨hball_sub (hrect_in_ball s hs_in_rect), h0⟩
      exact hH_ne s hmemZ (by simp [s, hy_abs])
    have hs0 : s ≠ 0 := by simpa using hsG 0
    have hLne : LFun s ≠ 0 := fun h0 =>
      hΛne ((LFun_zero_iff (by simp [s]; linarith only [hσ.1]) hs0).mp h0)
    have hlog_eq := logDeriv_Lambda_eq hsG hLne
    have hL_split : logDeriv LFun s = logDeriv Lambda s + (Real.log c23 : ℂ) - Complex.digamma s := by
      linear_combination -hlog_eq
    -- Bound `‖logDeriv Lambda s‖` by splitting `Z` into `Z_strip` and `Z \ Z_strip`!
    have hpf := hZ_pf s (hrect_in_ball s hs_in_rect) hΛne
    have hrem_bd : ‖logDeriv Lambda s - ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) / (s - ρ)‖ ≤
        130200 * K₁ * Real.log (4 * R + 2) := by
      calc ‖logDeriv Lambda s - ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) / (s - ρ)‖
          ≤ 130200 / (4 * R) * Real.log B := hpf
        _ ≤ 130200 / (4 * R) * (K₁ * R * Real.log (4 * R + 2)) :=
            mul_le_mul_of_nonneg_left hlogB_le (by positivity)
        _ = (130200 / 4) * K₁ * Real.log (4 * R + 2) := by field_simp [hR_pos.ne']
        _ ≤ 130200 * K₁ * Real.log (4 * R + 2) := by
            have hnn : 0 ≤ K₁ * Real.log (4 * R + 2) := mul_nonneg hK₁_pos.le (by linarith only [hlog4_ge1])
            linarith only [hnn]
    have hsum_bd : ‖∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) / (s - ρ)‖ ≤
        (K₁ / Real.log (12 / 11) + 2 * (A_strip + 1) ^ 2) * R * Real.log (4 * R + 2) := by
      have htri : ‖∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) / (s - ρ)‖ ≤
          ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℝ) / ‖s - ρ‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
        rw [norm_div, Complex.norm_natCast]
      have hsplitZ : (∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℝ) / ‖s - ρ‖) =
          (∑ ρ ∈ Z_strip, (analyticOrderNatAt Lambda ρ : ℝ) / ‖s - ρ‖) +
          (∑ ρ ∈ Z.filter (fun ρ => ¬ (R - 1 ≤ |ρ.im| ∧ |ρ.im| ≤ R + 2)),
            (analyticOrderNatAt Lambda ρ : ℝ) / ‖s - ρ‖) := by
        simpa [Z_strip] using (Finset.sum_filter_add_sum_filter_not Z
          (fun ρ : ℂ => R - 1 ≤ |ρ.im| ∧ |ρ.im| ≤ R + 2)
          (fun ρ => (analyticOrderNatAt Lambda ρ : ℝ) / ‖s - ρ‖)).symm
      have hdist_ge (ρ : ℂ) : |H - abs ρ.im| ≤ ‖s - ρ‖ := by
        have h1 : |H - abs ρ.im| ≤ |y - ρ.im| := by
          rw [← hy_abs]
          exact abs_abs_sub_abs_le_abs_sub y ρ.im
        have h2 : |y - ρ.im| = |(s - ρ).im| := by simp [s]
        exact h1.trans (h2 ▸ Complex.abs_im_le_norm (s - ρ))
      have hnear_bd : (∑ ρ ∈ Z_strip, (analyticOrderNatAt Lambda ρ : ℝ) / ‖s - ρ‖) ≤
          2 * (A_strip + 1) ^ 2 * (Real.log (4 * R + 2)) ^ 2 := by
        have hgap_pos : (0 : ℝ) < 1 / (2 * (1 + (Z_strip.card : ℝ))) :=
          div_pos one_pos (mul_pos two_pos (by linarith only [Nat.cast_nonneg (α := ℝ) Z_strip.card]))
        have h1 : (∑ ρ ∈ Z_strip, (analyticOrderNatAt Lambda ρ : ℝ) / ‖s - ρ‖) ≤
            (∑ ρ ∈ Z_strip, (analyticOrderNatAt Lambda ρ : ℝ)) * (2 * (1 + (Z_strip.card : ℝ))) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun ρ hρ => ?_
          have hg := (hH_gap ρ hρ).trans (hdist_ge ρ)
          have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) (analyticOrderNatAt Lambda ρ)) hgap_pos hg
          rw [one_div, div_inv_eq_mul] at hdiv
          exact hdiv
        have hcard1 : 1 + (Z_strip.card : ℝ) ≤ (A_strip + 1) * Real.log (4 * R + 2) := by
          nlinarith only [hZ_strip_card, hlog4_ge1]
        have hsum1 : (∑ ρ ∈ Z_strip, (analyticOrderNatAt Lambda ρ : ℝ)) ≤ (A_strip + 1) * Real.log (4 * R + 2) := by
          nlinarith only [hZ_strip_sum, hlog4_ge1]
        have hnn_card : 0 ≤ 2 * (1 + (Z_strip.card : ℝ)) := by
          linarith only [Nat.cast_nonneg (α := ℝ) Z_strip.card]
        have hnn_rhs : 0 ≤ (A_strip + 1) * Real.log (4 * R + 2) :=
          mul_nonneg (by linarith only [hA_nn]) (by linarith only [hlog4_ge1])
        calc _ ≤ ((A_strip + 1) * Real.log (4 * R + 2)) * (2 * ((A_strip + 1) * Real.log (4 * R + 2))) :=
              h1.trans (mul_le_mul hsum1 (by linarith only [hcard1]) hnn_card hnn_rhs)
          _ = 2 * (A_strip + 1) ^ 2 * (Real.log (4 * R + 2)) ^ 2 := by ring
      have hlog_le_R : Real.log (4 * R + 2) ≤ R := by
        have hsq : Real.log (4 * R + 2) = 2 * Real.log (Real.sqrt (4 * R + 2)) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith only [hR20])]
        have hle1 : Real.log (Real.sqrt (4 * R + 2)) ≤ Real.sqrt (4 * R + 2) := by
          linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith only [hR20] : 0 < 4 * R + 2))]
        have hle2 : 2 * Real.sqrt (4 * R + 2) ≤ R := by
          have : (2 * Real.sqrt (4 * R + 2)) ^ 2 ≤ R ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by linarith only [hR20])]; nlinarith only [hR20]
          nlinarith [Real.sqrt_nonneg (4 * R + 2), hR_pos]
        linarith only [hsq, hle1, hle2]
      have hnear_bd' : (∑ ρ ∈ Z_strip, (analyticOrderNatAt Lambda ρ : ℝ) / ‖s - ρ‖) ≤
          2 * (A_strip + 1) ^ 2 * R * Real.log (4 * R + 2) := by
        have hnn : 0 ≤ 2 * (A_strip + 1) ^ 2 * Real.log (4 * R + 2) := by positivity
        nlinarith only [hnear_bd, hlog_le_R, hnn]
      have hfar_bd : (∑ ρ ∈ Z.filter (fun ρ => ¬ (R - 1 ≤ |ρ.im| ∧ |ρ.im| ≤ R + 2)),
            (analyticOrderNatAt Lambda ρ : ℝ) / ‖s - ρ‖) ≤
          (K₁ / Real.log (12 / 11)) * R * Real.log (4 * R + 2) := by
        have h1 : (∑ ρ ∈ Z.filter (fun ρ => ¬ (R - 1 ≤ |ρ.im| ∧ |ρ.im| ≤ R + 2)),
              (analyticOrderNatAt Lambda ρ : ℝ) / ‖s - ρ‖) ≤
            ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℝ) := by
          have h1a : (∑ ρ ∈ Z.filter (fun ρ => ¬ (R - 1 ≤ |ρ.im| ∧ |ρ.im| ≤ R + 2)),
                (analyticOrderNatAt Lambda ρ : ℝ) / ‖s - ρ‖) ≤
              ∑ ρ ∈ Z.filter (fun ρ => ¬ (R - 1 ≤ |ρ.im| ∧ |ρ.im| ≤ R + 2)),
                (analyticOrderNatAt Lambda ρ : ℝ) := by
            refine Finset.sum_le_sum fun ρ hρ => ?_
            have hnot := (Finset.mem_filter.mp hρ).2
            have hge1 : 1 ≤ |H - abs ρ.im| := by
              by_cases h1 : R - 1 ≤ |ρ.im|
              · have h2 : R + 2 < |ρ.im| := not_le.mp fun h => hnot ⟨h1, h⟩
                rw [abs_of_neg (by linarith only [hHR1, h2])]; linarith only [hHR1, h2]
              · push Not at h1
                rw [abs_of_nonneg (by linarith only [hHR, h1])]; linarith only [hHR, h1]
            have hden1 : 1 ≤ ‖s - ρ‖ := hge1.trans (hdist_ge ρ)
            exact div_le_self (Nat.cast_nonneg _) hden1
          exact h1a.trans (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _))
        calc _ ≤ Real.log B / Real.log (12 / 11) := h1.trans hZ_sum
          _ ≤ (K₁ * R * Real.log (4 * R + 2)) / Real.log (12 / 11) :=
              div_le_div_of_nonneg_right hlogB_le hlog12_pos.le
          _ = (K₁ / Real.log (12 / 11)) * R * Real.log (4 * R + 2) := by ring
      linarith only [htri, hsplitZ, hnear_bd', hfar_bd]
    have hΛ_bd : ‖logDeriv Lambda s‖ ≤
        (130200 * K₁ + K₁ / Real.log (12 / 11) + 2 * (A_strip + 1) ^ 2) * R * Real.log (4 * R + 2) := by
      have hsplit_Λ : logDeriv Lambda s =
          (logDeriv Lambda s - ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) / (s - ρ)) +
          ∑ ρ ∈ Z, (analyticOrderNatAt Lambda ρ : ℂ) / (s - ρ) := by ring
      rw [hsplit_Λ]
      have h1 : 130200 * K₁ * Real.log (4 * R + 2) ≤ 130200 * K₁ * R * Real.log (4 * R + 2) := by
        have hnn : 0 ≤ 130200 * K₁ * Real.log (4 * R + 2) := by positivity
        nlinarith only [hR20, hnn]
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ 130200 * K₁ * Real.log (4 * R + 2) +
            (K₁ / Real.log (12 / 11) + 2 * (A_strip + 1) ^ 2) * R * Real.log (4 * R + 2) := by
            exact add_le_add hrem_bd hsum_bd
        _ ≤ _ := by linarith only [h1]
    have hdig : ‖Complex.digamma s‖ ≤ Real.log (4 * R + 2) + 12 := by
      have h1 := digamma_strip_norm_le hσ.1 hσ.2 (by linarith only [hH_ge20, hy_abs])
      have h2 : Real.log (|y| + 2) ≤ Real.log (4 * R + 2) :=
        Real.log_le_log (by linarith only [hH_ge20, hy_abs]) (by linarith only [hHR1, hR20, hy_abs])
      exact h1.trans (by linarith only [h2])
    have hc_norm : ‖(Real.log c23 : ℂ)‖ = Real.log c23 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg c23_gt_one.le)]
    have hRlog : 1 ≤ R * Real.log (4 * R + 2) := by nlinarith only [hR20, hlog4_ge1]
    rw [hL_split]
    calc ‖logDeriv Lambda s + (Real.log c23 : ℂ) - Complex.digamma s‖
        ≤ ‖logDeriv Lambda s + (Real.log c23 : ℂ)‖ + ‖Complex.digamma s‖ := norm_sub_le _ _
      _ ≤ ‖logDeriv Lambda s‖ + ‖(Real.log c23 : ℂ)‖ + ‖Complex.digamma s‖ := by
          linarith [norm_add_le (logDeriv Lambda s) (Real.log c23 : ℂ)]
      _ ≤ (130200 * K₁ + K₁ / Real.log (12 / 11) + 2 * (A_strip + 1) ^ 2) * R * Real.log (4 * R + 2) +
            Real.log c23 + (Real.log (4 * R + 2) + 12) := by
          rw [hc_norm]; linarith only [hΛ_bd, hdig]
      _ ≤ C_hor * R * Real.log (4 * R + 2) := by
          dsimp [C_hor]
          have hlogc_nn : 0 ≤ Real.log c23 := Real.log_nonneg c23_gt_one.le
          nlinarith only [hR20, hlog4_ge1, hRlog, hlogc_nn]
  exact ⟨H, hHR, hHR1, ⟨Z_H, hzeros⟩, fun σ hσ => ⟨hline_bd H (Or.inl rfl) σ hσ, hline_bd (-H) (Or.inr rfl) σ hσ⟩⟩


end TraceLogTail
