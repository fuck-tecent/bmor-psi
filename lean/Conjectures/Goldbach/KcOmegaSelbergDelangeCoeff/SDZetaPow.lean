import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

/-!
# Analytic Logarithm and Complex Powers of `riemannZeta` on `Re s > 1/2` (under RH)

Using `Main` (`LFunction_eq_zero_re`) and `Conjectures.Goldbach.GrhProgressionError`
(`Goldbach.norm_logDeriv_regularizedL_le`), constructs `logRegZeta s` holomorphic on `{Re s > 1/2}`
satisfying:
- `exp (logRegZeta s) = regZeta s = (s - 1) * riemannZeta s`, `logRegZeta 1 = 0`,
- `logRegZeta s - Complex.log (s - 1) = ∑' p : ℕ, if p.Prime then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0`
  for `1 < s.re`,
- `‖logRegZeta (σ + i t)‖ ≤ C * Real.log (4 + 2 * |t|)` for `3/4 ≤ σ ≤ 2`,
- `‖logRegZeta s‖ ≤ C * ‖s - 1‖` for `‖s - 1‖ ≤ 1/4`.
-/

namespace KcOmegaSD

open Complex Real Filter MeasureTheory Set Topology
open scoped BigOperators Interval

noncomputable section

/-- GRH hypothesis packaged in the exact shape expected by `GrhProgressionError`. -/
lemma grh_from_main : Goldbach.GRH := fun q _ χ s hpos hlt hzero =>
  LFunction_eq_zero_re q χ s hpos hlt hzero

/-- The entire regularized zeta function `regZeta s = (s - 1) * riemannZeta s` (`regZeta 1 = 1`). -/
def regZeta (s : ℂ) : ℂ := Goldbach.regularizedL (1 : DirichletCharacter ℂ 1) s

lemma regZeta_eq_triv (s : ℂ) : regZeta s = DirichletCharacter.LFunctionTrivChar₁ 1 s := by
  simp [regZeta, Goldbach.regularizedL]

lemma regZeta_apply_one : regZeta 1 = 1 := by
  rw [regZeta_eq_triv, DirichletCharacter.LFunctionTrivChar₁]
  simp

lemma regZeta_of_ne_one {s : ℂ} (hs : s ≠ 1) : regZeta s = (s - 1) * riemannZeta s := by
  rw [regZeta_eq_triv, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
  change (s - 1) * DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = (s - 1) * riemannZeta s
  rw [DirichletCharacter.LFunction_modOne_eq]

lemma analytic_regZeta : AnalyticOnNhd ℂ regZeta Set.univ :=
  Goldbach.analytic_regularizedL (1 : DirichletCharacter ℂ 1)

lemma differentiable_regZeta : Differentiable ℂ regZeta := fun s =>
  (analytic_regZeta s (Set.mem_univ s)).differentiableAt

lemma regZeta_ne_zero {s : ℂ} (hs : 1 / 2 < s.re) : regZeta s ≠ 0 := by
  intro hzero
  have hre := Goldbach.regularizedL_zero_line (1 : DirichletCharacter ℂ 1) grh_from_main
    (by linarith) hzero
  linarith

lemma differentiableOn_logDeriv_regZeta :
    DifferentiableOn ℂ (logDeriv regZeta) {s : ℂ | 1 / 2 < s.re} := by
  intro s hs
  have hd : DifferentiableAt ℂ regZeta s := differentiable_regZeta s
  have hdd : DifferentiableAt ℂ (deriv regZeta) s :=
    (analytic_regZeta s (Set.mem_univ s)).deriv.differentiableAt
  exact (hdd.div hd (regZeta_ne_zero hs)).differentiableWithinAt

lemma differentiableAt_logDeriv_regZeta {s : ℂ} (hs : 1 / 2 < s.re) :
    DifferentiableAt ℂ (logDeriv regZeta) s :=
  (differentiableOn_logDeriv_regZeta s hs).differentiableAt
    (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hs)

lemma continuousOn_logDeriv_regZeta :
    ContinuousOn (logDeriv regZeta) {s : ℂ | 1 / 2 < s.re} :=
  differentiableOn_logDeriv_regZeta.continuousOn

/-- Straight-line antiderivative of `logDeriv regZeta` anchored at `s = 1`. -/
def logRegZeta (s : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, (s - 1) * logDeriv regZeta (1 + (t : ℂ) * (s - 1))

lemma logRegZeta_one : logRegZeta 1 = 0 := by
  simp [logRegZeta]

/-- Chain rule for `f : ℂ → ℂ` composed with `h : ℝ → ℂ`. -/
lemma hasDerivAt_comp_real {f : ℂ → ℂ} {h : ℝ → ℂ} {f' h' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (h t)) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun u : ℝ => f (h u)) (f' * h') t := by
  have h1 : HasDerivAt (f ∘ h) ((ContinuousLinearMap.toSpanSingleton ℂ f') h') t :=
    (hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hh
  simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
    mul_comm] using h1

/-- For `1/2 < s.re`, the closed segment from `1` to `s` lies inside `{w | 1/2 < w.re}`. -/
private lemma seg_re_gt_half {s : ℂ} (hs : 1 / 2 < s.re) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 / 2 < (1 + (t : ℂ) * (s - 1)).re := by
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, sub_re, zero_mul, sub_zero]
  by_cases ht : t = 0
  · subst ht; norm_num
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    nlinarith

private lemma hasDerivAt_logRegZeta_integrand {s : ℂ} (hs : 1 / 2 < s.re) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasDerivAt (fun z : ℂ => (z - 1) * logDeriv regZeta (1 + (t : ℂ) * (z - 1)))
      (logDeriv regZeta (1 + (t : ℂ) * (s - 1)) +
        (s - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1))) s := by
  have hw : 1 / 2 < (1 + (t : ℂ) * (s - 1)).re := seg_re_gt_half hs ht0 ht1
  have hsub : HasDerivAt (fun z : ℂ => z - 1) 1 s := (hasDerivAt_id s).sub_const 1
  have hlin : HasDerivAt (fun z : ℂ => 1 + (t : ℂ) * (z - 1)) (t : ℂ) s := by
    simpa only [mul_one] using (hsub.const_mul (t : ℂ)).const_add (1 : ℂ)
  have hcomp : HasDerivAt (fun z : ℂ => logDeriv regZeta (1 + (t : ℂ) * (z - 1)))
      (deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1)) * (t : ℂ)) s := by
    have h1 := HasDerivAt.comp (h := fun z : ℂ => 1 + (t : ℂ) * (z - 1)) s
      (differentiableAt_logDeriv_regZeta hw).hasDerivAt hlin
    simpa only [Function.comp_def] using h1
  convert hsub.mul hcomp using 1
  ring

private lemma continuousOn_deriv_logDeriv_regZeta :
    ContinuousOn (deriv (logDeriv regZeta)) {w : ℂ | 1 / 2 < w.re} := by
  intro w hw
  have ha : AnalyticAt ℂ (logDeriv regZeta) w :=
    differentiableOn_logDeriv_regZeta.analyticAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw)
  exact ha.deriv.continuousAt.continuousWithinAt

private lemma integral_logRegZeta_deriv_eq {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) :
    (∫ t in (0 : ℝ)..1,
      (logDeriv regZeta (1 + (t : ℂ) * (s₀ - 1)) +
        (s₀ - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s₀ - 1)))) =
      logDeriv regZeta s₀ := by
  have hmap : Set.MapsTo (fun t : ℝ => 1 + (t : ℂ) * (s₀ - 1)) (Set.Icc 0 1) {w : ℂ | 1 / 2 < w.re} :=
    fun t ht => seg_re_gt_half hs₀ ht.1 ht.2
  have hlin_cont : ContinuousOn (fun t : ℝ => 1 + (t : ℂ) * (s₀ - 1)) (Set.Icc 0 1) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hF'_cont : ContinuousOn
      (fun t : ℝ => logDeriv regZeta (1 + (t : ℂ) * (s₀ - 1)) +
        (s₀ - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s₀ - 1)))
      (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact (continuousOn_logDeriv_regZeta.comp hlin_cont hmap).add
      ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
        (continuousOn_deriv_logDeriv_regZeta.comp hlin_cont hmap))
  have hderiv_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => (u : ℂ) * logDeriv regZeta (1 + (u : ℂ) * (s₀ - 1)))
        (logDeriv regZeta (1 + (t : ℂ) * (s₀ - 1)) +
          (s₀ - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s₀ - 1))) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hw : 1 / 2 < (1 + (t : ℂ) * (s₀ - 1)).re := seg_re_gt_half hs₀ ht.1 ht.2
    have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ => 1 + (u : ℂ) * (s₀ - 1)) (s₀ - 1) t := by
      simpa only [one_mul] using (hof.mul_const (s₀ - 1)).const_add (1 : ℂ)
    have hg_comp : HasDerivAt (fun u : ℝ => logDeriv regZeta (1 + (u : ℂ) * (s₀ - 1)))
        (deriv (logDeriv regZeta) (1 + (t : ℂ) * (s₀ - 1)) * (s₀ - 1)) t :=
      hasDerivAt_comp_real (differentiableAt_logDeriv_regZeta hw).hasDerivAt hlin
    convert hof.mul hg_comp using 1
    ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hF'_cont.intervalIntegrable
  simpa using heq

/-- `logRegZeta` is a holomorphic antiderivative of `logDeriv regZeta` on `{Re s > 1/2}`. -/
theorem hasDerivAt_logRegZeta {s₀ : ℂ} (hs₀ : 1 / 2 < s₀.re) :
    HasDerivAt logRegZeta (logDeriv regZeta s₀) s₀ := by
  let δ : ℝ := (s₀.re - 1 / 2) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hre_ball : ∀ s ∈ Metric.closedBall s₀ δ, 1 / 2 + δ ≤ s.re := by
    intro s hs
    have h1 : |s.re - s₀.re| ≤ δ := by
      calc |s.re - s₀.re| = |(s - s₀).re| := by simp
        _ ≤ ‖s - s₀‖ := Complex.abs_re_le_norm _
        _ ≤ δ := mem_closedBall_iff_norm.mp hs
    dsimp only [δ] at h1 ⊢
    linarith [(abs_le.mp h1).1]
  let F : ℂ → ℝ → ℂ := fun s t => (s - 1) * logDeriv regZeta (1 + (t : ℂ) * (s - 1))
  let F' : ℂ → ℝ → ℂ := fun s t =>
    logDeriv regZeta (1 + (t : ℂ) * (s - 1)) +
      (s - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1))
  let K : Set ℂ := (fun p : ℂ × ℝ => 1 + (p.2 : ℂ) * (p.1 - 1)) ''
      (Metric.closedBall s₀ δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_cpt : IsCompact K :=
    ((isCompact_closedBall s₀ δ).prod isCompact_Icc).image
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul
        (continuous_fst.sub continuous_const)))
  have hK_sub : K ⊆ {w : ℂ | 1 / 2 < w.re} := by
    rintro w ⟨⟨s, t⟩, ⟨hs, ht0, ht1⟩, rfl⟩
    have hsre : 1 / 2 < s.re := by linarith [hre_ball s hs]
    exact seg_re_gt_half hsre ht0 ht1
  obtain ⟨M1, hM1⟩ := hK_cpt.exists_bound_of_continuousOn (continuousOn_logDeriv_regZeta.mono hK_sub)
  obtain ⟨M2, hM2⟩ := hK_cpt.exists_bound_of_continuousOn (continuousOn_deriv_logDeriv_regZeta.mono hK_sub)
  let B : ℝ := max M1 0 + (‖s₀ - 1‖ + δ) * max M2 0
  have hF_deriv : ∀ s ∈ Metric.ball s₀ δ, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun z => F z t) (F' s t) s := by
    intro s hs t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hsre : 1 / 2 < s.re := by linarith [hre_ball s (Metric.ball_subset_closedBall hs)]
    exact hasDerivAt_logRegZeta_integrand hsre ht.1 ht.2
  have hF'_bound : ∀ s ∈ Metric.ball s₀ δ, ∀ t ∈ Set.uIcc (0 : ℝ) 1, ‖F' s t‖ ≤ B := by
    intro s hs t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hwK : 1 + (t : ℂ) * (s - 1) ∈ K := ⟨⟨s, t⟩, ⟨Metric.ball_subset_closedBall hs, ht⟩, rfl⟩
    have hg1 : ‖logDeriv regZeta (1 + (t : ℂ) * (s - 1))‖ ≤ max M1 0 :=
      (hM1 _ hwK).trans (le_max_left _ _)
    have hg2 : ‖deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1))‖ ≤ max M2 0 :=
      (hM2 _ hwK).trans (le_max_left _ _)
    have hs1 : ‖s - 1‖ ≤ ‖s₀ - 1‖ + δ := by
      have h1 : ‖s - s₀‖ ≤ δ := (mem_ball_iff_norm.mp hs).le
      calc ‖s - 1‖ = ‖(s - s₀) + (s₀ - 1)‖ := by ring_nf
        _ ≤ ‖s - s₀‖ + ‖s₀ - 1‖ := norm_add_le _ _
        _ ≤ ‖s₀ - 1‖ + δ := by linarith
    have ht_norm : ‖(t : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
    calc ‖F' s t‖
        ≤ ‖logDeriv regZeta (1 + (t : ℂ) * (s - 1))‖ +
            ‖(s - 1) * (t : ℂ) * deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1))‖ :=
          norm_add_le _ _
      _ = ‖logDeriv regZeta (1 + (t : ℂ) * (s - 1))‖ +
            ‖s - 1‖ * ‖(t : ℂ)‖ * ‖deriv (logDeriv regZeta) (1 + (t : ℂ) * (s - 1))‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ max M1 0 + ((‖s₀ - 1‖ + δ) * 1) * max M2 0 := by gcongr
      _ = B := by dsimp only [B]; ring
  have hF_cont : ∀ s ∈ Metric.ball s₀ δ, ContinuousOn (fun t : ℝ => F s t) (Set.uIcc 0 1) := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one]
    have hsre : 1 / 2 < s.re := by linarith [hre_ball s (Metric.ball_subset_closedBall hs)]
    refine continuousOn_const.mul
      (continuousOn_logDeriv_regZeta.comp ?_ (fun t ht => seg_re_gt_half hsre ht.1 ht.2))
    exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
  have hF'_cont : ContinuousOn (fun t : ℝ => F' s₀ t) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    have hmap : Set.MapsTo (fun t : ℝ => 1 + (t : ℂ) * (s₀ - 1)) (Set.Icc 0 1) {w : ℂ | 1 / 2 < w.re} :=
      fun t ht => seg_re_gt_half hs₀ ht.1 ht.2
    have hlin : ContinuousOn (fun t : ℝ => 1 + (t : ℂ) * (s₀ - 1)) (Set.Icc 0 1) :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
    exact (continuousOn_logDeriv_regZeta.comp hlin hmap).add
      ((continuousOn_const.mul Complex.continuous_ofReal.continuousOn).mul
        (continuousOn_deriv_logDeriv_regZeta.comp hlin hmap))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hδ)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds s₀ hδ) fun s hs =>
      ((hF_cont s hs).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hF_cont s₀ (Metric.mem_ball_self hδ)).intervalIntegrable)
    ((hF'_cont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht s hs => hF'_bound s hs t (Set.uIoc_subset_uIcc ht))
    (intervalIntegrable_const (μ := volume))
    (Filter.Eventually.of_forall fun t ht s hs => hF_deriv s hs t (Set.uIoc_subset_uIcc ht))
  rw [integral_logRegZeta_deriv_eq hs₀] at hmain
  exact hmain.2

lemma differentiableOn_logRegZeta :
    DifferentiableOn ℂ logRegZeta {s : ℂ | 1 / 2 < s.re} := fun _s hs =>
  (hasDerivAt_logRegZeta hs).differentiableAt.differentiableWithinAt

/-- `exp (logRegZeta s) = regZeta s` everywhere on `{Re s > 1/2}`. -/
theorem exp_logRegZeta_eq_regZeta {s : ℂ} (hs : 1 / 2 < s.re) :
    Complex.exp (logRegZeta s) = regZeta s := by
  let q : ℝ → ℂ := fun t =>
    Complex.exp (logRegZeta (1 + (t : ℂ) * (s - 1))) / regZeta (1 + (t : ℂ) * (s - 1))
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt q 0 t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    set w : ℂ := 1 + (t : ℂ) * (s - 1)
    have hw : 1 / 2 < w.re := seg_re_gt_half hs ht.1 ht.2
    have hne : regZeta w ≠ 0 := regZeta_ne_zero hw
    have hof : HasDerivAt (fun u : ℝ => (u : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hlin : HasDerivAt (fun u : ℝ => 1 + (u : ℂ) * (s - 1)) (s - 1) t := by
      simpa only [one_mul] using (hof.mul_const (s - 1)).const_add (1 : ℂ)
    have hlog : HasDerivAt (fun u : ℝ => logRegZeta (1 + (u : ℂ) * (s - 1)))
        (logDeriv regZeta w * (s - 1)) t :=
      hasDerivAt_comp_real (hasDerivAt_logRegZeta hw) hlin
    have hexp : HasDerivAt (fun u : ℝ => Complex.exp (logRegZeta (1 + (u : ℂ) * (s - 1))))
        (Complex.exp (logRegZeta w) * (logDeriv regZeta w * (s - 1))) t :=
      hlog.cexp
    have hreg : HasDerivAt (fun u : ℝ => regZeta (1 + (u : ℂ) * (s - 1)))
        (deriv regZeta w * (s - 1)) t :=
      hasDerivAt_comp_real (differentiable_regZeta w).hasDerivAt hlin
    have hdiv := hexp.div hreg hne
    have hzero :
        (Complex.exp (logRegZeta w) * (logDeriv regZeta w * (s - 1)) * regZeta w -
          Complex.exp (logRegZeta w) * (deriv regZeta w * (s - 1))) / (regZeta w) ^ 2 = 0 := by
      simp only [logDeriv, Pi.div_apply]
      field_simp [hne]
      ring
    rw [hzero] at hdiv
    exact hdiv
  have hconst : q 1 = q 0 := by
    have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at h0
    exact sub_eq_zero.mp h0.symm
  have hq0 : q 0 = 1 := by simp [q, logRegZeta_one, regZeta_apply_one]
  have hq1 : q 1 = Complex.exp (logRegZeta s) / regZeta s := by simp [q]
  rw [hq1, hq0] at hconst
  exact (div_eq_one_iff_eq (regZeta_ne_zero hs)).mp hconst

/-- Prime-logarithm Dirichlet series `-∑'_{p prime} log(1 - p^{-s})` on `Re s > 1`. -/
def primeLogSum (s : ℂ) : ℂ :=
  ∑' p : ℕ, if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0

lemma norm_log_one_sub_le {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖Complex.log (1 - z)‖ ≤ 2 * ‖z‖ := by
  have h1 : ‖-z‖ ≤ 1 / 2 := by simpa using hz
  have h := Complex.norm_log_one_add_le (z := -z) (by linarith)
  rw [show (1 : ℂ) + -z = 1 - z by ring, norm_neg] at h
  have hinv : (1 - ‖z‖)⁻¹ ≤ 2 := by
    have hden : (1 / 2 : ℝ) ≤ 1 - ‖z‖ := by linarith
    exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
  have hsq : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 ≤ ‖z‖ := by
    have hnn : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    have h2 : ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ ≤ ‖z‖ ^ 2 * 2 := mul_le_mul_of_nonneg_left hinv hnn
    nlinarith [norm_nonneg z]
  linarith

lemma summable_primeLogSum {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : ℕ => if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0) := by
  have hsum : Summable (fun p : ℕ => (2 : ℝ) * (p : ℝ) ^ (-s.re)) :=
    (Real.summable_nat_rpow_inv.mpr hs).congr (fun p => by rw [Real.rpow_neg (Nat.cast_nonneg p), inv_eq_one_div])
      |>.mul_left 2
  refine Summable.of_norm_bounded_eventually_nat hsum ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with p hp
  split_ifs with hpr
  · rw [norm_neg]
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
    have hle : (p : ℝ) ^ (-s.re) ≤ 1 / 2 := by
      calc (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (by linarith)
        _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    rw [← hnorm]
    exact norm_log_one_sub_le (by rwa [hnorm])
  · rw [norm_zero]; positivity

lemma norm_primeLogSum_le_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖primeLogSum s‖ ≤ 4 := by
  have hs1 : 1 < s.re := by linarith
  have hbound : ∀ p : ℕ, ‖if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0‖ ≤
      if 2 ≤ p then (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0 := by
    intro p
    split_ifs with hpr hp2 hp2
    · rw [norm_neg]
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hnorm : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
      have hle2 : (p : ℝ) ^ (-s.re) ≤ (p : ℝ) ^ (-(2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have hle12 : (p : ℝ) ^ (-(2 : ℝ)) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by linarith), Real.rpow_two]
        have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
        exact (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
      have h1 := norm_log_one_sub_le (hnorm.symm ▸ (hle2.trans hle12))
      rw [hnorm] at h1
      have hsq : (p : ℝ) ^ (-(2 : ℝ)) = 1 / ((p : ℝ) ^ 2) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_two, inv_eq_one_div]
      have htel : 1 / ((p : ℝ) ^ 2) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) :=
        one_div_le_one_div_of_le (by nlinarith) (by nlinarith)
      calc ‖Complex.log (1 - (p : ℂ) ^ (-s))‖ ≤ 2 * (p : ℝ) ^ (-s.re) := h1
        _ ≤ 2 * (1 / ((p : ℝ) ^ 2)) := by linarith [hsq]
        _ ≤ 2 * (1 / ((p : ℝ) * ((p : ℝ) - 1))) := by linarith
        _ = 2 / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
    · exfalso; exact hp2 hpr.two_le
    · rw [norm_zero]
      have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      exact div_nonneg (by norm_num) (by nlinarith)
    · rw [norm_zero]
  have htel_sum : HasSum (fun p : ℕ => if 2 ≤ p then (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) 2 := by
    have hpart : ∀ N : ℕ, 2 ≤ N →
        ∑ p ∈ Finset.range N, (if 2 ≤ p then (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) =
          2 - 2 / ((N : ℝ) - 1) := by
      intro N hN
      induction N, hN using Nat.le_induction with
      | base =>
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        norm_num
      | succ k hk ih =>
        rw [Finset.sum_range_succ, ih, ite_eq_left hk]
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast
        field_simp [show (k : ℝ) ≠ 0 by linarith, show (k : ℝ) - 1 ≠ 0 by linarith]
        ring
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun p => by
      split_ifs with hp2
      · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
        exact div_nonneg (by norm_num) (by nlinarith)
      · exact le_rfl)]
    have hlim : Tendsto (fun N : ℕ => (2 : ℝ) - 2 / ((N : ℝ) - 1)) atTop (nhds (2 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h1 : Tendsto (fun N : ℕ => (N : ℝ) - 1) atTop atTop :=
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop).congr (fun _ => by ring)
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop h1
    rw [sub_zero] at hlim
    exact hlim.congr' (by filter_upwards [Filter.eventually_ge_atTop 2] with N hN; exact (hpart N hN).symm)
  calc ‖primeLogSum s‖
      ≤ ∑' p : ℕ, ‖if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0‖ :=
        norm_tsum_le_tsum_norm (summable_primeLogSum hs1).norm
    _ ≤ ∑' p : ℕ, (if 2 ≤ p then (2 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) else 0) :=
        Summable.tsum_le_tsum hbound (summable_primeLogSum hs1).norm htel_sum.summable
    _ = 2 := htel_sum.tsum_eq
    _ ≤ 4 := by norm_num

/-- On `Re s > 1`, `exp (primeLogSum s) = riemannZeta s`. -/
theorem exp_primeLogSum_eq_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (primeLogSum s) = riemannZeta s := by
  have hsum := summable_primeLogSum hs
  have hprod_nat : HasProd (fun p : ℕ => Complex.exp (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0))
      (Complex.exp (primeLogSum s)) := hsum.hasSum.cexp
  have hsimp : (fun p : ℕ => Complex.exp (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0)) =
      fun p : ℕ => if Nat.Prime p then (1 - (p : ℂ) ^ (-s))⁻¹ else 1 := by
    ext p
    split_ifs with hp
    · rw [Complex.exp_neg]
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
      have hne : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
        intro h0
        have h1 : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
        have h2 : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [h1, norm_one]
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re] at h2
        have hlt : (p : ℝ) ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
        linarith
      rw [Complex.exp_log hne]
    · exact Complex.exp_zero
  rw [hsimp] at hprod_nat
  have heuler : HasProd (fun p : Nat.Primes => (1 - ((p : ℕ) : ℂ) ^ (-s))⁻¹) (riemannZeta s) :=
    riemannZeta_eulerProduct_hasProd hs
  -- Match subtype `Nat.Primes` product to `ℕ` product supported on primes
  have hprod_eq : HasProd (fun p : ℕ => if Nat.Prime p then (1 - (p : ℂ) ^ (-s))⁻¹ else 1) (riemannZeta s) := by
    rw [← hasProd_subtype_iff_of_mulSupport_subset (s := {p : ℕ | Nat.Prime p})]
    · exact heuler.congr (fun t => Finset.prod_congr rfl fun b _ => by
        have hbp : Nat.Prime (b : ℕ) := b.prop
        simp [hbp])
    · intro p hp
      simp only [Function.mem_mulSupport, ne_eq, Set.mem_ofPred_eq] at hp ⊢
      by_contra hnp
      exact hp (ite_eq_right hnp)
  exact hprod_nat.unique hprod_eq

/-- For `Re s > 1`, `logRegZeta s = Complex.log (s - 1) + primeLogSum s`. -/
theorem logRegZeta_eq_log_add_primeLogSum {s : ℂ} (hs : 1 < s.re) :
    logRegZeta s = Complex.log (s - 1) + primeLogSum s := by
  -- First prove for real `σ > 1` by continuity of `(logRegZeta σ - log (σ - 1) - primeLogSum σ) / (2πi) ∈ ℤ`
  -- and checking the limit as `σ → +∞` is `0`! Wait: even simpler, on the connected open set `{1 < w.re}`,
  -- the function `h w := logRegZeta w - Complex.log (w - 1) - primeLogSum w` is continuous with `exp (h w) = 1`!
  have hexp_one : ∀ w : ℂ, 1 < w.re →
      Complex.exp (logRegZeta w - Complex.log (w - 1) - primeLogSum w) = 1 := by
    intro w hw
    have hw_ne : w ≠ 1 := by intro h; rw [h] at hw; norm_num at hw
    have hsub_ne : w - 1 ≠ 0 := sub_ne_zero.mpr hw_ne
    have hreg := exp_logRegZeta_eq_regZeta (by linarith : 1 / 2 < w.re)
    have hpr := exp_primeLogSum_eq_riemannZeta hw
    have hz_ne : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hw
    rw [Complex.exp_sub, Complex.exp_sub, hreg, hpr, Complex.exp_log hsub_ne, regZeta_of_ne_one hw_ne]
    field_simp [hsub_ne, hz_ne]
  have hcont_prime : ContinuousOn primeLogSum {w : ℂ | 1 < w.re} := by
    intro w hw
    let σ₀ : ℝ := (1 + w.re) / 2
    have hσ₀ : 1 < σ₀ := by dsimp only [σ₀]; linarith [Set.mem_ofPred.mp hw]
    have hopen : IsOpen {z : ℂ | σ₀ < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : {z : ℂ | σ₀ < z.re} ∈ 𝓝 w := hopen.mem_nhds (by
      change σ₀ < w.re; dsimp only [σ₀]; linarith [Set.mem_ofPred.mp hw])
    -- Uniform Weierstrass M-test on `{z | σ₀ < z.re}`
    have hM_sum : Summable (fun p : ℕ => if 2 ≤ p then (2 : ℝ) * (p : ℝ) ^ (-σ₀) else 0) := by
      have h1 : Summable (fun p : ℕ => (2 : ℝ) * (p : ℝ) ^ (-σ₀)) :=
        ((Real.summable_nat_rpow_inv.mpr hσ₀).congr fun p => by
          rw [Real.rpow_neg (Nat.cast_nonneg p), inv_eq_one_div]).mul_left 2
      exact h1.of_nonneg_of_le (fun p => by split_ifs <;> positivity)
        (fun p => by split_ifs; exact le_rfl; positivity)
    have hcont_sub : ContinuousOn primeLogSum {z : ℂ | σ₀ < z.re} := by
      refine continuousOn_tsum (fun p => ?_) hM_sum (fun p z hz => ?_)
      · by_cases hp : Nat.Prime p
        · simp only [hp, ite_true]
          refine ContinuousOn.neg (ContinuousOn.clog ?_ ?_)
          · refine continuousOn_const.sub (ContinuousOn.cpow continuousOn_const continuousOn_id.neg ?_)
            intro z _; exact Or.inl (by exact_mod_cast hp.pos)
          · intro z hz
            left
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
            have hlt : ‖(p : ℂ) ^ (-z)‖ < 1 := by
              rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
              exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith [Set.mem_ofPred.mp hz])
            have hre := Complex.re_le_norm ((p : ℂ) ^ (-z))
            simp only [sub_re, one_re]
            linarith
        · simp only [hp, ite_false]; exact continuousOn_const
      · split_ifs with hp hp2 hp2
        · rw [norm_neg]
          have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
          have hnorm : ‖(p : ℂ) ^ (-z)‖ = (p : ℝ) ^ (-z.re) := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
          have hle1 : (p : ℝ) ^ (-z.re) ≤ (p : ℝ) ^ (-σ₀) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [Set.mem_ofPred.mp hz])
          have hle12 : (p : ℝ) ^ (-σ₀) ≤ 1 / 2 := by
            calc (p : ℝ) ^ (-σ₀) ≤ (2 : ℝ) ^ (-σ₀) := Real.rpow_le_rpow_of_nonpos (by norm_num) hpR (by linarith)
              _ ≤ (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
              _ = 1 / 2 := by norm_num
          have hb := norm_log_one_sub_le (hnorm.symm ▸ (hle1.trans hle12))
          rw [hnorm] at hb
          linarith
        · exfalso; exact hp2 hp.two_le
        · rw [norm_zero]; positivity
        · rw [norm_zero]
    exact (hcont_sub.continuousAt hmem).continuousWithinAt
  have hcont_h : ContinuousOn (fun w : ℂ => logRegZeta w - Complex.log (w - 1) - primeLogSum w)
      {w : ℂ | 1 < w.re} := by
    refine ((differentiableOn_logRegZeta.continuousOn.mono (fun w hw => by dsimp at hw ⊢; linarith)).sub ?_).sub hcont_prime
    intro w hw
    have hlog_cont : ContinuousAt Complex.log (w - 1) :=
      (Complex.hasDerivAt_log (Or.inl (by simp only [sub_re, one_re]; linarith [Set.mem_ofPred.mp hw]))).continuousAt
    have hsub_cont : ContinuousAt (fun z : ℂ => z - 1) w := continuousAt_id.sub continuousAt_const
    exact (ContinuousAt.comp (g := Complex.log) (f := fun z : ℂ => z - 1) hlog_cont hsub_cont).continuousWithinAt
  -- On connected `{1 < w.re}`, `w ↦ (h w) / (2πi)` takes values in `ℤ` so is locally constant, hence constant!
  have hconv : IsPreconnected {w : ℂ | 1 < w.re} := by
    have hcvx : Convex ℝ {w : ℂ | 1 < w.re} := convex_halfSpace_re_gt 1
    exact hcvx.isPreconnected
  -- Evaluate at `w = (2 : ℂ)`? Wait: even better, check that `h` is real on real `σ > 1`, so `h(2) ∈ ℝ ∩ 2πiℤ = {0}`!
  have hreal_at_two : (logRegZeta 2 - Complex.log ((2 : ℂ) - 1) - primeLogSum 2).im = 0 := by
    -- Every term in `logRegZeta 2`, `Complex.log 1`, and `primeLogSum 2` is real!
    have hlog1 : Complex.log ((2 : ℂ) - 1) = 0 := by norm_num
    have hreg_real : ∀ x : ℝ, 1 / 2 < x → (regZeta (x : ℂ)).im = 0 := by
      intro x hx
      by_cases hx1 : x = 1
      · subst hx1; simp [regZeta_apply_one]
      · have hxc : (x : ℂ) ≠ 1 := by exact_mod_cast hx1
        rw [regZeta_of_ne_one hxc]
        have hz_conj : starRingEnd ℂ (riemannZeta (x : ℂ)) = riemannZeta (x : ℂ) := by
          simpa using (riemannZeta_conj (x : ℂ)).symm
        have hmul_conj : starRingEnd ℂ (((x : ℂ) - 1) * riemannZeta (x : ℂ)) =
            ((x : ℂ) - 1) * riemannZeta (x : ℂ) := by
          rw [map_mul, map_sub, map_one, Complex.conj_ofReal, hz_conj]
        exact Complex.conj_eq_iff_im.mp hmul_conj
    have hlogd_real : ∀ x : ℝ, 1 / 2 < x → (logDeriv regZeta (x : ℂ)).im = 0 := by
      intro x hx
      have hconj_eq : ∀ z : ℂ, starRingEnd ℂ (regZeta z) = regZeta (starRingEnd ℂ z) := by
        intro z
        by_cases hz1 : z = 1
        · subst hz1; simp [regZeta_apply_one]
        · have hcz1 : starRingEnd ℂ z ≠ 1 := by
            intro h; exact hz1 (by simpa using congrArg (starRingEnd ℂ) h)
          rw [regZeta_of_ne_one hz1, regZeta_of_ne_one hcz1, map_mul, map_sub, map_one, riemannZeta_conj]
      have hd_conj : starRingEnd ℂ (deriv regZeta (x : ℂ)) = deriv regZeta (x : ℂ) := by
        have hd1 := (differentiable_regZeta (x : ℂ)).hasDerivAt
        have hd2 : HasDerivAt (fun t : ℝ => regZeta (t : ℂ)) (deriv regZeta (x : ℂ)) x :=
          hd1.comp_ofReal
        have hd3 : HasDerivAt (fun t : ℝ => starRingEnd ℂ (regZeta (t : ℂ)))
            (starRingEnd ℂ (deriv regZeta (x : ℂ))) x :=
          Complex.conjCLE.hasFDerivAt.comp_hasDerivAt x hd2
        have hfun : (fun t : ℝ => starRingEnd ℂ (regZeta (t : ℂ))) = fun t : ℝ => regZeta (t : ℂ) := by
          ext t; rw [hconj_eq, Complex.conj_ofReal]
        rw [hfun] at hd3
        exact hd3.unique hd2
      have hr_conj : starRingEnd ℂ (regZeta (x : ℂ)) = regZeta (x : ℂ) := by
        rw [hconj_eq, Complex.conj_ofReal]
      have hld_conj : starRingEnd ℂ (logDeriv regZeta (x : ℂ)) = logDeriv regZeta (x : ℂ) := by
        simp only [logDeriv, Pi.div_apply, map_div₀, hd_conj, hr_conj]
      exact Complex.conj_eq_iff_im.mp hld_conj
    have hLRZ_im : (logRegZeta 2).im = 0 := by
      unfold logRegZeta
      have hsub : ((2 : ℂ) - 1) = 1 := by norm_num
      rw [hsub]
      simp only [one_mul, mul_one]
      have hint : IntervalIntegrable (fun t : ℝ => logDeriv regZeta (1 + (t : ℂ))) volume 0 1 := by
        refine (continuousOn_logDeriv_regZeta.comp
          (continuous_const.add Complex.continuous_ofReal).continuousOn
          (fun t ht => by rw [Set.uIcc_of_le zero_le_one] at ht; simp; linarith [ht.1])).intervalIntegrable
      have him := Complex.imCLM.intervalIntegral_comp_comm hint
      change (Complex.imCLM (∫ t in (0 : ℝ)..1, logDeriv regZeta (1 + (t : ℂ)))) = 0
      rw [← him]
      have hzero_on : Set.EqOn (fun t : ℝ => Complex.imCLM (logDeriv regZeta (1 + (t : ℂ))))
          (fun _ => 0) (Set.uIcc 0 1) := by
        intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        change (logDeriv regZeta (1 + (t : ℂ))).im = 0
        have heq : (1 : ℂ) + (t : ℂ) = ((1 + t : ℝ) : ℂ) := by push_cast; ring
        rw [heq]
        exact hlogd_real (1 + t) (by linarith [ht.1])
      rw [intervalIntegral.integral_congr hzero_on, intervalIntegral.integral_zero]
    have hPL_im : (primeLogSum 2).im = 0 := by
      unfold primeLogSum
      have hsum := summable_primeLogSum (s := (2 : ℂ)) (by norm_num)
      have him := Complex.imCLM.map_tsum hsum
      change (Complex.imCLM (∑' p : ℕ, if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-(2 : ℂ))) else 0)) = 0
      rw [him]
      have hzero_fn : (fun p : ℕ =>
          Complex.imCLM (if Nat.Prime p then -Complex.log (1 - (p : ℂ) ^ (-(2 : ℂ))) else 0)) =
          fun _ => (0 : ℝ) := by
        ext p
        split_ifs with hp
        · change (-Complex.log (1 - (p : ℂ) ^ (-(2 : ℂ)))).im = 0
          rw [neg_im]
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
          have hval : (1 : ℂ) - (p : ℂ) ^ (-(2 : ℂ)) = (((1 : ℝ) - (p : ℝ) ^ (-(2 : ℝ)) : ℝ) : ℂ) := by
            push_cast; congr 1
            rw [show -(2 : ℂ) = ((-(2 : ℝ) : ℝ) : ℂ) by norm_num, ← Complex.ofReal_natCast,
              Complex.ofReal_cpow (by linarith)]
          rw [hval, ← Complex.ofReal_log (by
            rw [Real.rpow_neg (by linarith), Real.rpow_two]
            have h4 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
            have hinv : ((p : ℝ) ^ 2)⁻¹ ≤ 1 / 4 :=
              (inv_le_comm₀ (by linarith) (by norm_num)).mpr (by norm_num; linarith)
            linarith)]
          simp
        · simp
      rw [hzero_fn, tsum_zero]
    rw [hlog1, sub_zero, sub_im, hLRZ_im, hPL_im, sub_zero]
  have hzero_at_two : logRegZeta 2 - Complex.log ((2 : ℂ) - 1) - primeLogSum 2 = 0 := by
    have h1 := Complex.exp_eq_one_iff.mp (hexp_one 2 (by norm_num))
    obtain ⟨n, hn⟩ := h1
    have him := congrArg Complex.im hn
    rw [hreal_at_two] at him
    simp at him
    rw [hn, him]; simp
  -- Show `h s = h 2 = 0` via discreteness of `2πiℤ` on connected `{1 < w.re}`
  let h : ℂ → ℂ := fun w => logRegZeta w - Complex.log (w - 1) - primeLogSum w
  have hclopen : {w : ℂ | 1 < w.re} ⊆ {w : ℂ | h w = 0} := by
    have hopen0 : IsOpen ({w : ℂ | 1 < w.re} ∩ {w : ℂ | ‖h w‖ < 1}) := by
      have ho1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hc : ContinuousOn (fun w => ‖h w‖) {w : ℂ | 1 < w.re} := hcont_h.norm
      exact hc.isOpen_inter_preimage ho1 (isOpen_Iio (a := (1 : ℝ)))
    have hopen1 : IsOpen ({w : ℂ | 1 < w.re} ∩ {w : ℂ | 1 < ‖h w‖}) := by
      have ho1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      have hc : ContinuousOn (fun w => ‖h w‖) {w : ℂ | 1 < w.re} := hcont_h.norm
      exact hc.isOpen_inter_preimage ho1 (isOpen_Ioi (a := (1 : ℝ)))
    have hval_dich : ∀ w : ℂ, 1 < w.re → h w = 0 ∨ 1 < ‖h w‖ := by
      intro w hw
      obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hexp_one w hw)
      by_cases hn0 : n = 0
      · left; dsimp only [h]; rw [hn, hn0]; simp
      · right
        dsimp only [h]
        have h2pi : ‖(2 : ℂ) * Real.pi‖ = 2 * Real.pi := by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        rw [hn, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one, h2pi]
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        nlinarith [Real.pi_gt_three]
    have hsub_u : {w : ℂ | 1 < w.re} ⊆ ({w : ℂ | 1 < w.re} ∩ {w : ℂ | ‖h w‖ < 1}) ∪
        ({w : ℂ | 1 < w.re} ∩ {w : ℂ | 1 < ‖h w‖}) := by
      intro w hw
      rcases hval_dich w hw with h0 | hgt
      · left; refine ⟨hw, ?_⟩; change ‖h w‖ < 1; rw [h0, norm_zero]; norm_num
      · right; exact ⟨hw, hgt⟩
    have hne0 : ({w : ℂ | 1 < w.re} ∩ ({w : ℂ | 1 < w.re} ∩ {w : ℂ | ‖h w‖ < 1})).Nonempty :=
      ⟨2, by norm_num, by norm_num, by change ‖h 2‖ < 1; rw [show h 2 = 0 from hzero_at_two, norm_zero]; norm_num⟩
    have hdisj : Disjoint ({w : ℂ | 1 < w.re} ∩ {w : ℂ | ‖h w‖ < 1})
        ({w : ℂ | 1 < w.re} ∩ {w : ℂ | 1 < ‖h w‖}) := by
      rw [Set.disjoint_left]
      rintro w ⟨_, hlt⟩ ⟨_, hgt⟩
      change ‖h w‖ < 1 at hlt
      change 1 < ‖h w‖ at hgt
      linarith
    have hempty : ¬ ({w : ℂ | 1 < w.re} ∩ ({w : ℂ | 1 < w.re} ∩ {w : ℂ | 1 < ‖h w‖})).Nonempty := by
      intro hne1
      obtain ⟨w, _, hw0, hw1⟩ := hconv _ _ hopen0 hopen1 hsub_u hne0 hne1
      exact Set.disjoint_left.mp hdisj hw0 hw1
    intro w hw
    rcases hval_dich w hw with h0 | hgt
    · exact h0
    · exfalso; exact hempty ⟨w, hw, hw, hgt⟩
  have hs0 : h s = 0 := hclopen hs
  dsimp only [h] at hs0
  linear_combination hs0

/-- Logarithmic growth bound `‖logRegZeta (σ + i t)‖ ≤ C * log (4 + 2 |t|)` on `3/4 ≤ σ ≤ 2`. -/
theorem norm_logRegZeta_le_log :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (σ t : ℝ), 3 / 4 ≤ σ → σ ≤ 2 →
      ‖logRegZeta (⟨σ, t⟩ : ℂ)‖ ≤ C * Real.log (4 + 2 * |t|) := by
  obtain ⟨C₀, hC₀_pos, hld⟩ := Goldbach.norm_logDeriv_regularizedL_le
  refine ⟨max 1 (10 * C₀ + 20), le_max_left _ _, fun σ t hσ1 hσ2 => ?_⟩
  -- Horizontal FTC from `σ + i t` to `2 + i t`
  have hftc : logRegZeta (⟨2, t⟩ : ℂ) - logRegZeta (⟨σ, t⟩ : ℂ) =
      ∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ) := by
    have hderiv : ∀ u ∈ Set.uIcc σ 2,
        HasDerivAt (fun x : ℝ => logRegZeta (⟨x, t⟩ : ℂ)) (logDeriv regZeta (⟨u, t⟩ : ℂ)) u := by
      intro u hu
      rw [Set.uIcc_of_le hσ2] at hu
      have hre : 1 / 2 < (⟨u, t⟩ : ℂ).re := by simp; linarith [hu.1]
      have hlin : HasDerivAt (fun x : ℝ => (⟨x, t⟩ : ℂ)) (1 : ℂ) u := by
        have h1 : (fun x : ℝ => (⟨x, t⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I := by
          ext x; apply Complex.ext <;> simp
        rw [h1]
        exact Complex.ofRealCLM.hasDerivAt.add_const _
      have hcomp := hasDerivAt_comp_real (f := logRegZeta) (h := fun x : ℝ => (⟨x, t⟩ : ℂ))
        (hasDerivAt_logRegZeta hre) hlin
      simpa only [mul_one] using hcomp
    have hcont : ContinuousOn (fun u : ℝ => logDeriv regZeta (⟨u, t⟩ : ℂ)) (Set.uIcc σ 2) := by
      rw [Set.uIcc_of_le hσ2]
      refine continuousOn_logDeriv_regZeta.comp ?_ (fun u hu => by simp; linarith [hu.1])
      have h1 : (fun x : ℝ => (⟨x, t⟩ : ℂ)) = fun x : ℝ => (x : ℂ) + (t : ℂ) * Complex.I := by
        ext x; apply Complex.ext <;> simp
      rw [h1]
      exact (Complex.continuous_ofReal.add continuous_const).continuousOn
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable).symm
  have hlog_ge1 : 1 ≤ Real.log (4 + 2 * |t|) := by
    have h1 : Real.exp 1 ≤ 4 + 2 * |t| := by linarith [Real.exp_one_lt_d9, abs_nonneg t]
    exact (Real.le_log_iff_exp_le (by positivity)).mpr h1
  -- Bound at anchor `2 + i t`
  have h2_bd : ‖logRegZeta (⟨2, t⟩ : ℂ)‖ ≤ 10 * Real.log (4 + 2 * |t|) := by
    rw [logRegZeta_eq_log_add_primeLogSum (by change (1 : ℝ) < 2; norm_num)]
    have hpl : ‖primeLogSum (⟨2, t⟩ : ℂ)‖ ≤ 4 := norm_primeLogSum_le_of_two_le_re (by simp)
    have hnorm_sub : 1 ≤ ‖(⟨2, t⟩ : ℂ) - 1‖ ∧ ‖(⟨2, t⟩ : ℂ) - 1‖ ≤ 4 + 2 * |t| := by
      have heq : (⟨2, t⟩ : ℂ) - 1 = (⟨1, t⟩ : ℂ) := by apply Complex.ext <;> simp; norm_num
      rw [heq]
      constructor
      · calc (1 : ℝ) = |(⟨1, t⟩ : ℂ).re| := by simp
          _ ≤ ‖(⟨1, t⟩ : ℂ)‖ := Complex.abs_re_le_norm _
      · calc ‖(⟨1, t⟩ : ℂ)‖ ≤ |(⟨1, t⟩ : ℂ).re| + |(⟨1, t⟩ : ℂ).im| := Complex.norm_le_abs_re_add_abs_im _
          _ = 1 + |t| := by simp
          _ ≤ 4 + 2 * |t| := by linarith [abs_nonneg t]
    have hclog : ‖Complex.log ((⟨2, t⟩ : ℂ) - 1)‖ ≤ Real.log (4 + 2 * |t|) + Real.pi := by
      calc ‖Complex.log ((⟨2, t⟩ : ℂ) - 1)‖
          ≤ |Real.log ‖(⟨2, t⟩ : ℂ) - 1‖| + |((⟨2, t⟩ : ℂ) - 1).arg| := by
            simpa [Complex.log_re, Complex.log_im] using Complex.norm_le_abs_re_add_abs_im (Complex.log ((⟨2, t⟩ : ℂ) - 1))
        _ ≤ Real.log (4 + 2 * |t|) + Real.pi := by
            have h1 : |Real.log ‖(⟨2, t⟩ : ℂ) - 1‖| = Real.log ‖(⟨2, t⟩ : ℂ) - 1‖ :=
              abs_of_nonneg (Real.log_nonneg hnorm_sub.1)
            rw [h1]
            exact add_le_add (Real.log_le_log (by linarith [hnorm_sub.1]) hnorm_sub.2)
              (Complex.abs_arg_le_pi _)
    calc ‖Complex.log ((⟨2, t⟩ : ℂ) - 1) + primeLogSum (⟨2, t⟩ : ℂ)‖
        ≤ ‖Complex.log ((⟨2, t⟩ : ℂ) - 1)‖ + ‖primeLogSum (⟨2, t⟩ : ℂ)‖ := norm_add_le _ _
      _ ≤ (Real.log (4 + 2 * |t|) + Real.pi) + 4 := add_le_add hclog hpl
      _ ≤ 10 * Real.log (4 + 2 * |t|) := by linarith [Real.pi_lt_four]
  -- Bound on horizontal integral `∫ u in σ..2, logDeriv regZeta (u + i t)`
  have hint_bd : ‖∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ)‖ ≤ 7 * C₀ * Real.log (4 + 2 * |t|) := by
    have hpt : ∀ u ∈ Set.Ioc σ 2, ‖logDeriv regZeta (⟨u, t⟩ : ℂ)‖ ≤ 5 * C₀ * Real.log (4 + 2 * |t|) := by
      intro u hu
      have hdist : ∀ ρ : ℂ, 0 < ρ.re → Goldbach.regularizedL (1 : DirichletCharacter ℂ 1) ρ = 0 →
          (1 / 4 : ℝ) ≤ ‖(⟨u, t⟩ : ℂ) - ρ‖ := by
        intro ρ hρ0 hρz
        have hρhalf := Goldbach.regularizedL_zero_line (1 : DirichletCharacter ℂ 1) grh_from_main hρ0 hρz
        have hre : 1 / 4 ≤ ((⟨u, t⟩ : ℂ) - ρ).re := by simp; linarith [hu.1, hρhalf]
        exact hre.trans (Complex.re_le_norm _)
      have hb := hld 1 1 t u (1 / 4) (by linarith [hu.1]) hu.2 (by norm_num) hdist
      have heq : 2 * ((1 : ℕ) : ℝ) * (2 + |t|) = 4 + 2 * |t| := by push_cast; ring
      rw [heq] at hb
      norm_num at hb
      change ‖logDeriv regZeta (⟨u, t⟩ : ℂ)‖ ≤ _ at hb
      linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 5 * C₀ * Real.log (4 + 2 * |t|))
      (fun u hu => by rw [Set.uIoc_of_le hσ2] at hu; exact hpt u hu)
    have hlen : |2 - σ| ≤ 5 / 4 := by rw [abs_of_nonneg (by linarith)]; linarith
    have hnn : 0 ≤ 5 * C₀ * Real.log (4 + 2 * |t|) := by positivity
    calc ‖∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ)‖
        ≤ 5 * C₀ * Real.log (4 + 2 * |t|) * |2 - σ| := h1
      _ ≤ 5 * C₀ * Real.log (4 + 2 * |t|) * (5 / 4) := mul_le_mul_of_nonneg_left hlen hnn
      _ ≤ 7 * C₀ * Real.log (4 + 2 * |t|) := by nlinarith [hC₀_pos, hlog_ge1]
  have heq : logRegZeta (⟨σ, t⟩ : ℂ) = logRegZeta (⟨2, t⟩ : ℂ) - ∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ) := by
    linear_combination -hftc
  rw [heq]
  calc ‖logRegZeta (⟨2, t⟩ : ℂ) - ∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ)‖
      ≤ ‖logRegZeta (⟨2, t⟩ : ℂ)‖ + ‖∫ u in σ..2, logDeriv regZeta (⟨u, t⟩ : ℂ)‖ := norm_sub_le _ _
    _ ≤ 10 * Real.log (4 + 2 * |t|) + 7 * C₀ * Real.log (4 + 2 * |t|) := add_le_add h2_bd hint_bd
    _ = (7 * C₀ + 10) * Real.log (4 + 2 * |t|) := by ring
    _ ≤ max 1 (10 * C₀ + 20) * Real.log (4 + 2 * |t|) :=
        mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) (by linarith)

/-- Local Lipschitz bound near `s = 1`: `‖logRegZeta s‖ ≤ C * ‖s - 1‖` for `‖s - 1‖ ≤ 1/4`. -/
theorem norm_logRegZeta_near_one :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ s : ℂ, ‖s - 1‖ ≤ 1 / 4 → ‖logRegZeta s‖ ≤ C * ‖s - 1‖ := by
  obtain ⟨C₀, hC₀_pos, hld⟩ := Goldbach.norm_logDeriv_regularizedL_le
  refine ⟨max 1 (10 * C₀ * Real.log 5), le_max_left _ _, fun s hs => ?_⟩
  unfold logRegZeta
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖(s - 1) * logDeriv regZeta (1 + (t : ℂ) * (s - 1))‖ ≤ (10 * C₀ * Real.log 5) * ‖s - 1‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    set w : ℂ := 1 + (t : ℂ) * (s - 1)
    have hw1 : ‖w - 1‖ ≤ 1 / 4 := by
      have : w - 1 = (t : ℂ) * (s - 1) := by dsimp only [w]; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2, norm_nonneg (s - 1)]
    have hw_re : 3 / 4 ≤ w.re ∧ w.re ≤ 5 / 4 := by
      have h1 : |w.re - 1| ≤ 1 / 4 := by
        calc |w.re - 1| = |(w - 1).re| := by simp
          _ ≤ ‖w - 1‖ := Complex.abs_re_le_norm _
          _ ≤ 1 / 4 := hw1
      exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
    have hw_im : |w.im| ≤ 1 / 4 := by
      calc |w.im| = |(w - 1).im| := by simp
        _ ≤ ‖w - 1‖ := Complex.abs_im_le_norm _
        _ ≤ 1 / 4 := hw1
    have hdist : ∀ ρ : ℂ, 0 < ρ.re → Goldbach.regularizedL (1 : DirichletCharacter ℂ 1) ρ = 0 →
        (1 / 4 : ℝ) ≤ ‖(⟨w.re, w.im⟩ : ℂ) - ρ‖ := by
      intro ρ hρ0 hρz
      have hρhalf := Goldbach.regularizedL_zero_line (1 : DirichletCharacter ℂ 1) grh_from_main hρ0 hρz
      have hre : 1 / 4 ≤ ((⟨w.re, w.im⟩ : ℂ) - ρ).re := by simp; linarith [hw_re.1, hρhalf]
      exact hre.trans (Complex.re_le_norm _)
    have hb := hld 1 1 w.im w.re (1 / 4) (by linarith [hw_re.1]) (by linarith [hw_re.2]) (by norm_num) hdist
    have hlog5 : Real.log (2 * ((1 : ℕ) : ℝ) * (2 + |w.im|)) ≤ Real.log 5 :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have h5 : ‖logDeriv regZeta w‖ ≤ 5 * C₀ * Real.log 5 := by
      have hweq : (⟨w.re, w.im⟩ : ℂ) = w := Complex.eta w
      rw [hweq] at hb
      norm_num at hb
      change ‖logDeriv regZeta w‖ ≤ _ at hb
      have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      have hle_mul : C₀ * Real.log (2 * (2 + |w.im|)) * 5 ≤ 5 * C₀ * Real.log 5 := by
        have h2 : Real.log (2 * (2 + |w.im|)) ≤ Real.log 5 := by simpa using hlog5
        nlinarith [hC₀_pos, h2]
      exact hb.trans hle_mul
    rw [norm_mul]
    have hlog5_nn : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    have hC_nn : 0 ≤ C₀ * Real.log 5 := mul_nonneg hC₀_pos.le hlog5_nn
    calc ‖s - 1‖ * ‖logDeriv regZeta w‖
        ≤ ‖s - 1‖ * (5 * C₀ * Real.log 5) := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
      _ ≤ (10 * C₀ * Real.log 5) * ‖s - 1‖ := by nlinarith [hC_nn, norm_nonneg (s - 1)]
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  simp only [sub_zero, abs_one, mul_one] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

/-- Analytic complex power `ζ(s)^ξ` on the slit half-plane `{Re s > 1/2} \ (-∞, 1]`. -/
def zetaPow (ξ s : ℂ) : ℂ :=
  Complex.exp (ξ * (logRegZeta s - Complex.log (s - 1)))

lemma differentiableOn_zetaPow (ξ : ℂ) :
    DifferentiableOn ℂ (zetaPow ξ) ({s : ℂ | 1 / 2 < s.re} ∩ {s : ℂ | s - 1 ∈ Complex.slitPlane}) := by
  intro s hs
  have h1 : DifferentiableAt ℂ logRegZeta s := (hasDerivAt_logRegZeta hs.1).differentiableAt
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.log (z - 1)) s := by
    have h := ((Complex.hasDerivAt_log hs.2).comp s ((hasDerivAt_id s).sub_const 1)).differentiableAt
    simpa only [Function.comp_def, id_eq] using h
  exact ((h1.sub h2).const_mul ξ).cexp.differentiableWithinAt

lemma zetaPow_eq_exp_primeLogSum (ξ : ℂ) {s : ℂ} (hs : 1 < s.re) :
    zetaPow ξ s = Complex.exp (ξ * primeLogSum s) := by
  unfold zetaPow
  rw [logRegZeta_eq_log_add_primeLogSum hs]
  ring_nf

end
end KcOmegaSD
