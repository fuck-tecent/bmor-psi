import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace AlcDirectBoxKernel

open Complex Real MeasureTheory Set

noncomputable def WA (t : ℝ) : ℝ :=
  (3 / 5 : ℝ) * t ^ 2 * (1 - t)

noncomputable def f0 (N : ℕ) (u : ℝ) : ℝ :=
  if (1 / 2 : ℝ) ≤ u ∧ u ≤ Real.log (N : ℝ) then
    (3 / 5 : ℝ) * (Real.exp (2 * u) / (N : ℝ) ^ 2) * (1 - Real.exp u / (N : ℝ))
  else 0

noncomputable def boxStep (δ : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / δ) * ∫ v in (0 : ℝ)..δ, g (u + v)

noncomputable def hKern (N : ℕ) (δ : ℝ) (u : ℝ) : ℝ :=
  boxStep δ (boxStep δ (f0 N)) u

noncomputable def lap (h : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ s : ℝ, (h s : ℂ) * Complex.exp (z * (s : ℂ))

noncomputable def deltaOf (N : ℕ) : ℝ :=
  1 / (4 * (N : ℝ))

private lemma N_pos {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) : (0 : ℝ) < (N : ℝ) := by
  have h1 : (4 * 10 ^ 18 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith

private lemma N_ge_real {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) : (4 * 10 ^ 18 : ℝ) ≤ (N : ℝ) := by
  exact_mod_cast hN

private lemma deltaOf_pos {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) : 0 < deltaOf N := by
  unfold deltaOf
  have hNp := N_pos hN
  positivity

private lemma two_deltaOf_le_quarter {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) :
    2 * deltaOf N ≤ 1 / 4 := by
  unfold deltaOf
  have hNg := N_ge_real hN
  have hNp := N_pos hN
  rw [show 2 * (1 / (4 * (N : ℝ))) = 1 / (2 * (N : ℝ)) by ring]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  linarith [Real.log_two_gt_d9]

private lemma half_lt_log_N {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) : (1 / 2 : ℝ) < Real.log (N : ℝ) := by
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by linarith [N_ge_real hN]
  have hlog : Real.log 2 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) h2N
  linarith [half_lt_log_two]

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  linarith [Real.exp_one_lt_d9]

private lemma exp_five_quarters_lt_four : Real.exp (5 / 4 : ℝ) < 4 := by
  have h1 : Real.exp 1 < 3 := exp_one_lt_three
  have hpow : (Real.exp (5 / 4 : ℝ)) ^ 4 < 4 ^ 4 := by
    rw [← Real.exp_nat_mul]
    have hmul : ((4 : ℕ) : ℝ) * (5 / 4 : ℝ) = ((5 : ℕ) : ℝ) * 1 := by norm_num
    rw [hmul, Real.exp_nat_mul]
    have h5 : (Real.exp 1) ^ 5 < (3 : ℝ) ^ 5 := by
      gcongr
    linarith [show (3 : ℝ) ^ 5 < (4 : ℝ) ^ 4 by norm_num]
  by_contra h
  push Not at h
  have hge : (4 : ℝ) ^ 4 ≤ (Real.exp (5 / 4 : ℝ)) ^ 4 := by gcongr
  linarith

private lemma exp_two_lt_nine : Real.exp 2 < 9 := by
  have h1 : Real.exp 1 < 3 := exp_one_lt_three
  have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [h2]
  nlinarith [Real.exp_pos 1]

private lemma exp_seven_quarters_lt_nine : Real.exp (7 / 4 : ℝ) < 9 := by
  have hle : Real.exp (7 / 4 : ℝ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  linarith [exp_two_lt_nine]

private lemma exp_three_halves_lt_nine : Real.exp (3 / 2 : ℝ) < 9 := by
  have hle : Real.exp (3 / 2 : ℝ) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
  linarith [exp_two_lt_nine]

private lemma WA_nonneg {t : ℝ} (ht1 : t ≤ 1) : 0 ≤ WA t := by
  unfold WA
  have : 0 ≤ 1 - t := by linarith
  positivity

private lemma WA_le {t : ℝ} (ht0 : 0 ≤ t) : WA t ≤ 4 / 45 := by
  unfold WA
  have hdiff : (4 / 45 : ℝ) - (3 / 5 : ℝ) * t ^ 2 * (1 - t) =
      (3 / 5 : ℝ) * (t - 2 / 3) ^ 2 * (t + 1 / 3) := by ring
  have hnonneg : 0 ≤ (3 / 5 : ℝ) * (t - 2 / 3) ^ 2 * (t + 1 / 3) := by positivity
  linarith

private lemma abs_WA_sub_le {s t : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t ≤ 1) :
    |WA t - WA s| ≤ (6 / 5 : ℝ) * (t - s) := by
  have hfac : WA t - WA s = (3 / 5 : ℝ) * (t - s) * (t + s - (t ^ 2 + t * s + s ^ 2)) := by
    unfold WA
    ring
  rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5),
    abs_of_nonneg (by linarith : 0 ≤ t - s)]
  have hA_le : t + s - (t ^ 2 + t * s + s ^ 2) ≤ 2 := by nlinarith
  have hA_ge : -2 ≤ t + s - (t ^ 2 + t * s + s ^ 2) := by nlinarith
  have hA_abs : |t + s - (t ^ 2 + t * s + s ^ 2)| ≤ 2 := abs_le.mpr ⟨hA_ge, hA_le⟩
  nlinarith

private lemma f0_eq_WA {N : ℕ} {u : ℝ}
    (hu1 : 1 / 2 ≤ u) (hu2 : u ≤ Real.log (N : ℝ)) :
    f0 N u = WA (Real.exp u / (N : ℝ)) := by
  unfold f0 WA
  simp only [hu1, hu2, and_self, ↓reduceIte]
  have h2u : Real.exp (2 * u) = (Real.exp u) ^ 2 := by
    rw [show (2 : ℝ) * u = ((2 : ℕ) : ℝ) * u by norm_num, Real.exp_nat_mul]
  rw [h2u, div_pow]

private lemma f0_nonneg {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) (u : ℝ) : 0 ≤ f0 N u := by
  by_cases hu : (1 / 2 : ℝ) ≤ u ∧ u ≤ Real.log (N : ℝ)
  · rw [f0_eq_WA hu.1 hu.2]
    have hNp := N_pos hN
    apply WA_nonneg
    rw [div_le_one hNp]
    calc Real.exp u ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hu.2
      _ = (N : ℝ) := Real.exp_log hNp
  · unfold f0
    simp only [hu, ↓reduceIte, le_refl]

private lemma f0_le {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) (u : ℝ) : f0 N u ≤ 4 / 45 := by
  by_cases hu : (1 / 2 : ℝ) ≤ u ∧ u ≤ Real.log (N : ℝ)
  · rw [f0_eq_WA hu.1 hu.2]
    have hNp := N_pos hN
    exact WA_le (by positivity)
  · unfold f0
    simp only [hu, ↓reduceIte]
    norm_num

private lemma abs_f0_le {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) (u : ℝ) : |f0 N u| ≤ 4 / 45 := by
  rw [abs_of_nonneg (f0_nonneg hN u)]
  exact f0_le hN u

private lemma f0_eq_zero_of_lt {N : ℕ} {u : ℝ} (hu : u < 1 / 2) : f0 N u = 0 := by
  unfold f0
  have hnot : ¬ ((1 / 2 : ℝ) ≤ u ∧ u ≤ Real.log (N : ℝ)) := fun h => by linarith [h.1]
  simp only [hnot, ↓reduceIte]

private lemma f0_eq_zero_of_ge {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {u : ℝ}
    (hu : Real.log (N : ℝ) ≤ u) : f0 N u = 0 := by
  rcases eq_or_lt_of_le hu with rfl | hlt
  · have hNp := N_pos hN
    have h1 : (1 / 2 : ℝ) ≤ Real.log (N : ℝ) := (half_lt_log_N hN).le
    rw [f0_eq_WA h1 le_rfl, Real.exp_log hNp, div_self hNp.ne']
    unfold WA
    ring
  · unfold f0
    have hnot : ¬ ((1 / 2 : ℝ) ≤ u ∧ u ≤ Real.log (N : ℝ)) := fun h => by linarith [h.2]
    simp only [hnot, ↓reduceIte]

private lemma f0_eq_zero_of_not_mem_Icc {N : ℕ} {u : ℝ}
    (hu : u ∉ Set.Icc (1 / 2 : ℝ) (Real.log (N : ℝ))) : f0 N u = 0 := by
  unfold f0
  simp only [Set.mem_Icc] at hu
  simp only [hu, ↓reduceIte]

private lemma abs_f0_sub_le_of_le_log {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {x y : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.log (N : ℝ)) :
    |f0 N y - f0 N x| ≤ 2 * (y - x) := by
  have hNp := N_pos hN
  rw [f0_eq_WA (hx.trans hxy) hy, f0_eq_WA hx (hxy.trans hy)]
  set s := Real.exp x / (N : ℝ)
  set t := Real.exp y / (N : ℝ)
  have hs0 : 0 ≤ s := by positivity
  have hst : s ≤ t := div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hxy) hNp.le
  have ht1 : t ≤ 1 := by
    rw [div_le_one hNp]
    calc Real.exp y ≤ Real.exp (Real.log (N : ℝ)) := Real.exp_le_exp.mpr hy
      _ = (N : ℝ) := Real.exp_log hNp
  have hWA := abs_WA_sub_le hs0 hst ht1
  have hts : t - s ≤ y - x := by
    have hsexp : s = t * Real.exp (x - y) := by
      simp only [s, t]
      rw [div_mul_eq_mul_div, ← Real.exp_add]
      congr 2
      ring
    have hsub : t - s = t * (1 - Real.exp (x - y)) := by
      rw [hsexp]
      ring
    rw [hsub]
    have hexp1 : 1 - Real.exp (x - y) ≤ y - x := by
      have := Real.add_one_le_exp (x - y)
      linarith
    have h0 : 0 ≤ 1 - Real.exp (x - y) := by
      have : Real.exp (x - y) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_zero] at this
      linarith
    have ht0 : 0 ≤ t := hs0.trans hst
    nlinarith
  nlinarith

private lemma abs_f0_sub_le {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {x y : ℝ}
    (hx : 1 / 2 ≤ x) (hxy : x ≤ y) :
    |f0 N y - f0 N x| ≤ 2 * (y - x) := by
  by_cases hy : y ≤ Real.log (N : ℝ)
  · exact abs_f0_sub_le_of_le_log hN hx hxy hy
  · push Not at hy
    by_cases hxL : x ≤ Real.log (N : ℝ)
    · rw [f0_eq_zero_of_ge hN hy.le, ← f0_eq_zero_of_ge hN le_rfl]
      have h1 := abs_f0_sub_le_of_le_log hN hx hxL le_rfl
      linarith
    · push Not at hxL
      rw [f0_eq_zero_of_ge hN hy.le, f0_eq_zero_of_ge hN hxL.le, sub_self, abs_zero]
      linarith

private lemma measurable_f0 (N : ℕ) : Measurable (f0 N) := by
  have hcont : Continuous (fun u : ℝ =>
      (3 / 5 : ℝ) * (Real.exp (2 * u) / (N : ℝ) ^ 2) * (1 - Real.exp u / (N : ℝ))) := by
    fun_prop
  have hset : MeasurableSet {u : ℝ | (1 / 2 : ℝ) ≤ u ∧ u ≤ Real.log (N : ℝ)} :=
    measurableSet_Icc
  exact Measurable.ite hset hcont.measurable measurable_const

private lemma intervalIntegrable_of_measurable_bounded {M : ℝ} {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ x, |g x| ≤ M) (a b : ℝ) :
    IntervalIntegrable g volume a b := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIoc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hint : Integrable g (volume.restrict (Set.uIoc a b)) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hg_bd x)
  exact intervalIntegrable_iff.mpr hint

private lemma intervalIntegrable_f0 {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) (a b : ℝ) :
    IntervalIntegrable (f0 N) volume a b :=
  intervalIntegrable_of_measurable_bounded (measurable_f0 N) (abs_f0_le hN) a b

private lemma continuous_boxStep {δ M : ℝ} (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hg_int : ∀ a b, IntervalIntegrable g volume a b) (hg_bd : ∀ x, |g x| ≤ M) :
    Continuous (boxStep δ g) := by
  have hF : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..x, g t) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (M + 1), by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hsub : (∫ t in (0 : ℝ)..y, g t) - (∫ t in (0 : ℝ)..x, g t) = ∫ t in x..y, g t := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 x) (hg_int x y)
      linarith
    rw [hsub]
    have hbd : ‖∫ t in x..y, g t‖ ≤ M * |y - x| :=
      intervalIntegral.norm_integral_le_of_norm_le_const
        (fun t _ => by simpa [Real.norm_eq_abs] using hg_bd t)
    rw [Real.norm_eq_abs] at hbd
    have hM1 : 0 < M + 1 := by linarith
    have hlt : (M + 1) * |y - x| < ε := by
      have := (lt_div_iff₀' hM1).mp hy
      linarith
    have hle : M * |y - x| ≤ (M + 1) * |y - x| := by
      have : 0 ≤ |y - x| := abs_nonneg _
      nlinarith
    linarith
  have heq : boxStep δ g =
      fun u : ℝ => (1 / δ) * ((∫ t in (0 : ℝ)..(u + δ), g t) - (∫ t in (0 : ℝ)..u, g t)) := by
    funext u
    unfold boxStep
    congr 1
    rw [intervalIntegral.integral_comp_add_left]
    simp only [add_zero]
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hg_int 0 u) (hg_int u (u + δ))
    linarith
  rw [heq]
  exact continuous_const.mul ((hF.comp (continuous_id.add continuous_const)).sub hF)

private lemma boxStep_nonneg {δ : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ} (hg : ∀ x, 0 ≤ g x) (u : ℝ) :
    0 ≤ boxStep δ g u := by
  unfold boxStep
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg hδ.le (fun v _ => hg (u + v))

private lemma boxStep_le {δ M : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg_int : ∀ a b, IntervalIntegrable g volume a b) (hg : ∀ x, g x ≤ M) (u : ℝ) :
    boxStep δ g u ≤ M := by
  unfold boxStep
  have hcomp : IntervalIntegrable (fun v => g (u + v)) volume 0 δ := by
    simpa using (hg_int (u + 0) (u + δ)).comp_add_left u
  have hmono : (∫ v in (0 : ℝ)..δ, g (u + v)) ≤ ∫ _v in (0 : ℝ)..δ, M :=
    intervalIntegral.integral_mono_on hδ.le hcomp intervalIntegrable_const (fun v _ => hg (u + v))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
  calc (1 / δ) * (∫ v in (0 : ℝ)..δ, g (u + v))
      ≤ (1 / δ) * (δ * M) := mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = M := by field_simp [hδ.ne']

private lemma boxStep_eq_zero_of_lt {δ a : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ∀ x, x < a → g x = 0) {u : ℝ} (hu : u < a - δ) :
    boxStep δ g u = 0 := by
  unfold boxStep
  have hzero : ∫ v in (0 : ℝ)..δ, g (u + v) = ∫ _v in (0 : ℝ)..δ, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hδ.le] at hv
    exact hg (u + v) (by linarith [hv.2])
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

private lemma boxStep_eq_zero_of_ge {δ b : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ∀ x, b ≤ x → g x = 0) {u : ℝ} (hu : b ≤ u) :
    boxStep δ g u = 0 := by
  unfold boxStep
  have hzero : ∫ v in (0 : ℝ)..δ, g (u + v) = ∫ _v in (0 : ℝ)..δ, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hδ.le] at hv
    exact hg (u + v) (by linarith [hv.1])
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

private lemma boxStep_eq_zero_of_not_mem_Icc {δ a b : ℝ} (hδ : 0 < δ) {g : ℝ → ℝ}
    (hg : ∀ x, x ∉ Set.Icc a b → g x = 0) {u : ℝ} (hu : u ∉ Set.Icc (a - δ) b) :
    boxStep δ g u = 0 := by
  unfold boxStep
  have hzero : ∫ v in (0 : ℝ)..δ, g (u + v) = ∫ _v in (0 : ℝ)..δ, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [Set.uIcc_of_le hδ.le] at hv
    apply hg
    intro hmem
    apply hu
    exact ⟨by linarith [hmem.1, hv.2], by linarith [hmem.2, hv.1]⟩
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

private lemma continuous_boxStep_f0 {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) :
    Continuous (boxStep (deltaOf N) (f0 N)) :=
  continuous_boxStep (by norm_num) (intervalIntegrable_f0 hN) (abs_f0_le hN)

private lemma boxStep_f0_nonneg {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) (u : ℝ) :
    0 ≤ boxStep (deltaOf N) (f0 N) u :=
  boxStep_nonneg (deltaOf_pos hN) (f0_nonneg hN) u

private lemma boxStep_f0_le {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) (u : ℝ) :
    boxStep (deltaOf N) (f0 N) u ≤ 4 / 45 :=
  boxStep_le (deltaOf_pos hN) (intervalIntegrable_f0 hN) (f0_le hN) u

private lemma abs_boxStep_f0_le {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) (u : ℝ) :
    |boxStep (deltaOf N) (f0 N) u| ≤ 4 / 45 := by
  rw [abs_of_nonneg (boxStep_f0_nonneg hN u)]
  exact boxStep_f0_le hN u

private lemma hKern_nonneg {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) (u : ℝ) :
    0 ≤ hKern N (deltaOf N) u :=
  boxStep_nonneg (deltaOf_pos hN) (boxStep_f0_nonneg hN) u

private lemma hKern_le {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) (u : ℝ) :
    hKern N (deltaOf N) u ≤ 4 / 45 :=
  boxStep_le (deltaOf_pos hN)
    (fun a b => (continuous_boxStep_f0 hN).intervalIntegrable a b)
    (boxStep_f0_le hN) u

private lemma hKern_eq_zero_of_lt {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {u : ℝ}
    (hu : u < 1 / 4) : hKern N (deltaOf N) u = 0 := by
  have hδ := deltaOf_pos hN
  have h2δ := two_deltaOf_le_quarter hN
  apply boxStep_eq_zero_of_lt hδ (a := 1 / 2 - deltaOf N)
  · intro x hx
    exact boxStep_eq_zero_of_lt hδ (fun y hy => f0_eq_zero_of_lt hy) hx
  · linarith

private lemma hKern_eq_zero_of_ge_log {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {u : ℝ}
    (hu : Real.log (N : ℝ) ≤ u) : hKern N (deltaOf N) u = 0 := by
  have hδ := deltaOf_pos hN
  apply boxStep_eq_zero_of_ge hδ (b := Real.log (N : ℝ))
  · intro x hx
    exact boxStep_eq_zero_of_ge hδ (fun y hy => f0_eq_zero_of_ge hN hy) hx
  · exact hu

private lemma hKern_eq_zero_of_not_mem_Icc {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {u : ℝ}
    (hu : u ∉ Set.Icc (1 / 4 : ℝ) (Real.log (N : ℝ))) : hKern N (deltaOf N) u = 0 := by
  simp only [Set.mem_Icc, not_and_or, not_le] at hu
  rcases hu with hlt | hgt
  · exact hKern_eq_zero_of_lt hN hlt
  · exact hKern_eq_zero_of_ge_log hN hgt.le

theorem hKern_continuous {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) :
    Continuous (hKern N (deltaOf N)) :=
  continuous_boxStep (by norm_num)
    (fun a b => (continuous_boxStep_f0 hN).intervalIntegrable a b)
    (abs_boxStep_f0_le hN)

theorem hKern_tsupport {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) :
    tsupport (hKern N (deltaOf N)) ⊆ Set.Icc (1 / 4 : ℝ) (Real.log (N : ℝ)) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  by_contra hnot
  exact hu (hKern_eq_zero_of_not_mem_Icc hN hnot)

theorem hKern_eq_zero_of_ge {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {b : ℕ} (hb : N ≤ b) :
    hKern N (deltaOf N) (Real.log (b : ℝ)) = 0 := by
  apply hKern_eq_zero_of_ge_log hN
  exact Real.log_le_log (N_pos hN) (by exact_mod_cast hb)

theorem hKern_pointwise_err {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {b : ℕ} (hb1 : 2 ≤ b) (hb2 : b < N) :
    |hKern N (deltaOf N) (Real.log (b : ℝ)) - WA ((b : ℝ) / (N : ℝ))| ≤ 1 / (N : ℝ) := by
  set δ := deltaOf N
  have hδ : 0 < δ := deltaOf_pos hN
  have hNp : (0 : ℝ) < (N : ℝ) := N_pos hN
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    linarith
  have hu1 : (1 / 2 : ℝ) ≤ Real.log (b : ℝ) := by
    have h2b : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
    have hlog := Real.log_le_log (by norm_num) h2b
    linarith [half_lt_log_two]
  have hu2 : Real.log (b : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hb_pos (by exact_mod_cast hb2.le)
  have hf0_eq : f0 N (Real.log (b : ℝ)) = WA ((b : ℝ) / (N : ℝ)) := by
    rw [f0_eq_WA hu1 hu2, Real.exp_log hb_pos]
  rw [← hf0_eq]
  set u := Real.log (b : ℝ)
  have hinner : ∀ w ∈ Set.Icc (0 : ℝ) δ, |boxStep δ (f0 N) (u + w) - f0 N u| ≤ 4 * δ := by
    intro w hw
    have hint1 : IntervalIntegrable (fun v => f0 N (u + w + v)) volume 0 δ := by
      simpa using (intervalIntegrable_f0 hN (u + w + 0) (u + w + δ)).comp_add_left (u + w)
    have hsub : boxStep δ (f0 N) (u + w) - f0 N u =
        (1 / δ) * ∫ v in (0 : ℝ)..δ, (f0 N (u + w + v) - f0 N u) := by
      unfold boxStep
      rw [intervalIntegral.integral_sub hint1 intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_sub]
      congr 1
      field_simp [hδ.ne']
    rw [hsub, abs_mul, abs_of_pos (by positivity : 0 < 1 / δ)]
    have hbd : ‖∫ v in (0 : ℝ)..δ, (f0 N (u + w + v) - f0 N u)‖ ≤ (4 * δ) * |δ - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro v hv
      rw [Set.uIoc_of_le hδ.le] at hv
      rw [Real.norm_eq_abs]
      have hlip := abs_f0_sub_le hN hu1 (y := u + w + v) (by linarith [hw.1, hv.1])
      linarith [hw.2, hv.2]
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hδ] at hbd
    calc (1 / δ) * |∫ v in (0 : ℝ)..δ, (f0 N (u + w + v) - f0 N u)|
        ≤ (1 / δ) * (4 * δ * δ) := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 4 * δ := by field_simp [hδ.ne']
  have hint2 : IntervalIntegrable (fun w => boxStep δ (f0 N) (u + w)) volume 0 δ := by
    simpa using ((continuous_boxStep_f0 hN).intervalIntegrable (u + 0) (u + δ)).comp_add_left u
  have houter : hKern N δ u - f0 N u =
      (1 / δ) * ∫ w in (0 : ℝ)..δ, (boxStep δ (f0 N) (u + w) - f0 N u) := by
    change (1 / δ) * (∫ w in (0 : ℝ)..δ, boxStep δ (f0 N) (u + w)) - f0 N u = _
    rw [intervalIntegral.integral_sub hint2 intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_sub]
    congr 1
    field_simp [hδ.ne']
  rw [houter, abs_mul, abs_of_pos (by positivity : 0 < 1 / δ)]
  have hbd2 : ‖∫ w in (0 : ℝ)..δ, (boxStep δ (f0 N) (u + w) - f0 N u)‖ ≤ (4 * δ) * |δ - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro w hw
    rw [Set.uIoc_of_le hδ.le] at hw
    rw [Real.norm_eq_abs]
    exact hinner w ⟨hw.1.le, hw.2⟩
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hδ] at hbd2
  have h4δ : 4 * δ = 1 / (N : ℝ) := by
    simp only [δ, deltaOf]
    field_simp [hNp.ne']
  calc (1 / δ) * |∫ w in (0 : ℝ)..δ, (boxStep δ (f0 N) (u + w) - f0 N u)|
      ≤ (1 / δ) * (4 * δ * δ) := mul_le_mul_of_nonneg_left hbd2 (by positivity)
    _ = 4 * δ := by field_simp [hδ.ne']
    _ = 1 / (N : ℝ) := h4δ

private lemma norm_lap_hKern_trivial {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) (z : ℂ) :
    ‖lap (hKern N (deltaOf N)) z‖ ≤
      (4 / 45 : ℝ) * Real.log (N : ℝ) *
        Real.exp (max (z.re * (1 / 4)) (z.re * Real.log (N : ℝ))) := by
  have hlog : (1 / 4 : ℝ) ≤ Real.log (N : ℝ) := by linarith [half_lt_log_N hN]
  have heq : lap (hKern N (deltaOf N)) z =
      ∫ s in (1 / 4 : ℝ)..(Real.log (N : ℝ)),
        ((hKern N (deltaOf N) s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ)) := by
    unfold lap
    rw [intervalIntegral.integral_of_le hlog, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      rw [hKern_eq_zero_of_not_mem_Icc hN hs, Complex.ofReal_zero, zero_mul]
  rw [heq]
  have hbd : ‖∫ s in (1 / 4 : ℝ)..(Real.log (N : ℝ)),
      ((hKern N (deltaOf N) s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))‖ ≤
      ((4 / 45 : ℝ) * Real.exp (max (z.re * (1 / 4)) (z.re * Real.log (N : ℝ)))) *
        |Real.log (N : ℝ) - 1 / 4| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro s hs
    rw [Set.uIoc_of_le hlog] at hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hKern_nonneg hN s),
      Complex.norm_exp]
    have hre : (z * (s : ℂ)).re = z.re * s := by simp
    rw [hre]
    have hle_exp : z.re * s ≤ max (z.re * (1 / 4)) (z.re * Real.log (N : ℝ)) := by
      rcases le_total 0 z.re with hz | hz
      · exact le_trans (mul_le_mul_of_nonneg_left hs.2 hz) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hs.1.le hz) (le_max_left _ _)
    exact mul_le_mul (hKern_le hN s) (Real.exp_le_exp.mpr hle_exp)
      (Real.exp_pos _).le (by norm_num)
  rw [abs_of_nonneg (by linarith)] at hbd
  have hE : 0 ≤ Real.exp (max (z.re * (1 / 4)) (z.re * Real.log (N : ℝ))) := (Real.exp_pos _).le
  calc ‖∫ s in (1 / 4 : ℝ)..(Real.log (N : ℝ)),
        ((hKern N (deltaOf N) s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))‖
      ≤ (4 / 45 : ℝ) * Real.exp (max (z.re * (1 / 4)) (z.re * Real.log (N : ℝ))) *
          (Real.log (N : ℝ) - 1 / 4) := hbd
    _ ≤ (4 / 45 : ℝ) * Real.exp (max (z.re * (1 / 4)) (z.re * Real.log (N : ℝ))) *
          Real.log (N : ℝ) := by nlinarith
    _ = (4 / 45 : ℝ) * Real.log (N : ℝ) *
          Real.exp (max (z.re * (1 / 4)) (z.re * Real.log (N : ℝ))) := by ring

theorem hKern_lap_nonpos_re_bound {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {z : ℂ} (hz : z.re ≤ 0) :
    ‖lap (hKern N (deltaOf N)) z‖ ≤
      (4 / 45 : ℝ) * Real.log (N : ℝ) * Real.exp (z.re / 4) := by
  have hlog : (1 / 4 : ℝ) ≤ Real.log (N : ℝ) := by linarith [half_lt_log_N hN]
  have hmax : max (z.re * (1 / 4)) (z.re * Real.log (N : ℝ)) = z.re / 4 := by
    rw [max_eq_left (mul_le_mul_of_nonpos_left hlog hz)]
    ring
  simpa only [hmax] using norm_lap_hKern_trivial hN z

private noncomputable def boxFactor (δ : ℝ) (z : ℂ) : ℂ :=
  (1 / (δ : ℂ)) * ∫ v in (0 : ℝ)..δ, Complex.exp (-z * (v : ℂ))

private lemma integral_cexp_mul_ofReal {w : ℂ} (hw : w ≠ 0) (a b : ℝ) :
    (∫ s in a..b, Complex.exp (w * (s : ℂ))) =
      (Complex.exp (w * (b : ℂ)) - Complex.exp (w * (a : ℂ))) / w := by
  have hderiv : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => Complex.exp (w * (t : ℂ)) / w)
        (Complex.exp (w * (s : ℂ))) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 s := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun t : ℝ => w * (t : ℂ)) w s := by
      simpa using h1.const_mul w
    have h3 : HasDerivAt (fun t : ℝ => Complex.exp (w * (t : ℂ)))
        (Complex.exp (w * (s : ℂ)) * w) s := h2.cexp
    simpa [mul_div_cancel_right₀ _ hw] using h3.div_const w
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp (w * (t : ℂ))) volume a b := by
    have hcont : Continuous (fun t : ℝ => Complex.exp (w * (t : ℂ))) := by fun_prop
    exact hcont.intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]

private lemma boxFactor_eq {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0) :
    boxFactor δ z = (1 - Complex.exp (-(δ : ℂ) * z)) / ((δ : ℂ) * z) := by
  unfold boxFactor
  rw [integral_cexp_mul_ofReal (neg_ne_zero.mpr hz) 0 δ]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hmul : -z * (δ : ℂ) = -(δ : ℂ) * z := by ring
  rw [hmul]
  field_simp [hδc, hz]
  ring

private lemma norm_boxFactor_le_one {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖boxFactor δ z‖ ≤ 1 := by
  unfold boxFactor
  rw [norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hbd : ‖∫ v in (0 : ℝ)..δ, Complex.exp (-z * (v : ℂ))‖ ≤ 1 * |δ - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    rw [Set.uIoc_of_le hδ.le] at hv
    rw [Complex.norm_exp]
    have hre : (-z * (v : ℂ)).re = -z.re * v := by simp
    rw [hre]
    have hle : -z.re * v ≤ 0 := by nlinarith [hv.1]
    exact Real.exp_le_one_iff.mpr hle
  rw [one_mul, sub_zero, abs_of_pos hδ] at hbd
  calc δ⁻¹ * ‖∫ v in (0 : ℝ)..δ, Complex.exp (-z * (v : ℂ))‖
      ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 1 := inv_mul_cancel₀ hδ.ne'

private lemma norm_boxFactor_le_div_norm {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z ≠ 0) :
    ‖boxFactor δ z‖ ≤ 2 * Real.exp (max 0 (-δ * z.re)) / (δ * ‖z‖) := by
  rw [boxFactor_eq hδ hz, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have htri : ‖(1 : ℂ) - Complex.exp (-(δ : ℂ) * z)‖ ≤ 1 + ‖Complex.exp (-(δ : ℂ) * z)‖ := by
    calc ‖(1 : ℂ) - Complex.exp (-(δ : ℂ) * z)‖
        ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-(δ : ℂ) * z)‖ := norm_sub_le _ _
      _ = 1 + ‖Complex.exp (-(δ : ℂ) * z)‖ := by simp
  rw [Complex.norm_exp] at htri
  have hre : (-(δ : ℂ) * z).re = -δ * z.re := by simp
  rw [hre] at htri
  have h1 : (1 : ℝ) ≤ Real.exp (max 0 (-δ * z.re)) :=
    Real.one_le_exp (le_max_left 0 (-δ * z.re))
  have h2 : Real.exp (-δ * z.re) ≤ Real.exp (max 0 (-δ * z.re)) :=
    Real.exp_le_exp.mpr (le_max_right 0 (-δ * z.re))
  linarith

private lemma norm_boxFactor_le_div_abs_im {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖boxFactor δ z‖ ≤ 2 * Real.exp (max 0 (-δ * z.re)) / (δ * |z.im|) := by
  have hz0 : z ≠ 0 := by
    intro h
    apply hz
    simp [h]
  have him : 0 < |z.im| := abs_pos.mpr hz
  have him_le : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  calc ‖boxFactor δ z‖
      ≤ 2 * Real.exp (max 0 (-δ * z.re)) / (δ * ‖z‖) := norm_boxFactor_le_div_norm hδ hz0
    _ ≤ 2 * Real.exp (max 0 (-δ * z.re)) / (δ * |z.im|) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left him_le hδ.le

private lemma norm_boxFactor_one_sub_one {δ : ℝ} (hδ : 0 < δ) :
    ‖boxFactor δ 1 - 1‖ ≤ δ := by
  have hcont : Continuous (fun v : ℝ => Complex.exp (-(1 : ℂ) * (v : ℂ))) := by fun_prop
  have hsub : boxFactor δ 1 - 1 =
      (1 / (δ : ℂ)) * ∫ v in (0 : ℝ)..δ, (Complex.exp (-(1 : ℂ) * (v : ℂ)) - 1) := by
    unfold boxFactor
    rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 δ) intervalIntegrable_const,
      intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_sub]
    congr 1
    have hδc : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
    field_simp [hδc]
  rw [hsub, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
  have hbd : ‖∫ v in (0 : ℝ)..δ, (Complex.exp (-(1 : ℂ) * (v : ℂ)) - 1)‖ ≤ δ * |δ - 0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro v hv
    rw [Set.uIoc_of_le hδ.le] at hv
    have hcast : Complex.exp (-(1 : ℂ) * (v : ℂ)) - 1 = ((Real.exp (-v) - 1 : ℝ) : ℂ) := by
      simp [Complex.ofReal_exp]
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
    have hle1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
    have hge : 1 - v ≤ Real.exp (-v) := by
      have := Real.add_one_le_exp (-v)
      linarith
    rw [abs_of_nonpos (by linarith)]
    linarith [hv.2]
  rw [sub_zero, abs_of_pos hδ] at hbd
  calc δ⁻¹ * ‖∫ v in (0 : ℝ)..δ, (Complex.exp (-(1 : ℂ) * (v : ℂ)) - 1)‖
      ≤ δ⁻¹ * (δ * δ) := mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = δ := by field_simp [hδ.ne']

private lemma lap_boxStep {δ a b M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M) {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_bd : ∀ x, |g x| ≤ M)
    (hg_supp : ∀ x, x ∉ Set.Icc a b → g x = 0) (z : ℂ) :
    lap (boxStep δ g) z = lap g z * boxFactor δ z := by
  set S : Set ℝ := Set.Icc (a - δ) b
  set T : Set ℝ := Set.Ioc (0 : ℝ) δ
  set μ : Measure ℝ := volume.restrict S
  set ν : Measure ℝ := volume.restrict T
  have hfinμ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hfinν : IsFiniteMeasure ν :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  let F : ℝ → ℝ → ℂ := fun u v => (g (u + v) : ℂ) * Complex.exp (z * (u : ℂ))
  have hlap_restrict : lap (boxStep δ g) z =
      ∫ u in S, ((boxStep δ g u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) := by
    unfold lap
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      rw [boxStep_eq_zero_of_not_mem_Icc hδ hg_supp hu, Complex.ofReal_zero, zero_mul]
  have hrewrite :
      (∫ u in S, ((boxStep δ g u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ))) =
      (1 / (δ : ℂ)) * ∫ u, (∫ v, F u v ∂ν) ∂μ := by
    have hpt : ∀ u : ℝ,
        ((boxStep δ g u : ℝ) : ℂ) * Complex.exp (z * (u : ℂ)) =
        (1 / (δ : ℂ)) * ∫ v, F u v ∂ν := by
      intro u
      unfold boxStep
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one,
        ← intervalIntegral.integral_ofReal, intervalIntegral.integral_of_le hδ.le,
        mul_assoc, ← MeasureTheory.integral_mul_const]
    simp_rw [hpt]
    rw [MeasureTheory.integral_const_mul]
  have hF_meas : Measurable (Function.uncurry F) := by
    have h1 : Measurable (fun p : ℝ × ℝ => (g (p.1 + p.2) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (hg_meas.comp measurable_add)
    have h2 : Measurable (fun p : ℝ × ℝ => Complex.exp (z * (p.1 : ℂ))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))
    exact h1.mul h2
  have hF_int : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable
      (M * Real.exp (max (z.re * (a - δ)) (z.re * b))) ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), p ∈ S ×ˢ T := by
      rw [show μ.prod ν = (volume.prod volume).restrict (S ×ˢ T) from Measure.prod_restrict S T]
      exact ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioc)
    filter_upwards [hae] with p hp
    simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp]
    have hre : (z * (p.1 : ℂ)).re = z.re * p.1 := by simp
    rw [hre]
    have hle_exp : z.re * p.1 ≤ max (z.re * (a - δ)) (z.re * b) := by
      rcases le_total 0 z.re with hz | hz
      · exact le_trans (mul_le_mul_of_nonneg_left hp.1.2 hz) (le_max_right _ _)
      · exact le_trans (mul_le_mul_of_nonpos_left hp.1.1 hz) (le_max_left _ _)
    exact mul_le_mul (hg_bd (p.1 + p.2)) (Real.exp_le_exp.mpr hle_exp)
      (Real.exp_pos _).le hM
  have hswap : (∫ u, (∫ v, F u v ∂ν) ∂μ) = ∫ v, (∫ u, F u v ∂μ) ∂ν :=
    MeasureTheory.integral_integral_swap hF_int
  have hinner : ∀ v ∈ T,
      (∫ u, F u v ∂μ) = lap g z * Complex.exp (-z * (v : ℂ)) := by
    intro v hv
    have hcompl : ∀ u : ℝ, u ∉ S → F u v = 0 := by
      intro u hu
      have hnot : u + v ∉ Set.Icc a b := by
        intro hmem
        apply hu
        exact ⟨by linarith [hmem.1, hv.2], by linarith [hmem.2, hv.1]⟩
      simp only [F, hg_supp (u + v) hnot, Complex.ofReal_zero, zero_mul]
    rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
    have hsplit : ∀ u : ℝ,
        F u v = ((g (u + v) : ℂ) * Complex.exp (z * ((u + v : ℝ) : ℂ))) *
          Complex.exp (-z * (v : ℂ)) := by
      intro u
      simp only [F]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    simp_rw [hsplit]
    rw [MeasureTheory.integral_mul_const]
    have hshift :
        (∫ u : ℝ, (g (u + v) : ℂ) * Complex.exp (z * ((u + v : ℝ) : ℂ))) = lap g z :=
      MeasureTheory.integral_add_right_eq_self
        (fun s : ℝ => (g s : ℂ) * Complex.exp (z * (s : ℂ))) v
    rw [hshift]
  have houter : (∫ v, (∫ u, F u v ∂μ) ∂ν) =
      lap g z * ∫ v in (0 : ℝ)..δ, Complex.exp (-z * (v : ℂ)) := by
    have hcongr : (∫ v, (∫ u, F u v ∂μ) ∂ν) =
        ∫ v, (lap g z * Complex.exp (-z * (v : ℂ))) ∂ν := by
      apply MeasureTheory.integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact hinner v hv
    rw [hcongr, MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hδ.le]
  rw [hlap_restrict, hrewrite, hswap, houter]
  unfold boxFactor
  ring

private lemma lap_hKern_eq {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) (z : ℂ) :
    lap (hKern N (deltaOf N)) z = lap (f0 N) z * (boxFactor (deltaOf N) z) ^ 2 := by
  have hδ := deltaOf_pos hN
  have h1 : lap (hKern N (deltaOf N)) z =
      lap (boxStep (deltaOf N) (f0 N)) z * boxFactor (deltaOf N) z :=
    lap_boxStep hδ (by norm_num) (continuous_boxStep_f0 hN).measurable (abs_boxStep_f0_le hN)
      (fun u hu => boxStep_eq_zero_of_not_mem_Icc hδ (fun x hx => f0_eq_zero_of_not_mem_Icc hx) hu) z
  have h2 : lap (boxStep (deltaOf N) (f0 N)) z =
      lap (f0 N) z * boxFactor (deltaOf N) z :=
    lap_boxStep hδ (by norm_num) (measurable_f0 N) (abs_f0_le hN)
      (fun x hx => f0_eq_zero_of_not_mem_Icc hx) z
  rw [h1, h2]
  ring

private lemma lap_f0_eq {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {z : ℂ}
    (hz2 : z + 2 ≠ 0) (hz3 : z + 3 ≠ 0) :
    lap (f0 N) z =
      (3 / 5 : ℂ) * Complex.exp (z * (Real.log (N : ℝ) : ℂ)) / ((z + 2) * (z + 3))
        - (3 / 5 : ℂ) * Complex.exp ((z + 2) / 2) / ((N : ℂ) ^ 2 * (z + 2))
        + (3 / 5 : ℂ) * Complex.exp ((z + 3) / 2) / ((N : ℂ) ^ 3 * (z + 3)) := by
  set L := Real.log (N : ℝ)
  have hlog : (1 / 2 : ℝ) ≤ L := (half_lt_log_N hN).le
  have hNp : (0 : ℝ) < (N : ℝ) := N_pos hN
  have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNp.ne'
  have heq : lap (f0 N) z =
      ∫ s in (1 / 2 : ℝ)..L,
        ((f0 N s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ)) := by
    unfold lap
    rw [intervalIntegral.integral_of_le hlog, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
      rw [f0_eq_zero_of_not_mem_Icc hs, Complex.ofReal_zero, zero_mul]
  rw [heq]
  have hcongr : (∫ s in (1 / 2 : ℝ)..L, ((f0 N s : ℝ) : ℂ) * Complex.exp (z * (s : ℂ))) =
      ∫ s in (1 / 2 : ℝ)..L,
        (((3 / 5 : ℂ) / (N : ℂ) ^ 2) * Complex.exp ((z + 2) * (s : ℂ)) -
          ((3 / 5 : ℂ) / (N : ℂ) ^ 3) * Complex.exp ((z + 3) * (s : ℂ))) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hlog] at hs
    have hs' : (1 / 2 : ℝ) ≤ s ∧ s ≤ Real.log (N : ℝ) := hs
    unfold f0
    simp only [hs'.1, hs'.2, and_self, ↓reduceIte]
    have h2 : Complex.exp (2 * (s : ℂ)) * Complex.exp (z * (s : ℂ)) =
        Complex.exp ((z + 2) * (s : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      ring
    have h3 : Complex.exp (2 * (s : ℂ)) * Complex.exp (s : ℂ) * Complex.exp (z * (s : ℂ)) =
        Complex.exp ((z + 3) * (s : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      ring
    push_cast
    rw [← h2, ← h3]
    ring
  rw [hcongr]
  have hint2 : IntervalIntegrable
      (fun s : ℝ => ((3 / 5 : ℂ) / (N : ℂ) ^ 2) * Complex.exp ((z + 2) * (s : ℂ)))
      volume (1 / 2) L := by
    have hc : Continuous (fun s : ℝ =>
        ((3 / 5 : ℂ) / (N : ℂ) ^ 2) * Complex.exp ((z + 2) * (s : ℂ))) := by fun_prop
    exact hc.intervalIntegrable _ _
  have hint3 : IntervalIntegrable
      (fun s : ℝ => ((3 / 5 : ℂ) / (N : ℂ) ^ 3) * Complex.exp ((z + 3) * (s : ℂ)))
      volume (1 / 2) L := by
    have hc : Continuous (fun s : ℝ =>
        ((3 / 5 : ℂ) / (N : ℂ) ^ 3) * Complex.exp ((z + 3) * (s : ℂ))) := by fun_prop
    exact hc.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hint2 hint3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cexp_mul_ofReal hz2, integral_cexp_mul_ofReal hz3]
  have hexpL : Complex.exp (L : ℂ) = (N : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hNp, Complex.ofReal_natCast]
  have hexp2L : Complex.exp ((z + 2) * (L : ℂ)) =
      Complex.exp (z * (L : ℂ)) * (N : ℂ) ^ 2 := by
    rw [show (z + 2) * (L : ℂ) = z * (L : ℂ) + ((L : ℂ) + (L : ℂ)) by ring,
      Complex.exp_add, Complex.exp_add, hexpL]
    ring
  have hexp3L : Complex.exp ((z + 3) * (L : ℂ)) =
      Complex.exp (z * (L : ℂ)) * (N : ℂ) ^ 3 := by
    rw [show (z + 3) * (L : ℂ) = z * (L : ℂ) + ((L : ℂ) + ((L : ℂ) + (L : ℂ))) by ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_add, hexpL]
    ring
  have hhalf2 : (z + 2) * ((1 / 2 : ℝ) : ℂ) = (z + 2) / 2 := by push_cast; ring
  have hhalf3 : (z + 3) * ((1 / 2 : ℝ) : ℂ) = (z + 3) / 2 := by push_cast; ring
  rw [hexp2L, hexp3L, hhalf2, hhalf3]
  field_simp [hNc, hz2, hz3]
  ring

theorem hKern_lap_critical_bound {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) {z : ℂ} (hz : z.re = 1 / 2) :
    ‖lap (hKern N (deltaOf N)) z‖ ≤
      (3 / 5 : ℝ) * Real.sqrt (N : ℝ) / ‖(z + 2) * (z + 3)‖ +
        (25 / (N : ℝ)) / ((1 / 2 : ℝ) ^ 2 + z.im ^ 2) := by
  set δ := deltaOf N
  set L := Real.log (N : ℝ)
  have hδ : 0 < δ := deltaOf_pos hN
  have hNp : (0 : ℝ) < (N : ℝ) := N_pos hN
  have hNg : (4 * 10 ^ 18 : ℝ) ≤ (N : ℝ) := N_ge_real hN
  have hz0 : z ≠ 0 := by
    intro h
    have : z.re = 0 := by simp [h]
    linarith
  have hz2 : z + 2 ≠ 0 := by
    intro h
    have : (z + 2).re = 0 := by simp [h]
    simp only [Complex.add_re, Complex.re_ofNat] at this
    linarith
  have hz3 : z + 3 ≠ 0 := by
    intro h
    have : (z + 3).re = 0 := by simp [h]
    simp only [Complex.add_re, Complex.re_ofNat] at this
    linarith
  have hznorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hznorm_sq : ‖z‖ ^ 2 = (1 / 2 : ℝ) ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz]
    ring
  have hnorm_le2 : ‖z‖ ≤ ‖z + 2‖ := by
    have hsq : ‖z‖ ^ 2 ≤ ‖z + 2‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, hz]
      nlinarith
    nlinarith [norm_nonneg z, norm_nonneg (z + 2)]
  have hnorm_le3 : ‖z‖ ≤ ‖z + 3‖ := by
    have hsq : ‖z‖ ^ 2 ≤ ‖z + 3‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.re_ofNat, Complex.im_ofNat, hz]
      nlinarith
    nlinarith [norm_nonneg z, norm_nonneg (z + 3)]
  have hbf1 : ‖boxFactor δ z‖ ≤ 1 := norm_boxFactor_le_one hδ (by linarith)
  have hbf2 : ‖boxFactor δ z‖ ≤ 8 * (N : ℝ) / ‖z‖ := by
    have hraw := norm_boxFactor_le_div_norm hδ hz0
    have hmax : max 0 (-δ * z.re) = 0 := max_eq_left (by nlinarith)
    rw [hmax, Real.exp_zero, mul_one] at hraw
    have heq : 2 / (δ * ‖z‖) = 8 * (N : ℝ) / ‖z‖ := by
      simp only [δ, deltaOf]
      field_simp [hNp.ne', hznorm_pos.ne']
      ring
    linarith
  have hbf_sq_one : ‖(boxFactor δ z) ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    nlinarith [norm_nonneg (boxFactor δ z)]
  have hbf_sq_decay : ‖(boxFactor δ z) ^ 2‖ ≤ 8 * (N : ℝ) / ‖z‖ := by
    rw [norm_pow, sq]
    calc ‖boxFactor δ z‖ * ‖boxFactor δ z‖
        ≤ 1 * (8 * (N : ℝ) / ‖z‖) :=
          mul_le_mul hbf1 hbf2 (norm_nonneg _) (by norm_num)
      _ = 8 * (N : ℝ) / ‖z‖ := one_mul _
  rw [lap_hKern_eq hN, lap_f0_eq hN hz2 hz3]
  set M1 : ℂ := (3 / 5 : ℂ) * Complex.exp (z * (L : ℂ)) / ((z + 2) * (z + 3))
  set E1 : ℂ := (3 / 5 : ℂ) * Complex.exp ((z + 2) / 2) / ((N : ℂ) ^ 2 * (z + 2))
  set E2 : ℂ := (3 / 5 : ℂ) * Complex.exp ((z + 3) / 2) / ((N : ℂ) ^ 3 * (z + 3))
  have hsplit : (M1 - E1 + E2) * (boxFactor δ z) ^ 2 =
      M1 * (boxFactor δ z) ^ 2 - E1 * (boxFactor δ z) ^ 2 + E2 * (boxFactor δ z) ^ 2 := by ring
  rw [hsplit]
  have htri : ‖M1 * (boxFactor δ z) ^ 2 - E1 * (boxFactor δ z) ^ 2 + E2 * (boxFactor δ z) ^ 2‖ ≤
      ‖M1 * (boxFactor δ z) ^ 2‖ + ‖E1 * (boxFactor δ z) ^ 2‖ + ‖E2 * (boxFactor δ z) ^ 2‖ := by
    calc ‖M1 * (boxFactor δ z) ^ 2 - E1 * (boxFactor δ z) ^ 2 + E2 * (boxFactor δ z) ^ 2‖
        ≤ ‖M1 * (boxFactor δ z) ^ 2 - E1 * (boxFactor δ z) ^ 2‖ + ‖E2 * (boxFactor δ z) ^ 2‖ :=
          norm_add_le _ _
      _ ≤ ‖M1 * (boxFactor δ z) ^ 2‖ + ‖E1 * (boxFactor δ z) ^ 2‖ + ‖E2 * (boxFactor δ z) ^ 2‖ := by
          gcongr
          exact norm_sub_le _ _
  have hM1_norm : ‖M1‖ = (3 / 5 : ℝ) * Real.sqrt (N : ℝ) / ‖(z + 2) * (z + 3)‖ := by
    simp only [M1, norm_div, norm_mul, Complex.norm_exp, Complex.norm_ofNat]
    have hre : (z * (L : ℂ)).re = L / 2 := by simp [hz]; ring
    have hsqrt : Real.exp (L / 2) = Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (Real.exp_pos _).le, ← Real.exp_nat_mul]
      have hmul : ((2 : ℕ) : ℝ) * (L / 2) = L := by push_cast; ring
      rw [hmul, Real.exp_log hNp]
    rw [hre, hsqrt]
  have hM1_bd : ‖M1 * (boxFactor δ z) ^ 2‖ ≤
      (3 / 5 : ℝ) * Real.sqrt (N : ℝ) / ‖(z + 2) * (z + 3)‖ := by
    rw [norm_mul, hM1_norm]
    calc (3 / 5 : ℝ) * Real.sqrt (N : ℝ) / ‖(z + 2) * (z + 3)‖ * ‖(boxFactor δ z) ^ 2‖
        ≤ (3 / 5 : ℝ) * Real.sqrt (N : ℝ) / ‖(z + 2) * (z + 3)‖ * 1 :=
          mul_le_mul_of_nonneg_left hbf_sq_one (by positivity)
      _ = (3 / 5 : ℝ) * Real.sqrt (N : ℝ) / ‖(z + 2) * (z + 3)‖ := mul_one _
  have hE1_bd : ‖E1 * (boxFactor δ z) ^ 2‖ ≤ (96 / 5 : ℝ) / ((N : ℝ) * ‖z‖ ^ 2) := by
    rw [norm_mul]
    have hE1 : ‖E1‖ ≤ (12 / 5 : ℝ) / ((N : ℝ) ^ 2 * ‖z‖) := by
      simp only [E1, norm_div, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_natCast,
        Complex.norm_ofNat]
      have hre : ((z + 2) / 2).re = 5 / 4 := by
        simp [Complex.div_ofNat_re, hz]
        norm_num
      rw [hre]
      calc (3 / 5 : ℝ) * Real.exp (5 / 4 : ℝ) / ((N : ℝ) ^ 2 * ‖z + 2‖)
          ≤ (3 / 5 : ℝ) * 4 / ((N : ℝ) ^ 2 * ‖z‖) := by
            apply div_le_div₀ (by norm_num)
            · linarith [exp_five_quarters_lt_four]
            · positivity
            · exact mul_le_mul_of_nonneg_left hnorm_le2 (by positivity)
        _ = (12 / 5 : ℝ) / ((N : ℝ) ^ 2 * ‖z‖) := by ring
    calc ‖E1‖ * ‖(boxFactor δ z) ^ 2‖
        ≤ ((12 / 5 : ℝ) / ((N : ℝ) ^ 2 * ‖z‖)) * (8 * (N : ℝ) / ‖z‖) :=
          mul_le_mul hE1 hbf_sq_decay (norm_nonneg _) (by positivity)
      _ = (96 / 5 : ℝ) / ((N : ℝ) * ‖z‖ ^ 2) := by
          field_simp [hNp.ne', hznorm_pos.ne']
          ring
  have hE2_bd : ‖E2 * (boxFactor δ z) ^ 2‖ ≤ 1 / ((N : ℝ) * ‖z‖ ^ 2) := by
    rw [norm_mul]
    have hE2 : ‖E2‖ ≤ (27 / 5 : ℝ) / ((N : ℝ) ^ 3 * ‖z‖) := by
      simp only [E2, norm_div, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_natCast,
        Complex.norm_ofNat]
      have hre : ((z + 3) / 2).re = 7 / 4 := by
        simp [Complex.div_ofNat_re, hz]
        norm_num
      rw [hre]
      calc (3 / 5 : ℝ) * Real.exp (7 / 4 : ℝ) / ((N : ℝ) ^ 3 * ‖z + 3‖)
          ≤ (3 / 5 : ℝ) * 9 / ((N : ℝ) ^ 3 * ‖z‖) := by
            apply div_le_div₀ (by norm_num)
            · linarith [exp_seven_quarters_lt_nine]
            · positivity
            · exact mul_le_mul_of_nonneg_left hnorm_le3 (by positivity)
        _ = (27 / 5 : ℝ) / ((N : ℝ) ^ 3 * ‖z‖) := by ring
    calc ‖E2‖ * ‖(boxFactor δ z) ^ 2‖
        ≤ ((27 / 5 : ℝ) / ((N : ℝ) ^ 3 * ‖z‖)) * (8 * (N : ℝ) / ‖z‖) :=
          mul_le_mul hE2 hbf_sq_decay (norm_nonneg _) (by positivity)
      _ = ((216 / 5 : ℝ) / (N : ℝ)) / ((N : ℝ) * ‖z‖ ^ 2) := by
          field_simp [hNp.ne', hznorm_pos.ne']
          ring
      _ ≤ 1 / ((N : ℝ) * ‖z‖ ^ 2) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          rw [div_le_one hNp]
          linarith
  have hE_sum : (96 / 5 : ℝ) / ((N : ℝ) * ‖z‖ ^ 2) + 1 / ((N : ℝ) * ‖z‖ ^ 2) ≤
      (25 / (N : ℝ)) / ((1 / 2 : ℝ) ^ 2 + z.im ^ 2) := by
    rw [← hznorm_sq, show (25 / (N : ℝ)) / ‖z‖ ^ 2 = 25 / ((N : ℝ) * ‖z‖ ^ 2) by rw [div_div],
      ← add_div]
    apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
  linarith

theorem hKern_lap_one_bound {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) :
    ‖lap (hKern N (deltaOf N)) 1 - (N : ℂ) / 20‖ ≤ 2 := by
  set δ := deltaOf N
  have hδ : 0 < δ := deltaOf_pos hN
  have hNp : (0 : ℝ) < (N : ℝ) := N_pos hN
  have hNg : (4 * 10 ^ 18 : ℝ) ≤ (N : ℝ) := N_ge_real hN
  have hz2 : (1 : ℂ) + 2 ≠ 0 := by norm_num
  have hz3 : (1 : ℂ) + 3 ≠ 0 := by norm_num
  have hlap1 : lap (f0 N) 1 - (N : ℂ) / 20 =
      -(3 / 5 : ℂ) * Complex.exp (3 / 2 : ℂ) / ((N : ℂ) ^ 2 * 3) +
        (3 / 5 : ℂ) * Complex.exp (2 : ℂ) / ((N : ℂ) ^ 3 * 4) := by
    rw [lap_f0_eq hN hz2 hz3]
    have hexp : Complex.exp (1 * (Real.log (N : ℝ) : ℂ)) = (N : ℂ) := by
      rw [one_mul, ← Complex.ofReal_exp, Real.exp_log hNp, Complex.ofReal_natCast]
    rw [hexp]
    norm_num
    ring
  have hf0_err : ‖lap (f0 N) 1 - (N : ℂ) / 20‖ ≤ 1 := by
    rw [hlap1]
    have htri : ‖-(3 / 5 : ℂ) * Complex.exp (3 / 2 : ℂ) / ((N : ℂ) ^ 2 * 3) +
        (3 / 5 : ℂ) * Complex.exp (2 : ℂ) / ((N : ℂ) ^ 3 * 4)‖ ≤
        ‖-(3 / 5 : ℂ) * Complex.exp (3 / 2 : ℂ) / ((N : ℂ) ^ 2 * 3)‖ +
        ‖(3 / 5 : ℂ) * Complex.exp (2 : ℂ) / ((N : ℂ) ^ 3 * 4)‖ := norm_add_le _ _
    have ht1 : ‖-(3 / 5 : ℂ) * Complex.exp (3 / 2 : ℂ) / ((N : ℂ) ^ 2 * 3)‖ ≤ 1 / 2 := by
      simp only [norm_div, norm_mul, norm_neg, norm_pow, Complex.norm_exp, Complex.norm_natCast,
        Complex.norm_ofNat]
      have hre : ((3 / 2 : ℂ)).re = (3 / 2 : ℝ) := by norm_num
      rw [hre]
      rw [div_le_iff₀ (by positivity)]
      nlinarith [exp_three_halves_lt_nine]
    have ht2 : ‖(3 / 5 : ℂ) * Complex.exp (2 : ℂ) / ((N : ℂ) ^ 3 * 4)‖ ≤ 1 / 2 := by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_natCast,
        Complex.norm_ofNat]
      have hre : ((2 : ℂ)).re = (2 : ℝ) := by norm_num
      rw [hre]
      rw [div_le_iff₀ (by positivity)]
      have hN3 : (4 * 10 ^ 18 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by gcongr
      nlinarith [exp_two_lt_nine]
    linarith
  have hf0_norm : ‖lap (f0 N) 1‖ ≤ (N : ℝ) / 20 + 1 := by
    have h := norm_add_le (lap (f0 N) 1 - (N : ℂ) / 20) ((N : ℂ) / 20)
    rw [sub_add_cancel] at h
    have hN20 : ‖(N : ℂ) / 20‖ = (N : ℝ) / 20 := by
      rw [norm_div, Complex.norm_natCast]
      norm_num
    linarith
  have hbf_sq_err : ‖(boxFactor δ 1) ^ 2 - 1‖ ≤ 2 * δ := by
    have hfac : (boxFactor δ 1) ^ 2 - 1 = (boxFactor δ 1 - 1) * (boxFactor δ 1 + 1) := by ring
    rw [hfac, norm_mul]
    have h1 : ‖boxFactor δ 1 - 1‖ ≤ δ := norm_boxFactor_one_sub_one hδ
    have h2 : ‖boxFactor δ 1 + 1‖ ≤ 2 := by
      calc ‖boxFactor δ 1 + 1‖ ≤ ‖boxFactor δ 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by
            have := norm_boxFactor_le_one hδ (z := 1) (by norm_num)
            simp only [norm_one]
            linarith
        _ = 2 := by norm_num
    calc ‖boxFactor δ 1 - 1‖ * ‖boxFactor δ 1 + 1‖
        ≤ δ * 2 := mul_le_mul h1 h2 (norm_nonneg _) hδ.le
      _ = 2 * δ := by ring
  rw [lap_hKern_eq hN]
  have hsplit : lap (f0 N) 1 * (boxFactor δ 1) ^ 2 - (N : ℂ) / 20 =
      lap (f0 N) 1 * ((boxFactor δ 1) ^ 2 - 1) + (lap (f0 N) 1 - (N : ℂ) / 20) := by ring
  rw [hsplit]
  have htri := norm_add_le (lap (f0 N) 1 * ((boxFactor δ 1) ^ 2 - 1)) (lap (f0 N) 1 - (N : ℂ) / 20)
  rw [norm_mul] at htri
  have hprod : ‖lap (f0 N) 1‖ * ‖(boxFactor δ 1) ^ 2 - 1‖ ≤ 1 := by
    have h2δ : 2 * δ = 1 / (2 * (N : ℝ)) := by
      simp only [δ, deltaOf]
      field_simp [hNp.ne']
      ring
    calc ‖lap (f0 N) 1‖ * ‖(boxFactor δ 1) ^ 2 - 1‖
        ≤ ((N : ℝ) / 20 + 1) * (2 * δ) :=
          mul_le_mul hf0_norm hbf_sq_err (norm_nonneg _) (by positivity)
      _ = ((N : ℝ) / 20 + 1) * (1 / (2 * (N : ℝ))) := by rw [h2δ]
      _ = 1 / 40 + 1 / (2 * (N : ℝ)) := by field_simp [hNp.ne']; ring
      _ ≤ 1 := by
          have : 1 / (2 * (N : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
  linarith

theorem hKern_cubic_decay {N : ℕ} (hN : 4 * 10 ^ 18 ≤ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ,
      ‖lap (hKern N (deltaOf N)) z‖ ≤
        C * Real.exp (max (z.re * (1 / 4)) (z.re * Real.log (N : ℝ))) / (1 + |z.im| ^ 3) := by
  set δ := deltaOf N
  set L := Real.log (N : ℝ)
  have hδ : 0 < δ := deltaOf_pos hN
  have hNp : (0 : ℝ) < (N : ℝ) := N_pos hN
  have hNg : (4 * 10 ^ 18 : ℝ) ≤ (N : ℝ) := N_ge_real hN
  have hlog : (1 / 2 : ℝ) < L := half_lt_log_N hN
  set C : ℝ := max ((8 / 45 : ℝ) * L) (16 / δ ^ 2)
  refine ⟨C, le_trans (by positivity : (0 : ℝ) ≤ 16 / δ ^ 2) (le_max_right _ _), fun z => ?_⟩
  set E : ℝ := Real.exp (max (z.re * (1 / 4)) (z.re * L))
  have hE_pos : 0 < E := Real.exp_pos _
  by_cases him : |z.im| ≤ 1
  · have hden : 1 + |z.im| ^ 3 ≤ 2 := by
      have h3 : |z.im| ^ 3 ≤ 1 := by
        have h0 : 0 ≤ |z.im| := abs_nonneg _
        nlinarith [sq_nonneg |z.im|]
      linarith
    have htriv := norm_lap_hKern_trivial hN z
    have hC1 : (8 / 45 : ℝ) * L ≤ C := le_max_left _ _
    have hden_pos : 0 < 1 + |z.im| ^ 3 := by positivity
    rw [le_div_iff₀ hden_pos]
    calc ‖lap (hKern N δ) z‖ * (1 + |z.im| ^ 3)
        ≤ ((4 / 45 : ℝ) * L * E) * 2 :=
          mul_le_mul htriv hden hden_pos.le (by positivity)
      _ = ((8 / 45 : ℝ) * L) * E := by ring
      _ ≤ C * E := mul_le_mul_of_nonneg_right hC1 hE_pos.le
  · push Not at him
    have him_pos : 0 < |z.im| := by linarith
    have him_ne : z.im ≠ 0 := abs_pos.mp him_pos
    have hz2 : z + 2 ≠ 0 := by
      intro h
      have : (z + 2).im = 0 := by simp [h]
      simp only [Complex.add_im, Complex.im_ofNat, add_zero] at this
      exact him_ne this
    have hz3 : z + 3 ≠ 0 := by
      intro h
      have : (z + 3).im = 0 := by simp [h]
      simp only [Complex.add_im, Complex.im_ofNat, add_zero] at this
      exact him_ne this
    have hnorm2 : |z.im| ≤ ‖z + 2‖ := by
      have h := Complex.abs_im_le_norm (z + 2)
      simpa using h
    have hnorm3 : |z.im| ≤ ‖z + 3‖ := by
      have h := Complex.abs_im_le_norm (z + 3)
      simpa using h
    have hbf := norm_boxFactor_le_div_abs_im hδ him_ne
    have hbf_sq : ‖(boxFactor δ z) ^ 2‖ ≤
        (4 / δ ^ 2) * Real.exp (max 0 (-2 * δ * z.re)) / |z.im| ^ 2 := by
      rw [norm_pow]
      have hsq : ‖boxFactor δ z‖ ^ 2 ≤
          (2 * Real.exp (max 0 (-δ * z.re)) / (δ * |z.im|)) ^ 2 := by
        gcongr
      have hexp_sq : (Real.exp (max 0 (-δ * z.re))) ^ 2 =
          Real.exp (max 0 (-2 * δ * z.re)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        rcases le_total 0 (-δ * z.re) with h | h
        · rw [max_eq_right h, max_eq_right (by linarith)]
          ring
        · rw [max_eq_left h, max_eq_left (by linarith)]
          ring
      calc ‖boxFactor δ z‖ ^ 2
          ≤ (2 * Real.exp (max 0 (-δ * z.re)) / (δ * |z.im|)) ^ 2 := hsq
        _ = (4 / δ ^ 2) * (Real.exp (max 0 (-δ * z.re))) ^ 2 / |z.im| ^ 2 := by
            field_simp [hδ.ne', him_pos.ne']
            ring
        _ = (4 / δ ^ 2) * Real.exp (max 0 (-2 * δ * z.re)) / |z.im| ^ 2 := by rw [hexp_sq]
    set E0 : ℝ := Real.exp (max (z.re * (1 / 2)) (z.re * L))
    have hf0_bd : ‖lap (f0 N) z‖ ≤ 2 * E0 / |z.im| := by
      rw [lap_f0_eq hN hz2 hz3]
      set T1 : ℂ := (3 / 5 : ℂ) * Complex.exp (z * (L : ℂ)) / ((z + 2) * (z + 3))
      set T2 : ℂ := (3 / 5 : ℂ) * Complex.exp ((z + 2) / 2) / ((N : ℂ) ^ 2 * (z + 2))
      set T3 : ℂ := (3 / 5 : ℂ) * Complex.exp ((z + 3) / 2) / ((N : ℂ) ^ 3 * (z + 3))
      have htri : ‖T1 - T2 + T3‖ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
        calc ‖T1 - T2 + T3‖ ≤ ‖T1 - T2‖ + ‖T3‖ := norm_add_le _ _
          _ ≤ ‖T1‖ + ‖T2‖ + ‖T3‖ := by
              gcongr
              exact norm_sub_le _ _
      have hT1 : ‖T1‖ ≤ (3 / 5 : ℝ) * E0 / |z.im| := by
        simp only [T1, norm_div, norm_mul, Complex.norm_exp, Complex.norm_ofNat]
        have hre : (z * (L : ℂ)).re = z.re * L := by simp
        rw [hre]
        have hexp_le : Real.exp (z.re * L) ≤ E0 := Real.exp_le_exp.mpr (le_max_right _ _)
        have hden_ge : |z.im| ≤ ‖z + 2‖ * ‖z + 3‖ := by
          calc |z.im| = |z.im| * 1 := (mul_one _).symm
            _ ≤ ‖z + 2‖ * ‖z + 3‖ :=
              mul_le_mul hnorm2 (by linarith) (by norm_num) (norm_nonneg _)
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) him_pos hden_ge
      have hT2 : ‖T2‖ ≤ (3 / 5 : ℝ) * E0 / |z.im| := by
        simp only [T2, norm_div, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_natCast,
          Complex.norm_ofNat]
        have hre : ((z + 2) / 2).re = z.re * (1 / 2) + 1 := by
          simp [Complex.div_ofNat_re]
          ring
        rw [hre, Real.exp_add]
        have hexp_le : Real.exp (z.re * (1 / 2)) ≤ E0 := Real.exp_le_exp.mpr (le_max_left _ _)
        have hsmall : Real.exp 1 ≤ (N : ℝ) ^ 2 := by nlinarith [exp_one_lt_three]
        have hnum : (3 / 5 : ℝ) * (Real.exp (z.re * (1 / 2)) * Real.exp 1) ≤
            (3 / 5 : ℝ) * E0 * (N : ℝ) ^ 2 := by
          have h1 : Real.exp (z.re * (1 / 2)) * Real.exp 1 ≤ E0 * (N : ℝ) ^ 2 :=
            mul_le_mul hexp_le hsmall (Real.exp_pos _).le (Real.exp_pos _).le
          linarith
        calc (3 / 5 : ℝ) * (Real.exp (z.re * (1 / 2)) * Real.exp 1) / ((N : ℝ) ^ 2 * ‖z + 2‖)
            ≤ (3 / 5 : ℝ) * E0 * (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 * |z.im|) :=
              div_le_div₀ (by positivity) hnum (by positivity)
                (mul_le_mul_of_nonneg_left hnorm2 (by positivity))
          _ = (3 / 5 : ℝ) * E0 / |z.im| := by field_simp [hNp.ne', him_pos.ne']
      have hT3 : ‖T3‖ ≤ (3 / 5 : ℝ) * E0 / |z.im| := by
        simp only [T3, norm_div, norm_mul, norm_pow, Complex.norm_exp, Complex.norm_natCast,
          Complex.norm_ofNat]
        have hre : ((z + 3) / 2).re = z.re * (1 / 2) + 3 / 2 := by
          simp [Complex.div_ofNat_re]
          ring
        rw [hre, Real.exp_add]
        have hexp_le : Real.exp (z.re * (1 / 2)) ≤ E0 := Real.exp_le_exp.mpr (le_max_left _ _)
        have hsmall : Real.exp (3 / 2 : ℝ) ≤ (N : ℝ) ^ 3 := by
          have hN3 : (4 * 10 ^ 18 : ℝ) ^ 3 ≤ (N : ℝ) ^ 3 := by gcongr
          linarith [exp_three_halves_lt_nine]
        have hnum : (3 / 5 : ℝ) * (Real.exp (z.re * (1 / 2)) * Real.exp (3 / 2 : ℝ)) ≤
            (3 / 5 : ℝ) * E0 * (N : ℝ) ^ 3 := by
          have h1 : Real.exp (z.re * (1 / 2)) * Real.exp (3 / 2 : ℝ) ≤ E0 * (N : ℝ) ^ 3 :=
            mul_le_mul hexp_le hsmall (Real.exp_pos _).le (Real.exp_pos _).le
          linarith
        calc (3 / 5 : ℝ) * (Real.exp (z.re * (1 / 2)) * Real.exp (3 / 2 : ℝ)) /
              ((N : ℝ) ^ 3 * ‖z + 3‖)
            ≤ (3 / 5 : ℝ) * E0 * (N : ℝ) ^ 3 / ((N : ℝ) ^ 3 * |z.im|) :=
              div_le_div₀ (by positivity) hnum (by positivity)
                (mul_le_mul_of_nonneg_left hnorm3 (by positivity))
          _ = (3 / 5 : ℝ) * E0 / |z.im| := by field_simp [hNp.ne', him_pos.ne']
      have hsum : (3 / 5 : ℝ) * E0 / |z.im| + (3 / 5 : ℝ) * E0 / |z.im| +
          (3 / 5 : ℝ) * E0 / |z.im| ≤ 2 * E0 / |z.im| := by
        have hE0 : 0 ≤ E0 / |z.im| := by positivity
        linarith [show (3 / 5 : ℝ) * E0 / |z.im| = (3 / 5 : ℝ) * (E0 / |z.im|) by ring,
          show 2 * E0 / |z.im| = 2 * (E0 / |z.im|) by ring]
      linarith
    have hexp_comb : E0 * Real.exp (max 0 (-2 * δ * z.re)) ≤ E := by
      simp only [E0, E]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      rcases le_total 0 z.re with hz | hz
      · rw [max_eq_right (mul_le_mul_of_nonneg_left hlog.le hz),
          max_eq_left (by nlinarith : -2 * δ * z.re ≤ 0), add_zero]
        exact le_max_right _ _
      · rw [max_eq_left (mul_le_mul_of_nonpos_left hlog.le hz),
          max_eq_right (by nlinarith : 0 ≤ -2 * δ * z.re)]
        have h2δ := two_deltaOf_le_quarter hN
        have hle : z.re * (1 / 2) + -2 * δ * z.re ≤ z.re * (1 / 4) := by
          have : z.re * (1 / 2) + -2 * δ * z.re = z.re * (1 / 2 - 2 * δ) := by ring
          rw [this]
          exact mul_le_mul_of_nonpos_left (by linarith) hz
        exact le_trans hle (le_max_left _ _)
    rw [lap_hKern_eq hN, norm_mul]
    have hprod : ‖lap (f0 N) z‖ * ‖(boxFactor δ z) ^ 2‖ ≤ (8 / δ ^ 2) * E / |z.im| ^ 3 := by
      calc ‖lap (f0 N) z‖ * ‖(boxFactor δ z) ^ 2‖
          ≤ (2 * E0 / |z.im|) * ((4 / δ ^ 2) * Real.exp (max 0 (-2 * δ * z.re)) / |z.im| ^ 2) :=
            mul_le_mul hf0_bd hbf_sq (norm_nonneg _) (by positivity)
        _ = (8 / δ ^ 2) * (E0 * Real.exp (max 0 (-2 * δ * z.re))) / |z.im| ^ 3 := by ring
        _ ≤ (8 / δ ^ 2) * E / |z.im| ^ 3 := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    have hden_le : 1 + |z.im| ^ 3 ≤ 2 * |z.im| ^ 3 := by
      have h1 : (1 : ℝ) ≤ |z.im| ^ 3 := by nlinarith [sq_nonneg |z.im|]
      linarith
    have hC2 : 16 / δ ^ 2 ≤ C := le_max_right _ _
    have hden_pos : 0 < 1 + |z.im| ^ 3 := by positivity
    calc ‖lap (f0 N) z‖ * ‖(boxFactor δ z) ^ 2‖
        ≤ (8 / δ ^ 2) * E / |z.im| ^ 3 := hprod
      _ = (16 / δ ^ 2) * E / (2 * |z.im| ^ 3) := by ring
      _ ≤ (16 / δ ^ 2) * E / (1 + |z.im| ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
      _ ≤ C * E / (1 + |z.im| ^ 3) := by
          apply div_le_div_of_nonneg_right _ hden_pos.le
          exact mul_le_mul_of_nonneg_right hC2 hE_pos.le

end AlcDirectBoxKernel
