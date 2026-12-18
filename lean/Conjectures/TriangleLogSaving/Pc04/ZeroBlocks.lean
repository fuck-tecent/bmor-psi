import Conjectures.TriangleLogSaving.Am110a.Kernel
import Conjectures.Goldbach.MertensGuinandWeilAndLittlewoodS.RiemannZetaZeroCounting
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Conjectures.TriangleLogSaving.Pc04.ZeroBlocks

open MeasureTheory Set Filter Finset AM110Seed AnalyticNumberTheory.RiemannZeta
open scoped Topology

noncomputable section

private lemma sum_union_le_nonneg {α : Type*} [DecidableEq α] {s t : Finset α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

/-! ### Part 1: Elementary Cauchy & bilateral-exponential integrals -/

lemma integral_inv_one_add_sq_sq :
    (∫ u : ℝ, (1 : ℝ) / (1 + u ^ 2) ^ 2) = Real.pi / 2 := by
  let F : ℝ → ℝ := fun u => (u / (1 + u ^ 2) + Real.arctan u) / 2
  have hderiv : ∀ u : ℝ, HasDerivAt F ((1 : ℝ) / (1 + u ^ 2) ^ 2) u := by
    intro u
    have hpos : (1 : ℝ) + u ^ 2 ≠ 0 := by positivity
    have hd : HasDerivAt (fun x : ℝ => (1 : ℝ) + x ^ 2) (2 * u) u := by
      simpa using ((hasDerivAt_id' u).pow 2).const_add (1 : ℝ)
    have h1 : HasDerivAt (fun x : ℝ => x / (1 + x ^ 2))
        ((1 * (1 + u ^ 2) - u * (2 * u)) / (1 + u ^ 2) ^ 2) u :=
      (hasDerivAt_id' u).div hd hpos
    have h2 : HasDerivAt Real.arctan (1 / (1 + u ^ 2)) u := by
      simpa [one_div] using Real.hasDerivAt_arctan u
    have h3 := (h1.add h2).div_const 2
    convert h3 using 1
    field_simp [hpos]
    ring
  have hdiv_top : Tendsto (fun u : ℝ => u / (1 + u ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => (1 : ℝ) / u) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hdiv_bot : Tendsto (fun u : ℝ => u / (1 + u ^ 2)) atBot (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => -(u / (1 + u ^ 2))) atTop (𝓝 0) := by
      simpa using hdiv_top.neg
    have h2 := h1.comp tendsto_neg_atBot_atTop
    refine h2.congr fun u => ?_
    dsimp [Function.comp]
    ring
  have harc_top : Tendsto Real.arctan atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have harc_bot : Tendsto Real.arctan atBot (𝓝 (-(Real.pi / 2))) :=
    Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds
  have hF_top : Tendsto F atTop (𝓝 (Real.pi / 4)) := by
    have h := (hdiv_top.add harc_top).div_const 2
    convert h using 2
    ring
  have hF_bot : Tendsto F atBot (𝓝 (-(Real.pi / 4))) := by
    have h := (hdiv_bot.add harc_bot).div_const 2
    convert h using 2
    ring
  have hint : Integrable (fun u : ℝ => (1 : ℝ) / (1 + u ^ 2) ^ 2) := by
    have hcont : Continuous (fun u : ℝ => (1 : ℝ) / (1 + u ^ 2) ^ 2) :=
      continuous_const.div ((continuous_const.add (continuous_id.pow 2)).pow 2)
        (fun u => ne_of_gt (by positivity : 0 < (1 + u ^ 2) ^ 2))
    have hbase : Integrable (fun u : ℝ => (1 : ℝ) / (1 + u ^ 2)) := by
      simpa [one_div] using integrable_inv_one_add_sq
    refine hbase.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [sq_nonneg u]
  rw [integral_of_hasDerivAt_of_tendsto hderiv hint hF_bot hF_top]
  ring

lemma integral_four_add_sq (a : ℝ) :
    (∫ t : ℝ, (1 : ℝ) / (4 + (t - a) ^ 2)) = Real.pi / 2 := by
  rw [integral_sub_right_eq_self (fun t : ℝ => (1 : ℝ) / (4 + t ^ 2)) a]
  have hsub : (∫ t : ℝ, (1 : ℝ) / (4 + t ^ 2)) =
      (1 / 2 : ℝ) * (∫ u : ℝ, (1 : ℝ) / (1 + u ^ 2)) := by
    have h := Measure.integral_comp_mul_left (fun t : ℝ => (1 : ℝ) / (4 + t ^ 2)) (a := (2 : ℝ))
    simp only [smul_eq_mul] at h
    have heq : (fun u : ℝ => (1 : ℝ) / (4 + (2 * u) ^ 2)) =
        fun u : ℝ => (1 / 4 : ℝ) * ((1 : ℝ) / (1 + u ^ 2)) := by
      ext u; field_simp; ring
    rw [heq, integral_const_mul] at h
    have h2 : |(2 : ℝ)⁻¹| = 1 / 2 := by norm_num
    rw [h2] at h
    linarith
  rw [hsub]
  have hpi : (∫ u : ℝ, (1 : ℝ) / (1 + u ^ 2)) = Real.pi := by
    simp [one_div]
  rw [hpi]
  ring

lemma integrable_cauchy_shift (a : ℝ) :
    Integrable (fun t : ℝ => (1 : ℝ) / (4 + (t - a) ^ 2)) := by
  have hbase : Integrable (fun t : ℝ => (1 : ℝ) / (4 + t ^ 2)) := by
    have hcont : Continuous (fun t : ℝ => (1 : ℝ) / (4 + t ^ 2)) :=
      continuous_const.div (continuous_const.add (continuous_id.pow 2))
        (fun t => ne_of_gt (by positivity : 0 < 4 + t ^ 2))
    have h1 : Integrable (fun t : ℝ => (1 : ℝ) / (1 + t ^ 2)) := by
      simpa [one_div] using integrable_inv_one_add_sq
    refine h1.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  exact hbase.comp_sub_right a

private def logRatDeriv (d t : ℝ) : ℝ :=
  2 * t / (4 + t ^ 2) - 2 * (t - d) / (4 + (t - d) ^ 2)

private lemma integrable_logRatDeriv (d : ℝ) : Integrable (logRatDeriv d) := by
  have hcont : Continuous (logRatDeriv d) := by
    unfold logRatDeriv
    have h1 : Continuous (fun t : ℝ => 2 * t / (4 + t ^ 2)) :=
      (continuous_const.mul continuous_id).div (continuous_const.add (continuous_id.pow 2))
        (fun t => ne_of_gt (by positivity : 0 < 4 + t ^ 2))
    have h2 : Continuous (fun t : ℝ => 2 * (t - d) / (4 + (t - d) ^ 2)) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).div
        (continuous_const.add ((continuous_id.sub continuous_const).pow 2))
        (fun t => ne_of_gt (by positivity : 0 < 4 + (t - d) ^ 2))
    exact h1.sub h2
  have h0 : Integrable (fun t : ℝ => (1 : ℝ) / (4 + t ^ 2)) := by
    simpa using integrable_cauchy_shift 0
  have hdom : Integrable (fun t : ℝ =>
      (2 * |d| + 2 * d ^ 2) * ((1 : ℝ) / (4 + t ^ 2) + (1 : ℝ) / (4 + (t - d) ^ 2))) :=
    (h0.add (integrable_cauchy_shift d)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
  have halg : logRatDeriv d t =
      (8 * d - 2 * d * t ^ 2 + 2 * d ^ 2 * t) / ((4 + t ^ 2) * (4 + (t - d) ^ 2)) := by
    unfold logRatDeriv
    have ha : (4 : ℝ) + t ^ 2 ≠ 0 := by positivity
    have hb : (4 : ℝ) + (t - d) ^ 2 ≠ 0 := by positivity
    field_simp [ha, hb]
    ring
  rw [Real.norm_eq_abs, halg, abs_div, abs_of_pos (by positivity : 0 < (4 + t ^ 2) * (4 + (t - d) ^ 2))]
  have hnum : |8 * d - 2 * d * t ^ 2 + 2 * d ^ 2 * t| ≤
      (2 * |d| + 2 * d ^ 2) * ((4 + (t - d) ^ 2) + (4 + t ^ 2)) := by
    have h1 : |8 * d - 2 * d * t ^ 2 + 2 * d ^ 2 * t| ≤ 8 * |d| + 2 * |d| * t ^ 2 + 2 * d ^ 2 * |t| := by
      have ht1 := abs_add_le (8 * d - 2 * d * t ^ 2) (2 * d ^ 2 * t)
      have ht2 := abs_sub (8 * d) (2 * d * t ^ 2)
      have ha1 : |8 * d| = 8 * |d| := by rw [abs_mul, abs_of_pos (by norm_num)]
      have ha2 : |2 * d * t ^ 2| = 2 * |d| * t ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num), abs_of_nonneg (sq_nonneg t)]
      have ha3 : |2 * d ^ 2 * t| = 2 * d ^ 2 * |t| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
      linarith
    have ht_le : |t| ≤ 4 + t ^ 2 := by
      have hsq : 0 ≤ (|t| - 1) ^ 2 := sq_nonneg _
      have habs : |t| ^ 2 = t ^ 2 := sq_abs t
      nlinarith
    nlinarith [abs_nonneg d, sq_nonneg (t - d), sq_nonneg t, sq_nonneg d]
  calc
    |8 * d - 2 * d * t ^ 2 + 2 * d ^ 2 * t| / ((4 + t ^ 2) * (4 + (t - d) ^ 2))
      ≤ (2 * |d| + 2 * d ^ 2) * ((4 + (t - d) ^ 2) + (4 + t ^ 2)) /
          ((4 + t ^ 2) * (4 + (t - d) ^ 2)) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (2 * |d| + 2 * d ^ 2) * ((1 : ℝ) / (4 + t ^ 2) + (1 : ℝ) / (4 + (t - d) ^ 2)) := by
        have ha : (4 : ℝ) + t ^ 2 ≠ 0 := by positivity
        have hb : (4 : ℝ) + (t - d) ^ 2 ≠ 0 := by positivity
        field_simp [ha, hb]

lemma integral_log_ratio_deriv (d : ℝ) : (∫ t : ℝ, logRatDeriv d t) = 0 := by
  let G : ℝ → ℝ := fun t => Real.log ((4 + t ^ 2) / (4 + (t - d) ^ 2))
  have hderiv : ∀ t : ℝ, HasDerivAt G (logRatDeriv d t) t := by
    intro t
    have h1 : 0 < 4 + t ^ 2 := by positivity
    have h2 : 0 < 4 + (t - d) ^ 2 := by positivity
    have hG : G = fun x => Real.log (4 + x ^ 2) - Real.log (4 + (x - d) ^ 2) := by
      ext x
      exact Real.log_div (by positivity) (by positivity)
    rw [hG]
    have ha : HasDerivAt (fun x : ℝ => (4 : ℝ) + x ^ 2) (2 * t) t := by
      simpa using ((hasDerivAt_id' t).pow 2).const_add (4 : ℝ)
    have hb : HasDerivAt (fun x : ℝ => (4 : ℝ) + (x - d) ^ 2) (2 * (t - d)) t := by
      have hsub : HasDerivAt (fun x : ℝ => x - d) 1 t := (hasDerivAt_id' t).sub_const d
      simpa using (hsub.pow 2).const_add (4 : ℝ)
    exact (ha.log h1.ne').sub (hb.log h2.ne')
  have hratio_top : Tendsto (fun t : ℝ => (4 + t ^ 2) / (4 + (t - d) ^ 2)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ => (1 : ℝ) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have hinv2 : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 2) atTop (𝓝 0) := by
      simpa [mul_one, sq] using hinv.mul hinv
    have hnum : Tendsto (fun t : ℝ => 4 * ((1 : ℝ) / t ^ 2) + 1) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.mul hinv2).add (tendsto_const_nhds (x := (1 : ℝ)))
    have hden : Tendsto (fun t : ℝ => 4 * ((1 : ℝ) / t ^ 2) + (1 - d * ((1 : ℝ) / t)) ^ 2)
        atTop (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ => (4 : ℝ) * ((1 : ℝ) / t ^ 2)) atTop (𝓝 ((4 : ℝ) * 0)) :=
        tendsto_const_nhds.mul hinv2
      have h2 : Tendsto (fun t : ℝ => ((1 : ℝ) - d * ((1 : ℝ) / t)) ^ 2) atTop (𝓝 ((1 - d * 0) ^ 2)) :=
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).pow 2)
      simpa using h1.add h2
    have hdiv : Tendsto (fun t : ℝ => (4 * ((1 : ℝ) / t ^ 2) + 1) /
        (4 * ((1 : ℝ) / t ^ 2) + (1 - d * ((1 : ℝ) / t)) ^ 2)) atTop (𝓝 1) := by
      have hd := hnum.div hden one_ne_zero
      rw [div_one] at hd
      exact hd
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ht.ne'
    have hden0 : (4 : ℝ) + (t - d) ^ 2 ≠ 0 := by positivity
    field_simp [ht0, hden0]
  have hratio_bot : Tendsto (fun t : ℝ => (4 + t ^ 2) / (4 + (t - d) ^ 2)) atBot (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ => (1 : ℝ) / t) atBot (𝓝 0) :=
      tendsto_const_nhds.div_atBot tendsto_id
    have hinv2 : Tendsto (fun t : ℝ => (1 : ℝ) / t ^ 2) atBot (𝓝 0) := by
      simpa [mul_one, sq] using hinv.mul hinv
    have hnum : Tendsto (fun t : ℝ => 4 * ((1 : ℝ) / t ^ 2) + 1) atBot (𝓝 1) := by
      simpa using (tendsto_const_nhds.mul hinv2).add (tendsto_const_nhds (x := (1 : ℝ)))
    have hden : Tendsto (fun t : ℝ => 4 * ((1 : ℝ) / t ^ 2) + (1 - d * ((1 : ℝ) / t)) ^ 2)
        atBot (𝓝 1) := by
      have h1 : Tendsto (fun t : ℝ => (4 : ℝ) * ((1 : ℝ) / t ^ 2)) atBot (𝓝 ((4 : ℝ) * 0)) :=
        tendsto_const_nhds.mul hinv2
      have h2 : Tendsto (fun t : ℝ => ((1 : ℝ) - d * ((1 : ℝ) / t)) ^ 2) atBot (𝓝 ((1 - d * 0) ^ 2)) :=
        ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hinv)).pow 2)
      simpa using h1.add h2
    have hdiv : Tendsto (fun t : ℝ => (4 * ((1 : ℝ) / t ^ 2) + 1) /
        (4 * ((1 : ℝ) / t ^ 2) + (1 - d * ((1 : ℝ) / t)) ^ 2)) atBot (𝓝 1) := by
      have hd := hnum.div hden one_ne_zero
      rw [div_one] at hd
      exact hd
    refine hdiv.congr' ?_
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with t ht
    have ht0 : t ≠ 0 := ht.ne
    have hden0 : (4 : ℝ) + (t - d) ^ 2 ≠ 0 := by positivity
    field_simp [ht0, hden0]
  have hG_top : Tendsto G atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_top
    rw [Real.log_one] at h
    exact h
  have hG_bot : Tendsto G atBot (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio_bot
    rw [Real.log_one] at h
    exact h
  rw [integral_of_hasDerivAt_of_tendsto hderiv (integrable_logRatDeriv d) hG_bot hG_top, sub_self]

lemma integral_cauchy_prod (y z : ℝ) :
    (∫ s : ℝ, (4 / (4 + (s - y) ^ 2)) * (4 / (4 + (s - z) ^ 2))) =
      Real.pi * (16 / (16 + (y - z) ^ 2)) := by
  have hshift :
      (∫ s : ℝ, (4 / (4 + (s - y) ^ 2)) * (4 / (4 + (s - z) ^ 2))) =
      ∫ t : ℝ, (4 / (4 + (t - (y - z)) ^ 2)) * (4 / (4 + t ^ 2)) := by
    have h := integral_add_right_eq_self (μ := volume)
      (fun s : ℝ => (4 / (4 + (s - y) ^ 2)) * (4 / (4 + (s - z) ^ 2))) z
    rw [← h]
    congr 1; ext t
    congr 2 <;> ring
  rw [hshift]
  set d : ℝ := y - z
  by_cases hd : d = 0
  · rw [hd]
    simp only [sub_zero, sq, mul_zero, add_zero]
    have hmul : (∫ t : ℝ, (4 / (4 + t * t)) * (4 / (4 + t * t))) =
        2 * (∫ u : ℝ, (1 : ℝ) / (1 + u ^ 2) ^ 2) := by
      have h := Measure.integral_comp_mul_left
        (fun t : ℝ => (4 / (4 + t * t)) * (4 / (4 + t * t))) (a := (2 : ℝ))
      simp only [smul_eq_mul] at h
      have heq : (fun u : ℝ => (4 / (4 + (2 * u) * (2 * u))) * (4 / (4 + (2 * u) * (2 * u)))) =
          fun u : ℝ => (1 : ℝ) / (1 + u ^ 2) ^ 2 := by
        ext u; field_simp; ring
      rw [heq] at h
      have h2 : |(2 : ℝ)⁻¹| = 1 / 2 := by norm_num
      rw [h2] at h
      linarith
    rw [hmul, integral_inv_one_add_sq_sq]
    ring
  · have hpf : ∀ t : ℝ,
        (4 / (4 + (t - d) ^ 2)) * (4 / (4 + t ^ 2)) =
        (16 / (16 + d ^ 2)) * ((1 : ℝ) / (4 + (t - d) ^ 2) + (1 : ℝ) / (4 + t ^ 2)) +
        (16 / (d * (16 + d ^ 2))) * logRatDeriv d t := by
      intro t
      unfold logRatDeriv
      have ha : (4 : ℝ) + t ^ 2 ≠ 0 := by positivity
      have hb : (4 : ℝ) + (t - d) ^ 2 ≠ 0 := by positivity
      have hc : (16 : ℝ) + d ^ 2 ≠ 0 := by positivity
      field_simp [ha, hb, hc, hd]
      ring
    simp_rw [hpf]
    have h0 : Integrable (fun t : ℝ => (1 : ℝ) / (4 + t ^ 2)) := by
      simpa using integrable_cauchy_shift 0
    have hi1 : Integrable (fun t : ℝ =>
        (16 / (16 + d ^ 2)) * ((1 : ℝ) / (4 + (t - d) ^ 2) + (1 : ℝ) / (4 + t ^ 2))) :=
      ((integrable_cauchy_shift d).add h0).const_mul _
    have hi2 : Integrable (fun t : ℝ => (16 / (d * (16 + d ^ 2))) * logRatDeriv d t) :=
      (integrable_logRatDeriv d).const_mul _
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
        integral_log_ratio_deriv d, mul_zero, add_zero,
        integral_add (integrable_cauchy_shift d) h0,
        integral_four_add_sq d]
    have h40 := integral_four_add_sq 0
    simp only [sub_zero] at h40
    rw [h40]
    ring

lemma integral_exp_abs_cos {a : ℝ} (ha : 0 < a) (d : ℝ) :
    (∫ t : ℝ, Real.exp (-a * |t|) * Real.cos (d * t)) = 2 * a / (a ^ 2 + d ^ 2) := by
  let g : ℝ → ℝ := fun t => Real.exp (-a * |t|) * Real.cos (d * t)
  have hg_even : ∀ t, g (-t) = g t := fun t => by simp [g]
  have hg_int_pos : IntegrableOn g (Ioi (0 : ℝ)) := by
    have hcont : Continuous g := by unfold g; fun_prop
    refine (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos ht0]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hg_int_neg : IntegrableOn g (Iio (0 : ℝ)) := by
    have h : IntegrableOn (fun x => g (-x)) (Iio (0 : ℝ)) := by
      simpa only [Set.neg_Ioi, neg_zero] using hg_int_pos.comp_neg
    exact h.congr_fun (fun t _ => hg_even t) measurableSet_Iio
  have hg_int : Integrable g := by
    have hiic : IntegrableOn g (Ioi (0 : ℝ))ᶜ := by
      rw [Set.compl_Ioi, integrableOn_Iic_iff_integrableOn_Iio]
      exact hg_int_neg
    rw [← integrableOn_univ, ← Set.union_compl_self (Ioi (0 : ℝ))]
    exact integrableOn_union.mpr ⟨hg_int_pos, hiic⟩
  have hsplit : (∫ t : ℝ, g t) = 2 * ∫ t in Ioi (0 : ℝ), g t := by
    rw [← integral_add_compl measurableSet_Ioi hg_int, Set.compl_Ioi]
    have hneg_eq : (∫ t in Iic (0 : ℝ), g t) = ∫ t in Ioi (0 : ℝ), g t := by
      have h := integral_comp_neg_Ioi (f := g) (c := (0 : ℝ))
      simp only [neg_zero, hg_even] at h
      exact h.symm
    rw [hneg_eq]; ring
  rw [hsplit]
  have hpos_val : (∫ t in Ioi (0 : ℝ), g t) = a / (a ^ 2 + d ^ 2) := by
    let z : ℂ := ((-a : ℝ) : ℂ) + (d : ℂ) * Complex.I
    have hzre : z.re < 0 := by simp [z, ha]
    have hcexp := integral_exp_mul_complex_Ioi hzre 0
    have hre_eq : ∀ t ∈ Ioi (0 : ℝ),
        g t = (Complex.exp (z * (t : ℂ))).re := by
      intro t ht
      have ht0 : 0 < t := ht
      simp only [g, abs_of_pos ht0, z]
      have hmul : (((-a : ℝ) : ℂ) + (d : ℂ) * Complex.I) * (t : ℂ) =
          ((-a * t : ℝ) : ℂ) + ((d * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hmul, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
      simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hre_eq]
    have hre_int := Complex.reCLM.integral_comp_comm (integrableOn_exp_mul_complex_Ioi hzre 0)
    change ∫ t in Ioi (0 : ℝ), Complex.reCLM (Complex.exp (z * (t : ℂ))) = _
    rw [hre_int, hcexp]
    simp only [Complex.reCLM_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have hnz : (a : ℝ) ^ 2 + d ^ 2 ≠ 0 := by positivity
    have hzne : z ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp [z] at this; linarith
    have hdiv : -(1 : ℂ) / z =
        (((a / (a ^ 2 + d ^ 2) : ℝ) : ℂ) + ((d / (a ^ 2 + d ^ 2) : ℝ) : ℂ) * Complex.I) := by
      rw [div_eq_iff hzne]
      apply Complex.ext
      · simp only [z, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.neg_re, Complex.one_re]
        field_simp [hnz]
        ring
      · simp only [z, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.neg_im, Complex.one_im]
        field_simp [hnz]
        ring
    rw [hdiv]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hpos_val]
  ring

/-! ### Part 2: Unit-interval zeta zero counting and Cauchy tail bounds -/

lemma zeroCountUpTo_zero : (zeroCountUpTo 0 : ℝ) = 0 := by
  have h0 : zeroCountUpTo 0 = 0 := by
    rw [zeroCountUpTo_eq_sum]
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    obtain ⟨hmem, hpos⟩ := Finset.mem_filter.mp hρ
    have hle := ((criticalStripZeros_strip_finite 0 0).mem_toFinset.mp hmem).2.2
    linarith
  exact_mod_cast h0

lemma zeroCountUpTo_mono {a b : ℝ} (hab : a ≤ b) :
    (zeroCountUpTo a : ℝ) ≤ (zeroCountUpTo b : ℝ) := by
  exact_mod_cast (by
    rw [zeroCountUpTo_eq_sum, zeroCountUpTo_eq_sum]
    refine Finset.sum_le_sum_of_subset ?_
    intro ρ hρ
    rw [Finset.mem_filter, (criticalStripZeros_strip_finite 0 a).mem_toFinset] at hρ
    rw [Finset.mem_filter, (criticalStripZeros_strip_finite 0 b).mem_toFinset]
    exact ⟨⟨hρ.1.1, hρ.1.2.1, hρ.1.2.2.trans hab⟩, hρ.2⟩ :
    zeroCountUpTo a ≤ zeroCountUpTo b)

lemma zeroCountUpTo_unit_step :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
      (zeroCountUpTo ((k : ℝ) + 1) : ℝ) - (zeroCountUpTo (k : ℝ) : ℝ) ≤
        C * Real.log ((k : ℝ) + 2) := by
  obtain ⟨c, hc, hRVM⟩ := riemannVonMangoldt_asymptotic
  let R : ℝ := 2 * Real.pi * Real.exp 1
  have hR1 : 1 ≤ R := by
    have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
    have hp := Real.pi_gt_three
    unfold R; nlinarith
  have hRpos : 0 < R := by linarith
  let C0 : ℝ := max (2 * (zeroCountUpTo 2 : ℝ) + 1) (2 * c + 2)
  have hC0_pos : 0 < C0 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨C0, hC0_pos, fun k => ?_⟩
  by_cases hk : k < 2
  · have hk1 : ((k : ℝ) + 1) ≤ 2 := by
      exact_mod_cast (show k + 1 ≤ 2 by omega)
    have hlog : 1 / 2 ≤ Real.log ((k : ℝ) + 2) := by
      have h2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
    have hm := zeroCountUpTo_mono hk1
    have hnn : (0 : ℝ) ≤ (zeroCountUpTo (k : ℝ) : ℝ) := Nat.cast_nonneg _
    have hC0 : 2 * (zeroCountUpTo 2 : ℝ) + 1 ≤ C0 := le_max_left _ _
    nlinarith
  · have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 ≤ k by omega)
    have hkpos : (0 : ℝ) < (k : ℝ) := by linarith
    have hk1 : (2 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hhi := (abs_le.mp (hRVM ((k : ℝ) + 1) hk1)).2
    have hlo := (abs_le.mp (hRVM (k : ℝ) hk2)).1
    have hdiff_log : ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / R) -
        (k : ℝ) * Real.log ((k : ℝ) / R) ≤ Real.log ((k : ℝ) + 2) + 1 := by
      have hsplit : ((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / R) -
          (k : ℝ) * Real.log ((k : ℝ) / R) =
          Real.log (((k : ℝ) + 1) / R) +
          (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
        rw [Real.log_div (by positivity) hRpos.ne', Real.log_div hkpos.ne' hRpos.ne',
            Real.log_div (by positivity) hkpos.ne']
        ring
      rw [hsplit]
      have h1 : Real.log (((k : ℝ) + 1) / R) ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_le_log (by positivity) ((div_le_iff₀ hRpos).mpr (by nlinarith))
      have h2 : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 / (k : ℝ) := by
        have hl := Real.log_le_sub_one_of_pos (show 0 < ((k : ℝ) + 1) / (k : ℝ) by positivity)
        have he : ((k : ℝ) + 1) / (k : ℝ) - 1 = 1 / (k : ℝ) := by field_simp [hkpos.ne']; ring
        linarith
      have h3 : (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ 1 := by
        calc
          (k : ℝ) * Real.log (((k : ℝ) + 1) / (k : ℝ))
            ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left h2 hkpos.le
          _ = 1 := by field_simp [hkpos.ne']
      linarith
    have hlog_ge : 1 / 2 ≤ Real.log ((k : ℝ) + 2) := by
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ (k : ℝ) + 2)]
    have hlog_k : Real.log (k : ℝ) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log hkpos (by linarith)
    have hlog_k1 : Real.log ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hmain : (((k : ℝ) + 1) / (2 * Real.pi)) * Real.log (((k : ℝ) + 1) / R) -
        ((k : ℝ) / (2 * Real.pi)) * Real.log ((k : ℝ) / R) ≤ 2 * Real.log ((k : ℝ) + 2) := by
      have h2pi : (2 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hdiv : (((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / R) -
          (k : ℝ) * Real.log ((k : ℝ) / R)) / (2 * Real.pi) ≤
          (Real.log ((k : ℝ) + 2) + 1) / (2 * Real.pi) :=
        div_le_div_of_nonneg_right hdiff_log (by positivity)
      have hdiv2 : (Real.log ((k : ℝ) + 2) + 1) / (2 * Real.pi) ≤ 2 * Real.log ((k : ℝ) + 2) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      linarith [show (((k : ℝ) + 1) / (2 * Real.pi)) * Real.log (((k : ℝ) + 1) / R) -
          ((k : ℝ) / (2 * Real.pi)) * Real.log ((k : ℝ) / R) =
          (((k : ℝ) + 1) * Real.log (((k : ℝ) + 1) / R) -
            (k : ℝ) * Real.log ((k : ℝ) / R)) / (2 * Real.pi) by ring]
    have hC0 : 2 * c + 2 ≤ C0 := le_max_right _ _
    have hsub : (zeroCountUpTo ((k : ℝ) + 1) : ℝ) - (zeroCountUpTo (k : ℝ) : ℝ) ≤
        2 * Real.log ((k : ℝ) + 2) + c * Real.log ((k : ℝ) + 1) + c * Real.log (k : ℝ) := by
      change (zeroCountUpTo ((k : ℝ) + 1) : ℝ) -
        ((((k : ℝ) + 1) / (2 * Real.pi)) * Real.log (((k : ℝ) + 1) / R) + 7 / 8) ≤
        c * Real.log ((k : ℝ) + 1) at hhi
      change -(c * Real.log (k : ℝ)) ≤ (zeroCountUpTo (k : ℝ) : ℝ) -
        (((k : ℝ) / (2 * Real.pi)) * Real.log ((k : ℝ) / R) + 7 / 8) at hlo
      linarith
    have herr : c * Real.log ((k : ℝ) + 1) + c * Real.log (k : ℝ) ≤ 2 * c * Real.log ((k : ℝ) + 2) := by
      nlinarith
    nlinarith

lemma posPart_mass_eq (H : ℝ) :
    (∑ ρ ∈ AM110Seed.posPart H, (AM110Seed.mult ρ : ℝ)) = (zeroCountUpTo H : ℝ) := by
  have he : (AM110Seed.posPart H).map
      (⟨Subtype.val, Subtype.val_injective⟩ : CriticalStripZeros ↪ ℂ) =
      (criticalStripZeros_strip_finite 0 H).toFinset.filter (fun ρ : ℂ => 0 < ρ.im) := by
    ext ρ
    rw [Finset.mem_map, Finset.mem_filter, (criticalStripZeros_strip_finite 0 H).mem_toFinset]
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hp := (Finset.mem_filter.mp hz).2
      have hW := (finite_complex_window H).mem_toFinset.mp (Finset.mem_filter.mp hz).1
      exact ⟨⟨z.property, hp.le, (le_abs_self _).trans hW⟩, hp⟩
    · rintro ⟨⟨hr, _, hH⟩, hp⟩
      refine ⟨⟨ρ, hr⟩, Finset.mem_filter.mpr ⟨(finite_complex_window H).mem_toFinset.mpr ?_, hp⟩, rfl⟩
      change |ρ.im| ≤ H
      rwa [abs_of_pos hp]
  rw [zeroCountUpTo_eq_sum, Nat.cast_sum, ← he, Finset.sum_map]
  rfl

/-- Count of indices `n` in `Z` whose zero has imaginary part in `(a, b]`, for `0 ≤ a ≤ b`. -/
lemma num_Ioc_card (Z : ZetaZeroEnumeration) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((((finite_num_window Z b).toFinset.filter
      (fun n => a < (Z.zero n).im ∧ (Z.zero n).im ≤ b)).card : ℝ)) =
      (zeroCountUpTo b : ℝ) - (zeroCountUpTo a : ℝ) := by
  let K := (finite_num_window Z b).toFinset.filter (fun n => a < (Z.zero n).im ∧ (Z.zero n).im ≤ b)
  let W : Finset CriticalStripZeros :=
    (AM110Seed.posPart b).filter (fun ρ : CriticalStripZeros => a < (ρ : ℂ).im)
  let g : ℂ → ℂ := fun w => if a < w.im ∧ w.im ≤ b then 1 else 0
  have hg : HasSum (fun n => g (Z.zero n)) (∑ n ∈ K, g (Z.zero n)) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    refine ite_eq_right fun h => hn ?_
    have habs : |(Z.zero n).im| ≤ b := by
      rw [abs_of_pos (lt_of_le_of_lt ha h.1)]
      exact h.2
    exact Finset.mem_filter.mpr ⟨(finite_num_window Z b).mem_toFinset.mpr habs, h⟩
  have hD := (Z.hasSum_distinct hg).tsum_eq
  rw [tsum_eq_sum (s := W) (fun ρ hρ => by
    have hnot : ¬ (a < (ρ : ℂ).im ∧ (ρ : ℂ).im ≤ b) := by
      rintro ⟨h1, h2⟩
      apply hρ
      have habs : |(ρ : ℂ).im| ≤ b := by rw [abs_of_pos (lt_of_le_of_lt ha h1)]; exact h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(finite_complex_window b).mem_toFinset.mpr habs, lt_of_le_of_lt ha h1⟩, h1⟩
    simp [g, hnot])] at hD
  have hK : (∑ n ∈ K, g (Z.zero n)) = (K.card : ℂ) := by
    rw [show (K.card : ℂ) = ∑ _n ∈ K, (1 : ℂ) by simp]
    exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_filter.mp hn).2
  have hW : (∑ ρ ∈ W, (AM110Seed.mult ρ : ℂ) * g ρ) = ∑ ρ ∈ W, (AM110Seed.mult ρ : ℂ) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have h1 : a < (ρ : ℂ).im := (Finset.mem_filter.mp hρ).2
    have h2 : (ρ : ℂ).im ≤ b := by
      have hm := (finite_complex_window b).mem_toFinset.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
      exact (le_abs_self _).trans hm
    simp [g, h1, h2]
  have hcard : (K.card : ℝ) = ∑ ρ ∈ W, (AM110Seed.mult ρ : ℝ) := by
    have hre := congrArg Complex.re (hK.symm.trans (hD.symm.trans hW))
    simpa [Complex.re_sum] using hre
  rw [hcard]
  have hsplit : AM110Seed.posPart b = AM110Seed.posPart a ∪ W := by
    ext ρ
    simp only [W, AM110Seed.posPart, Finset.mem_union, Finset.mem_filter,
      Set.Finite.mem_toFinset, AM110Seed.complexWindow, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hb, hp⟩
      rw [abs_of_pos hp] at hb
      by_cases hle : (ρ : ℂ).im ≤ a
      · left; exact ⟨by rwa [abs_of_pos hp], hp⟩
      · right; exact ⟨⟨by rwa [abs_of_pos hp], hp⟩, lt_of_not_ge hle⟩
    · rintro (⟨ha', hp⟩ | ⟨⟨hb, hp⟩, _⟩)
      · exact ⟨ha'.trans hab, hp⟩
      · exact ⟨hb, hp⟩
  have hdisj : Disjoint (AM110Seed.posPart a) W := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have hle : (ρ : ℂ).im ≤ a := (le_abs_self _).trans
      ((finite_complex_window a).mem_toFinset.mp (Finset.mem_filter.mp h1).1)
    have hgt : a < (ρ : ℂ).im := (Finset.mem_filter.mp h2).2
    linarith
  have hsum := Finset.sum_union hdisj (f := fun ρ => (AM110Seed.mult ρ : ℝ))
  rw [← hsplit, posPart_mass_eq b, posPart_mass_eq a] at hsum
  linarith

lemma num_Ico_neg_card (Z : ZetaZeroEnumeration) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((((finite_num_window Z b).toFinset.filter
      (fun n => -b ≤ (Z.zero n).im ∧ (Z.zero n).im < -a)).card : ℝ)) =
      (zeroCountUpTo b : ℝ) - (zeroCountUpTo a : ℝ) := by
  let K := (finite_num_window Z b).toFinset.filter (fun n => -b ≤ (Z.zero n).im ∧ (Z.zero n).im < -a)
  let W : Finset CriticalStripZeros :=
    (AM110Seed.negPart b).filter (fun ρ : CriticalStripZeros => (ρ : ℂ).im < -a)
  let g : ℂ → ℂ := fun w => if -b ≤ w.im ∧ w.im < -a then 1 else 0
  have hg : HasSum (fun n => g (Z.zero n)) (∑ n ∈ K, g (Z.zero n)) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    refine ite_eq_right fun h => hn ?_
    have habs : |(Z.zero n).im| ≤ b := by
      rw [abs_of_neg (lt_of_lt_of_le h.2 (by linarith))]; linarith
    exact Finset.mem_filter.mpr ⟨(finite_num_window Z b).mem_toFinset.mpr habs, h⟩
  have hD := (Z.hasSum_distinct hg).tsum_eq
  rw [tsum_eq_sum (s := W) (fun ρ hρ => by
    have hnot : ¬ (-b ≤ (ρ : ℂ).im ∧ (ρ : ℂ).im < -a) := by
      rintro ⟨h1, h2⟩
      apply hρ
      have habs : |(ρ : ℂ).im| ≤ b := by
        rw [abs_of_neg (lt_of_lt_of_le h2 (by linarith))]; linarith
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨(finite_complex_window b).mem_toFinset.mpr habs, lt_of_lt_of_le h2 (by linarith)⟩, h2⟩
    simp [g, hnot])] at hD
  have hK : (∑ n ∈ K, g (Z.zero n)) = (K.card : ℂ) := by
    rw [show (K.card : ℂ) = ∑ _n ∈ K, (1 : ℂ) by simp]
    exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_filter.mp hn).2
  have hW : (∑ ρ ∈ W, (AM110Seed.mult ρ : ℂ) * g ρ) = ∑ ρ ∈ W, (AM110Seed.mult ρ : ℂ) := by
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    have h1 : (ρ : ℂ).im < -a := (Finset.mem_filter.mp hρ).2
    have h2 : -b ≤ (ρ : ℂ).im := by
      have hm := (finite_complex_window b).mem_toFinset.mp
        (Finset.mem_filter.mp (Finset.mem_filter.mp hρ).1).1
      linarith [(neg_le_abs ((ρ : ℂ).im)).trans hm]
    simp [g, h1, h2]
  have hcard : (K.card : ℝ) = ∑ ρ ∈ W, (AM110Seed.mult ρ : ℝ) := by
    have hre := congrArg Complex.re (hK.symm.trans (hD.symm.trans hW))
    simpa [Complex.re_sum] using hre
  rw [hcard]
  have hbij : (∑ ρ ∈ W, (AM110Seed.mult ρ : ℝ)) =
      ∑ ρ ∈ (AM110Seed.posPart b).filter (fun ρ : CriticalStripZeros => a < (ρ : ℂ).im),
        (AM110Seed.mult ρ : ℝ) := by
    refine Finset.sum_bij (fun ρ _ => conjugateRoot ρ) ?_
      (fun x _ y _ h => conjugateRoot_involutive.injective h) ?_ (fun ρ _ => (conjugateRoot_mult ρ).symm ▸ rfl)
    · intro ρ hρ
      obtain ⟨hneg, hlt⟩ := Finset.mem_filter.mp hρ
      refine Finset.mem_filter.mpr ⟨conjugateRoot_mem_neg.mp ?_, ?_⟩
      · rwa [conjugateRoot_involutive]
      · rw [conjugateRoot_im]; linarith
    · intro ρ hρ
      obtain ⟨hpos, hgt⟩ := Finset.mem_filter.mp hρ
      refine ⟨conjugateRoot ρ, Finset.mem_filter.mpr ⟨conjugateRoot_mem_neg.mpr hpos, ?_⟩,
        conjugateRoot_involutive ρ⟩
      rw [conjugateRoot_im]; linarith
  rw [hbij]
  have hsplit : AM110Seed.posPart b =
      AM110Seed.posPart a ∪ (AM110Seed.posPart b).filter (fun ρ : CriticalStripZeros => a < (ρ : ℂ).im) := by
    ext ρ
    simp only [AM110Seed.posPart, Finset.mem_union, Finset.mem_filter,
      Set.Finite.mem_toFinset, AM110Seed.complexWindow, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hb, hp⟩
      rw [abs_of_pos hp] at hb
      by_cases hle : (ρ : ℂ).im ≤ a
      · left; exact ⟨by rwa [abs_of_pos hp], hp⟩
      · right; exact ⟨⟨by rwa [abs_of_pos hp], hp⟩, lt_of_not_ge hle⟩
    · rintro (⟨ha', hp⟩ | ⟨⟨hb, hp⟩, _⟩)
      · exact ⟨ha'.trans hab, hp⟩
      · exact ⟨hb, hp⟩
  have hdisj : Disjoint (AM110Seed.posPart a)
      ((AM110Seed.posPart b).filter (fun ρ : CriticalStripZeros => a < (ρ : ℂ).im)) := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    have hle : (ρ : ℂ).im ≤ a := (le_abs_self _).trans
      ((finite_complex_window a).mem_toFinset.mp (Finset.mem_filter.mp h1).1)
    linarith [(Finset.mem_filter.mp h2).2]
  have hsum := Finset.sum_union hdisj (f := fun ρ => (AM110Seed.mult ρ : ℝ))
  rw [← hsplit, posPart_mass_eq b, posPart_mass_eq a] at hsum
  linarith

lemma num_zero_im_card (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    (((finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0)).card : ℝ) ≤
      (AM110Seed.ord 0 : ℝ) := by
  let K := (finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0)
  let g : ℂ → ℂ := fun w => if w.im = 0 then 1 else 0
  have hg : HasSum (fun n => g (Z.zero n)) (∑ n ∈ K, g (Z.zero n)) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
    refine ite_eq_right fun h => hn ?_
    exact Finset.mem_filter.mpr ⟨(finite_num_window Z 0).mem_toFinset.mpr (by simp [h]), h⟩
  have hD := (Z.hasSum_distinct hg).tsum_eq
  rw [tsum_eq_sum (s := AM110Seed.centerPart 0) (fun ρ hρ => by
    have hne : (ρ : ℂ).im ≠ 0 := by
      intro h0
      apply hρ
      exact Finset.mem_filter.mpr ⟨(finite_complex_window 0).mem_toFinset.mpr (by simp [h0]), h0⟩
    simp [g, hne])] at hD
  have hK : (∑ n ∈ K, g (Z.zero n)) = (K.card : ℂ) := by
    rw [show (K.card : ℂ) = ∑ _n ∈ K, (1 : ℂ) by simp]
    exact Finset.sum_congr rfl fun n hn => ite_eq_left (Finset.mem_filter.mp hn).2
  have hW : (∑ ρ ∈ AM110Seed.centerPart 0, (AM110Seed.mult ρ : ℂ) * g ρ) =
      ∑ ρ ∈ AM110Seed.centerPart 0, (AM110Seed.mult ρ : ℂ) :=
    Finset.sum_congr rfl fun ρ hρ => by simp [g, (Finset.mem_filter.mp hρ).2]
  have hcard : (K.card : ℝ) = ∑ ρ ∈ AM110Seed.centerPart 0, (AM110Seed.mult ρ : ℝ) := by
    have hre := congrArg Complex.re (hK.symm.trans (hD.symm.trans hW))
    simpa [Complex.re_sum] using hre
  rw [hcard]
  have he : ∀ ρ ∈ AM110Seed.centerPart 0, (ρ : ℂ) = AM110Seed.critPt 0 := fun ρ hρ => by
    rw [← AM110Seed.critPt_eta (AM110Seed.root_re hRH ρ.property), (Finset.mem_filter.mp hρ).2]
  by_cases h : AM110Seed.critPt 0 ∈ CriticalStripZeros
  · let ρ0 : CriticalStripZeros := ⟨AM110Seed.critPt 0, h⟩
    have hh : AM110Seed.centerPart 0 ⊆ {ρ0} := fun ρ hρ =>
      Finset.mem_singleton.mpr (Subtype.ext (he ρ hρ))
    simpa [ρ0, AM110Seed.mult, AM110Seed.ord] using
      Finset.sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => Nat.cast_nonneg _)
  · have hh : AM110Seed.centerPart 0 = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
      fun ρ hρ => h (he ρ hρ ▸ ρ.property)
    rw [hh, Finset.sum_empty]
    positivity

def unitBlock (Z : ZetaZeroEnumeration) (m : ℤ) : Finset ℕ :=
  (finite_num_window Z (|(m : ℝ)| + 1)).toFinset.filter
    (fun n => (m : ℝ) ≤ (Z.zero n).im ∧ (Z.zero n).im < (m : ℝ) + 1)

lemma mem_unitBlock_iff (Z : ZetaZeroEnumeration) (m : ℤ) (n : ℕ) :
    n ∈ unitBlock Z m ↔ (m : ℝ) ≤ (Z.zero n).im ∧ (Z.zero n).im < (m : ℝ) + 1 := by
  unfold unitBlock
  rw [Finset.mem_filter, (finite_num_window Z _).mem_toFinset]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    change |(Z.zero n).im| ≤ |(m : ℝ)| + 1
    rw [abs_le]
    constructor
    · linarith [neg_le_abs (m : ℝ)]
    · linarith [le_abs_self (m : ℝ)]

lemma unitBlock_card_le (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℤ, ((unitBlock Z m).card : ℝ) ≤ C * Real.log (|(m : ℝ)| + 2) := by
  obtain ⟨Cs, hCs, hstep⟩ := zeroCountUpTo_unit_step
  let C : ℝ := 2 * Cs + 2 * (AM110Seed.ord 0 : ℝ) + 1
  refine ⟨C, by positivity, fun m => ?_⟩
  by_cases hm : 0 ≤ m
  · lift m to ℕ using hm with k
    have hmk : |(((k : ℤ) : ℝ))| = (k : ℝ) := by
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
    by_cases hk0 : k = 0
    · subst hk0
      have hsub : unitBlock Z 0 ⊆
          ((finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0)) ∪
          ((finite_num_window Z 1).toFinset.filter (fun n => 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ 1)) := by
        intro n hn
        have h := (mem_unitBlock_iff Z 0 n).mp hn
        simp only [Int.cast_zero, zero_add] at h
        rw [Finset.mem_union]
        by_cases hz : (Z.zero n).im = 0
        · left
          exact Finset.mem_filter.mpr ⟨(finite_num_window Z 0).mem_toFinset.mpr (by simp [hz]), hz⟩
        · right
          have hpos : 0 < (Z.zero n).im := lt_of_le_of_ne h.1 (Ne.symm hz)
          exact Finset.mem_filter.mpr ⟨(finite_num_window Z 1).mem_toFinset.mpr
            (by change |(Z.zero n).im| ≤ 1; rw [abs_of_pos hpos]; exact h.2.le), ⟨hpos, h.2.le⟩⟩
      have hcard_nat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hc : ((unitBlock Z 0).card : ℝ) ≤
          (((finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0)).card : ℝ) +
          (((finite_num_window Z 1).toFinset.filter
            (fun n => 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ 1)).card : ℝ) := by
        exact_mod_cast hcard_nat
      have h1 := num_zero_im_card Z hRH
      have h2 := num_Ioc_card Z (a := 0) (b := 1) le_rfl (by norm_num)
      have h3 := hstep 0
      simp only [Nat.cast_zero, zero_add] at h3
      rw [zeroCountUpTo_zero, sub_zero] at h2 h3
      have hlog0 : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      simpa only [Nat.cast_zero, Int.cast_zero, abs_zero, zero_add] using
        (by dsimp only [C]; nlinarith : ((unitBlock Z 0).card : ℝ) ≤ C * Real.log 2)
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hsub : unitBlock Z (k : ℤ) ⊆
          ((finite_num_window Z (k : ℝ)).toFinset.filter
            (fun n => ((k - 1 : ℕ) : ℝ) < (Z.zero n).im ∧ (Z.zero n).im ≤ (k : ℝ))) ∪
          ((finite_num_window Z ((k : ℝ) + 1)).toFinset.filter
            (fun n => (k : ℝ) < (Z.zero n).im ∧ (Z.zero n).im ≤ (k : ℝ) + 1)) := by
        intro n hn
        have h := (mem_unitBlock_iff Z (k : ℤ) n).mp hn
        simp only [Int.cast_natCast] at h
        rw [Finset.mem_union]
        by_cases heq : (Z.zero n).im = (k : ℝ)
        · left
          have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (show k - 1 < k by omega)
          exact Finset.mem_filter.mpr ⟨(finite_num_window Z (k : ℝ)).mem_toFinset.mpr
            (by change |(Z.zero n).im| ≤ (k : ℝ); rw [heq, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]),
            ⟨heq ▸ hlt, heq.le⟩⟩
        · right
          have hgt : (k : ℝ) < (Z.zero n).im := lt_of_le_of_ne h.1 (Ne.symm heq)
          exact Finset.mem_filter.mpr ⟨(finite_num_window Z ((k : ℝ) + 1)).mem_toFinset.mpr
            (by change |(Z.zero n).im| ≤ (k : ℝ) + 1; rw [abs_of_pos (lt_of_le_of_lt (Nat.cast_nonneg (α := ℝ) k) hgt)]; exact h.2.le),
            ⟨hgt, h.2.le⟩⟩
      have hcard_nat := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hc : ((unitBlock Z (k : ℤ)).card : ℝ) ≤
          (((finite_num_window Z (k : ℝ)).toFinset.filter
            (fun n => ((k - 1 : ℕ) : ℝ) < (Z.zero n).im ∧ (Z.zero n).im ≤ (k : ℝ))).card : ℝ) +
          (((finite_num_window Z ((k : ℝ) + 1)).toFinset.filter
            (fun n => (k : ℝ) < (Z.zero n).im ∧ (Z.zero n).im ≤ (k : ℝ) + 1)).card : ℝ) := by
        simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr hcard_nat
      have h1 := num_Ioc_card Z (a := ((k - 1 : ℕ) : ℝ)) (b := (k : ℝ))
        (Nat.cast_nonneg _) (by exact_mod_cast (show k - 1 ≤ k by omega))
      have h2 := num_Ioc_card Z (a := (k : ℝ)) (b := (k : ℝ) + 1) (Nat.cast_nonneg _) (by linarith)
      have hs1 := hstep (k - 1)
      have hs2 := hstep k
      have hkm : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (show k - 1 + 1 = k by omega)
      rw [hkm] at hs1
      have hlog_le : Real.log (((k - 1 : ℕ) : ℝ) + 2) ≤ Real.log ((k : ℝ) + 2) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [hmk]
      dsimp only [C]
      nlinarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ (k : ℝ) + 2)]
  · push Not at hm
    have hpos : 0 ≤ -(m + 1) := by omega
    lift -(m + 1) to ℕ using hpos with k hk
    have hm_eq : m = -((k : ℤ) + 1) := by omega
    rw [hm_eq]
    have habs : |((-((k : ℤ) + 1) : ℤ) : ℝ)| = (k : ℝ) + 1 := by
      push_cast
      rw [abs_neg, abs_of_pos (by positivity)]
    have hsub : unitBlock Z (-((k : ℤ) + 1)) ⊆
        (finite_num_window Z ((k : ℝ) + 1)).toFinset.filter
          (fun n => -((k : ℝ) + 1) ≤ (Z.zero n).im ∧ (Z.zero n).im < -(k : ℝ)) := by
      intro n hn
      have h := (mem_unitBlock_iff Z (-((k : ℤ) + 1)) n).mp hn
      push_cast at h
      have h1 : -((k : ℝ) + 1) ≤ (Z.zero n).im := by linarith [h.1]
      have h2 : (Z.zero n).im < -(k : ℝ) := by linarith [h.2]
      refine Finset.mem_filter.mpr ⟨(finite_num_window Z ((k : ℝ) + 1)).mem_toFinset.mpr ?_, ⟨h1, h2⟩⟩
      change |(Z.zero n).im| ≤ (k : ℝ) + 1
      rw [abs_le]
      constructor <;> linarith
    have hcard_nat := Finset.card_le_card hsub
    have hc : ((unitBlock Z (-((k : ℤ) + 1))).card : ℝ) ≤
        (((finite_num_window Z ((k : ℝ) + 1)).toFinset.filter
          (fun n => -((k : ℝ) + 1) ≤ (Z.zero n).im ∧ (Z.zero n).im < -(k : ℝ))).card : ℝ) :=
      (Nat.cast_le (α := ℝ)).mpr hcard_nat
    have h1 := num_Ico_neg_card Z (a := (k : ℝ)) (b := (k : ℝ) + 1) (Nat.cast_nonneg k) (by linarith)
    have h2 := hstep k
    have hlog_le : Real.log ((k : ℝ) + 2) ≤ Real.log ((k : ℝ) + 1 + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [habs]
    dsimp only [C]
    have hlog_nn : 0 ≤ Real.log ((k : ℝ) + 1 + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    nlinarith

lemma sum_inv_sq_shift_le (u : ℝ) (hu : 0 ≤ u) (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 : ℝ) / (1 + u + (k : ℝ)) ^ 2 ≤ 2 / (1 + u) := by
  have hstep : ∀ k : ℕ, (1 : ℝ) / (1 + u + ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
      1 / (1 + u + (k : ℝ)) - 1 / (1 + u + ((k + 1 : ℕ) : ℝ)) := by
    intro k
    push_cast
    rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  cases N with
  | zero => simp; positivity
  | succ N =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero]
    let g : ℕ → ℝ := fun k => 1 / (1 + u + (k : ℝ))
    have htail : ∑ k ∈ Finset.range N, (1 : ℝ) / (1 + u + ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
        1 / (1 + u) := by
      calc
        ∑ k ∈ Finset.range N, (1 : ℝ) / (1 + u + ((k + 1 : ℕ) : ℝ)) ^ 2
          ≤ ∑ k ∈ Finset.range N, (g k - g (k + 1)) :=
            Finset.sum_le_sum fun k _ => hstep k
        _ = g 0 - g N := Finset.sum_range_sub' g N
        _ ≤ g 0 := sub_le_self _ (by dsimp [g]; positivity)
        _ = 1 / (1 + u) := by simp [g]
    have h0 : (1 : ℝ) / (1 + u) ^ 2 ≤ 1 / (1 + u) := by
      apply one_div_le_one_div_of_le (by positivity)
      nlinarith
    linarith [show (2 : ℝ) / (1 + u) = 1 / (1 + u) + 1 / (1 + u) by ring]

lemma sum_int_log_div_sq :
    ∃ B : ℝ, 0 < B ∧ ∀ N : ℕ,
      ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        (1 + Real.log (|(d : ℝ)| + 2)) / (1 + |(d : ℝ)|) ^ 2 ≤ B := by
  refine ⟨100, by norm_num, fun N => ?_⟩
  have hpt : ∀ d : ℤ,
      (1 + Real.log (|(d : ℝ)| + 2)) / (1 + |(d : ℝ)|) ^ 2 ≤
      4 / (1 + |(d : ℝ)|) ^ (3 / 2 : ℝ) := by
    intro d
    set x : ℝ := |(d : ℝ)|
    have hx : 0 ≤ x := abs_nonneg _
    have hlog : 1 + Real.log (x + 2) ≤ 4 * Real.sqrt (1 + x) := by
      have h1 : Real.log (Real.sqrt (x + 2)) ≤ Real.sqrt (x + 2) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
      rw [Real.log_sqrt (by linarith)] at h1
      have h2 : Real.sqrt (x + 2) ≤ 2 * Real.sqrt (1 + x) := by
        calc
          Real.sqrt (x + 2) ≤ Real.sqrt (4 * (1 + x)) := Real.sqrt_le_sqrt (by linarith)
          _ = Real.sqrt 4 * Real.sqrt (1 + x) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (1 + x) := by norm_num
      have h3 : 1 ≤ Real.sqrt (1 + x) := Real.one_le_sqrt.mpr (by linarith)
      linarith
    have hpow : (1 + x) ^ (3 / 2 : ℝ) * Real.sqrt (1 + x) = (1 + x) ^ 2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]
      norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      (1 + Real.log (x + 2)) * (1 + x) ^ (3 / 2 : ℝ)
        ≤ (4 * Real.sqrt (1 + x)) * (1 + x) ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
      _ = 4 * ((1 + x) ^ (3 / 2 : ℝ) * Real.sqrt (1 + x)) := by ring
      _ = 4 * (1 + x) ^ 2 := by rw [hpow]
  have hsum_nat : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 : ℝ) / (1 + (k : ℝ)) ^ (3 / 2 : ℝ) ≤ 3 := by
    intro M
    cases M with
    | zero => simp
    | succ M =>
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, add_zero, Real.one_rpow, div_one]
      let g : ℕ → ℝ := fun k => 2 / Real.sqrt (1 + (k : ℝ))
      have htel : ∀ k : ℕ, (1 : ℝ) / (1 + ((k + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ) ≤ g k - g (k + 1) := by
        intro k
        dsimp only [g]
        set a : ℝ := 1 + (k : ℝ)
        have ha : 1 ≤ a := by dsimp [a]; linarith [Nat.cast_nonneg (α := ℝ) k]
        have ha1 : 1 + ((k + 1 : ℕ) : ℝ) = a + 1 := by dsimp [a]; push_cast; ring
        rw [ha1]
        have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (by linarith)
        have hsqa1 : 0 < Real.sqrt (a + 1) := Real.sqrt_pos.mpr (by linarith)
        have hpow : (a + 1) ^ (3 / 2 : ℝ) = (a + 1) * Real.sqrt (a + 1) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (by positivity) (by norm_num)]
          norm_num
        rw [hpow, div_sub_div _ _ hsqa.ne' hsqa1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have hdiff : 1 ≤ (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a) := by
          have : (Real.sqrt (a + 1) - Real.sqrt a) * (Real.sqrt (a + 1) + Real.sqrt a) =
              Real.sqrt (a + 1) ^ 2 - Real.sqrt a ^ 2 := by ring
          rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
          linarith
        have hsum_sq : Real.sqrt (a + 1) + Real.sqrt a ≤ 2 * Real.sqrt (a + 1) := by
          linarith [Real.sqrt_le_sqrt (by linarith : a ≤ a + 1)]
        have hgap : 1 ≤ 2 * Real.sqrt (a + 1) * (Real.sqrt (a + 1) - Real.sqrt a) := by
          nlinarith [Real.sqrt_le_sqrt (by linarith : a ≤ a + 1)]
        have hmul := mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ Real.sqrt a)
        have hle : Real.sqrt a * Real.sqrt (a + 1) ≤ a + 1 := by
          have := mul_le_mul (Real.sqrt_le_sqrt (by linarith : a ≤ a + 1)) le_rfl hsqa1.le hsqa1.le
          rwa [Real.mul_self_sqrt (by linarith)] at this
        have hsub_nn : 0 ≤ Real.sqrt (a + 1) - Real.sqrt a :=
          sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
        nlinarith
      calc
        (∑ k ∈ Finset.range M, (1 : ℝ) / (1 + ((k + 1 : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) + 1
          ≤ (∑ k ∈ Finset.range M, (g k - g (k + 1))) + 1 := by
            exact add_le_add (Finset.sum_le_sum fun k _ => htel k) le_rfl
        _ = (g 0 - g M) + 1 := by rw [Finset.sum_range_sub' g M]
        _ ≤ g 0 + 1 := by linarith [show 0 ≤ g M by dsimp [g]; positivity]
        _ = 3 := by simp [g]; norm_num
  calc
    ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (1 + Real.log (|(d : ℝ)| + 2)) / (1 + |(d : ℝ)|) ^ 2
      ≤ ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), 4 / (1 + |(d : ℝ)|) ^ (3 / 2 : ℝ) :=
        Finset.sum_le_sum fun d _ => hpt d
    _ ≤ ∑ k ∈ Finset.range (N + 1), (8 / (1 + (k : ℝ)) ^ (3 / 2 : ℝ)) := by
        have hsplit : Finset.Icc (-(N : ℤ)) (N : ℤ) ⊆
            (Finset.range (N + 1)).image (fun k : ℕ => (k : ℤ)) ∪
            (Finset.range (N + 1)).image (fun k : ℕ => -(k : ℤ)) := by
          intro d hd
          obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hd
          rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
          by_cases h0 : 0 ≤ d
          · left; exact ⟨d.toNat, Finset.mem_range.mpr (by omega), by omega⟩
          · right; exact ⟨(-d).toNat, Finset.mem_range.mpr (by omega), by omega⟩
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsplit
          (fun d _ _ => (by positivity : 0 ≤ (4 : ℝ) / (1 + |(d : ℝ)|) ^ (3 / 2 : ℝ)))
        have h2 := sum_union_le_nonneg
          (s := (Finset.range (N + 1)).image (fun k : ℕ => (k : ℤ)))
          (t := (Finset.range (N + 1)).image (fun k : ℕ => -(k : ℤ)))
          (f := fun d : ℤ => (4 : ℝ) / (1 + |(d : ℝ)|) ^ (3 / 2 : ℝ)) (fun _ => by positivity)
        have ha : (∑ d ∈ (Finset.range (N + 1)).image (fun k : ℕ => (k : ℤ)),
            4 / (1 + |(d : ℝ)|) ^ (3 / 2 : ℝ)) =
            ∑ k ∈ Finset.range (N + 1), 4 / (1 + (k : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
          refine Finset.sum_congr rfl fun k _ => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        have hb : (∑ d ∈ (Finset.range (N + 1)).image (fun k : ℕ => -(k : ℤ)),
            4 / (1 + |(d : ℝ)|) ^ (3 / 2 : ℝ)) =
            ∑ k ∈ Finset.range (N + 1), 4 / (1 + (k : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective (neg_inj.mp h))]
          refine Finset.sum_congr rfl fun k _ => by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
        have hc : (∑ k ∈ Finset.range (N + 1), 4 / (1 + (k : ℝ)) ^ (3 / 2 : ℝ)) +
            (∑ k ∈ Finset.range (N + 1), 4 / (1 + (k : ℝ)) ^ (3 / 2 : ℝ)) =
            ∑ k ∈ Finset.range (N + 1), 8 / (1 + (k : ℝ)) ^ (3 / 2 : ℝ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        linarith
    _ = 8 * ∑ k ∈ Finset.range (N + 1), (1 : ℝ) / (1 + (k : ℝ)) ^ (3 / 2 : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ 8 * 3 := mul_le_mul_of_nonneg_left (hsum_nat (N + 1)) (by norm_num)
    _ ≤ 100 := by norm_num

lemma zero_cauchy_sum_le (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ,
      Summable (fun n : ℕ => (1 : ℝ) / (4 + ((Z.zero n).im - s) ^ 2)) ∧
      (∑' n : ℕ, (1 : ℝ) / (4 + ((Z.zero n).im - s) ^ 2)) ≤ C * Real.log (|s| + 3) := by
  obtain ⟨Cb, hCb, hblk⟩ := unitBlock_card_le Z hRH
  obtain ⟨B, hB, hBsum⟩ := sum_int_log_div_sq
  refine ⟨4 * Cb * B, by positivity, fun s => ?_⟩
  have hfin : ∀ F : Finset ℕ,
      ∑ n ∈ F, (1 : ℝ) / (4 + ((Z.zero n).im - s) ^ 2) ≤ 4 * Cb * B * Real.log (|s| + 3) := by
    intro F
    let b : ℕ → ℤ := fun n => ⌊(Z.zero n).im⌋
    let S : Finset ℤ := F.image b
    let m0 : ℤ := ⌊s⌋
    let N : ℕ := S.sup (fun m => (m - m0).natAbs)
    have hlog_ge1 : 1 ≤ Real.log (|s| + 3) := by
      have h3 : (3 : ℝ) ≤ |s| + 3 := by linarith [abs_nonneg s]
      linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3) h3]
    calc
      ∑ n ∈ F, (1 : ℝ) / (4 + ((Z.zero n).im - s) ^ 2)
        = ∑ m ∈ S, ∑ n ∈ F.filter (fun n => b n = m), (1 : ℝ) / (4 + ((Z.zero n).im - s) ^ 2) :=
          (Finset.sum_fiberwise_of_maps_to (fun n hn => Finset.mem_image_of_mem b hn) _).symm
      _ ≤ ∑ m ∈ S, ((unitBlock Z m).card : ℝ) * (4 / (1 + |((m - m0 : ℤ) : ℝ)|) ^ 2) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hsub : F.filter (fun n => b n = m) ⊆ unitBlock Z m := by
            intro n hn
            have hbm : ⌊(Z.zero n).im⌋ = m := (Finset.mem_filter.mp hn).2
            rw [mem_unitBlock_iff]
            exact ⟨hbm ▸ Int.floor_le _, hbm ▸ Int.lt_floor_add_one _⟩
          have hterm : ∀ n ∈ F.filter (fun n => b n = m),
              (1 : ℝ) / (4 + ((Z.zero n).im - s) ^ 2) ≤ 4 / (1 + |((m - m0 : ℤ) : ℝ)|) ^ 2 := by
            intro n hn
            have hbm : ⌊(Z.zero n).im⌋ = m := (Finset.mem_filter.mp hn).2
            have hy1 : (m : ℝ) ≤ (Z.zero n).im := hbm ▸ Int.floor_le _
            have hy2 : (Z.zero n).im < (m : ℝ) + 1 := hbm ▸ Int.lt_floor_add_one _
            have hs1 : (m0 : ℝ) ≤ s := Int.floor_le s
            have hs2 : s < (m0 : ℝ) + 1 := Int.lt_floor_add_one s
            set d : ℝ := ((m - m0 : ℤ) : ℝ)
            have hd_eq : d = (m : ℝ) - (m0 : ℝ) := by push_cast [d]; ring
            have hgap : |d| - 1 ≤ |(Z.zero n).im - s| := by
              rw [hd_eq]
              rcases le_total (m : ℝ) (m0 : ℝ) with hle | hle
              · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
                have : -((Z.zero n).im - s) ≤ |(Z.zero n).im - s| := neg_le_abs _
                linarith
              · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
                have : (Z.zero n).im - s ≤ |(Z.zero n).im - s| := le_abs_self _
                linarith
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have hsq_gap : (1 + |d|) ^ 2 ≤ 4 * (4 + ((Z.zero n).im - s) ^ 2) := by
              by_cases hd2 : |d| ≤ 3
              · nlinarith [sq_nonneg ((Z.zero n).im - s), abs_nonneg d]
              · have h1 : (1 + |d|) / 2 ≤ |(Z.zero n).im - s| := by linarith
                have h2 := pow_le_pow_left₀ (by positivity) h1 2
                rw [sq_abs] at h2
                nlinarith
            linarith
          calc
            ∑ n ∈ F.filter (fun n => b n = m), (1 : ℝ) / (4 + ((Z.zero n).im - s) ^ 2)
              ≤ ∑ _n ∈ F.filter (fun n => b n = m), (4 / (1 + |((m - m0 : ℤ) : ℝ)|) ^ 2) :=
                Finset.sum_le_sum hterm
            _ = ((F.filter (fun n => b n = m)).card : ℝ) * (4 / (1 + |((m - m0 : ℤ) : ℝ)|) ^ 2) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((unitBlock Z m).card : ℝ) * (4 / (1 + |((m - m0 : ℤ) : ℝ)|) ^ 2) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) (by positivity)
      _ ≤ ∑ m ∈ S, (4 * Cb * Real.log (|s| + 3)) *
            ((1 + Real.log (|((m - m0 : ℤ) : ℝ)| + 2)) / (1 + |((m - m0 : ℤ) : ℝ)|) ^ 2) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hcard := hblk m
          have hlogm : Real.log (|(m : ℝ)| + 2) ≤
              Real.log (|s| + 3) * (1 + Real.log (|((m - m0 : ℤ) : ℝ)| + 2)) := by
            have hm_le : |(m : ℝ)| + 2 ≤ (|s| + 3) * (|((m - m0 : ℤ) : ℝ)| + 2) := by
              have h1 : |(m : ℝ)| ≤ |(m0 : ℝ)| + |((m - m0 : ℤ) : ℝ)| := by
                have := abs_add_le (m0 : ℝ) ((m - m0 : ℤ) : ℝ)
                simpa [Int.cast_sub] using this
              have h2 : |(m0 : ℝ)| ≤ |s| + 1 := by
                have hs1 : (m0 : ℝ) ≤ s := Int.floor_le s
                have hs2 : s < (m0 : ℝ) + 1 := Int.lt_floor_add_one s
                rw [abs_le]
                constructor
                · linarith [neg_le_abs s]
                · linarith [le_abs_self s]
              nlinarith [abs_nonneg s, abs_nonneg ((m - m0 : ℤ) : ℝ)]
            have hl := Real.log_le_log (by positivity) hm_le
            rw [Real.log_mul (by positivity) (by positivity)] at hl
            have hl2 : 0 ≤ Real.log (|((m - m0 : ℤ) : ℝ)| + 2) :=
              Real.log_nonneg (by linarith [abs_nonneg ((m - m0 : ℤ) : ℝ)])
            nlinarith
          have hmul := mul_le_mul_of_nonneg_right (hcard.trans (mul_le_mul_of_nonneg_left hlogm hCb.le))
            (by positivity : 0 ≤ 4 / (1 + |((m - m0 : ℤ) : ℝ)|) ^ 2)
          refine hmul.trans_eq ?_
          ring
      _ = (4 * Cb * Real.log (|s| + 3)) *
            ∑ m ∈ S, (1 + Real.log (|((m - m0 : ℤ) : ℝ)| + 2)) / (1 + |((m - m0 : ℤ) : ℝ)|) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (4 * Cb * Real.log (|s| + 3)) *
            ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              (1 + Real.log (|(d : ℝ)| + 2)) / (1 + |(d : ℝ)|) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          let φ : ℤ → ℝ := fun d => (1 + Real.log (|(d : ℝ)| + 2)) / (1 + |(d : ℝ)|) ^ 2
          have hinj : Set.InjOn (fun m : ℤ => m - m0) (S : Set ℤ) :=
            fun a _ b _ h => sub_left_injective h
          have hsub : S.image (fun m : ℤ => m - m0) ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
            intro d hd
            obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hd
            have hle : (m - m0).natAbs ≤ N := Finset.le_sup (f := fun m => (m - m0).natAbs) hm
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          calc
            ∑ m ∈ S, φ (m - m0)
              = ∑ d ∈ S.image (fun m : ℤ => m - m0), φ d :=
                (Finset.sum_image (f := φ) (fun a ha b hb h => hinj ha hb h)).symm
            _ ≤ ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), φ d :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun d _ _ =>
                  div_nonneg (add_nonneg zero_le_one (Real.log_nonneg (by linarith [abs_nonneg (d : ℝ)])))
                    (by positivity))
      _ ≤ (4 * Cb * Real.log (|s| + 3)) * B :=
          mul_le_mul_of_nonneg_left (hBsum N) (by positivity)
      _ = 4 * Cb * B * Real.log (|s| + 3) := by ring
  have hsum : Summable (fun n : ℕ => (1 : ℝ) / (4 + ((Z.zero n).im - s) ^ 2)) :=
    summable_of_sum_le (fun _ => by positivity) hfin
  exact ⟨hsum, Real.tsum_le_of_sum_le (fun _ => by positivity) hfin⟩

/-- Positive-height zeros of `Z` in `(0, T]`. -/
def posNum (Z : ZetaZeroEnumeration) (T : ℝ) : Finset ℕ :=
  (finite_num_window Z T).toFinset.filter (fun n => 0 < (Z.zero n).im)

lemma mem_posNum_iff (Z : ZetaZeroEnumeration) (T : ℝ) (n : ℕ) :
    n ∈ posNum Z T ↔ 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T := by
  unfold posNum
  rw [Finset.mem_filter, (finite_num_window Z T).mem_toFinset]
  change (|(Z.zero n).im| ≤ T ∧ 0 < (Z.zero n).im) ↔ _
  constructor
  · rintro ⟨h, hp⟩; exact ⟨hp, (le_abs_self _).trans h⟩
  · rintro ⟨hp, h⟩; exact ⟨by rwa [abs_of_pos hp], hp⟩

/-- Sum of `4 / (4 + (γ - s)^2)` over zeros outside `(0, T]` for `s ∈ [0, T]`. -/
lemma out_cauchy_pointwise (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T → ∀ s ∈ Set.Icc (0 : ℝ) T,
      (∑' n : ℕ, if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0 : ℝ)
          else 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤
        C * (Real.log (T + 3) / (1 + s) + Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T) := by
  obtain ⟨Cb, hCb, hblk⟩ := unitBlock_card_le Z hRH
  refine ⟨1000 * Cb + 100 * (AM110Seed.ord 0 : ℝ) + 1, by positivity, fun T hT s hs => ?_⟩
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2
  have hlogT_ge : 1 ≤ Real.log (T + 3) := by
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 3) (by linarith : (3 : ℝ) ≤ T + 3)]
  have hfin : ∀ F : Finset ℕ,
      ∑ n ∈ F, (if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0 : ℝ)
        else 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤
      (1000 * Cb + 100 * (AM110Seed.ord 0 : ℝ) + 1) *
        (Real.log (T + 3) / (1 + s) + Real.log (T + 3) / (1 + (T - s)) + 1 / Real.sqrt T) := by
    intro F
    let F0 := F.filter (fun n => (Z.zero n).im = 0)
    let Fneg := F.filter (fun n => (Z.zero n).im < 0)
    let Fhi := F.filter (fun n => T < (Z.zero n).im)
    have hsplit : ∑ n ∈ F, (if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0 : ℝ)
          else 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤
        (∑ n ∈ F0, 4 / (4 + ((Z.zero n).im - s) ^ 2)) +
        (∑ n ∈ Fneg, 4 / (4 + ((Z.zero n).im - s) ^ 2)) +
        (∑ n ∈ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2)) := by
      have hsub : F.filter (fun n => ¬ (0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T)) ⊆
          (F0 ∪ Fneg) ∪ Fhi := by
        intro n hn
        obtain ⟨hnF, hnot⟩ := Finset.mem_filter.mp hn
        rw [Finset.mem_union, Finset.mem_union]
        rcases lt_trichotomy (Z.zero n).im 0 with hlt | heq | hgt
        · left; right; exact Finset.mem_filter.mpr ⟨hnF, hlt⟩
        · left; left; exact Finset.mem_filter.mpr ⟨hnF, heq⟩
        · right
          exact Finset.mem_filter.mpr ⟨hnF, lt_of_not_ge fun hle => hnot ⟨hgt, hle⟩⟩
      calc
        ∑ n ∈ F, (if 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T then (0 : ℝ)
            else 4 / (4 + ((Z.zero n).im - s) ^ 2))
          = ∑ n ∈ F.filter (fun n => ¬ (0 < (Z.zero n).im ∧ (Z.zero n).im ≤ T)),
              4 / (4 + ((Z.zero n).im - s) ^ 2) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun n _ => by split_ifs <;> rfl
        _ ≤ ∑ n ∈ (F0 ∪ Fneg) ∪ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (∑ n ∈ F0 ∪ Fneg, 4 / (4 + ((Z.zero n).im - s) ^ 2)) +
            (∑ n ∈ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2)) :=
            sum_union_le_nonneg (fun _ => by positivity)
        _ ≤ (∑ n ∈ F0, 4 / (4 + ((Z.zero n).im - s) ^ 2)) +
            (∑ n ∈ Fneg, 4 / (4 + ((Z.zero n).im - s) ^ 2)) +
            (∑ n ∈ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2)) := by
            exact add_le_add (sum_union_le_nonneg (fun _ => by positivity)) le_rfl
    have hF0 : ∑ n ∈ F0, 4 / (4 + ((Z.zero n).im - s) ^ 2) ≤
        8 * (AM110Seed.ord 0 : ℝ) * (Real.log (T + 3) / (1 + s)) := by
      have hsub : F0 ⊆ (finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0) := by
        intro n hn
        have h0 := (Finset.mem_filter.mp hn).2
        exact Finset.mem_filter.mpr ⟨(finite_num_window Z 0).mem_toFinset.mpr (by simp [h0]), h0⟩
      have hpt : ∀ n ∈ F0, 4 / (4 + ((Z.zero n).im - s) ^ 2) ≤ 8 / (1 + s) := by
        intro n hn
        rw [(Finset.mem_filter.mp hn).2, zero_sub, neg_sq, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (s - 1)]
      have hcard_f0 : (F0.card : ℝ) ≤ (AM110Seed.ord 0 : ℝ) :=
        (by exact_mod_cast Finset.card_le_card hsub :
          (F0.card : ℝ) ≤ (((finite_num_window Z 0).toFinset.filter (fun n => (Z.zero n).im = 0)).card : ℝ)).trans
          (num_zero_im_card Z hRH)
      have h8le : (8 : ℝ) / (1 + s) ≤ 8 * (Real.log (T + 3) / (1 + s)) := by
        have : 8 * (Real.log (T + 3) / (1 + s)) = (8 * Real.log (T + 3)) / (1 + s) := by ring
        rw [this]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      calc
        ∑ n ∈ F0, 4 / (4 + ((Z.zero n).im - s) ^ 2)
          ≤ ∑ _n ∈ F0, (8 / (1 + s)) := Finset.sum_le_sum hpt
        _ = (F0.card : ℝ) * (8 / (1 + s)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (AM110Seed.ord 0 : ℝ) * (8 / (1 + s)) := mul_le_mul_of_nonneg_right hcard_f0 (by positivity)
        _ ≤ (AM110Seed.ord 0 : ℝ) * (8 * (Real.log (T + 3) / (1 + s))) :=
            mul_le_mul_of_nonneg_left h8le (Nat.cast_nonneg _)
        _ = 8 * (AM110Seed.ord 0 : ℝ) * (Real.log (T + 3) / (1 + s)) := by ring
    have hblock_sum : ∀ (u : ℝ) (M : ℕ), 0 ≤ u →
        ∑ k ∈ Finset.range M, Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤
          4 * Real.log (T + 3) / (1 + u) + 32 / Real.sqrt T := by
      intro u M hu
      let Kcut : ℕ := ⌈T⌉₊
      have hKcut_ge : T ≤ (Kcut : ℝ) := Nat.le_ceil T
      have hpart : ∑ k ∈ Finset.range M, Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 =
          (∑ k ∈ (Finset.range M).filter (fun k => k < Kcut),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2) +
          (∑ k ∈ (Finset.range M).filter (fun k => Kcut ≤ k),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2) := by
        simpa [not_lt] using (Finset.sum_filter_add_sum_filter_not (Finset.range M) (fun k => k < Kcut)
          (fun k => Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2)).symm
      rw [hpart]
      have hlo : ∑ k ∈ (Finset.range M).filter (fun k => k < Kcut),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤
          4 * Real.log (T + 3) / (1 + u) := by
        have hpt : ∀ k ∈ (Finset.range M).filter (fun k => k < Kcut),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤
            2 * Real.log (T + 3) * ((1 : ℝ) / (1 + u + (k : ℝ)) ^ 2) := by
          intro k hk
          have hklt : (k : ℝ) < (Kcut : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hk).2
          have hKlt : (Kcut : ℝ) < T + 1 := Nat.ceil_lt_add_one (by linarith)
          have harg : T + (k : ℝ) + 4 ≤ (T + 3) ^ 2 := by nlinarith
          have hlog : Real.log (T + (k : ℝ) + 4) ≤ 2 * Real.log (T + 3) := by
            calc
              Real.log (T + (k : ℝ) + 4) ≤ Real.log ((T + 3) ^ 2) :=
                Real.log_le_log (by positivity) harg
              _ = 2 * Real.log (T + 3) := by rw [Real.log_pow]; norm_num
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right hlog (by positivity)
        calc
          _ ≤ ∑ k ∈ (Finset.range M).filter (fun k => k < Kcut),
                2 * Real.log (T + 3) * ((1 : ℝ) / (1 + u + (k : ℝ)) ^ 2) :=
              Finset.sum_le_sum hpt
          _ ≤ ∑ k ∈ Finset.range M, 2 * Real.log (T + 3) * ((1 : ℝ) / (1 + u + (k : ℝ)) ^ 2) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
          _ = 2 * Real.log (T + 3) * ∑ k ∈ Finset.range M, (1 : ℝ) / (1 + u + (k : ℝ)) ^ 2 := by
              rw [Finset.mul_sum]
          _ ≤ 2 * Real.log (T + 3) * (2 / (1 + u)) :=
              mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le u hu M) (by positivity)
          _ = 4 * Real.log (T + 3) / (1 + u) := by ring
      have hhi : ∑ k ∈ (Finset.range M).filter (fun k => Kcut ≤ k),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤ 32 / Real.sqrt T := by
        let g : ℕ → ℝ := fun k => 16 / Real.sqrt (k : ℝ)
        have hsub : (Finset.range M).filter (fun k => Kcut ≤ k) ⊆ Finset.Ico Kcut (max Kcut M) := by
          intro k hk
          obtain ⟨hm, hge⟩ := Finset.mem_filter.mp hk
          exact Finset.mem_Ico.mpr ⟨hge, lt_of_lt_of_le (Finset.mem_range.mp hm) (le_max_right _ _)⟩
        have hpt : ∀ k ∈ Finset.Ico Kcut (max Kcut M),
            Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤ g k - g (k + 1) := by
          intro k hk
          have hkge : Kcut ≤ k := (Finset.mem_Ico.mp hk).1
          have hkr : T ≤ (k : ℝ) := hKcut_ge.trans (by exact_mod_cast hkge)
          have hlog : Real.log (T + (k : ℝ) + 4) ≤ 8 * Real.sqrt (k : ℝ) := by
            have h1 : Real.log (Real.sqrt (T + (k : ℝ) + 4)) ≤ Real.sqrt (T + (k : ℝ) + 4) - 1 :=
              Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith))
            rw [Real.log_sqrt (by linarith)] at h1
            have h2 : Real.sqrt (T + (k : ℝ) + 4) ≤ 4 * Real.sqrt (k : ℝ) := by
              calc
                Real.sqrt (T + (k : ℝ) + 4) ≤ Real.sqrt (16 * (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
                _ = Real.sqrt 16 * Real.sqrt (k : ℝ) := Real.sqrt_mul (by norm_num) _
                _ = 4 * Real.sqrt (k : ℝ) := by norm_num
            linarith
          have hden : ((k : ℝ) + 1) ^ 2 ≤ (1 + u + (k : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          have h1 : Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 ≤
              8 * Real.sqrt (k : ℝ) / ((k : ℝ) + 1) ^ 2 := by
            calc
              _ ≤ 8 * Real.sqrt (k : ℝ) / (1 + u + (k : ℝ)) ^ 2 :=
                div_le_div_of_nonneg_right hlog (by positivity)
              _ ≤ 8 * Real.sqrt (k : ℝ) / ((k : ℝ) + 1) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          refine h1.trans ?_
          dsimp only [g]
          push_cast
          have hsqk : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by linarith)
          have hsqk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
          rw [div_sub_div _ _ hsqk.ne' hsqk1.ne', div_le_div_iff₀ (by positivity) (by positivity)]
          have hdiff : 1 = (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
              (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) := by
            have : (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
                (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) =
                Real.sqrt ((k : ℝ) + 1) ^ 2 - Real.sqrt (k : ℝ) ^ 2 := by ring
            rw [this, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring
          have hsum_sq : Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
            linarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
          have hsub_nn : 0 ≤ Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) :=
            sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
          have hgap : 1 ≤ 2 * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
            nlinarith
          have hsq_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (by linarith)
          have hsq1_sq : Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) = (k : ℝ) + 1 :=
            Real.mul_self_sqrt (by linarith)
          have hmul : 8 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1) ≤
              16 * ((k : ℝ) + 1) ^ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
            have hstep1 : 8 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1) ≤
                8 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by nlinarith
            have hstep2 : 8 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) ≤
                8 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) *
                  (2 * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))) :=
              le_mul_of_one_le_right (by positivity) hgap
            have hstep3 : 8 * ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) *
                  (2 * Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))) =
                16 * ((k : ℝ) + 1) ^ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
              calc
                _ = 16 * ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) *
                      (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by ring
                _ = _ := by rw [hsq1_sq]; ring
            linarith
          calc
            8 * Real.sqrt (k : ℝ) * (Real.sqrt (k : ℝ) * Real.sqrt ((k : ℝ) + 1))
              = 8 * (Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * Real.sqrt ((k : ℝ) + 1) := by ring
            _ = 8 * (k : ℝ) * Real.sqrt ((k : ℝ) + 1) := by rw [hsq_sq]
            _ ≤ 16 * ((k : ℝ) + 1) ^ 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := hmul
            _ = (16 * Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) * 16) * ((k : ℝ) + 1) ^ 2 := by ring
        have htel_eq : ∑ k ∈ Finset.Ico Kcut (max Kcut M), (g k - g (k + 1)) = g Kcut - g (max Kcut M) := by
          have h := Finset.sum_Ico_sub (fun k => -g k) (le_max_left Kcut M)
          simp only [neg_sub_neg] at h
          exact h
        calc
          _ ≤ ∑ k ∈ Finset.Ico Kcut (max Kcut M),
                Real.log (T + (k : ℝ) + 4) / (1 + u + (k : ℝ)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ =>
                div_nonneg (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])) (by positivity))
          _ ≤ ∑ k ∈ Finset.Ico Kcut (max Kcut M), (g k - g (k + 1)) := Finset.sum_le_sum hpt
          _ = g Kcut - g (max Kcut M) := htel_eq
          _ ≤ g Kcut := sub_le_self _ (by dsimp [g]; positivity)
          _ = 16 / Real.sqrt (Kcut : ℝ) := rfl
          _ ≤ 16 / Real.sqrt T :=
              div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith))
                (Real.sqrt_le_sqrt hKcut_ge)
          _ ≤ 32 / Real.sqrt T := by
              have : 0 ≤ 1 / Real.sqrt T := by positivity
              linarith [show (16 : ℝ) / Real.sqrt T = 16 * (1 / Real.sqrt T) by ring,
                        show (32 : ℝ) / Real.sqrt T = 32 * (1 / Real.sqrt T) by ring]
      linarith
    have hFneg : ∑ n ∈ Fneg, 4 / (4 + ((Z.zero n).im - s) ^ 2) ≤
        8 * Cb * (4 * Real.log (T + 3) / (1 + s) + 32 / Real.sqrt T) := by
      let key : ℕ → ℕ := fun n => (-⌊(Z.zero n).im⌋ - 1).toNat
      let M : ℕ := Fneg.sup key + 1
      calc
        ∑ n ∈ Fneg, 4 / (4 + ((Z.zero n).im - s) ^ 2)
          = ∑ k ∈ Finset.range M, ∑ n ∈ Fneg.filter (fun n => key n = k),
              4 / (4 + ((Z.zero n).im - s) ^ 2) :=
            (Finset.sum_fiberwise_of_maps_to (fun n hn =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hn))) _).symm
        _ ≤ ∑ k ∈ Finset.range M,
              (8 * Cb) * (Real.log (T + (k : ℝ) + 4) / (1 + s + (k : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hsub : Fneg.filter (fun n => key n = k) ⊆ unitBlock Z (-((k : ℤ) + 1)) := by
              intro n hn
              obtain ⟨hn_neg, hkn⟩ := Finset.mem_filter.mp hn
              have hlt0 : (Z.zero n).im < 0 := (Finset.mem_filter.mp hn_neg).2
              have hfl : ⌊(Z.zero n).im⌋ ≤ -1 := Int.floor_le_iff.mpr (by norm_num; linarith)
              have hfl_eq : ⌊(Z.zero n).im⌋ = -((k : ℤ) + 1) := by dsimp [key] at hkn; omega
              rw [mem_unitBlock_iff]
              exact ⟨hfl_eq ▸ Int.floor_le _, hfl_eq ▸ Int.lt_floor_add_one _⟩
            have hpt : ∀ n ∈ Fneg.filter (fun n => key n = k),
                4 / (4 + ((Z.zero n).im - s) ^ 2) ≤ 8 / (1 + s + (k : ℝ)) ^ 2 := by
              intro n hn
              have hmem := (mem_unitBlock_iff Z (-((k : ℤ) + 1)) n).mp (hsub hn)
              have hym : (Z.zero n).im < -(k : ℝ) := by push_cast at hmem; linarith [hmem.2]
              have hgap : s + (k : ℝ) ≤ s - (Z.zero n).im := by linarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hsq : (s + (k : ℝ)) ^ 2 ≤ ((Z.zero n).im - s) ^ 2 := by
                have := pow_le_pow_left₀ (by positivity) hgap 2
                linarith [show (s - (Z.zero n).im) ^ 2 = ((Z.zero n).im - s) ^ 2 by ring]
              nlinarith [sq_nonneg (s + (k : ℝ) - 1)]
            have hc := (by exact_mod_cast Finset.card_le_card hsub :
                ((Fneg.filter (fun n => key n = k)).card : ℝ) ≤
                ((unitBlock Z (-((k : ℤ) + 1))).card : ℝ)).trans (hblk (-((k : ℤ) + 1)))
            have habs : |((-((k : ℤ) + 1) : ℤ) : ℝ)| = (k : ℝ) + 1 := by
              push_cast; rw [abs_neg, abs_of_pos (by positivity)]
            rw [habs] at hc
            have hlog : Real.log ((k : ℝ) + 1 + 2) ≤ Real.log (T + (k : ℝ) + 4) :=
              Real.log_le_log (by positivity) (by linarith)
            calc
              ∑ n ∈ Fneg.filter (fun n => key n = k), 4 / (4 + ((Z.zero n).im - s) ^ 2)
                ≤ ∑ _n ∈ Fneg.filter (fun n => key n = k), (8 / (1 + s + (k : ℝ)) ^ 2) :=
                  Finset.sum_le_sum hpt
              _ = ((Fneg.filter (fun n => key n = k)).card : ℝ) * (8 / (1 + s + (k : ℝ)) ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (Cb * Real.log (T + (k : ℝ) + 4)) * (8 / (1 + s + (k : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hlog hCb.le))
                    (by positivity)
              _ = (8 * Cb) * (Real.log (T + (k : ℝ) + 4) / (1 + s + (k : ℝ)) ^ 2) := by ring
        _ = (8 * Cb) * ∑ k ∈ Finset.range M, Real.log (T + (k : ℝ) + 4) / (1 + s + (k : ℝ)) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (8 * Cb) * (4 * Real.log (T + 3) / (1 + s) + 32 / Real.sqrt T) :=
            mul_le_mul_of_nonneg_left (hblock_sum s M hs0) (by positivity)
    have hFhi : ∑ n ∈ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2) ≤
        16 * Cb * (4 * Real.log (T + 3) / (1 + (T - s)) + 32 / Real.sqrt T) := by
      let key : ℕ → ℕ := fun n => ⌊(Z.zero n).im - T⌋₊
      let M : ℕ := Fhi.sup key + 1
      calc
        ∑ n ∈ Fhi, 4 / (4 + ((Z.zero n).im - s) ^ 2)
          = ∑ k ∈ Finset.range M, ∑ n ∈ Fhi.filter (fun n => key n = k),
              4 / (4 + ((Z.zero n).im - s) ^ 2) :=
            (Finset.sum_fiberwise_of_maps_to (fun n hn =>
              Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hn))) _).symm
        _ ≤ ∑ k ∈ Finset.range M,
              (16 * Cb) * (Real.log (T + (k : ℝ) + 4) / (1 + (T - s) + (k : ℝ)) ^ 2) := by
            refine Finset.sum_le_sum fun k _ => ?_
            let m1 : ℤ := ⌊T + (k : ℝ)⌋
            have hsub : Fhi.filter (fun n => key n = k) ⊆ unitBlock Z m1 ∪ unitBlock Z (m1 + 1) := by
              intro n hn
              obtain ⟨hn_hi, hkn⟩ := Finset.mem_filter.mp hn
              have hgt : T < (Z.zero n).im := (Finset.mem_filter.mp hn_hi).2
              dsimp [key] at hkn
              have hk1 : (k : ℝ) ≤ (Z.zero n).im - T := by rw [← hkn]; exact Nat.floor_le (by linarith)
              have hk2 : (Z.zero n).im - T < (k : ℝ) + 1 := by rw [← hkn]; exact Nat.lt_floor_add_one _
              have hm1_le : (m1 : ℝ) ≤ T + (k : ℝ) := Int.floor_le _
              have hm1_lt : T + (k : ℝ) < (m1 : ℝ) + 1 := Int.lt_floor_add_one _
              rw [Finset.mem_union, mem_unitBlock_iff, mem_unitBlock_iff]
              by_cases hlt : (Z.zero n).im < (m1 : ℝ) + 1
              · left; exact ⟨by linarith, hlt⟩
              · right; push_cast; exact ⟨by linarith, by linarith⟩
            have hpt : ∀ n ∈ Fhi.filter (fun n => key n = k),
                4 / (4 + ((Z.zero n).im - s) ^ 2) ≤ 8 / (1 + (T - s) + (k : ℝ)) ^ 2 := by
              intro n hn
              obtain ⟨hn_hi, hkn⟩ := Finset.mem_filter.mp hn
              have hgt : T < (Z.zero n).im := (Finset.mem_filter.mp hn_hi).2
              dsimp [key] at hkn
              have hk1 : (k : ℝ) ≤ (Z.zero n).im - T := by rw [← hkn]; exact Nat.floor_le (by linarith)
              have hgap : (T - s) + (k : ℝ) ≤ (Z.zero n).im - s := by linarith
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hsq : ((T - s) + (k : ℝ)) ^ 2 ≤ ((Z.zero n).im - s) ^ 2 :=
                pow_le_pow_left₀ (by linarith) hgap 2
              nlinarith [sq_nonneg ((T - s) + (k : ℝ) - 1)]
            have hm1_nn : (0 : ℝ) ≤ (m1 : ℝ) := by
              have : (0 : ℤ) ≤ m1 := Int.floor_nonneg.mpr (by positivity)
              exact_mod_cast this
            have hm1_le : (m1 : ℝ) ≤ T + (k : ℝ) := Int.floor_le _
            have hcard_u : ((unitBlock Z m1 ∪ unitBlock Z (m1 + 1)).card : ℝ) ≤
                2 * Cb * Real.log (T + (k : ℝ) + 4) := by
              have hu : ((unitBlock Z m1 ∪ unitBlock Z (m1 + 1)).card : ℝ) ≤
                  ((unitBlock Z m1).card : ℝ) + ((unitBlock Z (m1 + 1)).card : ℝ) := by
                exact_mod_cast Finset.card_union_le _ _
              have hb1 := hblk m1
              have hb2 := hblk (m1 + 1)
              have ha1 : |(m1 : ℝ)| = (m1 : ℝ) := abs_of_nonneg hm1_nn
              have ha2 : |((m1 + 1 : ℤ) : ℝ)| = (m1 : ℝ) + 1 := by
                push_cast; exact abs_of_nonneg (by linarith)
              rw [ha1] at hb1
              rw [ha2] at hb2
              have hl1 : Real.log ((m1 : ℝ) + 2) ≤ Real.log (T + (k : ℝ) + 4) :=
                Real.log_le_log (by linarith) (by linarith)
              have hl2 : Real.log ((m1 : ℝ) + 1 + 2) ≤ Real.log (T + (k : ℝ) + 4) :=
                Real.log_le_log (by linarith) (by linarith)
              nlinarith
            have hcard_flt : ((Fhi.filter (fun n => key n = k)).card : ℝ) ≤
                2 * Cb * Real.log (T + (k : ℝ) + 4) :=
              (by exact_mod_cast Finset.card_le_card hsub :
                ((Fhi.filter (fun n => key n = k)).card : ℝ) ≤
                ((unitBlock Z m1 ∪ unitBlock Z (m1 + 1)).card : ℝ)).trans hcard_u
            calc
              ∑ n ∈ Fhi.filter (fun n => key n = k), 4 / (4 + ((Z.zero n).im - s) ^ 2)
                ≤ ∑ _n ∈ Fhi.filter (fun n => key n = k), (8 / (1 + (T - s) + (k : ℝ)) ^ 2) :=
                  Finset.sum_le_sum hpt
              _ = ((Fhi.filter (fun n => key n = k)).card : ℝ) * (8 / (1 + (T - s) + (k : ℝ)) ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * Cb * Real.log (T + (k : ℝ) + 4)) * (8 / (1 + (T - s) + (k : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_right hcard_flt (by positivity)
              _ = (16 * Cb) * (Real.log (T + (k : ℝ) + 4) / (1 + (T - s) + (k : ℝ)) ^ 2) := by ring
        _ = (16 * Cb) * ∑ k ∈ Finset.range M,
              Real.log (T + (k : ℝ) + 4) / (1 + (T - s) + (k : ℝ)) ^ 2 := by
            rw [Finset.mul_sum]
        _ ≤ (16 * Cb) * (4 * Real.log (T + 3) / (1 + (T - s)) + 32 / Real.sqrt T) :=
            mul_le_mul_of_nonneg_left (hblock_sum (T - s) M (by linarith)) (by positivity)
    have hnn1 : 0 ≤ Real.log (T + 3) / (1 + s) := by positivity
    have hnn2 : 0 ≤ Real.log (T + 3) / (1 + (T - s)) :=
      div_nonneg (by linarith) (by linarith)
    have hnn3 : 0 ≤ 1 / Real.sqrt T := by positivity
    have h4a : 4 * Real.log (T + 3) / (1 + s) = 4 * (Real.log (T + 3) / (1 + s)) := by ring
    have h4b : 4 * Real.log (T + 3) / (1 + (T - s)) = 4 * (Real.log (T + 3) / (1 + (T - s))) := by ring
    have h32 : (32 : ℝ) / Real.sqrt T = 32 * (1 / Real.sqrt T) := by ring
    rw [h4a, h32] at hFneg
    rw [h4b, h32] at hFhi
    nlinarith
  exact Real.tsum_le_of_sum_le (fun _ => by split_ifs <;> positivity) hfin

/-- Tail bound for the finite in-window sum `∑_{n ∈ posNum Z T} 4 / (4 + (γ_n - s)^2)` outside `[0, T]`. -/
lemma in_cauchy_outside_pointwise (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      (∀ s : ℝ, s < 0 →
        (∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤ C * Real.log (T + 3) / (1 + (-s))) ∧
      (∀ s : ℝ, T < s →
        (∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2)) ≤ C * Real.log (T + 3) / (1 + (s - T))) := by
  obtain ⟨Cb, hCb, hblk⟩ := unitBlock_card_le Z hRH
  refine ⟨32 * Cb, by positivity, fun T hT => ⟨?_, ?_⟩⟩
  · intro s hs
    let key : ℕ → ℕ := fun n => ⌊(Z.zero n).im⌋₊
    let M : ℕ := (posNum Z T).sup key + 1
    calc
      ∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2)
        = ∑ k ∈ Finset.range M, ∑ n ∈ (posNum Z T).filter (fun n => key n = k),
            4 / (4 + ((Z.zero n).im - s) ^ 2) :=
          (Finset.sum_fiberwise_of_maps_to (fun n hn =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hn))) _).symm
      _ ≤ ∑ k ∈ Finset.range M, (8 * Cb * Real.log (T + 3)) * ((1 : ℝ) / (1 + (-s) + (k : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hne : ((posNum Z T).filter (fun n => key n = k)).Nonempty
          · obtain ⟨n0, hn0⟩ := hne
            have hn0_pos := (mem_posNum_iff Z T n0).mp (Finset.mem_filter.mp hn0).1
            have hkT : (k : ℝ) ≤ T := by
              have h1 := (Finset.mem_filter.mp hn0).2
              dsimp [key] at h1
              rw [← h1]
              exact (Nat.floor_le hn0_pos.1.le).trans hn0_pos.2
            have hsub : (posNum Z T).filter (fun n => key n = k) ⊆ unitBlock Z (k : ℤ) := by
              intro n hn
              have hpos := (mem_posNum_iff Z T n).mp (Finset.mem_filter.mp hn).1
              have hk' := (Finset.mem_filter.mp hn).2
              dsimp [key] at hk'
              rw [mem_unitBlock_iff]; push_cast
              exact ⟨by rw [← hk']; exact Nat.floor_le hpos.1.le, by rw [← hk']; exact Nat.lt_floor_add_one _⟩
            have hpt : ∀ n ∈ (posNum Z T).filter (fun n => key n = k),
                4 / (4 + ((Z.zero n).im - s) ^ 2) ≤ 8 / (1 + (-s) + (k : ℝ)) ^ 2 := by
              intro n hn
              have hmem := (mem_unitBlock_iff Z (k : ℤ) n).mp (hsub hn)
              push_cast at hmem
              have hgap : (-s) + (k : ℝ) ≤ (Z.zero n).im - s := by linarith [hmem.1]
              have hden : 0 < (1 + (-s) + (k : ℝ)) ^ 2 := by
                have : 0 < 1 + (-s) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
                positivity
              rw [div_le_div_iff₀ (by positivity) hden]
              have hsq : ((-s) + (k : ℝ)) ^ 2 ≤ ((Z.zero n).im - s) ^ 2 :=
                pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hgap 2
              nlinarith [sq_nonneg ((-s) + (k : ℝ) - 1)]
            have hc := (by exact_mod_cast Finset.card_le_card hsub :
                (((posNum Z T).filter (fun n => key n = k)).card : ℝ) ≤
                ((unitBlock Z (k : ℤ)).card : ℝ)).trans (hblk (k : ℤ))
            have habs : |((k : ℤ) : ℝ)| = (k : ℝ) := by simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
            rw [habs] at hc
            have hlog : Real.log ((k : ℝ) + 2) ≤ Real.log (T + 3) :=
              Real.log_le_log (by positivity) (by linarith)
            calc
              ∑ n ∈ (posNum Z T).filter (fun n => key n = k), 4 / (4 + ((Z.zero n).im - s) ^ 2)
                ≤ ∑ _n ∈ (posNum Z T).filter (fun n => key n = k), (8 / (1 + (-s) + (k : ℝ)) ^ 2) :=
                  Finset.sum_le_sum hpt
              _ = (((posNum Z T).filter (fun n => key n = k)).card : ℝ) *
                    (8 / (1 + (-s) + (k : ℝ)) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (Cb * Real.log (T + 3)) * (8 / (1 + (-s) + (k : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_right (hc.trans (mul_le_mul_of_nonneg_left hlog hCb.le))
                    (by positivity)
              _ = (8 * Cb * Real.log (T + 3)) * ((1 : ℝ) / (1 + (-s) + (k : ℝ)) ^ 2) := by ring
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
            exact mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) (by positivity)
      _ = (8 * Cb * Real.log (T + 3)) * ∑ k ∈ Finset.range M, (1 : ℝ) / (1 + (-s) + (k : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (8 * Cb * Real.log (T + 3)) * (2 / (1 + (-s))) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le (-s) (by linarith) M)
            (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
      _ ≤ 32 * Cb * Real.log (T + 3) / (1 + (-s)) := by
          have hnn : 0 ≤ Cb * Real.log (T + 3) / (1 + (-s)) :=
            div_nonneg (mul_nonneg hCb.le (Real.log_nonneg (by linarith))) (by linarith)
          linarith [show (8 * Cb * Real.log (T + 3)) * (2 / (1 + (-s))) =
                      16 * (Cb * Real.log (T + 3) / (1 + (-s))) by ring,
                    show 32 * Cb * Real.log (T + 3) / (1 + (-s)) =
                      32 * (Cb * Real.log (T + 3) / (1 + (-s))) by ring]
  · intro s hs
    let key : ℕ → ℕ := fun n => ⌊T - (Z.zero n).im⌋₊
    let M : ℕ := (posNum Z T).sup key + 1
    calc
      ∑ n ∈ posNum Z T, 4 / (4 + ((Z.zero n).im - s) ^ 2)
        = ∑ k ∈ Finset.range M, ∑ n ∈ (posNum Z T).filter (fun n => key n = k),
            4 / (4 + ((Z.zero n).im - s) ^ 2) :=
          (Finset.sum_fiberwise_of_maps_to (fun n hn =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hn))) _).symm
      _ ≤ ∑ k ∈ Finset.range M, (16 * Cb * Real.log (T + 3)) * ((1 : ℝ) / (1 + (s - T) + (k : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun k _ => ?_
          by_cases hne : ((posNum Z T).filter (fun n => key n = k)).Nonempty
          · obtain ⟨n0, hn0⟩ := hne
            have hn0_pos := (mem_posNum_iff Z T n0).mp (Finset.mem_filter.mp hn0).1
            have hkT : (k : ℝ) ≤ T := by
              have h1 := (Finset.mem_filter.mp hn0).2
              dsimp [key] at h1
              rw [← h1]
              exact (Nat.floor_le (by linarith [hn0_pos.2])).trans (by linarith [hn0_pos.1])
            let m1 : ℤ := ⌊T - ((k : ℝ) + 1)⌋
            have hsub : (posNum Z T).filter (fun n => key n = k) ⊆
                unitBlock Z m1 ∪ unitBlock Z (m1 + 1) := by
              intro n hn
              have hpos := (mem_posNum_iff Z T n).mp (Finset.mem_filter.mp hn).1
              have hk' := (Finset.mem_filter.mp hn).2
              dsimp [key] at hk'
              have hlo : (k : ℝ) ≤ T - (Z.zero n).im := by rw [← hk']; exact Nat.floor_le (by linarith [hpos.2])
              have hhi : T - (Z.zero n).im < (k : ℝ) + 1 := by rw [← hk']; exact Nat.lt_floor_add_one _
              have hm1_le : (m1 : ℝ) ≤ T - ((k : ℝ) + 1) := Int.floor_le _
              have hm1_lt : T - ((k : ℝ) + 1) < (m1 : ℝ) + 1 := Int.lt_floor_add_one _
              rw [Finset.mem_union, mem_unitBlock_iff, mem_unitBlock_iff]
              by_cases hlt : (Z.zero n).im < (m1 : ℝ) + 1
              · left; exact ⟨by linarith, hlt⟩
              · right; push_cast; exact ⟨by linarith, by linarith⟩
            have hpt : ∀ n ∈ (posNum Z T).filter (fun n => key n = k),
                4 / (4 + ((Z.zero n).im - s) ^ 2) ≤ 8 / (1 + (s - T) + (k : ℝ)) ^ 2 := by
              intro n hn
              have hpos := (mem_posNum_iff Z T n).mp (Finset.mem_filter.mp hn).1
              have hk' := (Finset.mem_filter.mp hn).2
              dsimp [key] at hk'
              have hlo : (k : ℝ) ≤ T - (Z.zero n).im := by rw [← hk']; exact Nat.floor_le (by linarith [hpos.2])
              have hgap : (s - T) + (k : ℝ) ≤ s - (Z.zero n).im := by linarith
              have hden : 0 < (1 + (s - T) + (k : ℝ)) ^ 2 := by
                have : 0 < 1 + (s - T) + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
                positivity
              rw [div_le_div_iff₀ (by positivity) hden]
              have hsq : ((s - T) + (k : ℝ)) ^ 2 ≤ ((Z.zero n).im - s) ^ 2 := by
                have := pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hgap 2
                linarith [show (s - (Z.zero n).im) ^ 2 = ((Z.zero n).im - s) ^ 2 by ring]
              nlinarith [sq_nonneg ((s - T) + (k : ℝ) - 1)]
            have hm1_abs : |(m1 : ℝ)| ≤ T := by
              have hm1_le : (m1 : ℝ) ≤ T - ((k : ℝ) + 1) := Int.floor_le _
              have hm1_lt : T - ((k : ℝ) + 1) < (m1 : ℝ) + 1 := Int.lt_floor_add_one _
              rw [abs_le]
              constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
            have hm2_abs : |((m1 + 1 : ℤ) : ℝ)| ≤ T + 1 := by
              push_cast
              have := abs_add_le (m1 : ℝ) 1
              rw [abs_of_pos zero_lt_one] at this
              linarith
            have hcard_u : ((unitBlock Z m1 ∪ unitBlock Z (m1 + 1)).card : ℝ) ≤
                2 * Cb * Real.log (T + 3) := by
              have hu : ((unitBlock Z m1 ∪ unitBlock Z (m1 + 1)).card : ℝ) ≤
                  ((unitBlock Z m1).card : ℝ) + ((unitBlock Z (m1 + 1)).card : ℝ) := by
                exact_mod_cast Finset.card_union_le _ _
              have hb1 := hblk m1
              have hb2 := hblk (m1 + 1)
              have hl1 : Real.log (|(m1 : ℝ)| + 2) ≤ Real.log (T + 3) :=
                Real.log_le_log (by positivity) (by linarith)
              have hl2 : Real.log (|((m1 + 1 : ℤ) : ℝ)| + 2) ≤ Real.log (T + 3) :=
                Real.log_le_log (by positivity) (by linarith)
              nlinarith
            have hcard_flt : (((posNum Z T).filter (fun n => key n = k)).card : ℝ) ≤
                2 * Cb * Real.log (T + 3) :=
              (by exact_mod_cast Finset.card_le_card hsub :
                (((posNum Z T).filter (fun n => key n = k)).card : ℝ) ≤
                ((unitBlock Z m1 ∪ unitBlock Z (m1 + 1)).card : ℝ)).trans hcard_u
            calc
              ∑ n ∈ (posNum Z T).filter (fun n => key n = k), 4 / (4 + ((Z.zero n).im - s) ^ 2)
                ≤ ∑ _n ∈ (posNum Z T).filter (fun n => key n = k),
                    (8 / (1 + (s - T) + (k : ℝ)) ^ 2) := Finset.sum_le_sum hpt
              _ = (((posNum Z T).filter (fun n => key n = k)).card : ℝ) *
                    (8 / (1 + (s - T) + (k : ℝ)) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * Cb * Real.log (T + 3)) * (8 / (1 + (s - T) + (k : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_right hcard_flt (by positivity)
              _ = (16 * Cb * Real.log (T + 3)) * ((1 : ℝ) / (1 + (s - T) + (k : ℝ)) ^ 2) := by ring
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
            exact mul_nonneg (mul_nonneg (by positivity) (Real.log_nonneg (by linarith))) (by positivity)
      _ = (16 * Cb * Real.log (T + 3)) *
            ∑ k ∈ Finset.range M, (1 : ℝ) / (1 + (s - T) + (k : ℝ)) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (16 * Cb * Real.log (T + 3)) * (2 / (1 + (s - T))) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_shift_le (s - T) (by linarith) M)
            (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
      _ = 32 * Cb * Real.log (T + 3) / (1 + (s - T)) := by ring

/-- Relating a `posNum Z T` sum to a weighted sum over a full finset `Γ` on `(0, T]`. -/
lemma posNum_sum_eq_full (Z : ZetaZeroEnumeration) (hRH : RiemannHypothesis) {T : ℝ}
    {Γ : Finset ℝ} (hΓ : ∀ y, y ∈ Γ ↔ y ∈ Set.Ioc 0 T ∧ 0 < AM110Seed.ord y)
    {E : Type*} [AddCommMonoid E] (f : ℝ → E) :
    (∑ n ∈ posNum Z T, f (Z.zero n).im) = ∑ y ∈ Γ, AM110Seed.ord y • f y := by
  have hmaps : ∀ n ∈ posNum Z T, (Z.zero n).im ∈ Γ := by
    intro n hn
    rw [hΓ]
    refine ⟨(mem_posNum_iff Z T n).mp hn, (AM110Seed.ord_pos_iff _).mpr ?_⟩
    rw [AM110Seed.critPt_eta (AM110Seed.root_re hRH (Z.mem_strip n))]
    exact Z.mem_strip n
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun n => f (Z.zero n).im)]
  refine Finset.sum_congr rfl fun y hy => ?_
  have hconst : ∑ n ∈ (posNum Z T).filter (fun n => (Z.zero n).im = y), f (Z.zero n).im =
      ((posNum Z T).filter (fun n => (Z.zero n).im = y)).card • f y := by
    rw [Finset.sum_congr rfl (fun n hn => congrArg f (Finset.mem_filter.mp hn).2),
        Finset.sum_const]
  rw [hconst]
  congr 1
  have hp := (hΓ y).mp hy
  let V : Set ℕ := {n | Z.zero n = AM110Seed.critPt y}
  have hV : V.Finite := (Z.finite_norm_le ‖AM110Seed.critPt y‖).subset fun n hn => by
    change Z.zero n = AM110Seed.critPt y at hn
    rw [Set.mem_ofPred_eq, hn]
  have hf : (posNum Z T).filter (fun n => (Z.zero n).im = y) = hV.toFinset := by
    ext n
    rw [Finset.mem_filter, hV.mem_toFinset]
    change (n ∈ posNum Z T ∧ (Z.zero n).im = y) ↔ Z.zero n = AM110Seed.critPt y
    constructor
    · rintro ⟨_, he⟩
      rw [← AM110Seed.critPt_eta (AM110Seed.root_re hRH (Z.mem_strip n)), he]
    · intro h
      rw [h, AM110Seed.critPt_im]
      exact ⟨(mem_posNum_iff Z T n).mpr (by simpa only [h, AM110Seed.critPt_im] using Set.mem_Ioc.mp hp.1), rfl⟩
  rw [hf, ← Set.ncard_eq_toFinset_card V hV]
  exact Z.count_fiber _ ((AM110Seed.ord_pos_iff y).mp hp.2)

/-- Trivial upper bound `F(x, t) ≤ C * t * (log (2 * t))^2` for all `t ≥ 1`. -/
lemma F_trivial_upper (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x t : ℝ) (Γ : Finset ℝ), 1 ≤ t →
      (∀ y, y ∈ Γ ↔ y ∈ Set.Ioc 0 t ∧ 0 < AM110Seed.ord y) →
      (∑ y ∈ Γ, ∑ z ∈ Γ, ((AM110Seed.ord y * AM110Seed.ord z : ℕ) : ℝ) *
        (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)) ≤
        C * t * (Real.log (2 * t)) ^ 2 := by
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨Cz, hCz, hCauchy⟩ := zero_cauchy_sum_le Z hRH
  obtain ⟨cR, hcR, hRVM⟩ := riemannVonMangoldt_asymptotic
  let Cu : ℝ := 1 / (2 * Real.pi) + cR + 1 / Real.log 2 + 2 * (zeroCountUpTo 2 : ℝ) + 1
  have hcount : ∀ t : ℝ, 1 ≤ t → (zeroCountUpTo t : ℝ) ≤ Cu * t * Real.log (2 * t) := by
    intro t ht
    by_cases ht2 : t < 2
    · have h1 := zeroCountUpTo_mono ht2.le
      have hl : 1 / 2 ≤ Real.log (2 * t) := by
        linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ 2 * t)]
      have hCu : 2 * (zeroCountUpTo 2 : ℝ) + 1 ≤ Cu := by
        dsimp only [Cu]; linarith [show 0 ≤ 1 / (2 * Real.pi) + cR + 1 / Real.log 2 by positivity]
      have hnn : 0 ≤ (zeroCountUpTo 2 : ℝ) := Nat.cast_nonneg _
      have htl : (1 / 2 : ℝ) ≤ t * Real.log (2 * t) := by nlinarith
      nlinarith
    · push Not at ht2
      let R : ℝ := 2 * Real.pi * Real.exp 1
      have hR1 : 1 ≤ R := by
        have h1 : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr zero_le_one
        have hp := Real.pi_gt_three
        unfold R; nlinarith
      have hb := (abs_le.mp (hRVM t ht2)).2
      have hlog1 : Real.log (t / R) ≤ Real.log (2 * t) :=
        Real.log_le_log (by positivity) ((div_le_iff₀ (by linarith)).mpr (by nlinarith))
      have hlog2 : Real.log t ≤ Real.log (2 * t) := Real.log_le_log (by linarith) (by linarith)
      have hlog3 : Real.log 2 ≤ Real.log (2 * t) := Real.log_le_log (by norm_num) (by linarith)
      have h78 : (7 / 8 : ℝ) ≤ (1 / Real.log 2) * t * Real.log (2 * t) := by
        have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        have h := mul_le_mul_of_nonneg_left hlog3 (show 0 ≤ t / Real.log 2 by positivity)
        rw [div_mul_cancel₀ _ hl2.ne'] at h
        rw [show (1 / Real.log 2) * t = t / Real.log 2 by ring]
        linarith
      have hct : cR * Real.log t ≤ cR * t * Real.log (2 * t) := by
        have hl_nn : 0 ≤ Real.log t := Real.log_nonneg (by linarith)
        have h1 : Real.log t ≤ t * Real.log (2 * t) := by nlinarith
        nlinarith
      have hmain : (t / (2 * Real.pi)) * Real.log (t / R) ≤
          (1 / (2 * Real.pi)) * t * Real.log (2 * t) := by
        have : (1 / (2 * Real.pi)) * t = t / (2 * Real.pi) := by ring
        rw [this]; exact mul_le_mul_of_nonneg_left hlog1 (by positivity)
      have hCu : 1 / (2 * Real.pi) + cR + 1 / Real.log 2 ≤ Cu := by
        dsimp only [Cu]; linarith [Nat.cast_nonneg (α := ℝ) (zeroCountUpTo 2)]
      have hl_nn : 0 ≤ t * Real.log (2 * t) := mul_nonneg (by linarith) (Real.log_nonneg (by linarith))
      change (zeroCountUpTo t : ℝ) - ((t / (2 * Real.pi)) * Real.log (t / R) + 7 / 8) ≤ cR * Real.log t at hb
      nlinarith
  refine ⟨16 * Cz * Cu, by positivity, fun x t Γ ht hΓ => ?_⟩
  have hlog_cmp : Real.log (t + 3) ≤ 4 * Real.log (2 * t) := by
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have h1 : t + 3 ≤ (2 * t) ^ 4 := by
      have : (2 * t) ^ 4 = 16 * (t ^ 2) ^ 2 := by ring
      nlinarith
    calc
      Real.log (t + 3) ≤ Real.log ((2 * t) ^ 4) := Real.log_le_log (by linarith) h1
      _ = 4 * Real.log (2 * t) := by rw [Real.log_pow]; norm_num
  have hinner : ∀ y ∈ Γ,
      ∑ z ∈ Γ, ((AM110Seed.ord z : ℝ)) * (4 / (4 + (y - z) ^ 2)) ≤ 16 * Cz * Real.log (2 * t) := by
    intro y hy
    have hy_mem := ((hΓ y).mp hy).1
    have heq : ∑ z ∈ Γ, ((AM110Seed.ord z : ℝ)) * (4 / (4 + (y - z) ^ 2)) =
        ∑ n ∈ posNum Z t, 4 / (4 + ((Z.zero n).im - y) ^ 2) := by
      have h := posNum_sum_eq_full Z hRH hΓ (fun z => 4 / (4 + (z - y) ^ 2))
      rw [h]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [nsmul_eq_mul, show (z - y) ^ 2 = (y - z) ^ 2 by ring]
    rw [heq]
    obtain ⟨hsum, hbd⟩ := hCauchy y
    have hle := hsum.sum_le_tsum (posNum Z t) (fun _ _ => by positivity)
    have h4 : ∑ n ∈ posNum Z t, 4 / (4 + ((Z.zero n).im - y) ^ 2) ≤ 4 * (Cz * Real.log (|y| + 3)) := by
      have : ∑ n ∈ posNum Z t, 4 / (4 + ((Z.zero n).im - y) ^ 2) =
          4 * ∑ n ∈ posNum Z t, (1 : ℝ) / (4 + ((Z.zero n).im - y) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (hle.trans hbd) (by norm_num)
    have habs : |y| = y := abs_of_pos hy_mem.1
    have hly : Real.log (|y| + 3) ≤ Real.log (t + 3) := by
      rw [habs]; exact Real.log_le_log (by linarith [hy_mem.1]) (by linarith [hy_mem.2])
    nlinarith
  have hmass : ∑ y ∈ Γ, (AM110Seed.ord y : ℝ) = (zeroCountUpTo t : ℝ) := by
    have h1 := posNum_sum_eq_full Z hRH hΓ (fun _ => (1 : ℝ))
    simp only [nsmul_eq_mul, mul_one, Finset.sum_const] at h1
    have h2 := num_Ioc_card Z (a := 0) (b := t) le_rfl (by linarith)
    rw [zeroCountUpTo_zero, sub_zero] at h2
    have hset : posNum Z t = (finite_num_window Z t).toFinset.filter
        (fun n => 0 < (Z.zero n).im ∧ (Z.zero n).im ≤ t) := by
      ext n
      rw [mem_posNum_iff, Finset.mem_filter, (finite_num_window Z t).mem_toFinset]
      constructor
      · intro h; exact ⟨by change |(Z.zero n).im| ≤ t; rw [abs_of_pos h.1]; exact h.2, h⟩
      · exact And.right
    rw [← h1, hset, h2]
  calc
    ∑ y ∈ Γ, ∑ z ∈ Γ, ((AM110Seed.ord y * AM110Seed.ord z : ℕ) : ℝ) *
        (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
      ≤ ∑ y ∈ Γ, (AM110Seed.ord y : ℝ) *
          (∑ z ∈ Γ, (AM110Seed.ord z : ℝ) * (4 / (4 + (y - z) ^ 2))) := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ => ?_
        push_cast
        have hcos : Real.cos ((y - z) * Real.log x) ≤ 1 := Real.cos_le_one _
        have hnn : 0 ≤ (AM110Seed.ord y : ℝ) * (AM110Seed.ord z : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          positivity
        nlinarith
    _ ≤ ∑ y ∈ Γ, (AM110Seed.ord y : ℝ) * (16 * Cz * Real.log (2 * t)) :=
        Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hinner y hy) (Nat.cast_nonneg _)
    _ = (∑ y ∈ Γ, (AM110Seed.ord y : ℝ)) * (16 * Cz * Real.log (2 * t)) := by rw [← Finset.sum_mul]
    _ = (zeroCountUpTo t : ℝ) * (16 * Cz * Real.log (2 * t)) := by rw [hmass]
    _ ≤ (Cu * t * Real.log (2 * t)) * (16 * Cz * Real.log (2 * t)) :=
        mul_le_mul_of_nonneg_right (hcount t ht) (mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
    _ = 16 * Cz * Cu * t * (Real.log (2 * t)) ^ 2 := by ring

end

end Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
