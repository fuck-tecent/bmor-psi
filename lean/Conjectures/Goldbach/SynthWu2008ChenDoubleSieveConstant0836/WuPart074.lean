import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart067
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart070

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: NodeCross

namespace NodeExtension

open Real

open scoped Interval

noncomputable def sigma (a b c : ℝ) : ℝ :=
  ∫ v in a..b, log (c / (v - 1)) / v

noncomputable def D0 : ℝ := sigma 3 5 4

theorem sigma_integrable {a b c : ℝ} (ha : 1 < a) (hab : a ≤ b) (hc : 0 < c) :
    IntervalIntegrable (fun v => log (c / (v - 1)) / v) MeasureTheory.volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le hab]
  apply ContinuousOn.div
  · apply ContinuousOn.log
    · exact continuousOn_const.div (continuousOn_id.sub continuousOn_const)
        (fun v hv => (sub_pos.mpr (ha.trans_le hv.1)).ne')
    · intro v hv
      exact ne_of_gt (div_pos hc (by linarith [hv.1]))
  · exact continuousOn_id
  · intro v hv
    dsimp
    linarith [hv.1]

theorem D0_bounds : 0 ≤ D0 ∧ D0 ≤ 2 / 3 := by
  have hi := sigma_integrable (a := 3) (b := 5) (c := 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hn (v : ℝ) (hv : v ∈ Set.Icc 3 5) : 0 ≤ log (4 / (v - 1)) / v := by
    apply div_nonneg
    · apply log_nonneg
      apply (le_div_iff₀ (by linarith [hv.1] : 0 < v - 1)).2
      linarith [hv.2]
    · linarith [hv.1]
  have hu (v : ℝ) (hv : v ∈ Set.Icc 3 5) : log (4 / (v - 1)) / v ≤ 1 / 3 := by
    have hp : 0 < v - 1 := by linarith [hv.1]
    have hq : 4 / (v - 1) ≤ 2 := (div_le_iff₀ hp).2 (by linarith [hv.1])
    have hl : log (4 / (v - 1)) ≤ 1 := by
      have hlog := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have hm := log_le_log (div_pos (by norm_num) hp) hq
      linarith
    apply (div_le_iff₀ (by linarith [hv.1] : 0 < v)).2
    linarith [hv.1]
  constructor
  · exact intervalIntegral.integral_nonneg (by norm_num) hn
  · have h := intervalIntegral.integral_mono_on (by norm_num : (3 : ℝ) ≤ 5)
      hi (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (1 : ℝ) / 3)
        MeasureTheory.volume 3 5) hu
    norm_num [D0, sigma] at h ⊢
    exact h

theorem D0_lt_one : D0 < 1 := by linarith [D0_bounds.2]

theorem actual_h4_tail {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10) :
    (∫ v in (3 : ℝ)..5, Wu2008DoubleSieve.wuImprovementLimit true δ v / v) ≤
      Wu2008DoubleSieve.wuImprovementLimit false δ 4 := by
  have hc := Wu2008DoubleSieve.wuImprovementLimit_lower_cross hd hdhi
    (s := 4) (t := 6) (by norm_num) (by norm_num) (by norm_num)
  have hn := Wu2008DoubleSieve.wuImprovementLimit_nonneg false hd
    (by linarith : δ < 1 / 2) (s := 6) (by norm_num) (by norm_num)
  norm_num at hc
  linarith

end NodeExtension

end

section

-- Source: NodeFubini

namespace NodeExtension

open Real Set MeasureTheory

open scoped Interval

theorem integral_Icc {a b : ℝ} (hab : a ≤ b) (f : ℝ → ℝ) :
    (∫ x in a..b, f x) = ∫ x in Icc a b, f x := by
  rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]

theorem clip_lower {a b c : ℝ} (hc : c ∈ Icc a b) (f : ℝ → ℝ) :
    (∫ x in Icc a b, if c ≤ x then f x else 0) = ∫ x in c..b, f x := by
  rw [integral_Icc hc.2]
  have he : (Ici c) ∩ Icc a b = Icc c b := by
    ext x
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨hcx, _, hxb⟩; exact ⟨hcx, hxb⟩
    · rintro ⟨hcx, hxb⟩; exact ⟨hcx, hc.1.trans hcx, hxb⟩
  change (∫ x in Icc a b, (Ici c).indicator f x) = _
  rw [MeasureTheory.integral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, he]

theorem clip_upper {a b c : ℝ} (hc : c ∈ Icc a b) (f : ℝ → ℝ) :
    (∫ x in Icc a b, if x ≤ c then f x else 0) = ∫ x in a..c, f x := by
  rw [integral_Icc hc.1]
  have he : (Iic c) ∩ Icc a b = Icc a c := by
    ext x
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    constructor
    · rintro ⟨hxc, hax, _⟩; exact ⟨hax, hxc⟩
    · rintro ⟨hax, hxc⟩; exact ⟨hxc, hax, hxc.trans hc.2⟩
  change (∫ x in Icc a b, (Iic c).indicator f x) = _
  rw [MeasureTheory.integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, he]

theorem triangle_swap {a b : ℝ} (hab : a ≤ b) (F : ℝ × ℝ → ℝ)
    (hF : IntegrableOn F (Icc a b ×ˢ Icc a b)) :
    (∫ x in a..b, ∫ t in x..b, F (x, t)) =
      ∫ t in a..b, ∫ x in a..t, F (x, t) := by
  let G : ℝ × ℝ → ℝ := {p | p.1 ≤ p.2}.indicator F
  have hi : Integrable G ((volume.restrict (Icc a b)).prod
      (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact hF.indicator (measurableSet_le measurable_fst measurable_snd)
  have hf := MeasureTheory.integral_integral_swap (f := fun x t => G (x,t)) hi
  rw [integral_Icc hab, integral_Icc hab]
  calc
    _ = ∫ x in Icc a b, ∫ t in Icc a b, G (x,t) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      exact (clip_lower hx (fun t => F (x,t))).symm
    _ = ∫ t in Icc a b, ∫ x in Icc a b, G (x,t) := hf
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      exact clip_upper ht (fun x => F (x,t))

theorem reciprocal_continuous {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ContinuousOn (fun x : ℝ => 1 / x) (uIcc a b) := by
  apply continuousOn_const.div continuousOn_id
  rw [uIcc_of_le hab]
  intro x hx
  dsimp
  linarith [hx.1]

theorem triangle_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {p : ℝ → ℝ} (hp : IntervalIntegrable p volume a b) :
    (∫ x in a..b, (∫ t in x..b, p t) / x) =
      ∫ t in a..b, p t * log (t / a) := by
  have hq := (reciprocal_continuous ha hab).intervalIntegrable (μ := volume)
  have hip := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hp
  have hiq := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hq
  have hF : IntegrableOn (fun z : ℝ × ℝ => (1 / z.1) * p z.2)
      (Icc a b ×ˢ Icc a b) := by
    change Integrable _ ((volume.prod volume).restrict (Icc a b ×ˢ Icc a b))
    rw [← Measure.prod_restrict]
    exact hiq.mul_prod hip
  have hleft (x : ℝ) :
      (∫ t in x..b, p t) / x = ∫ t in x..b, (1 / x) * p t := by
    rw [intervalIntegral.integral_const_mul, one_div_mul_eq_div]
  have hright (t : ℝ) (ht : t ∈ uIcc a b) :
      (∫ x in a..t, (1 / x) * p t) = p t * log (t / a) := by
    have ht' : a ≤ t := ((uIcc_of_le hab) ▸ ht).1
    rw [intervalIntegral.integral_mul_const,
      integral_one_div_of_pos ha (ha.trans_le ht'), mul_comm]
  exact (intervalIntegral.integral_congr (fun x _ => hleft x)).trans
    ((triangle_swap hab (fun z => (1 / z.1) * p z.2) hF).trans
      (intervalIntegral.integral_congr hright))

theorem tail_div_integrable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {p : ℝ → ℝ} (hp : IntervalIntegrable p volume a b) :
    IntervalIntegrable (fun x => (∫ t in x..b, p t) / x) volume a b := by
  apply ContinuousOn.intervalIntegrable
  apply ContinuousOn.div
  · exact intervalIntegral.continuousOn_primitive_interval_left
      ((intervalIntegrable_iff' (by finiteness)).mp hp)
  · exact continuousOn_id
  · rw [uIcc_of_le hab]
    intro x hx
    dsimp
    linarith [hx.1]

theorem shifted_tail {a b : ℝ} (ha : 0 < a + 1) (hab : a ≤ b)
    {p : ℝ → ℝ} (hp : IntervalIntegrable p volume a b) (c : ℝ) :
    IntervalIntegrable (fun x => (c + ∫ t in (x - 1)..b, p t) / x)
      volume (a + 1) (b + 1) ∧
    (∫ x in (a + 1)..(b + 1), (c + ∫ t in (x - 1)..b, p t) / x) =
      c * log ((b + 1) / (a + 1)) +
        ∫ t in a..b, p t * log ((t + 1) / (a + 1)) := by
  have hab' : a + 1 ≤ b + 1 := by linarith
  have hshift : IntervalIntegrable (fun y => p (y - 1)) volume (a + 1) (b + 1) := by
    exact hp.comp_sub_right 1
  have he (x : ℝ) : (∫ y in x..(b + 1), p (y - 1)) = ∫ t in (x - 1)..b, p t := by
    rw [intervalIntegral.integral_comp_sub_right]
    simp
  have hi1 : IntervalIntegrable (fun x : ℝ => c / x) volume (a + 1) (b + 1) := by
    simpa only [mul_one_div] using ((reciprocal_continuous ha hab').intervalIntegrable
      (μ := volume)).const_mul c
  have hi2 := tail_div_integrable ha hab' hshift
  simp_rw [he] at hi2
  constructor
  · simpa only [add_div] using hi1.add hi2
  · have heq : (fun x => (c + ∫ t in (x - 1)..b, p t) / x) =
        (fun x => c / x + (∫ t in (x - 1)..b, p t) / x) := by
      funext x
      exact add_div _ _ _
    rw [heq, intervalIntegral.integral_add hi1 hi2]
    have hc : (∫ x in (a + 1)..(b + 1), c / x) =
        c * log ((b + 1) / (a + 1)) := by
      have hec : (fun x : ℝ => c / x) = (fun x => c * (1 / x)) := by
        funext x
        ring
      rw [hec, intervalIntegral.integral_const_mul,
        integral_one_div_of_pos ha (by linarith)]
    rw [hc]
    apply congrArg (fun z => c * log ((b + 1) / (a + 1)) + z)
    simp_rw [← he]
    rw [triangle_log ha hab' hshift]
    have hs := intervalIntegral.integral_comp_add_right
      (a := a) (b := b) (fun t => p (t - 1) * log (t / (a + 1))) 1
    simpa using hs.symm

theorem triangle_tail_integrable {a b : ℝ} (hab : a ≤ b) (F : ℝ × ℝ → ℝ)
    (hF : IntegrableOn F (Icc a b ×ˢ Icc a b)) :
    IntervalIntegrable (fun x => ∫ t in x..b, F (x,t)) volume a b := by
  let G : ℝ × ℝ → ℝ := {p | p.1 ≤ p.2}.indicator F
  have hi : Integrable G ((volume.restrict (Icc a b)).prod
      (volume.restrict (Icc a b))) := by
    rw [Measure.prod_restrict]
    exact hF.indicator (measurableSet_le measurable_fst measurable_snd)
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  apply hi.integral_prod_left.congr
  apply ae_restrict_of_forall_mem measurableSet_Icc
  intro x hx
  exact clip_lower hx (fun t => F (x,t))

theorem sigma_feedback {p : ℝ → ℝ} (hp : IntervalIntegrable p volume 1 3) :
    IntervalIntegrable (fun v =>
      (∫ t in (v - 2)..3, p t * log ((t + 1) / (v - 1))) / v) volume 3 5 ∧
    (∫ v in (3 : ℝ)..5,
      (∫ t in (v - 2)..3, p t * log ((t + 1) / (v - 1))) / v) =
        ∫ t in (1 : ℝ)..3, p t * sigma 3 (t + 2) (t + 1) := by
  let F : ℝ × ℝ → ℝ := fun z => p (z.2 - 2) *
    (log ((z.2 - 1) / (z.1 - 1)) / z.1)
  have hs : IntervalIntegrable (fun t => p (t - 2)) volume 3 5 := by
    convert hp.comp_sub_right 2 using 1 <;> norm_num
  have hip := (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (3 : ℝ) ≤ 5)).mp hs
  have hbase : IntegrableOn (fun z : ℝ × ℝ => p (z.2 - 2))
      (Icc 3 5 ×ˢ Icc 3 5) := by
    change Integrable _ ((volume.prod volume).restrict (Icc 3 5 ×ˢ Icc 3 5))
    rw [← Measure.prod_restrict]
    exact hip.comp_snd _
  have hc : ContinuousOn (fun z : ℝ × ℝ => log ((z.2 - 1) / (z.1 - 1)) / z.1)
      (Icc 3 5 ×ˢ Icc 3 5) := by
    apply ContinuousOn.div
    · apply ContinuousOn.log
      · exact (continuousOn_snd.sub continuousOn_const).div
          (continuousOn_fst.sub continuousOn_const)
          (fun z hz => (sub_pos.mpr (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 3) hz.1.1)).ne')
      · intro z hz
        exact ne_of_gt (div_pos (by linarith [hz.2.1]) (by linarith [hz.1.1]))
    · exact continuousOn_fst
    · intro z hz
      dsimp
      linarith [hz.1.1]
  have hF : IntegrableOn F (Icc 3 5 ×ˢ Icc 3 5) :=
    hbase.mul_continuousOn hc (isCompact_Icc.prod isCompact_Icc)
  have he (v : ℝ) : (∫ t in v..5, F (v,t)) =
      (∫ t in (v - 2)..3, p t * log ((t + 1) / (v - 1))) / v := by
    have h := intervalIntegral.integral_comp_sub_right (a := v) (b := 5)
      (fun t => p t * log ((t + 1) / (v - 1))) 2
    norm_num only [show (5 : ℝ) - 2 = 3 by norm_num] at h
    rw [← h, ← intervalIntegral.integral_div]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [F]
    rw [show t - 2 + 1 = t - 1 by ring]
    ring
  constructor
  · simpa only [he] using triangle_tail_integrable (by norm_num : (3 : ℝ) ≤ 5) F hF
  · simp_rw [← he]
    rw [triangle_swap (by norm_num : (3 : ℝ) ≤ 5) F hF]
    have hs2 := intervalIntegral.integral_comp_add_right (a := 1) (b := 3)
      (fun t => ∫ v in (3 : ℝ)..t, F (v,t)) 2
    norm_num only [show (1 : ℝ) + 2 = 3 by norm_num,
      show (3 : ℝ) + 2 = 5 by norm_num] at hs2
    rw [← hs2]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [F, sigma]
    rw [show t + 2 - 2 = t by ring, show t + 2 - 1 = t + 1 by ring,
      intervalIntegral.integral_const_mul]

end NodeExtension

end

section

-- Source: NodeActual

namespace NodeExtension

open Real Set MeasureTheory Wu2008DoubleSieve

open scoped Interval

theorem actual_upper_log {δ v : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10)
    (hv : 3 ≤ v) (hv5 : v ≤ 5) :
    wuImprovementLimit false δ 4 * log (4 / (v - 1)) +
      (∫ t in (v - 2)..3, wuImprovementLimit true δ t / t *
        log ((t + 1) / (v - 1))) ≤ wuImprovementLimit true δ v := by
  have hp := wuImprovementLimit_div_intervalIntegrable true hd
    (by linarith : δ < 1 / 2) (a := v - 2) (b := 3)
    (by linarith) (by linarith) (by norm_num)
  have hs := shifted_tail (by linarith : 0 < (v - 2) + 1)
    (by linarith : v - 2 ≤ 3) hp (wuImprovementLimit false δ 4)
  have hvnorm : v - 2 + 1 = v - 1 := by ring
  norm_num only [hvnorm, show (3 : ℝ) + 1 = 4 by norm_num] at hs
  have hhi := wuImprovementLimit_div_intervalIntegrable false hd
    (by linarith : δ < 1 / 2) (a := v - 1) (b := 4)
    (by linarith) (by linarith) (by norm_num)
  have hm := intervalIntegral.integral_mono_on (by linarith : v - 1 ≤ 4) hs.1 hhi
    (fun x hx => div_le_div_of_nonneg_right
      (by
        have h := wuImprovementLimit_lower_cross hd hdhi (s := x) (t := 4)
          (by linarith [hx.1]) hx.2 (by norm_num)
        norm_num at h
        exact h) (by linarith [hx.1] : 0 ≤ x))
  rw [hs.2] at hm
  have hu := wuImprovementLimit_upper_cross hd hdhi (s := v) (t := 5)
    (by linarith) hv5 (by norm_num)
  norm_num at hu
  have hn := wuImprovementLimit_nonneg true hd (by linarith : δ < 1 / 2)
    (s := 5) (by norm_num) (by norm_num)
  linarith

noncomputable def sigma0 (t : ℝ) : ℝ := sigma 3 (t + 2) (t + 1) / (1 - D0)

noncomputable def aProfile (f : ℝ → ℝ) : ℝ := ∫ t in (1 : ℝ)..3, f t * sigma0 t / t

noncomputable def gProfile (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  aProfile f + ∫ t in (u - 1)..3, f t / t

noncomputable def eProfile (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  aProfile f * log (4 / (v - 1)) +
    ∫ t in (v - 2)..3, f t / t * log ((t + 1) / (v - 1))

theorem log_weight_continuous {v : ℝ} (hv : 3 ≤ v) (hv5 : v ≤ 5) :
    ContinuousOn (fun t => log ((t + 1) / (v - 1))) (uIcc (v - 2) 3) := by
  rw [uIcc_of_le (by linarith : v - 2 ≤ 3)]
  apply ContinuousOn.log
  · exact (continuousOn_id.add continuousOn_const).div_const _
  · intro t ht
    exact ne_of_gt (div_pos (by linarith [ht.1]) (by linarith))

theorem profile_div_integrable {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 1 3) :
    IntervalIntegrable (fun t => f t / t) volume 1 3 := by
  simpa only [mul_one_div] using hf.mul_continuousOn
    (reciprocal_continuous (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) ≤ 3))

theorem profile_subinterval {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 1 3)
    {a : ℝ} (ha : 1 ≤ a) (ha3 : a ≤ 3) : IntervalIntegrable f volume a 3 := by
  apply hf.mono_set
  rw [uIcc_of_le ha3, uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)]
  exact Icc_subset_Icc ha le_rfl

theorem profile_upper_log {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 1 3)
    (hfH : ∀ t ∈ Icc (1 : ℝ) 3, f t ≤ wuImprovementLimit true δ t)
    {v : ℝ} (hv : 3 ≤ v) (hv5 : v ≤ 5) :
    wuImprovementLimit false δ 4 * log (4 / (v - 1)) +
      (∫ t in (v - 2)..3, f t / t * log ((t + 1) / (v - 1))) ≤
        wuImprovementLimit true δ v := by
  have hi := (profile_subinterval (profile_div_integrable hf)
    (by linarith : 1 ≤ v - 2) (by linarith : v - 2 ≤ 3)).mul_continuousOn
    (log_weight_continuous hv hv5)
  have hH := (wuImprovementLimit_div_intervalIntegrable true hd
    (by linarith : δ < 1 / 2) (a := v - 2) (b := 3)
    (by linarith) (by linarith) (by norm_num)).mul_continuousOn
    (log_weight_continuous hv hv5)
  have hm := intervalIntegral.integral_mono_on (by linarith : v - 2 ≤ 3) hi hH
    (fun t ht => mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hfH t ⟨by linarith [ht.1], ht.2⟩)
        (by linarith [ht.1]))
      (log_nonneg ((le_div_iff₀ (by linarith : 0 < v - 1)).2 (by linarith [ht.1]))))
  exact (add_le_add le_rfl hm).trans (actual_upper_log hd hdhi hv hv5)

theorem aProfile_eq (f : ℝ → ℝ) : aProfile f =
    (∫ t in (1 : ℝ)..3, f t / t * sigma 3 (t + 2) (t + 1)) / (1 - D0) := by
  rw [aProfile, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp [sigma0]
  ring

theorem profile_feedback {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 1 3)
    (hfH : ∀ t ∈ Icc (1 : ℝ) 3, f t ≤ wuImprovementLimit true δ t) :
    aProfile f ≤ wuImprovementLimit false δ 4 := by
  let c := wuImprovementLimit false δ 4
  have hs := sigma_feedback (profile_div_integrable hf)
  have hi1 := (sigma_integrable (by norm_num : (1 : ℝ) < 3)
    (by norm_num : (3 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) < 4)).const_mul c
  have hiH := wuImprovementLimit_div_intervalIntegrable true hd
    (by linarith : δ < 1 / 2) (a := 3) (b := 5)
    (by norm_num) (by norm_num) (by norm_num)
  have hm := intervalIntegral.integral_mono_on (by norm_num : (3 : ℝ) ≤ 5)
    (hi1.add hs.1) hiH (fun v hv => by
      have h := div_le_div_of_nonneg_right (profile_upper_log hd hdhi hf hfH hv.1 hv.2)
        (by linarith [hv.1] : 0 ≤ v)
      dsimp [c] at *
      convert h using 1
      ring)
  rw [intervalIntegral.integral_add hi1 hs.1, intervalIntegral.integral_const_mul, hs.2] at hm
  have hc := actual_h4_tail hd hdhi
  change c * D0 + _ ≤ _ at hm
  rw [aProfile_eq]
  apply (div_le_iff₀ (sub_pos.mpr D0_lt_one)).2
  dsimp [c] at hm
  nlinarith

theorem profile_extension {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10)
    {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 1 3)
    (hfH : ∀ t ∈ Icc (1 : ℝ) 3, f t ≤ wuImprovementLimit true δ t) :
    aProfile f ≤ wuImprovementLimit false δ 4 ∧
    (∀ u ∈ Icc (2 : ℝ) 4, gProfile f u ≤ wuImprovementLimit false δ u) ∧
    (∀ v ∈ Icc (3 : ℝ) 5, eProfile f v ≤ wuImprovementLimit true δ v) := by
  have ha := profile_feedback hd hdhi hf hfH
  refine ⟨ha, ?_, ?_⟩
  · intro u hu
    have hm := intervalIntegral.integral_mono_on (by linarith [hu.2] : u - 1 ≤ 3)
      (profile_subinterval (profile_div_integrable hf) (by linarith [hu.1]) (by linarith [hu.2]))
      (wuImprovementLimit_div_intervalIntegrable true hd (by linarith : δ < 1 / 2)
        (a := u - 1) (b := 3) (by linarith [hu.1]) (by linarith [hu.2]) (by norm_num))
      (fun t ht => div_le_div_of_nonneg_right
        (hfH t ⟨by linarith [hu.1, ht.1], ht.2⟩) (by linarith [hu.1, ht.1]))
    have hc := wuImprovementLimit_lower_cross hd hdhi hu.1 hu.2 (by norm_num : (4 : ℝ) ≤ 10)
    norm_num at hc
    exact (add_le_add ha hm).trans hc
  · intro v hv
    have hl : 0 ≤ log (4 / (v - 1)) :=
      log_nonneg ((le_div_iff₀ (by linarith [hv.1] : 0 < v - 1)).2 (by linarith [hv.2]))
    exact (add_le_add (mul_le_mul_of_nonneg_right ha hl) le_rfl).trans
      (profile_upper_log hd hdhi hf hfH hv.1 hv.2)

theorem sigma0_nonneg {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 3) : 0 ≤ sigma0 t := by
  apply div_nonneg _ (sub_pos.mpr D0_lt_one).le
  apply intervalIntegral.integral_nonneg (by linarith [ht.1])
  intro v hv
  apply div_nonneg
  · apply log_nonneg
    apply (le_div_iff₀ (by linarith [hv.1] : 0 < v - 1)).2
    linarith [hv.2]
  · linarith [hv.1]

theorem profiles_nonneg {f : ℝ → ℝ} (hf : ∀ t ∈ Icc (1 : ℝ) 3, 0 ≤ f t) :
    0 ≤ aProfile f ∧ (∀ u ∈ Icc (2 : ℝ) 4, 0 ≤ gProfile f u) ∧
      (∀ v ∈ Icc (3 : ℝ) 5, 0 ≤ eProfile f v) := by
  have ha : 0 ≤ aProfile f := by
    apply intervalIntegral.integral_nonneg (by norm_num : (1 : ℝ) ≤ 3)
    intro t ht
    exact div_nonneg (mul_nonneg (hf t ht) (sigma0_nonneg ht)) (by linarith [ht.1])
  refine ⟨ha, ?_, ?_⟩
  · intro u hu
    apply add_nonneg ha
    apply intervalIntegral.integral_nonneg (by linarith [hu.2])
    intro t ht
    exact div_nonneg (hf t ⟨by linarith [hu.1, ht.1], ht.2⟩) (by linarith [hu.1, ht.1])
  · intro v hv
    apply add_nonneg
    · apply mul_nonneg ha
      exact log_nonneg ((le_div_iff₀ (by linarith [hv.1] : 0 < v - 1)).2 (by linarith [hv.2]))
    · apply intervalIntegral.integral_nonneg (by linarith [hv.2])
      intro t ht
      apply mul_nonneg
      · exact div_nonneg (hf t ⟨by linarith [hv.1, ht.1], ht.2⟩)
          (by linarith [hv.1, ht.1])
      · exact log_nonneg ((le_div_iff₀ (by linarith [hv.1] : 0 < v - 1)).2 (by linarith [ht.1]))

end NodeExtension

end

section

-- Source: NodeStaircase

namespace NodeExtension

open Real Set MeasureTheory Wu2008DoubleSieve

open scoped Interval BigOperators

noncomputable def upperNode (i : Fin 9) : ℝ := (22 + (i.val : ℝ)) / 10

noncomputable def upperLeft (i : Fin 9) : ℝ := if i.val = 0 then 1 else (21 + (i.val : ℝ)) / 10

noncomputable def nineProfile (z : Fin 9 → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin 9, (Ioc (upperLeft i) (upperNode i)).indicator (fun _ => z i) t

noncomputable def actualNine (δ : ℝ) (i : Fin 9) : ℝ :=
  wuImprovementLimit true δ (upperNode i)

theorem upperNode_bounds (i : Fin 9) : 1 ≤ upperNode i ∧ upperNode i ≤ 3 := by
  have hi : (i.val : ℝ) ≤ 8 := by exact_mod_cast (show i.val ≤ 8 by omega)
  have hz : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
  dsimp [upperNode]
  constructor <;> linarith

theorem cells_separated {i j : Fin 9} (hij : i < j) : upperNode i ≤ upperLeft j := by
  have hj : j.val ≠ 0 := by intro h; have h' : i.val < j.val := hij; omega
  have hh : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from hij)
  simp only [upperNode, upperLeft, ite_eq_right hj]
  linarith

theorem cells_unique {i j : Fin 9} {t : ℝ}
    (hi : t ∈ Ioc (upperLeft i) (upperNode i))
    (hj : t ∈ Ioc (upperLeft j) (upperNode j)) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · have he := cells_separated h
    linarith [hi.2, hj.1]
  · exact h
  · have he := cells_separated h
    linarith [hj.2, hi.1]

theorem nineProfile_cell (z : Fin 9 → ℝ) {i : Fin 9} {t : ℝ}
    (ht : t ∈ Ioc (upperLeft i) (upperNode i)) : nineProfile z t = z i := by
  classical
  unfold nineProfile
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem ht _
  · intro j _ hji
    exact indicator_of_notMem (fun hj => hji (cells_unique hj ht)) _
  · simp

theorem nineProfile_integrable (z : Fin 9 → ℝ) :
    IntervalIntegrable (nineProfile z) volume 1 3 := by
  classical
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (1 : ℝ) ≤ 3)).mpr
  apply integrable_finsetSum
  intro i _
  exact (integrable_const (z i)).indicator measurableSet_Ioc

theorem nineProfile_nonneg {z : Fin 9 → ℝ} (hz : ∀ i, 0 ≤ z i) (t : ℝ) :
    0 ≤ nineProfile z t := by
  apply Finset.sum_nonneg
  intro i _
  exact indicator_nonneg (fun _ _ => hz i) t

theorem actualNine_nonneg {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10) (i : Fin 9) :
    0 ≤ actualNine δ i :=
  wuImprovementLimit_nonneg true hd (by linarith : δ < 1 / 2)
    (upperNode_bounds i).1 ((upperNode_bounds i).2.trans (by norm_num))

theorem nineProfile_le_actual {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10)
    {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 3) :
    nineProfile (actualNine δ) t ≤ wuImprovementLimit true δ t := by
  classical
  by_cases he : ∃ i : Fin 9, t ∈ Ioc (upperLeft i) (upperNode i)
  · obtain ⟨i, hi⟩ := he
    rw [nineProfile_cell _ hi]
    exact wuImprovementLimit_upper_antitone hd hdhi
      ⟨ht.1, ht.2.trans (by norm_num)⟩
      ⟨(upperNode_bounds i).1, (upperNode_bounds i).2.trans (by norm_num)⟩ hi.2
  · have hz : nineProfile (actualNine δ) t = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      exact indicator_of_notMem (fun hi => he ⟨i, hi⟩) _
    rw [hz]
    exact wuImprovementLimit_nonneg true hd (by linarith : δ < 1 / 2)
      ht.1 (ht.2.trans (by norm_num))

theorem actual_nine_extension {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10) :
    (∀ t, 0 ≤ nineProfile (actualNine δ) t) ∧
    aProfile (nineProfile (actualNine δ)) ≤ wuImprovementLimit false δ 4 ∧
    (∀ u ∈ Icc (2 : ℝ) 4, gProfile (nineProfile (actualNine δ)) u ≤ wuImprovementLimit false δ u) ∧
    (∀ v ∈ Icc (3 : ℝ) 5, eProfile (nineProfile (actualNine δ)) v ≤ wuImprovementLimit true δ v) := by
  exact ⟨nineProfile_nonneg (actualNine_nonneg hd hdhi),
    profile_extension hd hdhi (nineProfile_integrable _) (fun _ ht => nineProfile_le_actual hd hdhi ht)⟩

end NodeExtension

end

section

-- Source: NodeGrid

namespace NodeExtension

open Real Set MeasureTheory Wu2008DoubleSieve

open scoped Interval BigOperators

noncomputable def rNode (i : ℕ) : ℝ := 2 + (i : ℝ) / 10

def gridStart (j : ℕ) : ℕ := max 2 (j - 10)

noncomputable def extendedNode (z : Fin 9 → ℝ) (i : ℕ) : ℝ :=
  if h : 2 ≤ i ∧ i ≤ 10 then z ⟨i - 2, by omega⟩
  else eProfile (nineProfile z) (rNode i)

noncomputable def originalTransfer (z : Fin 9 → ℝ) (j : ℕ) : ℝ :=
  z 0 * log (rNode (max 2 (j - 10)) / (rNode j - 1)) +
    ∑ i ∈ Finset.Icc (max 3 (j - 9)) 29,
      extendedNode z i * log (rNode i / rNode (i - 1))

theorem grid_start_index (j : ℕ) : gridStart j + 1 = max 3 (j - 9) := by
  unfold gridStart
  omega

theorem rNode_mono : Monotone rNode := by
  intro i j hij
  have h : (i : ℝ) ≤ j := by exact_mod_cast hij
  dsimp [rNode]
  linarith

theorem rNode_pos (i : ℕ) : 0 < rNode i := by
  have h := Nat.cast_nonneg (α := ℝ) i
  dsimp [rNode]
  linarith

theorem start_bounds {j : ℕ} (hj : 1 ≤ j) (hj21 : j ≤ 21) :
    2 ≤ gridStart j ∧ gridStart j ≤ 11 ∧
      1 ≤ rNode j - 1 ∧ rNode j - 1 ≤ rNode (gridStart j) := by
  have hp := Nat.cast_nonneg (α := ℝ) j
  have hn : gridStart j ≤ 11 := by unfold gridStart; omega
  refine ⟨by unfold gridStart; omega, hn, ?_, ?_⟩
  · dsimp [rNode]; linarith
  · by_cases h : j ≤ 12
    · have hs : gridStart j = 2 := by unfold gridStart; omega
      have hc : (j : ℝ) ≤ 12 := by exact_mod_cast h
      rw [hs]; dsimp [rNode]; norm_num; linarith
    · have hs : gridStart j = j - 10 := by unfold gridStart; omega
      rw [hs, rNode, rNode, Nat.cast_sub (by omega : 10 ≤ j)]
      norm_num
      linarith

theorem start_degenerate {j : ℕ} (hj : 12 ≤ j) :
    rNode (gridStart j) = rNode j - 1 := by
  have hs : gridStart j = j - 10 := by unfold gridStart; omega
  rw [hs, rNode, rNode, Nat.cast_sub (by omega : 10 ≤ j)]
  norm_num
  ring

theorem start_log_zero {j : ℕ} (hj : 12 ≤ j) :
    log (rNode (gridStart j) / (rNode j - 1)) = 0 := by
  rw [← start_degenerate hj, div_self (ne_of_gt (rNode_pos _)), log_one]

theorem rNode_upperNode {i : ℕ} (hi : 2 ≤ i) (hi10 : i ≤ 10) :
    rNode i = upperNode ⟨i - 2, by omega⟩ := by
  dsimp [rNode, upperNode]
  rw [Nat.cast_sub hi]
  norm_num
  ring

theorem rNode_bounds {i : ℕ} (hi : i ≤ 29) : 1 ≤ rNode i ∧ rNode i ≤ 5 := by
  have h := rNode_mono hi
  have hp := rNode_pos i
  have hn := Nat.cast_nonneg (α := ℝ) i
  norm_num [rNode] at h ⊢
  constructor <;> linarith

theorem extendedNode_le_actual {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10)
    {i : ℕ} (hi : 2 ≤ i) (hi29 : i ≤ 29) :
    extendedNode (actualNine δ) i ≤ wuImprovementLimit true δ (rNode i) := by
  unfold extendedNode
  split_ifs with h
  · rw [rNode_upperNode h.1 h.2]
    rfl
  · have hlo : 3 ≤ rNode i := by
      have hn : 10 ≤ i := by omega
      have hh := rNode_mono hn
      norm_num [rNode] at hh
      exact hh
    exact (actual_nine_extension hd hdhi).2.2.2 _ ⟨hlo, (rNode_bounds hi29).2⟩

theorem extendedNode_nonneg {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k)
    {i : ℕ} (hi : 2 ≤ i) (hi29 : i ≤ 29) : 0 ≤ extendedNode z i := by
  unfold extendedNode
  split_ifs with h
  · exact hz _
  · have hlo : 3 ≤ rNode i := by
      have hh := rNode_mono (show 10 ≤ i by omega)
      norm_num [rNode] at hh
      exact hh
    exact (profiles_nonneg (fun t _ => nineProfile_nonneg hz t)).2.2 _
      ⟨hlo, (rNode_bounds hi29).2⟩

theorem grid_integral_sum {f : ℝ → ℝ} {a n : ℕ} (han : a ≤ n)
    (hf : ∀ i, a ≤ i → i ≤ n → IntervalIntegrable f volume (rNode a) (rNode i)) :
    (∑ i ∈ Finset.Icc (a + 1) n, ∫ t in rNode (i - 1)..rNode i, f t) =
      ∫ t in rNode a..rNode n, f t := by
  induction n, han using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    rw [ih (fun i hi hin => hf i hi (by omega))]
    simp only [Nat.add_sub_cancel]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf n hn (by omega)) ((hf n hn (by omega)).symm.trans (hf (n + 1) (by omega) le_rfl))

end NodeExtension

end

section

-- Source: NodeTwentyOne

namespace NodeExtension

open Real Set MeasureTheory Wu2008DoubleSieve

open scoped Interval BigOperators

theorem constant_log_lower {δ a b c : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10)
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 5)
    (hc : ∀ t ∈ Icc a b, c ≤ wuImprovementLimit true δ t) :
    c * log (b / a) ≤ ∫ t in a..b, wuImprovementLimit true δ t / t := by
  have hp : 0 < a := by linarith
  have hbpos : 0 < b := hp.trans_le hab
  have hlo : IntervalIntegrable (fun t : ℝ => c * (1 / t)) volume a b :=
    ((reciprocal_continuous hp hab).intervalIntegrable).const_mul c
  have hhi := wuImprovementLimit_div_intervalIntegrable true hd
    (by linarith : δ < 1 / 2) ha hab (by linarith : b ≤ 10)
  have hm := intervalIntegral.integral_mono_on hab hlo hhi (fun t ht => by
    simpa only [mul_one_div] using div_le_div_of_nonneg_right (hc t ht)
      (by linarith [ht.1] : 0 ≤ t))
  rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos hp hbpos] at hm
  exact hm

theorem grid_cell_lower {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10)
    {i : ℕ} (hi : 3 ≤ i) (hi29 : i ≤ 29) :
    extendedNode (actualNine δ) i * log (rNode i / rNode (i - 1)) ≤
      ∫ t in rNode (i - 1)..rNode i, wuImprovementLimit true δ t / t := by
  have hl := rNode_bounds (show i - 1 ≤ 29 by omega)
  have hr := rNode_bounds hi29
  apply constant_log_lower hd hdhi hl.1 (rNode_mono (by omega)) hr.2
  intro t ht
  exact (extendedNode_le_actual hd hdhi (by omega) hi29).trans
    (wuImprovementLimit_upper_antitone hd hdhi
      ⟨hl.1.trans ht.1, ht.2.trans (hr.2.trans (by norm_num))⟩
      ⟨hr.1, hr.2.trans (by norm_num)⟩ ht.2)

theorem initial_segment_lower {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10)
    {j : ℕ} (hj : 1 ≤ j) (hj21 : j ≤ 21) :
    actualNine δ 0 * log (rNode (gridStart j) / (rNode j - 1)) ≤
      ∫ t in (rNode j - 1)..rNode (gridStart j), wuImprovementLimit true δ t / t := by
  by_cases hlate : 12 ≤ j
  · rw [start_log_zero hlate, start_degenerate hlate]
    simp
  · have hs : gridStart j = 2 := by unfold gridStart; omega
    have hb := start_bounds hj hj21
    apply constant_log_lower hd hdhi hb.2.2.1 hb.2.2.2
      ((rNode_bounds (by omega : gridStart j ≤ 29)).2)
    intro t ht
    have htup : t ≤ upperNode 0 := by
      rw [hs] at ht
      norm_num [rNode, upperNode] at ht ⊢
      exact ht.2
    exact wuImprovementLimit_upper_antitone hd hdhi
      ⟨hb.2.2.1.trans ht.1, htup.trans ((upperNode_bounds 0).2.trans (by norm_num))⟩
      ⟨(upperNode_bounds 0).1, (upperNode_bounds 0).2.trans (by norm_num)⟩ htup

theorem actual_twentyone_nat {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10)
    {j : ℕ} (hj : 1 ≤ j) (hj21 : j ≤ 21) :
    originalTransfer (actualNine δ) j ≤ wuImprovementLimit false δ (rNode j) := by
  let f : ℝ → ℝ := fun t => wuImprovementLimit true δ t / t
  have hb := start_bounds hj hj21
  have hs29 : gridStart j ≤ 29 := by omega
  have hr := rNode_bounds (i := 29) le_rfl
  have hsb := rNode_bounds hs29
  have hi (a b : ℝ) (ha : 1 ≤ a) (hab : a ≤ b) (hb5 : b ≤ 5) :
      IntervalIntegrable f volume a b :=
    wuImprovementLimit_div_intervalIntegrable true hd (by linarith : δ < 1 / 2)
      ha hab (by linarith)
  have hsum := grid_integral_sum (f := f) hs29
    (fun i hai hin => hi _ _ hsb.1 (rNode_mono hai) (rNode_bounds hin).2)
  have hm : (∑ i ∈ Finset.Icc (gridStart j + 1) 29,
      extendedNode (actualNine δ) i * log (rNode i / rNode (i - 1))) ≤
        ∫ t in rNode (gridStart j)..rNode 29, f t := by
    rw [← hsum]
    apply Finset.sum_le_sum
    intro i hit
    have hh := Finset.mem_Icc.mp hit
    exact grid_cell_lower hd hdhi (by omega) hh.2
  have hfirst := initial_segment_lower hd hdhi hj hj21
  have hjoin := intervalIntegral.integral_add_adjacent_intervals
    (hi _ _ hb.2.2.1 hb.2.2.2 hsb.2)
    (hi _ _ hsb.1 (rNode_mono hs29) hr.2)
  have hlow : originalTransfer (actualNine δ) j ≤ ∫ t in (rNode j - 1)..rNode 29, f t := by
    unfold originalTransfer
    rw [← grid_start_index]
    exact (add_le_add hfirst hm).trans_eq hjoin
  have htail : 0 ≤ ∫ t in rNode 29..5, f t := by
    apply intervalIntegral.integral_nonneg hr.2
    intro t ht
    exact div_nonneg
      (wuImprovementLimit_nonneg true hd (by linarith : δ < 1 / 2)
        (hr.1.trans ht.1) (ht.2.trans (by norm_num))) (by linarith [ht.1, hr.1])
  have hj29 : rNode j - 1 ≤ rNode 29 := hb.2.2.2.trans (rNode_mono hs29)
  have hjoin5 := intervalIntegral.integral_add_adjacent_intervals
    (hi _ _ hb.2.2.1 hj29 hr.2) (hi _ _ hr.1 hr.2 le_rfl)
  have hcross := wuImprovementLimit_lower_cross hd hdhi (s := rNode j) (t := 6)
    (by have hh := Nat.cast_nonneg (α := ℝ) j; dsimp [rNode]; linarith)
    ((rNode_bounds (by omega : j ≤ 29)).2.trans (by norm_num)) (by norm_num)
  have hn := wuImprovementLimit_nonneg false hd (by linarith : δ < 1 / 2)
    (s := 6) (by norm_num) (by norm_num)
  norm_num at hcross
  dsimp [f] at hlow htail hjoin5
  linarith

theorem actual_twentyone {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10) (j : Fin 21) :
    actualNine δ 0 * log (rNode (max 2 (j.val + 1 - 10)) / (rNode (j.val + 1) - 1)) +
      (∑ i ∈ Finset.Icc (max 3 (j.val + 1 - 9)) 29,
        extendedNode (actualNine δ) i * log (rNode i / rNode (i - 1))) ≤
      wuImprovementLimit false δ (rNode (j.val + 1)) :=
  actual_twentyone_nat hd hdhi (by omega) (by omega)

theorem originalTransfer_nonneg {z : Fin 9 → ℝ} (hz : ∀ k, 0 ≤ z k)
    {j : ℕ} (hj : 1 ≤ j) (hj21 : j ≤ 21) : 0 ≤ originalTransfer z j := by
  have hb := start_bounds hj hj21
  apply add_nonneg
  · apply mul_nonneg (hz 0)
    exact log_nonneg ((le_div_iff₀ (by linarith [hb.2.2.1] : 0 < rNode j - 1)).2
      (by simpa only [one_mul, gridStart] using hb.2.2.2))
  · apply Finset.sum_nonneg
    intro i hit
    have hh := Finset.mem_Icc.mp hit
    apply mul_nonneg (extendedNode_nonneg hz (by omega) hh.2)
    exact log_nonneg ((le_div_iff₀ (rNode_pos (i - 1))).2
      (by simpa only [one_mul] using rNode_mono (show i - 1 ≤ i by omega)))

end NodeExtension

end

section

-- Source: NodeTransfer

namespace NodeExtension

open Real Set MeasureTheory Wu2008DoubleSieve

open scoped Interval BigOperators

noncomputable def nodeBasis (k : Fin 9) (i : Fin 9) : ℝ := if i = k then 1 else 0

theorem nodeBasis_nonneg (k i : Fin 9) : 0 ≤ nodeBasis k i := by
  unfold nodeBasis
  split_ifs <;> norm_num

theorem nineProfile_basis (k : Fin 9) (t : ℝ) :
    nineProfile (nodeBasis k) t = (Ioc (upperLeft k) (upperNode k)).indicator (fun _ => 1) t := by
  classical
  unfold nineProfile
  rw [Finset.sum_eq_single k]
  · simp [nodeBasis]
  · intro i _ hik
    simp only [nodeBasis, ite_eq_right hik, indicator_zero]
  · simp

theorem nineProfile_expansion (z : Fin 9 → ℝ) (t : ℝ) :
    nineProfile z t = ∑ k : Fin 9, z k * nineProfile (nodeBasis k) t := by
  classical
  unfold nineProfile
  apply Finset.sum_congr rfl
  intro k _
  rw [← nineProfile, nineProfile_basis]
  by_cases ht : t ∈ Ioc (upperLeft k) (upperNode k)
  · simp only [indicator_of_mem ht, mul_one]
  · simp only [indicator_of_notMem ht, mul_zero]

theorem weighted_profile_expansion (z : Fin 9 → ℝ) {a : ℝ} (ha : 1 ≤ a) (ha3 : a ≤ 3)
    {w : ℝ → ℝ} (hw : ContinuousOn w (uIcc a 3)) :
    (∫ t in a..3, nineProfile z t * w t) =
      ∑ k : Fin 9, z k * ∫ t in a..3, nineProfile (nodeBasis k) t * w t := by
  have hpoint (t : ℝ) : nineProfile z t * w t =
      ∑ k : Fin 9, z k * (nineProfile (nodeBasis k) t * w t) := by
    rw [nineProfile_expansion, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [hpoint]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul]
  · intro k _
    exact ((profile_subinterval (nineProfile_integrable _) ha ha3).mul_continuousOn hw).const_mul _

noncomputable def logMoment (z : Fin 9 → ℝ) (v : ℝ) : ℝ :=
  ∫ t in (v - 2)..3, nineProfile z t / t * log ((t + 1) / (v - 1))

theorem logMoment_expansion (z : Fin 9 → ℝ) {v : ℝ} (hv : 3 ≤ v) (hv5 : v ≤ 5) :
    logMoment z v = ∑ k : Fin 9, z k * logMoment (nodeBasis k) v := by
  have hw := (reciprocal_continuous (by linarith : 0 < v - 2)
    (by linarith : v - 2 ≤ 3)).mul (log_weight_continuous hv hv5)
  have h := weighted_profile_expansion z (by linarith : 1 ≤ v - 2)
    (by linarith : v - 2 ≤ 3) hw
  simpa only [logMoment, Pi.mul_apply, ← mul_assoc, mul_one_div] using h

theorem aProfile_feedback_form (z : Fin 9 → ℝ) :
    aProfile (nineProfile z) = (∫ v in (3 : ℝ)..5, logMoment z v / v) / (1 - D0) := by
  rw [aProfile_eq, ← (sigma_feedback (profile_div_integrable (nineProfile_integrable z))).2]
  rfl

theorem aProfile_expansion (z : Fin 9 → ℝ) :
    aProfile (nineProfile z) = ∑ k : Fin 9, z k * aProfile (nineProfile (nodeBasis k)) := by
  rw [aProfile_feedback_form]
  have he : (∫ v in (3 : ℝ)..5, logMoment z v / v) =
      ∫ v in (3 : ℝ)..5, ∑ k : Fin 9, z k * (logMoment (nodeBasis k) v / v) := by
    apply intervalIntegral.integral_congr
    intro v hv
    rw [uIcc_of_le (by norm_num : (3 : ℝ) ≤ 5)] at hv
    dsimp only
    rw [logMoment_expansion z hv.1 hv.2, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [he, intervalIntegral.integral_finsetSum]
  · simp only [intervalIntegral.integral_const_mul, Finset.sum_div, aProfile_feedback_form,
      mul_div_assoc]
  · intro k _
    exact (sigma_feedback (profile_div_integrable (nineProfile_integrable (nodeBasis k)))).1.const_mul _

theorem eProfile_expansion (z : Fin 9 → ℝ) {v : ℝ} (hv : 3 ≤ v) (hv5 : v ≤ 5) :
    eProfile (nineProfile z) v =
      ∑ k : Fin 9, z k * eProfile (nineProfile (nodeBasis k)) v := by
  change aProfile (nineProfile z) * _ + logMoment z v = _
  rw [aProfile_expansion, logMoment_expansion z hv hv5, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  dsimp [eProfile, logMoment]
  ring

theorem extendedNode_expansion (z : Fin 9 → ℝ) {i : ℕ} (hi : 2 ≤ i) (hi29 : i ≤ 29) :
    extendedNode z i = ∑ k : Fin 9, z k * extendedNode (nodeBasis k) i := by
  classical
  by_cases h : 2 ≤ i ∧ i ≤ 10
  · simp only [extendedNode, dite_eq_left h, nodeBasis]
    simp
  · simp only [extendedNode, dite_eq_right h]
    apply eProfile_expansion
    · have hh := rNode_mono (show 10 ≤ i by omega)
      norm_num [rNode] at hh
      exact hh
    · exact (rNode_bounds hi29).2

noncomputable def transferMatrix (j : Fin 21) (k : Fin 9) : ℝ :=
  originalTransfer (nodeBasis k) (j.val + 1)

theorem transferMatrix_nonneg (j : Fin 21) (k : Fin 9) : 0 ≤ transferMatrix j k :=
  originalTransfer_nonneg (nodeBasis_nonneg k) (by omega) (by omega)

theorem originalTransfer_expansion (z : Fin 9 → ℝ) (j : Fin 21) :
    originalTransfer z (j.val + 1) = ∑ k : Fin 9, transferMatrix j k * z k := by
  classical
  simp only [transferMatrix, originalTransfer]
  simp only [Finset.sum_mul, add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [nodeBasis, mul_comm]
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hit
    have hh := Finset.mem_Icc.mp hit
    rw [extendedNode_expansion z (by omega) hh.2, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    ring

theorem actual_twentyone_matrix {δ : ℝ} (hd : 0 < δ) (hdhi : δ ≤ 1 / 10) (j : Fin 21) :
    (∑ k : Fin 9, transferMatrix j k * actualNine δ k) ≤
      wuImprovementLimit false δ (rNode (j.val + 1)) := by
  rw [← originalTransfer_expansion]
  exact actual_twentyone hd hdhi j

end NodeExtension

end

section

-- Source: HighO3Geometry

namespace HighO3

open Finset Real Wu2008DoubleSieve HighBoxRecovery HighTheta Filter

open scoped Classical Topology

noncomputable section

theorem phi_bounds {N d : ℕ} {δ η : ℝ} (hN : 2 ≤ N) (hd : 0 < d)
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hsize : (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) :
    (N : ℝ)^(10*η) ≤ (N : ℝ)^(1/2-δ)/d ∧
    1 < (N : ℝ)^(1/2-δ)/d ∧
    2+2*δ/(1/2-δ) ≤ omega3XPhi N d δ ∧
    omega3XPhi N d δ ≤ 1/(10*η) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : (0 : ℝ) < d := by linarith
  have hR : (N : ℝ)^(10*η) ≤ (N : ℝ)^(1/2-δ)/d := by
    apply (le_div_iff₀ hdpos).mpr
    calc
      _ ≤ (N : ℝ)^(10*η)*(N : ℝ)^(1/2-δ-10*η) :=
        mul_le_mul_of_nonneg_left hsize (by positivity)
      _ = _ := by rw [← rpow_add hN0]; congr 1; ring
  have hR1 := (one_lt_rpow hN1 (show 0 < 10*η by positivity)).trans_le hR
  have hL := log_pos hR1
  have hc : 0 < 1/2-δ := by linarith
  have hlogR : log ((N : ℝ)^(1/2-δ)/d) = (1/2-δ)*log N-log d := by
    rw [log_div (rpow_pos_of_pos hN0 _).ne' hdpos.ne',log_rpow hN0]
  have hlogNd : log ((N : ℝ)/d) = log N-log d := log_div hN0.ne' hdpos.ne'
  have hlogd : 0 ≤ log (d : ℝ) := log_nonneg hd1
  have hlo := log_le_log (rpow_pos_of_pos hN0 _) hR
  rw [log_rpow hN0] at hlo
  refine ⟨hR,hR1,?_,?_⟩
  · have heq : 2+2*δ/(1/2-δ) = 1/(1/2-δ) := by
      apply (eq_div_iff hc.ne').mpr
      rw [add_mul,div_mul_cancel₀ _ hc.ne']; ring
    rw [heq,omega3XPhi,le_div_iff₀ hL,one_div,← div_eq_inv_mul]
    apply (div_le_iff₀ hc).mpr
    rw [hlogR,hlogNd]
    nlinarith
  · rw [omega3XPhi,div_le_iff₀ hL,one_div,← div_eq_inv_mul]
    apply (le_div_iff₀ (show 0 < 10*η by positivity)).mpr
    rw [hlogNd]
    nlinarith

theorem support_bounds {N d : ℕ} {δ η s t : ℝ} (hN : 2 ≤ N) (hd : 0 < d)
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hsize : (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η))
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    0 < d ∧ d ≤ N ∧ 1 < (N : ℝ)^(1/2-δ)/d ∧
      wuLocalCutoff N δ d t ≤ wuLocalCutoff N δ d s ∧
      (N : ℝ)^η ≤ wuLocalCutoff N δ d t ∧
      wuLocalCutoff N δ d s ≤ ((N : ℝ)^(1/2-δ)/d)^(1/2 : ℝ) := by
  have hg := phi_bounds hN hd hδ hδhi hη hsize
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hdN : (d : ℝ) ≤ N := hsize.trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hN1
      (show 1/2-δ-10*η ≤ 1 by linarith))
  exact ⟨hd,by exact_mod_cast hdN,hg.2.1,
    rpow_le_rpow_of_exponent_le hg.2.1.le (one_div_le_one_div_of_le (by linarith) hst),
    cutoff_lower hN hd hη (by linarith) ht hsize,
    rpow_le_rpow_of_exponent_le hg.2.1.le (one_div_le_one_div_of_le (by norm_num) hs)⟩

end

end HighO3

end

section

-- Source: HighO3Atoms

namespace HighO3

open Finset Real Wu2008DoubleSieve HighBoxRecovery HighTheta Filter LiLiuPrereqBuchstab

open scoped Classical Topology

noncomputable section

theorem prime_interval {N d : ℕ} {δ η s t : ℝ} (hN : 2 ≤ N) (hd : 0 < d)
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hsize : (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η))
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    {p : ℕ × ℕ × ℕ} (hp : p ∈ omega3XPrimes N δ s t d) :
    p.1 ∈ primesIcc ((N : ℝ)^η) N ∧ p.2.1 ∈ primesIcc ((N : ℝ)^η) N ∧
      p.2.2 ∈ primesIcc ((N : ℝ)^η) N := by
  obtain ⟨hp2,hp1,hp3N,hp3,h23,_⟩ := mem_omega3XPrimes.mp hp
  have h1 := mem_primeWindow.mp hp1
  have h2 := mem_primeWindow.mp hp2
  have hg := support_bounds hN hd hδ hδhi hη hsize hs hst ht
  have h12 : p.1 < p.2.1 := by exact_mod_cast h1.2.2.2
  have hlo1 := hg.2.2.2.2.1.trans h1.2.2.1
  have hlo2 := hg.2.2.2.2.1.trans h2.2.2.1
  exact ⟨(mem_primesIcc (Nat.cast_nonneg N)).mpr ⟨h1.1,hlo1,by exact_mod_cast (h12.le.trans h23.le).trans hp3N⟩,
    (mem_primesIcc (Nat.cast_nonneg N)).mpr ⟨h2.1,hlo2,by exact_mod_cast h23.le.trans hp3N⟩,
    (mem_primesIcc (Nat.cast_nonneg N)).mpr ⟨hp3,hlo2.trans (by exact_mod_cast h23.le),by exact_mod_cast hp3N⟩⟩

theorem atom_geometry {N d : ℕ} {δ η s t : ℝ} (hN : 2 ≤ N) (hd : 0 < d)
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hsize : (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η))
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    {p : ℕ × ℕ × ℕ} (hp : p ∈ omega3XPrimes N δ s t d) :
    let x := omega3XScale N d p.1 p.2.1 p.2.2
    let y := (p.2.1 : ℝ)
    0 < x ∧ 2 ≤ y ∧ y ≤ x ∧ (N : ℝ)^η ≤ y ∧ (N : ℝ)^η ≤ x ∧ x ≤ N ∧
      1+4*δ/(1/2-δ) < log x/log y ∧ log x/log y ≤ 1/η := by
  obtain ⟨hp2,hp1,_,hp3,h23,h3s⟩ := mem_omega3XPrimes.mp hp
  have h1 := mem_primeWindow.mp hp1
  have h2 := mem_primeWindow.mp hp2
  have hg := support_bounds hN hd hδ hδhi hη hsize hs hst ht
  have hN1 : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h10 : (0 : ℝ) < p.1 := by exact_mod_cast h1.1.pos
  have h21 : (1 : ℝ) < p.2.1 := by exact_mod_cast h2.1.one_lt
  have h20 : (0 : ℝ) < p.2.1 := by linarith
  have h30 : (0 : ℝ) < p.2.2 := by exact_mod_cast hp3.pos
  have hx : 0 < omega3XScale N d p.1 p.2.1 p.2.2 := by unfold omega3XScale; positivity
  have hgap := omega3X_log_gap hN1 hd1 h10 h21 h1.2.2.2
    (by exact_mod_cast h23) (h3s.trans hg.2.2.2.2.2) hδ hδhi
  change 1+4*δ/(1/2-δ) < log (omega3XScale N d p.1 p.2.1 p.2.2)/log p.2.1 at hgap
  have hlog2 : 0 < log (p.2.1 : ℝ) := log_pos h21
  have hg0 : 0 < 4*δ/(1/2-δ) := by positivity
  have hxy : (p.2.1 : ℝ) < omega3XScale N d p.1 p.2.1 p.2.2 := by
    have hu : 1 < log (omega3XScale N d p.1 p.2.1 p.2.2)/log p.2.1 := by linarith
    have hl : log (p.2.1 : ℝ) < log (omega3XScale N d p.1 p.2.1 p.2.2) := by
      simpa only [one_mul] using (lt_div_iff₀ hlog2).mp hu
    exact (log_lt_log_iff h20 hx).mp hl
  have hyg := hg.2.2.2.2.1.trans h2.2.2.1
  have hden : 1 ≤ (d : ℝ)*p.1*p.2.1*p.2.2 := by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd h1.1.pos) h2.1.pos) hp3.pos
  have hxN : omega3XScale N d p.1 p.2.1 p.2.2 ≤ N := div_le_self hN0.le hden
  have hlo := log_le_log (rpow_pos_of_pos hN0 _) hyg
  rw [log_rpow hN0] at hlo
  have hhi := log_le_log hx hxN
  have hu : log (omega3XScale N d p.1 p.2.1 p.2.2)/log p.2.1 ≤ 1/η := by
    apply (div_le_iff₀ hlog2).mpr
    calc
      _ ≤ log (N : ℝ) := hhi
      _ ≤ log (p.2.1 : ℝ)/η := (le_div_iff₀ hη).mpr (by nlinarith)
      _ = _ := by ring
  exact ⟨hx,by exact_mod_cast h2.1.two_le,hxy.le,hyg,hyg.trans hxy.le,hxN,hgap,hu⟩

theorem scale_mass {N d : ℕ} {δ η s t : ℝ} (hN : 2 ≤ N) (hd : 0 < d)
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hsize : (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η))
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) (hstart : primeErrorStart ≤ (N : ℝ)^η) :
    (∑ p ∈ omega3XPrimes N δ s t d,omega3XScale N d p.1 p.2.1 p.2.2/log p.2.1) ≤
      ((5/η)^3/η)*((N : ℝ)/d/log N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hsum := omega3X_prime_triple_reciprocal_le hN hη hstart (omega3XPrimes N δ s t d)
    (fun p hp => prime_interval hN hd hδ hδhi hη hsize hs hst ht hp)
  calc
    _ ≤ ∑ p ∈ omega3XPrimes N δ s t d,
        ((N : ℝ)/d/(η*log N))*(1/((p.1 : ℝ)*p.2.1*p.2.2)) := by
      apply sum_le_sum
      intro p hp
      have hP := prime_interval hN hd hδ hδhi hη hsize hs hst ht hp
      have hlo := ((mem_primesIcc hN0.le).mp hP.2.1).2.1
      have hl := log_le_log (rpow_pos_of_pos hN0 _) hlo
      rw [log_rpow hN0] at hl
      calc
        _ ≤ omega3XScale N d p.1 p.2.1 p.2.2/(η*log N) :=
          div_le_div_of_nonneg_left (by unfold omega3XScale; positivity) (mul_pos hη hlogN) hl
        _ = _ := by unfold omega3XScale; ring
    _ = ((N : ℝ)/d/(η*log N))*∑ p ∈ omega3XPrimes N δ s t d,1/((p.1 : ℝ)*p.2.1*p.2.2) := (mul_sum ..).symm
    _ ≤ ((N : ℝ)/d/(η*log N))*(5/η)^3 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

end

end HighO3

end

section

-- Source: HighO3Quadrature

namespace HighO3

open Finset Real Wu2008DoubleSieve HighBoxRecovery HighTheta Filter LiLiuPrereqBuchstab

open scoped Classical Topology

noncomputable section

theorem finite_ordered {N d : ℕ} {δ η s t : ℝ} (hN : 2 ≤ N) (hd : 0 < d)
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hsize : (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η))
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    let R := (N : ℝ)^(1/2-δ)/d
    (∑ p ∈ omega3XPrimes N δ s t d,
      let x := omega3XScale N d p.1 p.2.1 p.2.2
      x*buchstab (log x/log p.2.1)/log p.2.1) ≤
    (N : ℝ)/((d : ℝ)*log R)*primeOrderedTripleSum R (1/t) (1/s)
      (primeOrderedBuchstabWeight (omega3XPhi N d δ)) := by
  let R := (N : ℝ)^(1/2-δ)/d
  have hg := phi_bounds hN hd hδ hδhi hη hsize
  have hR : 1 < R := hg.2.1
  have hφ : 2 ≤ omega3XPhi N d δ := by
    have : 0 < 2*δ/(1/2-δ) := by positivity
    linarith [hg.2.2.1]
  have hA : 1/10 ≤ 1/t := one_div_le_one_div_of_le (by linarith) ht
  have hB : 1/s ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hs
  let f := fun p1 p2 p3 : ℕ =>
    (N : ℝ)/((d : ℝ)*log R)*
      (primeOrderedBuchstabWeight (omega3XPhi N d δ)
        (log p1/log R) (log p2/log R) (log p3/log R)/((p1 : ℝ)*p2*p3))
  have hf : ∀ p1 ∈ primesIcc (wuLocalCutoff N δ d t) (wuLocalCutoff N δ d s),
      ∀ p2 ∈ primesIoc (p1 : ℝ) (wuLocalCutoff N δ d s),
      ∀ p3 ∈ primesIoc (p2 : ℝ) (wuLocalCutoff N δ d s), 0 ≤ f p1 p2 p3 := by
    intro p1 hp1 p2 hp2 p3 hp3
    have hR0 : 0 ≤ R := by linarith
    have h1 := (mem_primesIcc (rpow_nonneg hR0 (1/s))).mp hp1
    have h2 := (mem_primesIoc (rpow_nonneg hR0 (1/s))).mp hp2
    have h3 := (mem_primesIoc (rpow_nonneg hR0 (1/s))).mp hp3
    have hm1 := omega3XPrime_coordinate_mem hR hp1
    have hm2 := omega3XPrime_coordinate_mem hR ((mem_primesIcc
      (rpow_nonneg hR0 (1/s))).mpr ⟨h2.1,h1.2.1.trans h2.2.1.le,h2.2.2⟩)
    have hm3 := omega3XPrime_coordinate_mem hR ((mem_primesIcc
      (rpow_nonneg hR0 (1/s))).mpr
      ⟨h3.1,(h1.2.1.trans h2.2.1.le).trans h3.2.1.le,h3.2.2⟩)
    have hw := buchstab_pos (omega3X_argument_bounds hφ
      ⟨hA.trans hm1.1,hm1.2.trans hB⟩
      ⟨hA.trans hm2.1,hm2.2.trans hB⟩
      ⟨hA.trans hm3.1,hm3.2.trans hB⟩).2.2
    have hlR := log_pos hR
    have hl2 : 0 < log (p2 : ℝ) := log_pos (by exact_mod_cast h2.1.one_lt)
    dsimp [f,primeOrderedBuchstabWeight]
    positivity
  calc
    _ = ∑ p ∈ omega3XPrimes N δ s t d, f p.1 p.2.1 p.2.2 := by
      apply sum_congr rfl
      intro p hp
      have h := mem_omega3XPrimes.mp hp
      exact omega3XPrime_buchstab_term_eq (by omega) hd
        (mem_primeWindow.mp h.2.1).1 (mem_primeWindow.mp h.1).1 h.2.2.2.1 hR
    _ ≤ _ := (omega3XPrime_sum_le_nested f hf).trans_eq (by
      simp only [primeOrderedTripleSum,mul_sum,f,wuLocalCutoff,R])

theorem ordered_uniform {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ d : ℕ, 0 < d →
      (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      |primeOrderedTripleSum ((N : ℝ)^(1/2-δ)/d) (1/t) (1/s)
        (primeOrderedBuchstabWeight (omega3XPhi N d δ))-
        omega3XIntegral s t (omega3XPhi N d δ)| < ε := by
  let P := max 2 (1/(10*η))
  obtain ⟨R0,hR0⟩ := eventually_atTop.mp
    (primeOrdered_buchstab_uniform P ε (le_max_left _ _) hε)
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop (show 0 < 10*η by positivity)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop R0))
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN d hd hsize s t hs hst ht
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hg := phi_bounds (by omega) hd hδ hδhi hη hsize
  have hφ : 2 ≤ omega3XPhi N d δ := by
    have : 0 < 2*δ/(1/2-δ) := by positivity
    linarith [hg.2.2.1]
  exact hR0 _ ((hT N ((le_max_right _ _).trans hN)).trans hg.1) _ _ _ hφ
    (hg.2.2.2.trans (le_max_right _ _))
    (one_div_le_one_div_of_le (by linarith) ht)
    (one_div_le_one_div_of_le (by linarith) hst)
    (one_div_le_one_div_of_le (by norm_num) hs)

theorem log_error {N d : ℕ} {δ η ε : ℝ} (hN : 2 ≤ N) (hd : 0 < d)
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hsize : (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) (hε : 0 ≤ ε) :
    (N : ℝ)/((d : ℝ)*log ((N : ℝ)^(1/2-δ)/d))*(ε*(10*η)) ≤
      ε*((N : ℝ)/log N)/d := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlogN := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hg := phi_bounds hN hd hδ hδhi hη hsize
  have hl := log_le_log (rpow_pos_of_pos hN0 _) hg.1
  rw [log_rpow hN0] at hl
  calc
    _ = (ε*(10*η)*((N : ℝ)/d))/log ((N : ℝ)^(1/2-δ)/d) := by ring
    _ ≤ (ε*(10*η)*((N : ℝ)/d))/((10*η)*log N) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hl
    _ = _ := by field_simp

theorem buchstab_integral {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ (i : ℕ) (W : Fin i → Finset ℕ),
      (∀ d ∈ boxConvolutionSupport W, 0 < d ∧ (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      omega3XBuchstabMain N δ s t W ≤ omega3XIntegralMain N δ s t W+
        ε*((N : ℝ)/log N)*boxConvolutionReciprocalMass W := by
  obtain ⟨T,hT4,hT⟩ := ordered_uniform hδ hδhi hη (show 0 < ε*(10*η) by positivity)
  refine ⟨T,hT4,?_⟩
  intro N hN i W hw s t hs hst ht
  have hN2 : 2 ≤ N := by omega
  unfold omega3XBuchstabMain omega3XIntegralMain boxConvolutionReciprocalMass
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hg := phi_bounds hN2 (hw d hd).1 hδ hδhi hη (hw d hd).2
  have hlog := log_pos hg.2.1
  have hcoef : 0 ≤ (N : ℝ)/((d : ℝ)*log ((N : ℝ)^(1/2-δ)/d)) := by positivity
  have hdisc := le_of_lt ((le_abs_self _).trans_lt
    (hT N hN d (hw d hd).1 (hw d hd).2 s t hs hst ht))
  have hsum := finite_ordered hN2 (hw d hd).1 hδ hδhi hη (hw d hd).2 hs hst ht
  dsimp only at hsum hdisc
  have herr := log_error hN2 (hw d hd).1 hδ hδhi hη (hw d hd).2 hε.le
  have hmul := mul_le_mul_of_nonneg_left hdisc hcoef
  have hpoint :
      (∑ p ∈ omega3XPrimes N δ s t d,
        let x := omega3XScale N d p.1 p.2.1 p.2.2
        x*buchstab (log x/log p.2.1)/log p.2.1) ≤
      (N : ℝ)/((d : ℝ)*log ((N : ℝ)^(1/2-δ)/d))*
        omega3XIntegral s t (omega3XPhi N d δ)+ε*((N : ℝ)/log N)/d := by
    nlinarith only [hsum,hmul,herr]
  have hwgt := mul_le_mul_of_nonneg_left hpoint
    (Nat.cast_nonneg (convolutionCoeff W d) : (0 : ℝ) ≤ _)
  convert hwgt using 1
  ring

end

end HighO3

end

section

-- Source: HighO3Buchstab

namespace HighO3

open Finset Real Wu2008DoubleSieve HighBoxRecovery HighTheta Filter LiLiuPrereqBuchstab

open scoped Classical Topology

noncomputable section

theorem rough_uniform {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ d : ℕ, 0 < d →
      (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 → ∀ p ∈ omega3XPrimes N δ s t d,
      let x := omega3XScale N d p.1 p.2.1 p.2.2
      let y := (p.2.1 : ℝ)
      primeErrorStart ≤ y ∧
        |(roughCount x y : ℝ)-x*buchstab (log x/log y)/log y| ≤ ε*(x/log y) := by
  let u0 : ℝ := 1+2*δ/(1/2-δ)
  have hu0 : 1 < u0 := by
    have : 0 < 2*δ/(1/2-δ) := by positivity
    dsimp [u0]; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (max 2 (max (1/η) u0))
  have hM2 : 2 ≤ M := by
    have := (le_max_left 2 (max (1/η) u0)).trans_lt hM
    exact_mod_cast this.le
  obtain ⟨X,_,hX⟩ := roughCount_uniform_buchstab_fixed M hM2 hu0 hε
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max X primeErrorStart)))
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN d hd hsize s t hs hst ht p hp
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  obtain ⟨_,hy,hyx,hyg,hxg,_,hgap,hcap⟩ :=
    atom_geometry (by omega) hd hδ hδhi hη hsize hs hst ht hp
  have hu : log (omega3XScale N d p.1 p.2.1 p.2.2)/log p.2.1 ∈ Set.Icc u0 (M : ℝ) := by
    constructor
    · have hh := div_le_div_of_nonneg_right (show 2*δ ≤ 4*δ by linarith)
        (show 0 ≤ 1/2-δ by linarith)
      dsimp [u0]; linarith
    · exact hcap.trans (((le_max_left (1/η) u0).trans (le_max_right _ _)).trans_lt hM).le
  have hgrowth := hT N ((le_max_right _ _).trans hN)
  have hxX := ((le_max_left X primeErrorStart).trans hgrowth).trans hxg
  have hyStart := ((le_max_right X primeErrorStart).trans hgrowth).trans hyg
  have hy1 : (1 : ℝ) < p.2.1 := by linarith
  obtain ⟨_,_,_,hcoord,hnorm⟩ := omega3X_buchstab_coordinates hy1 hyx
  obtain ⟨hpos,hrel⟩ := hX _ hxX _ hu
  rw [← hcoord,hnorm] at hrel
  rw [hnorm] at hpos
  refine ⟨hyStart,?_⟩
  let B := omega3XScale N d p.1 p.2.1 p.2.2 *
    buchstab (log (omega3XScale N d p.1 p.2.1 p.2.2)/log p.2.1)/log p.2.1
  have heq : (roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ)/B-1 =
      ((roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ)-B)/B := by
    have hB : B ≠ 0 := hpos.ne'
    field_simp
  change |(roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ)/B-1| < ε at hrel
  rw [heq,abs_div,abs_of_pos hpos] at hrel
  exact ((div_lt_iff₀ hpos).mp hrel).le.trans
    (mul_le_mul_of_nonneg_left (omega3X_buchstab_main_term_bounds hy1 hyx).2 hε.le)

theorem rough_buchstab {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ (i : ℕ) (W : Fin i → Finset ℕ),
      (∀ d ∈ boxConvolutionSupport W, 0 < d ∧ (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      omega3XRoughMajorant N δ s t W ≤ omega3XBuchstabMain N δ s t W+
        ε*((N : ℝ)/log N)*boxConvolutionReciprocalMass W := by
  let C : ℝ := (5/η)^3/η
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨T1,hT14,hT1⟩ := rough_uniform hδ hδhi hη (div_pos hε hC)
  obtain ⟨T2,hT2⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop primeErrorStart))
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN i W hw s t hs hst ht
  have hN1 := (le_max_left T1 T2).trans hN
  have hN4 := hT14.trans hN1
  have hstart := hT2 N ((le_max_right _ _).trans hN)
  have hpoint : ∀ d ∈ boxConvolutionSupport W,
      (∑ p ∈ omega3XPrimes N δ s t d,(roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ)) ≤
      (∑ p ∈ omega3XPrimes N δ s t d,
        omega3XScale N d p.1 p.2.1 p.2.2 *buchstab (log (omega3XScale N d p.1 p.2.1 p.2.2)/log p.2.1)/log p.2.1)+
      ε*((N : ℝ)/d/log N) := by
    intro d hd
    have hb : (∑ p ∈ omega3XPrimes N δ s t d,
        (roughCount (omega3XScale N d p.1 p.2.1 p.2.2) p.2.1 : ℝ)) ≤
      (∑ p ∈ omega3XPrimes N δ s t d,
        omega3XScale N d p.1 p.2.1 p.2.2 *buchstab (log (omega3XScale N d p.1 p.2.1 p.2.2)/log p.2.1)/log p.2.1)+
      ε/C*(∑ p ∈ omega3XPrimes N δ s t d,omega3XScale N d p.1 p.2.1 p.2.2/log p.2.1) := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro p hp
      have hh := (hT1 N hN1 d (hw d hd).1 (hw d hd).2 s t hs hst ht p hp).2
      have hh' := (le_abs_self _).trans hh
      linarith
    have hm := mul_le_mul_of_nonneg_left
      (scale_mass (by omega) (hw d hd).1 hδ hδhi hη (hw d hd).2 hs hst ht hstart) (div_pos hε hC).le
    change ε/C* _ ≤ ε/C*(C*((N : ℝ)/d/log N)) at hm
    have heq : ε/C*(C*((N : ℝ)/d/log N)) = ε*((N : ℝ)/d/log N) := by field_simp
    rw [heq] at hm
    exact hb.trans (add_le_add le_rfl hm)
  unfold omega3XRoughMajorant omega3XBuchstabMain boxConvolutionReciprocalMass
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  have hm := mul_le_mul_of_nonneg_left (hpoint d hd) (Nat.cast_nonneg (convolutionCoeff W d) : (0 : ℝ) ≤ _)
  convert hm using 1
  ring

theorem X_buchstab {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ (i : ℕ) (W : Fin i → Finset ℕ),
      (∀ d ∈ boxConvolutionSupport W, 0 < d ∧ (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      omega3SieveX N δ s t W ≤ omega3XBuchstabMain N δ s t W+
        ε*((N : ℝ)/log N)*boxConvolutionReciprocalMass W := by
  obtain ⟨T1,hT14,hT1⟩ := rough_buchstab hδ hδhi hη (half_pos hε)
  obtain ⟨T2,hT2⟩ := eventually_atTop.mp (omega3_repeated_scalar_budget hη (half_pos hε))
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN i W hw s t hs hst ht
  have hN1 := (le_max_left T1 T2).trans hN
  have hN4 := hT14.trans hN1
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr : omega3XRepeatedMajorant N δ s t W ≤
      (((N : ℝ)/(N : ℝ)^η)*(1+log N)^3)*boxConvolutionReciprocalMass W := by
    unfold omega3XRepeatedMajorant omega3XScale
    apply omega3_repeated_weighted_floor_le _ _ (rpow_pos_of_pos hNr _)
    · exact fun d hd => (hw d hd).1
    · exact fun _ _ _ hp => omega3XPrimes_mem_Icc hp
    · intro d hd p hp
      exact ((mem_primesIcc hNr.le).mp
        (prime_interval (by omega) (hw d hd).1 hδ hδhi hη (hw d hd).2 hs hst ht hp).1).2.1
  have hm : 0 ≤ boxConvolutionReciprocalMass W :=
    sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  have hrpay := hr.trans (mul_le_mul_of_nonneg_right (hT2 N ((le_max_right _ _).trans hN)) hm)
  have hb := hT1 N hN1 i W hw s t hs hst ht
  have hf := omega3SieveX_le_rough_add_repeated N δ s t W (fun d hd => (hw d hd).1)
  linarith

end

end HighO3

end

section

-- Source: HighO3Losses

namespace HighO3

open Finset Real Wu2008DoubleSieve HighBoxRecovery HighTheta Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

noncomputable section

theorem power_payment {δ η ε C r : ℝ} (hδ : 0 ≤ δ) (hη : 0 < η)
    (hε : 0 < ε) (hC : 0 < C) (hr : 0 < r) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ (i : ℕ) (W : Fin i → Finset ℕ),
      (∀ j p, p ∈ W j → p.Prime) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      (C*((N : ℝ)/(N : ℝ)^r))*boxConvolutionReciprocalMass W ≤
        ε*boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  have hU := liuUniversalProduct_pos
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (box_eventually_log_power_budget 2
      (show 0 < C/(2*ε*liuUniversalProduct) by positivity) hr)
  refine ⟨max 4 T,le_max_left _ _,?_⟩
  intro N hN i W hW hsize
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hpay := hT N ((le_max_right _ _).trans hN)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hcoef : C*((N : ℝ)/(N : ℝ)^r) ≤ ε*(2*liuUniversalProduct*N/log N^2) := by
    calc
      _ ≤ C*((N : ℝ)/((C/(2*ε*liuUniversalProduct))*log N^2)) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (Nat.cast_nonneg N) (by positivity) hpay) hC.le
      _ = _ := by field_simp
  have hmass : 0 ≤ boxConvolutionReciprocalMass W :=
    sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  calc
    _ ≤ (ε*(2*liuUniversalProduct*N/log N^2))*boxConvolutionReciprocalMass W :=
      mul_le_mul_of_nonneg_right hcoef hmass
    _ = ε*((2*liuUniversalProduct*N/log N^2)*boxConvolutionReciprocalMass W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (theta_from_actual_support W hN4 hδ hη hW hsize) hε.le

theorem exceptional_mass {i N : ℕ} {δ η s t : ℝ} (W : Fin i → Finset ℕ)
    (hN : 4 ≤ N) (he : Even N) (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hw : ∀ d ∈ boxConvolutionSupport W, 0 < d ∧ (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η))
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    omega3ExceptionalOutputCount N δ s t W ≤
      (4*(1/η)^3*((N : ℝ)/(N : ℝ)^δ))*boxConvolutionReciprocalMass W := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hmass : (∑ d ∈ boxConvolutionSupport W,(convolutionCoeff W d : ℝ)) ≤
      (N : ℝ)^(1/2-δ)*boxConvolutionReciprocalMass W := by
    unfold boxConvolutionReciprocalMass
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (hw d hd).1
    have hQ : (d : ℝ) ≤ (N : ℝ)^(1/2-δ) := (hw d hd).2.trans
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by linarith))
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hd0).mpr
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg (convolutionCoeff W d))
  have hrec : 0 ≤ boxConvolutionReciprocalMass W :=
    sum_nonneg fun d _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg d)
  have hpow : sqrt (N : ℝ)*(N : ℝ)^(1/2-δ) = (N : ℝ)/(N : ℝ)^δ := by
    rw [sqrt_eq_rpow,← rpow_add hNr]
    calc
      _ = (N : ℝ)^(1-δ) := by congr 1; ring
      _ = _ := by rw [rpow_sub hNr,rpow_one]
  calc
    _ ≤ ∑ d ∈ boxConvolutionSupport W,(convolutionCoeff W d : ℝ)*
        ((1/η)^3*((omega3ExceptionalOutputs N δ).card : ℝ)) :=
      omega3_exceptional_count_le W hN he hη (fun d hd =>
        (support_bounds (by omega) (hw d hd).1 hδ hδhi hη (hw d hd).2 hs hst ht).2.2.2.2.1)
    _ = ((1/η)^3*((omega3ExceptionalOutputs N δ).card : ℝ))*
        ∑ d ∈ boxConvolutionSupport W,(convolutionCoeff W d : ℝ) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ ≤ ((1/η)^3*(4*sqrt (N : ℝ)))*
        ((N : ℝ)^(1/2-δ)*boxConvolutionReciprocalMass W) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (omega3ExceptionalOutputs_card_le (by omega) hδ.le) (by positivity))
        hmass (sum_nonneg fun d _ => Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← hpow]; ring

theorem repeated_mass {i N : ℕ} {δ η s t : ℝ} (W : Fin i → Finset ℕ)
    (hN : 4 ≤ N) (he : Even N) (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hw : ∀ d ∈ boxConvolutionSupport W, 0 < d ∧ (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η))
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    wuOmegaRepeatedSum N δ s t W ≤
      ((1/η)*((N : ℝ)/(N : ℝ)^η))*boxConvolutionReciprocalMass W := by
  unfold wuOmegaRepeatedSum boxConvolutionReciprocalMass
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  have hg := support_bounds (by omega) (hw d hd).1 hδ hδhi hη (hw d hd).2 hs hst ht
  have hf := omega_repeated_fibre_le (M := d*N)
    (v := wuLocalCutoff N δ d t) (w := wuLocalCutoff N δ d s)
    hN he hg.1 hg.2.1 hη hg.2.2.2.2.1
  have hm := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (convolutionCoeff W d) : (0 : ℝ) ≤ _)
  unfold wuOmegaRepeated
  convert hm using 1
  ring

theorem losses_paid {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ (i : ℕ) (W : Fin i → Finset ℕ),
      (∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ)^η ≤ p) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      HighCross.switchingLoss N δ s t W ≤ ε*boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  have heps : 0 < ε/3 := by positivity
  obtain ⟨T1,hT14,hB⟩ := power_payment hδ.le hη heps (show 0 < (1/η)^4 by positivity) hη
  obtain ⟨T2,_,hE⟩ := power_payment hδ.le hη heps (show 0 < 4*(1/η)^3 by positivity) hδ
  obtain ⟨T3,_,hP⟩ := power_payment hδ.le hη heps (show 0 < 1/η by positivity) hη
  refine ⟨max T1 (max T2 T3),hT14.trans (le_max_left _ _),?_⟩
  intro N hN he i W hW hsize s t hs hst ht
  have hN1 := (le_max_left T1 _).trans hN
  have hN2 := (le_max_left T2 T3).trans ((le_max_right T1 _).trans hN)
  have hN3 := (le_max_right T2 T3).trans ((le_max_right T1 _).trans hN)
  have hN4 := hT14.trans hN1
  have hw : ∀ d ∈ boxConvolutionSupport W, 0 < d ∧ (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η) :=
    fun d hd => ⟨boxConvolutionSupport_pos (fun j p hp => (hW j p hp).1.pos) hd,hsize d hd⟩
  have hg := fun d hd => support_bounds (show 2 ≤ N by omega) (hw d hd).1 hδ hδhi hη (hw d hd).2 hs hst ht
  have hb := omega3_badDCount_le_reciprocal_mass (s := s) W hN4 he hη
    (fun d hd => ⟨(hg d hd).1,(hg d hd).2.1⟩)
    (fun d hd => (hg d hd).2.2.2.2.1) (by
      intro d hd q hq
      have hp := Nat.mem_primeFactors.mp hq
      exact omega3_support_prime_lower W hW hd hp.1 hp.2.1)
  have hexc := exceptional_mass W hN4 he hδ hδhi hη hw hs hst ht
  have hr := repeated_mass W hN4 he hδ hδhi hη hw hs hst ht
  have hbpay := hb.trans (hB N hN1 i W (fun j p hp => (hW j p hp).1) hsize)
  have hepay := hexc.trans (hE N hN2 i W (fun j p hp => (hW j p hp).1) hsize)
  have hrpay := hr.trans (hP N hN3 i W (fun j p hp => (hW j p hp).1) hsize)
  unfold HighCross.switchingLoss
  linarith

end

end HighO3

end

section

-- Source: HighO3Normalize

namespace HighO3

open Finset Real Wu2008DoubleSieve HighBoxRecovery HighTheta Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem theta_singular {i N : ℕ} {δ η : ℝ} (W : Fin i → Finset ℕ)
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hw : ∀ d ∈ boxConvolutionSupport W, 0 < d ∧ (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) :
    2*wuSingularSeries N*N/log N^2*boxConvolutionReciprocalMass W ≤
      boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  apply boxTheta_lower_singular_of_support W hN (fun d hd => (hw d hd).1)
  intro d hd
  have hg := phi_bounds (by omega) (hw d hd).1 hδ hδhi hη (hw d hd).2
  refine ⟨hg.2.1,?_⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (hw d hd).1
  exact (div_le_self (rpow_nonneg (Nat.cast_nonneg N) _) hd1).trans (by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le
      (by exact_mod_cast (show 1 ≤ N by omega)) (show 1/2-δ ≤ 1 by linarith))

theorem scaled_error {i N : ℕ} {δ η ε K : ℝ} (W : Fin i → Finset ℕ)
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hw : ∀ d ∈ boxConvolutionSupport W, 0 < d ∧ (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η))
    (hε : 0 ≤ ε) (hK : 0 ≤ K) :
    (ε*((N : ℝ)/log N)*boxConvolutionReciprocalMass W)*(K*wuSingularSeries N/log N) ≤
      (ε*K/2)*boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  calc
    _ = (ε*K/2)*(2*wuSingularSeries N*N/log N^2*boxConvolutionReciprocalMass W) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (theta_singular W hN hδ hδhi hη hw) (by positivity)

theorem X_integral_scaled {δ η K ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ (i : ℕ) (W : Fin i → Finset ℕ),
      (∀ d ∈ boxConvolutionSupport W, 0 < d ∧ (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η)) →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      omega3SieveX N δ s t W*(K*wuSingularSeries N/log N) ≤
        omega3XIntegralMain N δ s t W*(K*wuSingularSeries N/log N)+
          ε*boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  obtain ⟨T1,hT14,hT1⟩ := X_buchstab hδ hδhi hη (div_pos hε hK)
  obtain ⟨T2,_,hT2⟩ := buchstab_integral hδ hδhi hη (div_pos hε hK)
  refine ⟨max T1 T2,hT14.trans (le_max_left _ _),?_⟩
  intro N hN i W hw s t hs hst ht
  have hN1 := (le_max_left T1 T2).trans hN
  have hN4 := hT14.trans hN1
  have h1 := hT1 N hN1 i W hw s t hs hst ht
  have h2 := hT2 N ((le_max_right _ _).trans hN) i W hw s t hs hst ht
  have hC := wuSingularSeries_pos N (show 0 < N by omega)
  have hl := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hf : 0 ≤ K*wuSingularSeries N/log N := by positivity
  have hraw : omega3SieveX N δ s t W ≤ omega3XIntegralMain N δ s t W+
      (2*ε/K)*((N : ℝ)/log N)*boxConvolutionReciprocalMass W := by
    calc
      _ ≤ (omega3XIntegralMain N δ s t W+ε/K*((N : ℝ)/log N)*boxConvolutionReciprocalMass W)+
          ε/K*((N : ℝ)/log N)*boxConvolutionReciprocalMass W := h1.trans (add_le_add h2 le_rfl)
      _ = _ := by ring
  have hmul := mul_le_mul_of_nonneg_right hraw hf
  have hp := scaled_error W hN4 hδ hδhi hη hw (show 0 ≤ 2*ε/K by positivity) hK.le
  have heq : (2*ε/K)*K/2 = ε := by field_simp
  rw [heq] at hp
  rw [add_mul] at hmul
  exact hmul.trans (add_le_add le_rfl hp)

theorem integral_envelope_scaled {i N : ℕ} {δ η s t K τ : ℝ} (W : Fin i → Finset ℕ)
    (hN : 4 ≤ N) (hδ : 0 < δ) (hδhi : δ < 1/2) (hη : 0 < η)
    (hw : ∀ d ∈ boxConvolutionSupport W, 0 < d ∧ (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*η))
    (hs : 2 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) (hK : 0 ≤ K)
    (hli : (N : ℝ)/log N ≤ (1+τ)*logarithmicIntegral N) :
    omega3XIntegralMain N δ s t W*(K*wuSingularSeries N/log N) ≤
      ((1+τ)*K/4*omega3XIntegralEnvelope s t)*boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  let Q := (N : ℝ)^(1/2-δ)
  let E := omega3XIntegralEnvelope s t
  let A := ∑ d ∈ boxConvolutionSupport W,(convolutionCoeff W d : ℝ)/((d : ℝ)*log (Q/d))
  let U := ∑ d ∈ boxConvolutionSupport W,(convolutionCoeff W d : ℝ)*wuSingularSeries (d*N)/
    ((Nat.totient d : ℝ)*log (Q/d))
  have hN0 : 0 < N := by omega
  have hC0 := wuSingularSeries_pos N hN0
  have hlog := log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
  have hE : 0 ≤ E := (omega3XIntegralEnvelope_bounds hs hst ht).1
  have hA : 0 ≤ A := sum_nonneg fun d hd => by
    have hl := log_pos (phi_bounds (by omega) (hw d hd).1 hδ hδhi hη (hw d hd).2).2.1
    dsimp [Q]; positivity
  have hS : wuSingularSeries N*A ≤ U := by
    dsimp [A,U]
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hd0 := (hw d hd).1
    have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
    have htpos : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd0
    have htot : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
    have hl := log_pos (phi_bounds (by omega) hd0 hδ hδhi hη (hw d hd).2).2.1
    have hC := wuSingularSeries_le_mul hN0 hd0
    have hCd := hC0.trans_le hC
    calc
      _ = (convolutionCoeff W d : ℝ)*wuSingularSeries N/((d : ℝ)*log (Q/d)) := by ring
      _ ≤ _ := by dsimp [Q]; gcongr
  have hU : 0 ≤ U := (mul_nonneg hC0.le hA).trans hS
  have hli0 : 0 ≤ logarithmicIntegral N :=
    (show (0 : ℝ) ≤ N/(2*log N) by positivity).trans (box_trueLi_lower hN)
  have he : omega3XIntegralMain N δ s t W ≤ (N : ℝ)*E*A := by
    unfold omega3XIntegralMain
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
    dsimp [A]
    rw [mul_sum]
    apply sum_le_sum
    intro d hd
    have hg := phi_bounds (by omega) (hw d hd).1 hδ hδhi hη (hw d hd).2
    have hl := log_pos hg.2.1
    have hφ : 2 ≤ omega3XPhi N d δ := by
      have : 0 < 2*δ/(1/2-δ) := by positivity
      linarith [hg.2.2.1]
    have he := omega3XIntegral_le_envelope hs hst ht hφ
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left he
      (show 0 ≤ (convolutionCoeff W d : ℝ)/((d : ℝ)*log ((N : ℝ)^(1/2-δ)/d)) by positivity)
  calc
    _ ≤ ((N : ℝ)*E*A)*(K*wuSingularSeries N/log N) := mul_le_mul_of_nonneg_right he (by positivity)
    _ = (E*K)*((N : ℝ)/log N)*(wuSingularSeries N*A) := by ring
    _ ≤ (E*K)*((N : ℝ)/log N)*U := mul_le_mul_of_nonneg_left hS (by positivity)
    _ ≤ (E*K)*((1+τ)*logarithmicIntegral N)*U := by gcongr
    _ = _ := by dsimp [boxTheta,E,U,Q]; ring

end

end HighO3

end

section

-- Source: HighO3Actual

namespace HighO3

open Finset Real Wu2008DoubleSieve HighBoxRecovery HighTheta Filter

open scoped Classical Topology

noncomputable section

def densityFactor (δ ρ : ℝ) : ℝ :=
  (1+ρ)*(1+ρ*exp (-eulerMascheroniConstant))*(8/(1-2*δ))

theorem original_and_inserted_integral {δ ρ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      (let W := convolutionWuWindows N Δ V
       omega3SwitchedSiftedCountLE N δ s t (sqrt ((N : ℝ)^(1/2-δ))) W+
         HighCross.switchingLoss N δ s t W ≤
       omega3XIntegralMain N δ s t W*(densityFactor δ ρ*wuSingularSeries N/log N)+
         ε*boxTheta N ((N : ℝ)^(1/2-δ)) W) ∧
      ∀ U : ℝ, ActualInsertion N δ Δ U V →
      let W := convolutionWuWindows N Δ (Fin.cons U V)
      omega3SwitchedSiftedCountLE N δ s t (sqrt ((N : ℝ)^(1/2-δ))) W+
        HighCross.switchingLoss N δ s t W ≤
      omega3XIntegralMain N δ s t W*(densityFactor δ ρ*wuSingularSeries N/log N)+
        ε*boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  have hη : 0 < highEta := by norm_num [highEta]
  have hδhalf : δ < 1/2 := lt_of_le_of_lt hδhi (by norm_num [highEta])
  have hK : 0 < densityFactor δ ρ := omega3X_fixed_density_factor_pos hδhalf hρ
  have hε3 : 0 < ε/3 := by positivity
  obtain ⟨T1,hT14,hX⟩ := X_integral_scaled hδ hδhalf hη hK hε3
  obtain ⟨T2,_,hL⟩ := losses_paid hδ hδhalf hη hε3
  obtain ⟨T3,_,hR⟩ := original_and_inserted_relative hδ hδhi hε3
  obtain ⟨T4,_,hS⟩ := omega3_switched_upper_source_density hδ hδhalf hρ
  obtain ⟨T5,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨max T1 (max T2 (max T3 (max T4 T5))),hT14.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hrect s t hs hst ht
  have hN1 := (le_max_left T1 _).trans hN
  have hN2 := (le_max_left T2 _).trans ((le_max_right T1 _).trans hN)
  have hN3 := (le_max_left T3 _).trans ((le_max_right T2 _).trans ((le_max_right T1 _).trans hN))
  have hN4 := (le_max_left T4 T5).trans ((le_max_right T3 _).trans ((le_max_right T2 _).trans ((le_max_right T1 _).trans hN)))
  have hN5 := (le_max_right T4 T5).trans ((le_max_right T3 _).trans ((le_max_right T2 _).trans ((le_max_right T1 _).trans hN)))
  have hNfour := hT14.trans hN1
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN5 Δ hlo hhi
  have hr := hR N hN3 Δ hlo hhi V hV hrect s t hs hst ht
  have hconsume : ∀ {i : ℕ} (W : Fin i → Finset ℕ),
      (∀ j p, p ∈ W j → p.Prime ∧ (N : ℝ)^highEta ≤ p) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta)) →
      RelativeRemainders N δ (ε/3) s t W →
      omega3SwitchedSiftedCountLE N δ s t (sqrt ((N : ℝ)^(1/2-δ))) W+
        HighCross.switchingLoss N δ s t W ≤
      omega3XIntegralMain N δ s t W*(densityFactor δ ρ*wuSingularSeries N/log N)+
        ε*boxTheta N ((N : ℝ)^(1/2-δ)) W := by
    intro i W hW hsize hrem
    have hx := hX N hN1 i W (fun d hd =>
      ⟨boxConvolutionSupport_pos (fun j p hp => (hW j p hp).1.pos) hd,hsize d hd⟩) s t hs hst ht
    have hloss := hL N hN2 he i W hW hsize s t hs hst ht
    have hsieve := hS N hN4 he i s t W
    dsimp only at hsieve
    change _ ≤ omega3SieveX N δ s t W*(densityFactor δ ρ*wuSingularSeries N/log N)+_+_ at hsieve
    dsimp [RelativeRemainders] at hrem
    linarith
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hrect
  refine ⟨hconsume _ hg.1 hg.2 hr.1,?_⟩
  intro U hw
  have hig := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hrect hw
  exact hconsume _ hig.1 hig.2 (hr.2 U hw)

theorem strict_add_loss_le_closed {i N : ℕ} {δ s t : ℝ} (W : Fin i → Finset ℕ)
    (hW : ∀ j p, p ∈ W j → p.Prime) :
    omega3SwitchedSiftedCount N δ s t (sqrt ((N : ℝ)^(1/2-δ))) W+
      HighCross.switchingLoss N δ s t W ≤
    omega3SwitchedSiftedCountLE N δ s t (sqrt ((N : ℝ)^(1/2-δ))) W+
      HighCross.switchingLoss N δ s t W := by
  exact add_le_add (omega3_switched_sifted_le_closed N δ s t _ W
    (fun _d hd => boxConvolutionSupport_pos (fun j p hp => (hW j p hp).pos) hd)) le_rfl

theorem omega3_add_repeated_le_closed {i N : ℕ} {δ s t : ℝ} (W : Fin i → Finset ℕ)
    (hN : 4 ≤ N) (he : Even N) (hW : ∀ j p, p ∈ W j → p.Prime) :
    wuOmega3Sum N δ s t W+wuOmegaRepeatedSum N δ s t W ≤
    omega3SwitchedSiftedCountLE N δ s t (sqrt ((N : ℝ)^(1/2-δ))) W+
      HighCross.switchingLoss N δ s t W := by
  have hf := wuOmega3Sum_le_switched_add_badD_add_exceptional
    (δ := δ) (s := s) (t := t) (W := W) hN he
    (fun _d hd => boxConvolutionSupport_pos (fun j p hp => (hW j p hp).pos) hd)
  have hc := strict_add_loss_le_closed (N := N) (δ := δ) (s := s) (t := t) W hW
  unfold HighCross.switchingLoss at hc ⊢
  linarith

end

end HighO3

end

section

-- Source: HighO3Envelope

namespace HighO3

open Finset Real Wu2008DoubleSieve HighBoxRecovery HighTheta Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable section

theorem original_and_inserted_envelope {δ ρ τ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hρ : 0 < ρ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      (let W := convolutionWuWindows N Δ V
       omega3SwitchedSiftedCountLE N δ s t (sqrt ((N : ℝ)^(1/2-δ))) W+
         HighCross.switchingLoss N δ s t W ≤
       ((1+τ)*densityFactor δ ρ/4*omega3XIntegralEnvelope s t+ε)*
         boxTheta N ((N : ℝ)^(1/2-δ)) W) ∧
      ∀ U : ℝ, ActualInsertion N δ Δ U V →
      let W := convolutionWuWindows N Δ (Fin.cons U V)
      omega3SwitchedSiftedCountLE N δ s t (sqrt ((N : ℝ)^(1/2-δ))) W+
        HighCross.switchingLoss N δ s t W ≤
      ((1+τ)*densityFactor δ ρ/4*omega3XIntegralEnvelope s t+ε)*
        boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  have hη : 0 < highEta := by norm_num [highEta]
  have hδhalf : δ < 1/2 := lt_of_le_of_lt hδhi (by norm_num [highEta])
  have hK : 0 < densityFactor δ ρ := omega3X_fixed_density_factor_pos hδhalf hρ
  obtain ⟨T1,hT14,hI⟩ := original_and_inserted_integral hδ hδhi hρ hε
  obtain ⟨T2,_,hLi⟩ := omega3X_trueLi_sharp_lower hτ
  obtain ⟨T3,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨max T1 (max T2 T3),hT14.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hrect s t hs hst ht
  have hN1 := (le_max_left T1 _).trans hN
  have hN2 := (le_max_left T2 T3).trans ((le_max_right T1 _).trans hN)
  have hN3 := (le_max_right T2 T3).trans ((le_max_right T1 _).trans hN)
  have hN4 := hT14.trans hN1
  have hi := hI N hN1 he Δ hlo hhi V hV hrect s t hs hst ht
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN3 Δ hlo hhi
  have hconsume : ∀ {i : ℕ} (W : Fin i → Finset ℕ),
      (∀ j p, p ∈ W j → p.Prime) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta)) →
      omega3SwitchedSiftedCountLE N δ s t (sqrt ((N : ℝ)^(1/2-δ))) W+
        HighCross.switchingLoss N δ s t W ≤
      omega3XIntegralMain N δ s t W*(densityFactor δ ρ*wuSingularSeries N/log N)+
        ε*boxTheta N ((N : ℝ)^(1/2-δ)) W →
      omega3SwitchedSiftedCountLE N δ s t (sqrt ((N : ℝ)^(1/2-δ))) W+
        HighCross.switchingLoss N δ s t W ≤
      ((1+τ)*densityFactor δ ρ/4*omega3XIntegralEnvelope s t+ε)*
        boxTheta N ((N : ℝ)^(1/2-δ)) W := by
    intro i W hW hsize hcount
    have hb := integral_envelope_scaled W hN4 hδ hδhalf hη
      (fun d hd => ⟨boxConvolutionSupport_pos (fun j p hp => (hW j p hp).pos) hd,hsize d hd⟩)
      hs hst ht hK.le (hLi N hN2)
    calc
      _ ≤ omega3XIntegralMain N δ s t W*(densityFactor δ ρ*wuSingularSeries N/log N)+
          ε*boxTheta N ((N : ℝ)^(1/2-δ)) W := hcount
      _ ≤ ((1+τ)*densityFactor δ ρ/4*omega3XIntegralEnvelope s t)*
          boxTheta N ((N : ℝ)^(1/2-δ)) W+ε*boxTheta N ((N : ℝ)^(1/2-δ)) W := add_le_add hb le_rfl
      _ = _ := by ring
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hrect
  refine ⟨hconsume _ (fun j p hp => (hg.1 j p hp).1) hg.2 hi.1,?_⟩
  intro U hw
  have hig := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hrect hw
  exact hconsume _ (fun j p hp => (hig.1 j p hp).1) hig.2 (hi.2 U hw)

theorem original_and_inserted_omega3_envelope {δ ρ τ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hρ : 0 < ρ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      (let W := convolutionWuWindows N Δ V
       wuOmega3Sum N δ s t W+wuOmegaRepeatedSum N δ s t W ≤
       ((1+τ)*densityFactor δ ρ/4*omega3XIntegralEnvelope s t+ε)*
         boxTheta N ((N : ℝ)^(1/2-δ)) W) ∧
      ∀ U : ℝ, ActualInsertion N δ Δ U V →
      let W := convolutionWuWindows N Δ (Fin.cons U V)
      wuOmega3Sum N δ s t W+wuOmegaRepeatedSum N δ s t W ≤
      ((1+τ)*densityFactor δ ρ/4*omega3XIntegralEnvelope s t+ε)*
        boxTheta N ((N : ℝ)^(1/2-δ)) W := by
  obtain ⟨T,hT4,hT⟩ := original_and_inserted_envelope hδ hδhi hρ hτ hε
  refine ⟨T,hT4,?_⟩
  intro N hN he Δ hlo hhi V hV hrect s t hs hst ht
  have hb := hT N hN he Δ hlo hhi V hV hrect s t hs hst ht
  refine ⟨(omega3_add_repeated_le_closed _ (hT4.trans hN) he
    (fun _ _ hp => (mem_convolutionWuWindows.mp hp).1)).trans hb.1,?_⟩
  intro U hw
  exact (omega3_add_repeated_le_closed _ (hT4.trans hN) he
    (fun _ _ hp => (mem_convolutionWuWindows.mp hp).1)).trans (hb.2 U hw)

end

end HighO3

end

section

-- Source: HighFullMother

namespace HighFull

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical Topology

noncomputable section

theorem signed_counts {i N : ℕ} {δ s t : ℝ} (W : Fin i → Finset ℕ)
    (hQ : ∀ d ∈ boxConvolutionSupport W, 1 < (N : ℝ)^(1/2-δ)/d)
    (hs : 2 ≤ s) (hst : s ≤ t) :
    wuBoxPhi N δ W s ≤ wuBoxPhi N δ W t-wuOmega2Sum N δ s t W/2+
      (wuOmega3Sum N δ s t W+wuOmegaRepeatedSum N δ s t W)/2 := by
  have hw := wu_omega_weighted_box (N := N) (δ := δ) (s := s) (t := t) W
    (fun d hd => rpow_le_rpow_of_exponent_le (hQ d hd).le
      (one_div_le_one_div_of_le (by linarith) hst))
  rw [HighCross.omega1_eq_twice_phi] at hw
  linarith

theorem original_inserted_mother {δ ρ τ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hρ : 0 < ρ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → t ≤ 10 →
      let claim := fun {i : ℕ} (W : Fin i → Finset ℕ) =>
        wuBoxPhi N δ W s ≤
          (wuUpperCoefficient t+(1+τ)*HighO3.densityFactor δ ρ/8*omega3XIntegralEnvelope s t+ε)*
            boxTheta N ((N : ℝ)^(1/2-δ)) W-wuOmega2Sum N δ s t W/2+
            C*N/log (N : ℝ)^(18 : ℝ)
      claim (convolutionWuWindows N Δ V) ∧
        ∀ U : ℝ, ActualInsertion N δ Δ U V → claim (convolutionWuWindows N Δ (Fin.cons U V)) := by
  obtain ⟨C,hC,T0,hT04,hu⟩ := original_inserted_upper hδ hδhi (show 0 < ε/2 by positivity)
  obtain ⟨T1,_,ho⟩ := HighO3.original_and_inserted_omega3_envelope hδ hδhi hρ hτ hε
  obtain ⟨T2,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨C,hC,max T0 (max T1 T2),hT04.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hr s t hs hst ht
  have hN0 := (le_max_left T0 _).trans hN
  have hN1 := (le_max_left T1 T2).trans ((le_max_right T0 _).trans hN)
  have hN2 := (le_max_right T1 T2).trans ((le_max_right T0 _).trans hN)
  have hN4 := hT04.trans hN0
  have hup := hu N hN0 he Δ hlo hhi V hV hr t (by linarith) ht
  have hop := ho N hN1 he Δ hlo hhi V hV hr s t hs hst ht
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN2 Δ hlo hhi
  have consume : ∀ {i : ℕ} (W : Fin i → Finset ℕ),
      (∀ j p, p ∈ W j → p.Prime) →
      (∀ d ∈ boxConvolutionSupport W, (d : ℝ) ≤ (N : ℝ)^(1/2-δ-10*highEta)) →
      wuBoxPhi N δ W t ≤
        (wuUpperCoefficient t+ε/2)*boxTheta N ((N : ℝ)^(1/2-δ)) W+C*N/log (N : ℝ)^(18 : ℝ) →
      wuOmega3Sum N δ s t W+wuOmegaRepeatedSum N δ s t W ≤
        ((1+τ)*HighO3.densityFactor δ ρ/4*omega3XIntegralEnvelope s t+ε)*
          boxTheta N ((N : ℝ)^(1/2-δ)) W →
      wuBoxPhi N δ W s ≤
        (wuUpperCoefficient t+(1+τ)*HighO3.densityFactor δ ρ/8*omega3XIntegralEnvelope s t+ε)*
          boxTheta N ((N : ℝ)^(1/2-δ)) W-wuOmega2Sum N δ s t W/2+
          C*N/log (N : ℝ)^(18 : ℝ) := by
    intro i W hW hsize hupper hO
    have hg := HighCross.support_admission W (show 2 ≤ N by omega)
      (show 0 < highEta by norm_num [highEta]) hW hsize
    have hfinite := signed_counts W hg.2 hs hst
    nlinarith only [hfinite,hupper,hO]
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr
  refine ⟨consume _ (fun j p hp => (hg.1 j p hp).1) hg.2 hup.1.2 hop.1,?_⟩
  intro U hi
  have hig := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr hi
  exact consume _ (fun j p hp => (hig.1 j p hp).1) hig.2 (hup.2 U hi).2 (hop.2 U hi)

end

end HighFull

end

section

-- Source: ActualLogGainPayment

namespace ActualLogGain

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical Topology

open MathlibNt.SieveTheory.SingularSeries

noncomputable section

theorem original_remainder_relative {δ ε : ℝ} (C : ℝ)
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      0 < boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) ∧
      C*N/log (N : ℝ)^(18 : ℝ) ≤
        ε*boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
  have hη : 0 < highEta := by norm_num [highEta]
  obtain ⟨T1,hmass⟩ := wu_boxConvolution_mass_bounds 3 hη
  obtain ⟨T2,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  let c : ℝ := 2*liuUniversalProduct*(1/12 : ℝ)^3
  have hc : 0 < c := by dsimp [c]; have := liuUniversalProduct_pos; positivity
  obtain ⟨T3,hlogBudget⟩ := eventually_atTop.mp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (max 1 (C/(ε*c)))))
  refine ⟨max 4 (max T1 (max T2 T3)),le_max_left _ _,?_⟩
  intro N hN Δ hlo hhi V hV hr
  have hN4 : 4 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hN2 : T2 ≤ N := by omega
  have hN3 : T3 ≤ N := by omega
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN2 Δ hlo hhi
  have hg := original_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr
  have hend := original_endpoints (show 2 ≤ N by omega) hV hr
  have hlog : 0 < log (N : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1)
    ((le_max_left _ _).trans (hlogBudget N hN3))
  have htheta : c*N/log N^17 ≤ boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ V) := by
    have hm := (hmass N hN1 2 (by norm_num) Δ hlo hhi V hend.1 hend.2).1
    have hw := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 2*liuUniversalProduct*N/log N^2 by have := liuUniversalProduct_pos; positivity)
    have ht := theta_from_actual_support _ hN4 hδ.le hη (fun j p hp => (hg.1 j p hp).1) hg.2
    calc
      _ = 2*liuUniversalProduct*N/log N^2*((1/12 : ℝ)^3/log N^(5*3)) := by dsimp [c]; ring
      _ ≤ _ := hw.trans ht
  have hb : C/log N ≤ ε*c := by
    apply (div_le_iff₀ hlog).mpr
    have hh := (div_le_iff₀ (show 0 < ε*c by positivity)).mp
      ((le_max_right _ _).trans (hlogBudget N hN3))
    dsimp only [Function.comp_apply] at hh
    nlinarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine ⟨(by positivity : 0 < c*N/log N^17).trans_le htheta,?_⟩
  calc
    _ = (C/log N)*((N : ℝ)/log N^17) := by norm_num; ring
    _ ≤ (ε*c)*((N : ℝ)/log N^17) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ε*(c*N/log N^17) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htheta hε.le

end

end ActualLogGain

end

section

-- Source: InsertedO2Final

namespace InsertedO2

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery HighOmega2 HighO2Terminal

open scoped Classical Topology Interval

noncomputable section

theorem inserted_log_integral_lower {δ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ U : ℝ, ActualInsertion N δ Δ U V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 → 2 ≤ t-t/s →
      ((∫ u in (1-1/s)..(1-1/t), log (t*u-1)/(u*(1-u)))-ε)*
        boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ (Fin.cons U V)) ≤
      wuOmega2Sum N δ s t (convolutionWuWindows N Δ (Fin.cons U V)) := by
  let e : ℝ := min 1 (ε/42)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1 := min_le_left _ _
  have heb : 42*e ≤ ε := by
    have := min_le_right (1 : ℝ) (ε/42)
    dsimp [e]
    linarith
  obtain ⟨T0,hT04,hcount⟩ := prime_lower hδ.le he he1
  obtain ⟨T1,_,hquad⟩ := selected_integral hδ.le he
  obtain ⟨T2,_,hAP⟩ := inserted_AP_relative hδ hδhi he
  obtain ⟨T3,hsmall⟩ := eventually_atTop.mp delta_eventually_small
  refine ⟨max T0 (max T1 (max T2 T3)),hT04.trans (le_max_left _ _),?_⟩
  intro N hN hEven Δ hlo hhi V hV hr U hU s t hs hst ht ht5 hc
  have hN0 : T0 ≤ N := by omega
  have hN1 : T1 ≤ N := by omega
  have hN2 : T2 ≤ N := by omega
  have hN3 : T3 ≤ N := by omega
  have hN4 := hT04.trans hN0
  obtain ⟨hΔ,hΔhi⟩ := hsmall N hN3 Δ hlo hhi
  have hg := inserted_box_geometry (show 2 ≤ N by omega) hδhi hΔ hΔhi hV hr hU
  have hfinite := hcount N hN0 hEven 3 (convolutionWuWindows N Δ (Fin.cons U V))
    (fun j p hp => (hg.1 j p hp).1) hg.2 s t hs ht ht5 hc
  have hquadrature := hquad N hN1 3 (convolutionWuWindows N Δ (Fin.cons U V))
    (fun j p hp => (hg.1 j p hp).1) hg.2 (logCoefficient e)
    ((logCoefficient_monotone e).monotoneOn _) (logCoefficient_bounded he.le he1)
    s t hs hst ht ht5
  have hap := hAP N hN2 Δ hlo hhi V hV hr U hU
  have hlocal := mul_le_mul_of_nonneg_right
    (log_integral_slack he.le hs hst ht ht5 hc) hap.1
  have hbudget := mul_le_mul_of_nonneg_right heb hap.1
  have hq := (abs_le.mp hquadrature).1
  nlinarith only [hfinite,hap.2,hlocal,hbudget,hq]

end

end InsertedO2

end

section

-- Source: InsertedO2Mother

namespace InsertedO2

open Finset Real Filter Wu2008DoubleSieve HighTheta HighBoxRecovery

open scoped Classical Topology Interval

noncomputable section

theorem inserted_log_integral_mother {δ ρ τ ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 50*highEta)
    (hρ : 0 < ρ) (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ Δ : ℝ,
      1+log (N : ℝ)^(-4 : ℝ) ≤ Δ → Δ < 1+2*log (N : ℝ)^(-4 : ℝ) →
      ∀ V : Fin 2 → ℝ, (∀ j, (N : ℝ)^(100/1327 : ℝ) ≤ V j) → OriginalRectangles N V →
      ∀ U : ℝ, ActualInsertion N δ Δ U V →
      ∀ s t : ℝ, 2 ≤ s → s ≤ t → 3 ≤ t → t ≤ 5 → 2 ≤ t-t/s →
      wuBoxPhi N δ (convolutionWuWindows N Δ (Fin.cons U V)) s ≤
        (wuUpperCoefficient t-
          (∫ u in (1-1/s)..(1-1/t), log (t*u-1)/(u*(1-u)))/2+
          (1+τ)*HighO3.densityFactor δ ρ/8*omega3XIntegralEnvelope s t+ε)*
          boxTheta N ((N : ℝ)^(1/2-δ)) (convolutionWuWindows N Δ (Fin.cons U V))+
        C*N/log (N : ℝ)^(18 : ℝ) := by
  obtain ⟨C,hC,T0,hT04,hupper⟩ := HighFull.original_inserted_mother
    hδ hδhi hρ hτ (half_pos hε)
  obtain ⟨T1,_,hlower⟩ := inserted_log_integral_lower hδ hδhi hε
  refine ⟨C,hC,max T0 T1,hT04.trans (le_max_left _ _),?_⟩
  intro N hN he Δ hlo hhi V hV hr U hU s t hs hst ht ht5 hc
  have hu := (hupper N ((le_max_left _ _).trans hN) he Δ hlo hhi V hV hr
    s t hs hst (by linarith)).2 U hU
  have hl := hlower N ((le_max_right _ _).trans hN) he Δ hlo hhi V hV hr
    U hU s t hs hst ht ht5 hc
  nlinarith only [hu,hl]

end

end InsertedO2

end
