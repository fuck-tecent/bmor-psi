import Mathlib

private lemma low4 (W : ℝ) (j : ℕ) (h : (j:ℝ) ≤ W / 200) :
    (1 / 100 : ℝ)^j ≤ Real.exp (17 * W / 2000 - W / 200) * (1 / 200 : ℝ)^j := by
  have hl : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
  have he : (j:ℝ) * Real.log 2 ≤ 17 * W / 2000 - W / 200 := by
    linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) j)]
  rw [show (1 / 100 : ℝ) = 2 * (1 / 200) by norm_num, mul_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [Real.exp_nat_mul, Real.exp_log (by norm_num : (0:ℝ) < 2)] using
    Real.exp_le_exp.mpr he

private lemma high4 (W : ℝ) (j : ℕ) (h : 2 * W / 125 ≤ (j:ℝ)) :
    (1 / 100 : ℝ)^j ≤ Real.exp (17 * W / 2000 - 2 * W / 125) * (2 / 125 : ℝ)^j := by
  have hlog : (15:ℝ) / 32 ≤ Real.log (8 / 5) := by
    have hpow := Real.log_le_log (show 0 < (2:ℝ)^21 by positivity)
      (show (2:ℝ)^21 ≤ (8 / 5 : ℝ)^31 by norm_num)
    rw [Real.log_pow, Real.log_pow] at hpow
    push_cast at hpow
    linarith only [hpow, Real.log_two_gt_d9]
  rw [← div_le_iff₀ (show 0 < (2 / 125 : ℝ)^j by positivity), ← div_pow,
    show (1 / 100 : ℝ) / (2 / 125) = (8 / 5 : ℝ)⁻¹ by norm_num,
    ← Real.log_le_iff_le_exp (by positivity), Real.log_pow, Real.log_inv]
  linarith only [h, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) j)]

private lemma arc5Tail : (by
  classical
  exact ∀ (I : Finset ℕ) (b : ℕ → ℂ) (W A : ℝ), 0 ≤ W → 0 < A →
    let J := I.filter (fun j : ℕ => W / 200 < (j : ℝ) ∧ (j : ℝ) < 2 * W / 125)
    (∑ j ∈ I, ‖b j‖ * ((1 : ℝ) / 200) ^ j) ≤ A * Real.exp (W / 200) →
    (∑ j ∈ I, ‖b j‖ * ((2 : ℝ) / 125) ^ j) ≤ A * Real.exp (2 * W / 125) →
    (∑ j ∈ I \ J, ‖b j‖ * ((1 : ℝ) / 100) ^ j) ≤ 2 * A * Real.exp (17 * W / 2000)) := by
  classical
  intro I b W A _ _ J h₁ h₂
  let T := 17 * W / 2000
  let f := fun (x y : ℝ) (j : ℕ) => Real.exp (T - x) * (‖b j‖ * y ^ j)
  have aux (x y : ℝ) (hy : 0 ≤ y)
      (h : (∑ j ∈ I, ‖b j‖ * y ^ j) ≤ A * Real.exp x) :
      ∑ j ∈ I \ J, f x y j ≤ A * Real.exp T := by
    dsimp only [f]
    rw [← Finset.mul_sum]
    calc
      _ ≤ Real.exp (T - x) * (A * Real.exp x) := by
        exact mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (by
            intros; positivity)).trans h) (Real.exp_pos _).le
      _ = _ := by rw [mul_left_comm, ← Real.exp_add, sub_add_cancel]
  have hpoint (j : ℕ) (hj : j ∈ I \ J) :
      ‖b j‖ * ((1 : ℝ) / 100) ^ j ≤ f (W / 200) (1/200) j + f (2*W/125) (2/125) j := by
    have hu := Finset.mem_sdiff.mp hj
    dsimp only [f,T]
    rw [mul_left_comm (Real.exp _) ‖b j‖, mul_left_comm (Real.exp _) ‖b j‖, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    by_cases hl : (j:ℝ) ≤ W / 200
    · exact (low4 W j hl).trans (le_add_of_nonneg_right (by positivity))
    · have hr : 2 * W / 125 ≤ (j:ℝ) :=
        le_of_not_gt fun h => hu.2 (Finset.mem_filter.mpr ⟨hu.1, not_le.mp hl, h⟩)
      exact (high4 W j hr).trans (le_add_of_nonneg_left (by positivity))
  refine (Finset.sum_le_sum hpoint).trans ?_
  rw [Finset.sum_add_distrib, two_mul A, add_mul]
  exact add_le_add (aux _ _ (by norm_num) h₁) (aux _ _ (by norm_num) h₂)

open MeasureTheory

lemma arc5Inner (f : ℝ → ℝ) (B : ℝ) (hB : 0 < B) (hf : Continuous f)
    (hn : ∀ᵐ t ∂MeasureTheory.volume, 0 < f t)
    (hi : IntervalIntegrable (fun t => Real.log (f t)) MeasureTheory.volume (-Real.pi) Real.pi)
    (hs : (∫ t in (-(1:ℝ)/4)..((1:ℝ)/4), f t) ≤ B/2) :
    (∫ t in (-(1:ℝ)/4)..((1:ℝ)/4), Real.log (f t)) ≤ (1/2) * Real.log B := by
  have hab : -(1:ℝ)/4 ≤ 1/4 := by norm_num
  have hi' : IntervalIntegrable (fun t => Real.log (f t)) volume (-(1:ℝ)/4) (1/4) := by
    apply hi.mono_set
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith [Real.pi_gt_three] : -Real.pi ≤ Real.pi)]
    exact Set.Icc_subset_Icc (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])
  have hf' : IntervalIntegrable (fun t => f t / B) volume (-(1:ℝ)/4) (1/4) :=
    (hf.intervalIntegrable _ _).div_const B
  have hle : (∫ t in (-(1:ℝ)/4)..((1:ℝ)/4), Real.log (f t) - Real.log B) ≤
      ∫ t in (-(1:ℝ)/4)..((1:ℝ)/4), f t / B - 1 := by
    apply intervalIntegral.integral_mono_ae hab (hi'.sub intervalIntegrable_const)
      (hf'.sub intervalIntegrable_const)
    filter_upwards [hn] with t ht
    rw [← Real.log_div ht.ne' hB.ne']
    exact Real.log_le_sub_one_of_pos (div_pos ht hB)
  rw [intervalIntegral.integral_sub hi' intervalIntegrable_const,
    intervalIntegral.integral_sub hf' intervalIntegrable_const,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    intervalIntegral.integral_div, smul_eq_mul, smul_eq_mul] at hle
  have hmean : (∫ t in (-(1:ℝ)/4)..((1:ℝ)/4), f t) / B ≤ 1 / 2 :=
    (div_le_iff₀ hB).2 (by linarith only [hs])
  linarith only [hmean, hle]

open MeasureTheory Filter

lemma arc5AE (f : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0:ℂ) 1)) (h0 : f 0 ≠ 0) :
    ∀ᵐ t : ℝ ∂MeasureTheory.volume, 0 < ‖f (Complex.exp ((t:ℂ)*Complex.I))‖ := by
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_closedBall (0 : ℂ) 1).isPreconnected with he | he
  · exact (h0 (he (Metric.mem_closedBall_self zero_le_one))).elim
  have hm := circleMap_preimage_codiscrete (c := 0) (R := 1) one_ne_zero
  rw [abs_one] at hm
  have hc : ∀ᶠ t : ℝ in codiscrete ℝ, f (circleMap 0 1 t) ≠ 0 :=
    he.filter_mono (hm.trans (codiscreteWithin_mono Metric.sphere_subset_closedBall))
  have ha := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ)) MeasurableSet.univ
  rw [Measure.restrict_univ] at ha
  filter_upwards [hc.filter_mono ha] with t ht
  exact norm_pos_iff.mpr (by simpa only [circleMap_zero, Complex.ofReal_one, one_mul] using ht)

open MeasureTheory

lemma arc5Bound (L : ℝ → ℝ) (W A : ℝ) (hw : 0 ≤ W) (ha : 0 < A)
    (hi : IntervalIntegrable L MeasureTheory.volume (-Real.pi) Real.pi)
    (h : ∀ᵐ t ∂MeasureTheory.volume, L t ≤ Real.log A + W * (Real.cos t / 100 + 1 / 20000))
    (hs : (∫ t in (-(1:ℝ)/4)..((1:ℝ)/4), L t) ≤ (1/2) * (Real.log (3*A) + 7*W/800)) :
    (∫ t in -Real.pi..Real.pi, L t) ≤ (2*Real.pi)*(Real.log (3*A) - W/50000) := by
  let G := fun t : ℝ => (Real.log (3*A) + W / 20000) + (W / 100) * Real.cos t
  have hg (a b : ℝ) : IntervalIntegrable G volume a b :=
    (show Continuous G by unfold G; fun_prop).intervalIntegrable _ _
  have hab : -(1:ℝ)/4 ≤ 1/4 := by norm_num
  have hleft : -Real.pi ≤ -(1:ℝ)/4 := by linarith [Real.pi_gt_three]
  have hright : (1:ℝ)/4 ≤ Real.pi := by linarith [Real.pi_gt_three]
  have hsub : Set.uIcc (-(1:ℝ)/4) (1/4) ⊆ Set.uIcc (-Real.pi) Real.pi := by
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc hleft hright
  have hdef : 0 ≤ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] fun t => G t - L t := by
    apply ae_restrict_of_ae
    filter_upwards [h] with t ht
    change 0 ≤ G t - L t
    unfold G
    linarith [Real.log_le_log ha (show A ≤ 3*A by linarith)]
  have hdiff := intervalIntegral.integral_mono_interval hleft hab hright hdef
    ((hg _ _).sub hi)
  rw [intervalIntegral.integral_sub (hg _ _) (hi.mono_set hsub),
      intervalIntegral.integral_sub (hg _ _) hi] at hdiff
  have hfull : (∫ t in -Real.pi..Real.pi, G t) =
      (2*Real.pi)*(Real.log (3*A) + W / 20000) := by
    unfold G
    have hint : IntervalIntegrable (fun t => W / 100 * Real.cos t) volume (-Real.pi) Real.pi :=
      (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const hint,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
      integral_cos, Real.sin_neg, Real.sin_pi]
    ring
  let c := (Real.log (3*A) + W / 20000) + W / 100 * (31 / 32)
  have hmid : (∫ _t in (-(1:ℝ)/4)..((1:ℝ)/4), c) ≤
      (∫ t in (-(1:ℝ)/4)..((1:ℝ)/4), G t) := by
    apply intervalIntegral.integral_mono_on hab intervalIntegrable_const (hg _ _)
    rintro t ⟨hl, hr⟩
    have hc : 31 / 32 ≤ Real.cos t := by
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := t),
        mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr)]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ W / 100)) _
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmid
  unfold c at hmid
  linarith only [hmid, hdiff, hfull, hs, hw, mul_le_mul_of_nonneg_right Real.pi_lt_d2.le hw]

private lemma arc5Periodic (f : ℂ → ℂ) :
    Function.Periodic (fun t => Real.log ‖f (circleMap 0 1 t)‖) (2 * Real.pi) := by
  intro t
  exact congrArg (fun z => Real.log ‖f z‖) (periodic_circleMap 0 1 t)

lemma arc5Int (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (_h0 : f 0 ≠ 0) :
    IntervalIntegrable (fun t : ℝ => Real.log ‖f (Complex.exp ((t : ℂ) * Complex.I))‖)
      MeasureTheory.volume (-Real.pi) Real.pi := by
  have hf' : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) |(1 : ℝ)|) := by simpa using hf
  have hi : CircleIntegrable (fun z => Real.log ‖f z‖) 0 1 :=
    (hf'.mono Metric.sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hi' : IntervalIntegrable (fun t => Real.log ‖f (circleMap 0 1 t)‖)
      MeasureTheory.volume 0 (0 + 2 * Real.pi) := by
    rw [zero_add]
    exact hi
  simpa only [circleMap_zero, Complex.ofReal_one, one_mul] using
    (arc5Periodic f).intervalIntegrable (by positivity) hi' (-Real.pi) Real.pi

lemma arc5Jensen (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) 1))
    (h0 : f 0 ≠ 0) :
    (2 * Real.pi) * Real.log ‖f 0‖ ≤
      ∫ t in -Real.pi..Real.pi, Real.log ‖f (Complex.exp ((t : ℂ) * Complex.I))‖ := by
  have hf' : AnalyticOnNhd ℂ f (Metric.closedBall (0 : ℂ) |(1 : ℝ)|) := by simpa using hf
  have h : Real.log ‖f 0‖ ≤ Real.circleAverage (fun z => Real.log ‖f z‖) 0 1 := by
    rw [hf'.circleAverage_log_norm h0]
    apply le_add_of_nonneg_left
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ Metric.closedBall (0 : ℂ) |(1 : ℝ)|
    · refine mul_nonneg
        (Int.cast_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf' u)) ?_
      rw [one_mul, Real.log_inv]
      apply neg_nonneg.mpr
      apply Real.log_nonpos (norm_nonneg _)
      simpa [Metric.mem_closedBall, dist_eq_norm'] using hu
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu, Int.cast_zero, zero_mul]
  rw [Real.circleAverage_def, smul_eq_mul] at h
  have hi := (le_inv_mul_iff₀ (by positivity : 0 < 2 * Real.pi)).mp h
  have hp := (arc5Periodic f).intervalIntegral_add_eq 0 (-Real.pi)
  rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at hp
  simpa only [circleMap_zero, Complex.ofReal_one, one_mul] using hi.trans_eq hp

theorem Conjectures.Erdos.SmoothTriplesShortArcPolynomialExtraction : (by
  classical
  exact ∀ (I : Finset ℕ) (b : ℕ → ℂ) (W A : ℝ), 0 ≤ W → 0 < A →
    let J := I.filter (fun j : ℕ => W / 200 < (j : ℝ) ∧ (j : ℝ) < 2 * W / 125)
    (∑ j ∈ I, ‖b j‖ * ((1 : ℝ) / 200) ^ j) ≤ A * Real.exp (W / 200) →
    (∑ j ∈ I, ‖b j‖ * ((2 : ℝ) / 125) ^ j) ≤ A * Real.exp (2 * W / 125) →
    let z := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) / 100
    let F := fun (K : Finset ℕ) (t : ℝ) => ∑ j ∈ K, b j * (z t) ^ j
    (∀ t : ℝ, ‖F I t‖ ≤ A * Real.exp (W * (Real.cos t / 100 + 1 / 20000))) →
    2 * (∫ t in (-(1 : ℝ) / 4)..((1 : ℝ) / 4), ‖F J t‖) ≤ A * Real.exp (7 * W / 800) →
    ‖∑ j ∈ I, if j = 0 then b j else 0‖ ≤ 3 * A * Real.exp (-W / 50000)) := by
  classical
  intro I b W A hw ha J h₁ h₂ z F hF hs
  have cont (K : Finset ℕ) : Continuous (fun t => ‖F K t‖) := by
    unfold F z
    fun_prop
  have sub : J ⊆ I := Finset.filter_subset _ _
  have he (t : ℝ) : ‖F I t‖ ≤ ‖F J t‖ + 2 * A * Real.exp (7 * W / 800) := by
    have hf : F I t = F J t + F (I \ J) t := by
      rw [add_comm]; exact (Finset.sum_sdiff sub).symm
    rw [hf]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (norm_sum_le _ _).trans ?_
    have hz : ‖z t‖ = (1:ℝ)/100 := by
      dsimp only [z]
      rw [norm_div, Complex.norm_exp_ofReal_mul_I]
      norm_num
    simp only [norm_mul, norm_pow, hz]
    exact (arc5Tail I b W A hw ha h₁ h₂).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))
  let B := 3*A * Real.exp (7*W/800)
  have hB : 0 < B := by unfold B; positivity
  have hint : (∫ t in (-(1:ℝ)/4)..((1:ℝ)/4), ‖F I t‖) ≤ B/2 := by
    refine (intervalIntegral.integral_mono_on (by norm_num : -(1:ℝ)/4 ≤ 1/4)
      ((cont I).intervalIntegrable _ _)
      (((cont J).add continuous_const).intervalIntegrable _ _)
      (fun t _ => he t)).trans ?_
    simp only [Pi.add_apply]
    rw [intervalIntegral.integral_add ((cont J).intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold B
    linarith
  let f := fun x : ℂ => ∑ j ∈ I, b j * (x / 100)^j
  have hf : AnalyticOnNhd ℂ f (Metric.closedBall (0:ℂ) 1) := by
    apply Finset.analyticOnNhd_fun_sum
    intro j _ x _
    exact analyticAt_const.mul (analyticAt_id.div_const.pow j)
  have hzero : f 0 = ∑ j ∈ I, if j = 0 then b j else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = 0
    · simp [hj]
    · simp [hj, zero_pow hj]
  rw [← hzero]
  by_cases h0 : f 0 = 0
  · rw [h0, norm_zero]; positivity
  have hn : ∀ᵐ t ∂MeasureTheory.volume, 0 < ‖F I t‖ := arc5AE f hf h0
  have hi : IntervalIntegrable (fun t => Real.log ‖F I t‖) MeasureTheory.volume
      (-Real.pi) Real.pi := arc5Int f hf h0
  have hinner := arc5Inner _ B hB (cont I) hn hi hint
  dsimp only [B] at hinner
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp] at hinner
  have hout : ∀ᵐ t ∂MeasureTheory.volume,
      Real.log ‖F I t‖ ≤ Real.log A + W * (Real.cos t / 100 + 1 / 20000) := by
    filter_upwards [hn] with t ht
    have le := Real.log_le_log ht (hF t)
    rwa [Real.log_mul ha.ne' (by positivity), Real.log_exp] at le
  have hfull := arc5Bound _ W A hw ha hi hout hinner
  have hlog := le_of_mul_le_mul_left ((arc5Jensen f hf h0).trans hfull)
    (show 0 < 2 * Real.pi by positivity)
  rw [← Real.log_le_log_iff (norm_pos_iff.mpr h0) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_exp]
  linarith
