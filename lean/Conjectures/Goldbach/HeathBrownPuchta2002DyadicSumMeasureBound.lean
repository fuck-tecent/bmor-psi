import Mathlib

open Finset MeasureTheory

noncomputable section

private def phase (t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

private theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem phase_half : phase (1/2) = -1 := by
  unfold phase
  rw [show (2 * Real.pi * (1/2) : ℝ) = Real.pi by ring]
  exact Complex.exp_pi_mul_I

private theorem phase_periodic (t : ℝ) : phase (t+1) = phase t := by
  rw [phase_add, show phase 1 = 1 by
    unfold phase
    push_cast
    simp, mul_one]

private def dyadic : ℕ → ℝ → ℂ
  | 0, _ => 0
  | n+1, t => phase t + dyadic n (2*t)

private theorem dyadic_periodic (n : ℕ) : Function.Periodic (dyadic n) 1 := by
  induction n with
  | zero => intro t; rfl
  | succ n ih =>
    intro t
    rw [dyadic, dyadic, phase_periodic, show 2*(t+1) = 2*t+1+1 by ring, ih, ih]

private theorem dyadic_continuous (n : ℕ) : Continuous (dyadic n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (show Continuous phase by unfold phase; fun_prop).add
      (ih.comp (continuous_const.mul continuous_id))

private theorem dyadic_eq_sum (n : ℕ) (t : ℝ) :
    dyadic n t = ∑ i ∈ range n, phase ((2 : ℝ)^i*t) := by
  induction n generalizing t with
  | zero => simp [dyadic]
  | succ n ih =>
    rw [dyadic, ih, sum_range_succ']
    simp only [pow_zero, one_mul, add_comm (phase t)]
    congr 1
    apply sum_congr rfl
    intro i hi
    rw [pow_succ]
    ring_nf

private theorem double_integral (f : ℝ → ℝ) (hf : Continuous f)
    (hp : Function.Periodic f 1) :
    (∫ t in (0:ℝ)..1, f (2*t)) = ∫ t in (0:ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0)]
  simp only [mul_zero, mul_one, smul_eq_mul]
  have h := intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (μ := volume) 0 1) (hf.intervalIntegrable (μ := volume) 1 2)
  rw [← h]
  have hper := hp.intervalIntegral_add_eq 1 0
  norm_num at hper
  rw [hper]
  ring

private theorem half_shift_integral (f : ℝ → ℝ) (hp : Function.Periodic f 1) :
    (∫ t in (0:ℝ)..1, f (t+1/2)) = ∫ t in (0:ℝ)..1, f t := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (1:ℝ) (1/2)]
  simpa only [zero_add] using hp.intervalIntegral_add_eq (1/2) 0

private def moment (n : ℕ) (w : ℂ) (s t : ℝ) : ℝ := Real.exp (s * (w * dyadic n t).re)

private theorem moment_cont (n : ℕ) (w : ℂ) (s : ℝ) : Continuous (moment n w s) :=
  Real.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_re.comp (continuous_const.mul (dyadic_continuous n))))

private theorem moment_periodic (n : ℕ) (w : ℂ) (s : ℝ) : Function.Periodic (moment n w s) 1 :=
  fun t => by unfold moment; rw [dyadic_periodic n t]

private theorem moment_bound (n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) (s : ℝ) :
    (∫ t in (0:ℝ)..1, moment n w s t) ≤ Real.exp ((n : ℝ)*s^2/2) := by
  induction n with
  | zero => simp [moment,dyadic]
  | succ n ih =>
    let f := moment (n+1) w s
    let g := moment n w s
    have hf := moment_cont (n+1) w s
    have hg := moment_cont n w s
    have he (t : ℝ) : (f t + f (t+1/2))/2 =
        g (2*t) * Real.cosh (s*(w*phase t).re) := by
      unfold f g moment
      rw [dyadic, dyadic, show 2*(t+1/2) = 2*t+1 by ring,
        dyadic_periodic n, phase_add, phase_half, mul_neg_one]
      rw [mul_add, mul_add, Complex.add_re, Complex.add_re, mul_neg,
        Complex.neg_re, mul_add, mul_add, mul_neg, Real.exp_add, Real.exp_add, Real.cosh_eq]
      ring
    have hpt (t : ℝ) : (f t + f (t+1/2))/2 ≤ Real.exp (s^2/2)*g (2*t) := by
      rw [he, mul_comm (Real.exp _)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      refine (Real.cosh_le_exp_half_sq _).trans (Real.exp_le_exp.mpr ?_)
      have hnorm : |(w*phase t).re| ≤ 1 := by
        have h := Complex.abs_re_le_norm (w*phase t)
        rw [norm_mul, show ‖phase t‖ = 1 from Complex.norm_exp_ofReal_mul_I _, mul_one] at h
        exact h.trans hw
      have hh := pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      rw [sq_abs, one_pow] at hh
      rw [mul_pow]
      nlinarith [mul_nonneg (sq_nonneg s) (sub_nonneg.mpr hh)]
    have hmean : (∫ t in (0:ℝ)..1, (f t + f (t+1/2))/2) =
        ∫ t in (0:ℝ)..1, f t := by
      have hsft : Continuous (fun t : ℝ => f (t+1/2)) := hf.comp (continuous_id.add continuous_const)
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add
        (hf.intervalIntegrable 0 1) (hsft.intervalIntegrable 0 1),
        half_shift_integral f (moment_periodic _ _ _)]
      ring
    calc
      _ = ∫ t in (0:ℝ)..1, (f t + f (t+1/2))/2 := hmean.symm
      _ ≤ ∫ t in (0:ℝ)..1, Real.exp (s^2/2)*g (2*t) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (((hf.add (hf.comp (continuous_id.add continuous_const))).div_const _).intervalIntegrable _ _)
          ((continuous_const.mul (hg.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _)
          (fun t _ => hpt t)
      _ = Real.exp (s^2/2) * (∫ t in (0:ℝ)..1, g t) := by
        rw [intervalIntegral.integral_const_mul, double_integral g hg (moment_periodic _ _ _)]
      _ ≤ Real.exp (s^2/2)*Real.exp ((n : ℝ)*s^2/2) :=
        mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; push_cast; ring

private theorem projected_tail (L : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) (s : ℝ) (hs : 0 < s) :
    (volume.restrict (Set.Icc (0:ℝ) 1)).real
      {t : ℝ | s * (L : ℝ) ≤ (w * dyadic L (2*t)).re} ≤
    Real.exp (-(L : ℝ)*s^2/2) := by
  let v := volume.restrict (Set.Icc (0:ℝ) 1)
  let f := fun t : ℝ => moment L w s (2*t)
  have hc : Continuous f := (moment_cont L w s).comp (continuous_const.mul continuous_id)
  have hi : Integrable f v := hc.integrableOn_Icc
  have hm := mul_meas_ge_le_integral_of_nonneg
    (μ := v) (f := f) (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _) hi
    (Real.exp (s * (s * (L : ℝ))))
  have he : {t : ℝ | Real.exp (s * (s * (L : ℝ))) ≤ f t} =
    {t : ℝ | s * (L : ℝ) ≤ (w * dyadic L (2*t)).re} := by
    ext t
    simp only [f, moment, Set.mem_ofPred_eq, Real.exp_le_exp,
      mul_le_mul_iff_right₀ hs]
  rw [he] at hm
  have hint : ∫ t, f t ∂v ≤ Real.exp ((L : ℝ)*s^2/2) := by
    change (∫ t in Set.Icc (0:ℝ) 1, f t) ≤ _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    exact (double_integral (moment L w s) (moment_cont _ _ _) (moment_periodic _ _ _)).le.trans
      (moment_bound L w hw s)
  rw [mul_comm] at hm
  have hh := (le_div_iff₀ (Real.exp_pos (s*(s*(L : ℝ))))).mpr (hm.trans hint)
  rwa [← Real.exp_sub, show (L : ℝ)*s^2/2-s*(s*(L : ℝ)) = -(L : ℝ)*s^2/2 by ring] at hh

private theorem four_tails (L : ℕ) (s : ℝ) (hs : 0 < s) :
    (volume.restrict (Set.Icc (0:ℝ) 1)).real
      {t : ℝ | 2*s*(L : ℝ) ≤ ‖dyadic L (2*t)‖} ≤
    4 * Real.exp (-(L : ℝ)*s^2/2) := by
  let v := volume.restrict (Set.Icc (0:ℝ) 1)
  let A := fun w : ℂ => {t : ℝ | s*(L : ℝ) ≤ (w*dyadic L (2*t)).re}
  have hsub : {t : ℝ | 2*s*(L : ℝ) ≤ ‖dyadic L (2*t)‖} ⊆
      (A 1 ∪ A (-1)) ∪ (A Complex.I ∪ A (-Complex.I)) := by
    intro t ht
    let z := dyadic L (2*t)
    simp only [A, Set.mem_union, Set.mem_ofPred_eq, one_mul, neg_mul, Complex.neg_re,
      Complex.I_mul_re]
    change 2*s*(L : ℝ) ≤ ‖z‖ at ht
    by_contra hh
    push Not at hh
    have h1 : |z.re| < s*(L : ℝ) := abs_lt.mpr ⟨by linarith [hh.1.2],hh.1.1⟩
    have h2 : |z.im| < s*(L : ℝ) := abs_lt.mpr ⟨by linarith [hh.2.1],by linarith [hh.2.2]⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  have h1 := projected_tail L 1 (by simp) s hs
  have h2 := projected_tail L (-1) (by simp) s hs
  have h3 := projected_tail L Complex.I (by simp) s hs
  have h4 := projected_tail L (-Complex.I) (by simp) s hs
  change v.real (A 1) ≤ _ at h1
  change v.real (A (-1)) ≤ _ at h2
  change v.real (A Complex.I) ≤ _ at h3
  change v.real (A (-Complex.I)) ≤ _ at h4
  have hle := measureReal_mono (μ := v) hsub
  have hu := measureReal_union_le (μ := v) (A 1 ∪ A (-1)) (A Complex.I ∪ A (-Complex.I))
  have hleft := measureReal_union_le (μ := v) (A 1) (A (-1))
  have hright := measureReal_union_le (μ := v) (A Complex.I) (A (-Complex.I))
  linarith only [hle,hu,hleft,hright,h1,h2,h3,h4]

private theorem dyadic_shift (L : ℕ) (t : ℝ) :
    dyadic L (2*t) = ∑ j ∈ Icc 1 L, phase ((2:ℝ)^j*t) := by
  rw [dyadic_eq_sum]
  have hsum : Icc 1 L = (range L).image (fun k => k+1) := by
    ext j
    simp only [mem_Icc, mem_image, mem_range]
    constructor
    · intro h
      exact ⟨j-1, by omega, by omega⟩
    · rintro ⟨k,hk,rfl⟩
      exact ⟨by omega,by omega⟩
  rw [hsum, sum_image (by intro i hi j hj h; dsimp at h; omega)]
  apply sum_congr rfl
  intro i hi
  rw [pow_succ]
  ring_nf

theorem Conjectures.Goldbach.HeathBrownPuchta2002DyadicSumMeasureBound : (letI := Classical.propDecidable;
∀ (lam : ℝ), 0 < lam → lam < 1 →
  ∃ (E C : ℝ), 0 < E ∧ 0 < C ∧
    ∀ (L : ℕ), 2 ≤ L →
      let G : ℝ → ℂ := fun α =>
        ∑ v ∈ Finset.Icc 1 L,
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (α : ℂ));
      MeasureTheory.volume.real {α : ℝ | 0 ≤ α ∧ α ≤ 1 ∧ lam * (L : ℝ) ≤ ‖G α‖} ≤
        C * ((2 : ℝ) ^ (-E * (L : ℝ)))) := by

  classical
  intro lam hlam _
  let s := lam/2
  have hs : 0 < s := by dsimp [s]; positivity
  let E := s^2/(2*Real.log 2)
  refine ⟨E,4,by dsimp [E]; positivity,by norm_num, ?_⟩
  intro L hL G
  have hG (t : ℝ) : G t = dyadic L (2*t) := by
    rw [dyadic_shift]
    apply sum_congr rfl
    intro j hj
    unfold phase
    congr 1
    push_cast
    ring
  have he : (2:ℝ)^(-E*(L : ℝ)) = Real.exp (-(L : ℝ)*s^2/2) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    dsimp [E]
    field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ) < 2) (by norm_num)]
  have hM : MeasurableSet {t : ℝ | 2*s*(L : ℝ) ≤ ‖dyadic L (2*t)‖} :=
    measurableSet_le continuous_const.measurable
      (((dyadic_continuous L).comp (continuous_const.mul continuous_id)).norm.measurable)
  have hb := four_tails L s hs
  rw [measureReal_restrict_apply hM] at hb
  rw [he]
  convert hb using 2
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Icc, hG]
  dsimp [s]
  constructor <;> rintro ⟨h1,h2,h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩
