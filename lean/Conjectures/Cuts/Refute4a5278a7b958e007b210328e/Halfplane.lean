import Conjectures.Cuts.Refute4a5278a7b958e007b210328e.Basic

open Filter Topology MeasureTheory Set Real Metric MeromorphicOn
open Complex (I)
noncomputable section
namespace Shift18.Half

/-- The weight is unnormalised, with integral π. -/
def wt (t : ℝ) : ℝ := (7 / 4) / ((7 / 4)^2 + t^2)

theorem wt_pos (t : ℝ) : 0 < wt t := by unfold wt; positivity

private def ang (t : ℝ) := π - 2 * Real.arctan (t / (7 / 4))

private lemma ang_inj : InjOn ang univ := by
  intro t _ u _ he
  have he' : Real.arctan (t / (7 / 4)) = Real.arctan (u / (7 / 4)) := by
    unfold ang at he
    linarith
  apply_fun Real.tan at he'
  rw [Real.tan_arctan, Real.tan_arctan] at he'
  linarith

private lemma ang_range : ang '' univ = Ioo 0 (2 * π) := by
  ext t
  constructor
  · rintro ⟨u, _, rfl⟩
    constructor <;> unfold ang
    · linarith [Real.arctan_lt_pi_div_two (u / (7 / 4))]
    · linarith [Real.neg_pi_div_two_lt_arctan (u / (7 / 4))]
  · rintro ⟨h₀, h₁⟩
    refine ⟨(7 / 4) * Real.tan ((π - t) / 2), mem_univ _, ?_⟩
    unfold ang
    rw [mul_div_cancel_left₀ _ (by norm_num : (7 / 4 : ℝ) ≠ 0),
      Real.arctan_tan (by linarith) (by linarith)]
    ring

private lemma ang_deriv (t : ℝ) (_ : t ∈ (univ : Set ℝ)) :
    HasDerivWithinAt ang (-2 * wt t) univ t := by
  apply HasDerivAt.hasDerivWithinAt
  have h₀ : HasDerivAt (fun t : ℝ => t / (7 / 4)) (1 / (7 /4)) t :=
    (hasDerivAt_id' t).div_const (7 / 4)
  have h := (h₀.arctan.const_mul (2:ℝ)).const_sub π
  have ht : -2 * wt t = -(2 * ((1 / (1+(t / (7/4))^2)) * (1 / (7/4)))) := by
    unfold wt
    field_simp
  rw [ht]
  exact h

theorem weight_integrable : Integrable wt := by
  have h := (integrableOn_image_iff_integrableOn_abs_deriv_smul
    (f' := fun t => -2 * wt t) MeasurableSet.univ ang_deriv ang_inj (fun _ => (1:ℝ))).mp
  rw [ang_range] at h
  have h' := h (integrableOn_const (measure_Ioo_lt_top.ne))
  simp only [integrableOn_univ, smul_eq_mul, abs_mul, abs_neg, abs_of_pos (wt_pos _),
    abs_of_pos (by norm_num : (0:ℝ) < 2), mul_one] at h'
  simpa [Function.comp_def] using h'.const_mul (1/2 : ℝ)

theorem weight_int : (∫ t : ℝ, wt t) = π := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f' := fun t => -2 * wt t) MeasurableSet.univ ang_deriv ang_inj (fun _ => (1:ℝ))
  rw [ang_range, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le two_pi_pos.le, intervalIntegral.integral_const,
    setIntegral_univ] at h
  simp only [smul_eq_mul, abs_mul, abs_neg, abs_of_pos (wt_pos _),
    abs_of_pos (by norm_num : (0:ℝ) < 2), mul_one, integral_const_mul] at h
  linarith

private def cayley (z : ℂ) := -(7 / 4 : ℂ) * I * (1+z) / (1-z)

private lemma circle_pt (t : ℝ) :
    circleMap 0 1 (ang t) = -((7/4:ℂ) - I*t)/((7/4:ℂ)+I*t) := by
  let u := t / (7/4)
  have hu : 0 < 1 + u^2 := by positivity
  have ha : (ang t : ℂ) * I = (π : ℂ) * I - ((2 * Real.arctan u : ℝ):ℂ) * I := by
    simp only [ang, u, Complex.ofReal_sub]
    ring
  have hb : (7/4:ℂ) + I*t ≠ 0 := by
    intro h
    apply_fun Complex.re at h
    norm_num [Complex.mul_re] at h
  rw [circleMap_zero, ha, Complex.ofReal_one, one_mul, sub_eq_add_neg,
    Complex.exp_add, Complex.exp_pi_mul_I, ← neg_mul, Complex.exp_mul_I,
    ← Complex.ofReal_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, Real.cos_two_mul, Real.sin_two_mul,
    Real.cos_arctan, Real.sin_arctan]
  rw [eq_div_iff hb]
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im] <;>
    norm_num [Complex.div_re, Complex.div_im] <;>
    field_simp <;> ring_nf <;>
    rw [Real.sq_sqrt hu.le] <;> unfold u <;> ring

private lemma not_pole (t : ℝ) : (1:ℂ) - circleMap 0 1 (ang t) ≠ 0 := by
  rw [sub_ne_zero, circle_pt]
  intro h
  have hb : (7/4:ℂ) + I*t ≠ 0 := by
    intro e
    apply_fun Complex.re at e
    norm_num [Complex.mul_re] at e
  rw [eq_div_iff hb] at h
  apply_fun Complex.re at h
  norm_num [Complex.mul_re] at h

private lemma cayley_pt (t : ℝ) : cayley (circleMap 0 1 (ang t)) = t := by
  unfold cayley
  rw [div_eq_iff (not_pole t), circle_pt]
  have hb : (7/4:ℂ) + I*t ≠ 0 := by
    intro h
    apply_fun Complex.re at h
    norm_num [Complex.mul_re] at h
  apply mul_right_cancel₀ hb
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ hb, mul_assoc (t : ℂ), sub_mul, div_mul_cancel₀ _ hb]
  linear_combination -7/2 * (t:ℂ) * Complex.I_sq

private lemma cayley_im {z : ℂ} (hz : ‖z‖ < 1) : (cayley z).im ≤ 0 := by
  have hn : 1 - z ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hz)
  have ha : z.re * z.re + z.im * z.im ≤ 1 := by
    change Complex.normSq z ≤ 1
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  unfold cayley
  rw [Complex.div_im, ← sub_div]
  apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_pos.mpr hn).le
  norm_num [Complex.mul_re, Complex.mul_im]
  nlinarith

private lemma jensen_rad {f : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : AnalyticOnNhd ℂ f (closedBall 0 |r|)) (hn : f 0 ≠ 0) :
    Real.log ‖f 0‖ ≤ circleAverage (fun z => Real.log (max 1 ‖f z‖)) 0 r := by
  refine le_trans ?_ (Real.circleAverage_mono (f₁ := fun z => Real.log ‖f z‖)
    (ha.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
    (ContinuousOn.circleIntegrable' ?_) ?_)
  · rw [ha.circleAverage_log_norm hn, le_add_iff_nonneg_left]
    refine finsum_nonneg (fun u => ?_)
    by_cases hu : u ∈ closedBall (0:ℂ) |r|
    · refine mul_nonneg (mod_cast ha.divisor_nonneg u) ?_
      rw [mem_closedBall, dist_eq_norm', abs_of_pos hr] at hu
      by_cases hz : ‖(0:ℂ) - u‖ = 0
      · rw [hz]; simp
      apply Real.log_nonneg
      rwa [← div_eq_mul_inv, one_le_div (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))]
    · simp [hu]
  · apply ContinuousOn.log
    · have hh := (ha.continuousOn.mono sphere_subset_closedBall).norm
      fun_prop
    · exact fun z _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  · intro z _
    rcases eq_zero_or_norm_pos (f z) with h | h
    · simp [h]
    · exact Real.log_le_log h (le_max_right _ _)

private lemma boundary_change (f : ℂ → ℝ) (r : ℝ) :
    circleAverage f 0 r = π⁻¹ * ∫ t : ℝ, wt t * f (↑r * circleMap 0 1 (ang t)) := by
  have h := integral_image_eq_integral_abs_deriv_smul
    (f' := fun t => -2 * wt t) MeasurableSet.univ ang_deriv ang_inj
      (fun x => f (circleMap 0 r x))
  rw [ang_range, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le two_pi_pos.le, setIntegral_univ] at h
  simp only [abs_mul, abs_neg, abs_of_pos (wt_pos _),
    abs_of_pos (by norm_num : (0:ℝ) < 2), smul_eq_mul, mul_assoc, integral_const_mul] at h
  rw [Real.circleAverage_def, smul_eq_mul, h]
  simp only [circleMap_zero, Complex.ofReal_one, one_mul]
  field_simp
  simp [mul_comm]

theorem wt_continuous : Continuous wt := by
  unfold wt
  fun_prop (disch := intro t; positivity)

private theorem cayley_cont {f : ℝ → ℂ} (hf : Continuous f)
    (hn : ∀ t, 1 - f t ≠ 0) : Continuous (fun t => cayley (f t)) := by
  unfold cayley
  exact (continuous_const.mul (continuous_const.add hf)).div (continuous_const.sub hf) hn

set_option maxHeartbeats 650000 in
private lemma half_jensen {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hn : f (-(7/4)*I) ≠ 0) {D : ℝ} (hD : 1 ≤ D)
    (hfD : ∀ z : ℂ, z.im ≤ 0 → ‖f z‖ ≤ D) :
    π * Real.log ‖f (-(7/4)*I)‖ ≤
      ∫ t : ℝ, wt t * Real.log (max 1 ‖f t‖) := by
  let Z (r t : ℝ) := (r:ℂ) * circleMap 0 1 (ang t)
  let U (r t : ℝ) := wt t * Real.log (max 1 ‖f (cayley (Z r t))‖)
  have hgood : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 :=
    (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      self_mem_nhdsWithin
  have hnZ : ∀ {r : ℝ}, 0 < r → r < 1 → ∀ t, ‖Z r t‖ < 1 := by
    intro r hr h t
    simpa [Z, norm_mul, norm_circleMap_zero, abs_of_pos hr]
  have hU : ∀ᶠ r : ℝ in 𝓝[<] 1, Continuous (U r) := by
    filter_upwards [hgood] with r hr
    have hzt (t : ℝ) : 1 - Z r t ≠ 0 := sub_ne_zero.mpr (by
      intro ht
      have h := hnZ hr.1 hr.2 t
      rw [← ht, norm_one] at h
      exact lt_irrefl _ h)
    have hcont : Continuous (Z r) := continuous_const.mul ((continuous_circleMap _ _).comp
      (show Continuous ang from by unfold ang; fun_prop))
    have hcy := cayley_cont hcont hzt
    have hd : Continuous (fun t => f (cayley (Z r t))) := hf.continuous.comp hcy
    unfold U
    refine wt_continuous.mul (Continuous.log ?_ (fun t => ne_of_gt
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _))))
    exact continuous_const.sup hd.norm
  have hlim : Tendsto (fun r => ∫ t, U r t) (𝓝[<] 1)
      (𝓝 (∫ t : ℝ, wt t * Real.log (max 1 ‖f t‖))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => wt t * Real.log D)
    · exact hU.mono (fun r h => h.aestronglyMeasurable)
    · filter_upwards [hgood] with r hr
      filter_upwards with t
      unfold U
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (wt_pos _).le
        (Real.log_nonneg (le_max_left _ _)))]
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
          (max_le hD (hfD _ (cayley_im (hnZ hr.1 hr.2 _))))) (wt_pos _).le
    · exact weight_integrable.mul_const _
    · filter_upwards with t
      have hz : ContinuousAt (fun r => Z r t) (1:ℝ) := by unfold Z; fun_prop
      have hw : (1:ℂ) - Z 1 t ≠ 0 := by simpa [Z] using not_pole t
      have hc : ContinuousAt (fun r => cayley (Z r t)) (1:ℝ) :=
        (continuousAt_const.mul (continuousAt_const.add hz)).div (continuousAt_const.sub hz) hw
      have hu : ContinuousAt (fun r => U r t) (1:ℝ) := by
        apply continuousAt_const.mul
        apply ContinuousAt.log
        · have hd : ContinuousAt (fun r => f (cayley (Z r t))) (1:ℝ) := hf.continuous.continuousAt.comp hc
          exact continuousAt_const.sup hd.norm
        · exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      simpa [ContinuousWithinAt, U, Z, cayley_pt] using hu.continuousWithinAt (s := Iio (1:ℝ))
  refine ge_of_tendsto hlim ?_
  filter_upwards [hgood] with r hr
  have hcy : AnalyticOnNhd ℂ (f ∘ cayley) (closedBall 0 |r|) := by
    intro z hz
    have hne : (1:ℂ)-z ≠ 0 := by
      apply sub_ne_zero.mpr
      rintro rfl
      simp [abs_of_pos hr.1, hr.2.not_ge] at hz
    have hcy : AnalyticAt ℂ cayley z := (analyticAt_const.mul
      (analyticAt_const.add analyticAt_id)).div (analyticAt_const.sub analyticAt_id) hne
    exact (hf.analyticAt _).comp hcy
  have h0 : cayley 0 = -(7/4)*I := by simp [cayley]
  have hj := jensen_rad hr.1 hcy (by simpa [Function.comp, h0] using hn)
  rw [boundary_change, Function.comp_apply, h0, ← div_eq_inv_mul, le_div_iff₀ pi_pos,
    mul_comm] at hj
  exact hj

private lemma norm_sum (K : ℕ) (z : ℂ) (hz : z.im ≤ 1/100) : ‖F K z‖ ≤ (K:ℝ) := by
  unfold F
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 K, (1:ℝ) := by
      refine Finset.sum_le_sum (fun n hn => ?_)
      have h : (1:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      apply Real.rpow_le_one_of_one_le_of_nonpos h
      norm_num
      linarith
    _ = _ := by simp

private theorem norm_tail (K : ℕ) (z : ℂ) (hz : z.im ≤ -(3/2)) :
    ‖∑ n ∈ Finset.Icc 3 K, (n:ℂ)^(-1/2-I*z)‖ ≤ 1/2 := by
  refine (norm_sum_le _ _).trans ?_
  by_cases hK : 3 ≤ K
  · calc
      _ ≤ ∑ n ∈ Finset.Icc 3 K,
          (-1 / ((n+1:ℕ)-1:ℝ) - -1 / ((n:ℝ)-1)) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have h : (3:ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
        refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (n:ℝ))
          (y := (-1/2-I*z).re) (z := -(2:ℝ)) (by norm_num; linarith)).trans ?_
        rw [Real.rpow_neg (by linarith)]
        norm_num
        have hn₁ : 0 < (n:ℝ) - 1 := by linarith
        have hn₂ : 0 < (n:ℝ) := by linarith
        field_simp
        linarith
      _ ≤ 1/2 := by
        rw [Finset.sum_Icc_sub hK (fun i : ℕ => -1 / ((i:ℝ)-1))]
        norm_num
        have hK' : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
        linarith [show -1 / (K:ℝ) ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) hK'.le]
  · simp [Finset.Icc_eq_empty_of_lt (show K < 3 by omega)]

theorem F_center {K : ℕ} (hK : 1 ≤ K) (z : ℂ) (hz : z.im ≤ -(3/2)) : 1/4 ≤ ‖F K z‖ := by
  by_cases hk : 2 ≤ K
  · have h2 : ‖(2:ℂ)^(-1/2-I*z)‖ ≤ 1 / 4 := by
      rw [← Complex.ofReal_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num)]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (y := (-1/2-I*z).re) (z := -(2:ℝ)) (by norm_num; linarith)).trans ?_
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    let u := ∑ n ∈ Finset.Icc 3 K, (n:ℂ)^(-1/2-I*z)
    have e : F K z = 1 + ((2:ℂ)^(-1/2-I*z) + u) := by
      unfold F
      rw [← Finset.insert_Icc_add_one_left_eq_Icc hK,
        Finset.sum_insert (by simp), show (1:ℕ) + 1 = 2 by rfl, ← Finset.insert_Icc_add_one_left_eq_Icc hk,
        Finset.sum_insert (by simp)]
      norm_num [u]
    rw [e]
    have h := norm_sub_le (1 + ((2:ℂ)^(-1/2-I*z) + u)) ((2:ℂ)^(-1/2-I*z) + u)
    rw [add_sub_cancel_right, norm_one] at h
    have hu : ‖u‖ ≤ 1/2 := norm_tail _ _ hz
    linarith [norm_add_le ((2:ℂ)^(-1/2-I*z)) u]
  · have hk' : K = 1 := by omega
    norm_num [hk',F]

def amp (K : ℕ) (y v t : ℝ) : ℝ := ‖F K ((y+t:ℝ)+I*(v:ℂ))‖

theorem amp_cont (K : ℕ) (y v : ℝ) : Continuous (amp K y v) := by
  unfold amp
  apply Continuous.norm
  exact (F_cont K).comp (show Continuous (fun t : ℝ => ((y+t:ℝ):ℂ)+I*(v:ℂ)) by fun_prop)

theorem amp_bound (K : ℕ) (y v t : ℝ) (hv : |v| ≤ 1/100) :
    amp K y v t ≤ K := by
  apply norm_sum
  simpa using (abs_le.mp hv).2

private theorem diff_F (K : ℕ) : Differentiable ℂ (F K) := by
  unfold F
  apply Differentiable.fun_sum
  intro i hi
  exact Differentiable.const_cpow (by fun_prop)
    (Or.inl <| Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1))

theorem scale_jensen (K : ℕ) (y v r : ℝ) (hK : 1 ≤ K) (hv : |v| ≤ 1/100)
    (hr : 0 < r) (hr' : r ≤ 1) :
    π * (Real.log (1 / 4) - Real.log r) ≤
      ∫ t : ℝ, wt t * Real.log (max 1 (amp K y v t / r)) := by
  let f (z : ℂ) := F K ((y : ℂ) + z + I*v) / (r:ℂ)
  have hf : Differentiable ℂ f := ((diff_F K).comp (show Differentiable ℂ
    (fun z => (y:ℂ) + z + I*v) from by fun_prop)).div_const _
  have he (z : ℂ) : ‖f z‖ = ‖F K ((y : ℂ) + z + I*v)‖ / r := by
    rw [show f z = _ from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr]
  have hc : 1/4 ≤ ‖F K ((y:ℂ) + (-(7/4)*I) + I*v)‖ := by
    apply F_center hK
    norm_num
    linarith [(abs_le.mp hv).2]
  have hn : f (-(7/4)*I) ≠ 0 := by
    rw [← norm_ne_zero_iff, he]
    exact ne_of_gt (div_pos (by linarith) hr)
  have hd : 1 ≤ (K:ℝ) / r := by
    apply (one_le_div hr).mpr
    exact hr'.trans (by exact_mod_cast hK)
  have hB : ∀ z : ℂ, z.im ≤ 0 → ‖f z‖ ≤ (K:ℝ)/r := by
    intro z hz
    rw [he]
    apply div_le_div_of_nonneg_right _ hr.le
    apply norm_sum
    norm_num
    linarith [(abs_le.mp hv).2]
  have hj := half_jensen hf hn hd hB
  simp only [he] at hj
  rw [← Real.log_div (by norm_num) hr.ne']
  simp only [amp, Complex.ofReal_add]
  exact le_trans (mul_le_mul_of_nonneg_left
    (Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hc hr.le)) pi_pos.le) hj

end Shift18.Half
