import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.Defs

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators FourierTransform


-- Part 1: Zeta bounds, nonvanishing right of 1/2, and analytic logarithm on balls

lemma lm_re_mul_I_ofReal (a b : ℝ) : ((a : ℂ) * Complex.I * (b : ℂ)).re = 0 := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

lemma lm_re_add_mul_I_mul_ofReal (a b c : ℝ) :
    (((a : ℂ) + (b : ℂ) * Complex.I) * (c : ℂ)).re = a * c := by
  simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma lm_conj_mul_I_ofReal (a b : ℝ) :
    starRingEnd ℂ ((a : ℂ) * Complex.I * (b : ℂ)) = -((a : ℂ) * Complex.I * (b : ℂ)) := by
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  ring

lemma lm_zeta_ne_zero_of_half_lt_re {s : ℂ} (hre : (1 : ℝ) / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro hzero
  have hnot_triv : ¬ ∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have hre_neg : (-2 * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
    linarith [hre, hre_neg, (Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
  have hhalf := riemannZeta_eq_zero_re s hzero hnot_triv hs1
  linarith

lemma lm_hasSum_inv_mul_succ_shift :
    HasSum (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ))) (1 / 2) := by
  have hterm : ∀ k : ℕ,
      (1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) = 1 / (k + 2 : ℝ) - 1 / (k + 3 : ℝ) := by
    intro k
    have h1 : (k + 2 : ℝ) ≠ 0 := by positivity
    have h2 : (k + 3 : ℝ) ≠ 0 := by positivity
    field_simp [h1, h2]
    ring
  simp_rw [hterm]
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hpart : ∀ n : ℕ,
        (∑ k ∈ Finset.range n, ((1 : ℝ) / (k + 2 : ℝ) - 1 / (k + 3 : ℝ))) =
          1 / 2 - 1 / (n + 2 : ℝ) := by
      intro n
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    simp_rw [hpart]
    have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n + 2 : ℝ)) atTop (𝓝 0) := by
      have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden
    have hsub : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - 1 / (n + 2 : ℝ)) atTop (𝓝 ((1 / 2 : ℝ) - 0)) :=
      tendsto_const_nhds.sub hinv
    rwa [sub_zero] at hsub
  · intro k
    have h1 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    have h2 : (k + 2 : ℝ) ≤ (k + 3 : ℝ) := by linarith
    have : (1 : ℝ) / (k + 3 : ℝ) ≤ 1 / (k + 2 : ℝ) := one_div_le_one_div_of_le h1 h2
    linarith

lemma lm_tsum_inv_sq_shift_le :
    (∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℝ) ^ 2)) ≤ 3 / 4 := by
  have hsum_sq : Summable (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℝ) ^ 2)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 2)
    refine h.congr fun k => ?_
    simp [Function.comp, one_div]
  have hpeel : (∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℝ) ^ 2)) =
      1 / 4 + ∑' k : ℕ, (1 : ℝ) / ((k + 3 : ℝ) ^ 2) := by
    rw [hsum_sq.tsum_eq_zero_add]
    congr 1
    · norm_num
    · congr 1; ext k; push_cast; ring_nf
  rw [hpeel]
  have hsum_tail : Summable (fun k : ℕ => (1 : ℝ) / ((k + 3 : ℝ) ^ 2)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 3)
    refine h.congr fun k => ?_
    simp [Function.comp, one_div]
  have hle_tele : (∑' k : ℕ, (1 : ℝ) / ((k + 3 : ℝ) ^ 2)) ≤
      ∑' k : ℕ, (1 : ℝ) / ((k + 2 : ℝ) * (k + 3 : ℝ)) := by
    refine hsum_tail.tsum_le_tsum (fun k => ?_) lm_hasSum_inv_mul_succ_shift.summable
    have h1 : (0 : ℝ) < (k + 2 : ℝ) * (k + 3 : ℝ) := by positivity
    have h2 : (k + 2 : ℝ) * (k + 3 : ℝ) ≤ (k + 3 : ℝ) ^ 2 := by nlinarith
    exact one_div_le_one_div_of_le h1 h2
  rw [lm_hasSum_inv_mul_succ_shift.tsum_eq] at hle_tele
  linarith

lemma lm_zeta_sub_one_norm_le {s : ℂ} (hre : (2 : ℝ) ≤ s.re) :
    ‖riemannZeta s - 1‖ ≤ 3 / 4 := by
  have hs1 : 1 < s.re := by linarith
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤ 1 / ((n + 1 : ℝ) ^ 2) := by
    intro n
    have hn_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    rw [norm_div, norm_one]
    have hcpow : ‖((n : ℂ) + 1) ^ s‖ = (n + 1 : ℝ) ^ s.re := by
      have : ((n : ℂ) + 1) = ((n + 1 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    rw [hcpow]
    have hpow : ((n + 1 : ℝ) ^ (2 : ℝ)) ≤ (n + 1 : ℝ) ^ s.re :=
      Real.rpow_le_rpow_of_exponent_le hn1 hre
    rw [Real.rpow_two] at hpow
    exact one_div_le_one_div_of_le (by positivity) hpow
  have hsummable_real : Summable (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 1)
    refine h.congr fun n => ?_
    simp [Function.comp, one_div]
  have hsummable : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) :=
    Summable.of_norm_bounded hsummable_real hnorm_term
  rw [hsummable.tsum_eq_zero_add]
  have h0 : (1 : ℂ) / (((0 : ℕ) : ℂ) + 1) ^ s = 1 := by simp
  rw [h0, add_sub_cancel_left]
  have htail_summable : Summable (fun n : ℕ => (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s) :=
    hsummable.comp_injective (add_left_injective 1)
  have htail_real : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℝ) ^ 2)) := by
    have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      (add_left_injective 2)
    refine h.congr fun n => ?_
    simp [Function.comp, one_div]
  calc ‖∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖
      ≤ ∑' n : ℕ, ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ :=
        norm_tsum_le_tsum_norm htail_summable.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℝ) ^ 2) := by
        refine htail_summable.norm.tsum_le_tsum (fun n => ?_) htail_real
        have h := hnorm_term (n + 1)
        convert h using 2
        push_cast
        ring
    _ ≤ 3 / 4 := lm_tsum_inv_sq_shift_le

lemma lm_log_norm_le_of_dist_one_le {w : ℂ} (hw : ‖w - 1‖ ≤ 3 / 4) :
    ‖Complex.log w‖ ≤ 7 := by
  have hnorm_ge : (1 / 4 : ℝ) ≤ ‖w‖ := by
    have h := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, norm_sub_rev] at h
    linarith
  have hnorm_le : ‖w‖ ≤ 7 / 4 := by
    have h := norm_add_le (w - 1) 1
    rw [sub_add_cancel, norm_one] at h
    linarith
  have hnorm_pos : 0 < ‖w‖ := by linarith
  have hlog_abs : |Real.log ‖w‖| ≤ 3 := by
    rw [abs_le]
    have hlog4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
      linarith
    constructor
    · have h1 : Real.log (1 / 4 : ℝ) ≤ Real.log ‖w‖ :=
        Real.log_le_log (by norm_num) hnorm_ge
      rw [one_div, Real.log_inv] at h1
      linarith
    · have h2 : Real.log ‖w‖ ≤ Real.log 4 :=
        Real.log_le_log hnorm_pos (by linarith)
      linarith
  have harg : |Complex.arg w| ≤ 4 :=
    le_trans (Complex.abs_arg_le_pi w) (le_of_lt Real.pi_lt_four)
  have hdecomp : Complex.log w = (Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I := by
    rw [← Complex.re_add_im (Complex.log w), Complex.log_re, Complex.log_im]
  rw [hdecomp]
  calc ‖(Real.log ‖w‖ : ℂ) + (Complex.arg w : ℂ) * Complex.I‖
      ≤ ‖(Real.log ‖w‖ : ℂ)‖ + ‖(Complex.arg w : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |Real.log ‖w‖| + |Complex.arg w| := by simp [Complex.norm_real]
    _ ≤ 3 + 4 := by linarith
    _ = 7 := by norm_num

set_option maxHeartbeats 600000 in
lemma lm_ball_primitive {F : ℂ → ℂ} {c : ℂ} {R : ℝ} (_hR : 0 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball c R)) :
    ∀ z ∈ Metric.ball c R,
      HasDerivAt (fun w => ∫ u in (0 : ℝ)..1, F (c + (u : ℂ) * (w - c)) * (w - c)) (F z) z := by
  intro z₀ hz₀
  have hdist₀ : ‖z₀ - c‖ < R := by simpa [Metric.mem_ball, Complex.dist_eq] using hz₀
  set ρ : ℝ := (R - ‖z₀ - c‖) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  set rK : ℝ := ‖z₀ - c‖ + ρ
  have hrK_lt : rK < R := by dsimp [rK, ρ]; linarith
  have hK_sub : Metric.closedBall c rK ⊆ Metric.ball c R :=
    Metric.closedBall_subset_ball hrK_lt
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball c R) :=
    fun w hw => hF.analyticAt (Metric.isOpen_ball.mem_nhds hw)
  have hF'_diff : DifferentiableOn ℂ (deriv F) (Metric.ball c R) :=
    fun w hw => (hF_an w hw).deriv.differentiableAt.differentiableWithinAt
  have hK_comp : IsCompact (Metric.closedBall c rK) := isCompact_closedBall c rK
  obtain ⟨M₀, hM₀⟩ := hK_comp.exists_bound_of_continuousOn (hF.continuousOn.mono hK_sub)
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hF'_diff.continuousOn.mono hK_sub)
  have hmem_K : ∀ z ∈ Metric.ball z₀ ρ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      c + (u : ℂ) * (z - c) ∈ Metric.closedBall c rK := by
    intro z hz u hu
    rw [Metric.mem_closedBall, Complex.dist_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hz_dist : ‖z - z₀‖ < ρ := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
    have hzc : ‖z - c‖ ≤ rK := by
      have htri : ‖z - c‖ ≤ ‖z - z₀‖ + ‖z₀ - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (z - z₀) (z₀ - c)
      dsimp [rK]
      linarith
    calc u * ‖z - c‖ ≤ 1 * ‖z - c‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖z - c‖ := one_mul _
      _ ≤ rK := hzc
  have hmem_K₀ : ∀ u ∈ Set.Icc (0 : ℝ) 1, c + (u : ℂ) * (z₀ - c) ∈ Metric.closedBall c rK :=
    fun u hu => hmem_K z₀ (Metric.mem_ball_self hρ_pos) u hu
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let G : ℂ → ℝ → ℂ := fun w u => F (c + (u : ℂ) * (w - c)) * (w - c)
  let G' : ℂ → ℝ → ℂ := fun w u =>
    deriv F (c + (u : ℂ) * (w - c)) * (u : ℂ) * (w - c) + F (c + (u : ℂ) * (w - c))
  have hG_eq : ∀ w : ℂ, (∫ u in (0 : ℝ)..1, G w u) = ∫ u, G w u ∂μ := by
    intro w
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hG_meas : ∀ᶠ w in 𝓝 z₀, AEStronglyMeasurable (G w) μ := by
    filter_upwards [Metric.ball_mem_nhds z₀ hρ_pos] with w hw
    have hcont : ContinuousOn (G w) (Set.Ioc (0 : ℝ) 1) := by
      intro u hu
      have hpt : c + (u : ℂ) * (w - c) ∈ Metric.ball c R :=
        hK_sub (hmem_K w hw u ⟨le_of_lt hu.1, hu.2⟩)
      have hFc : ContinuousAt F (c + (u : ℂ) * (w - c)) :=
        (hF.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hpt))
      have harg : ContinuousAt (fun t : ℝ => c + (t : ℂ) * (w - c)) u :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hcomp : ContinuousAt (fun t : ℝ => F (c + (t : ℂ) * (w - c))) u :=
        hFc.comp (f := fun t : ℝ => c + (t : ℂ) * (w - c)) harg
      exact (hcomp.mul continuousAt_const).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  have hG_int : Integrable (G z₀) μ := by
    have hcont : ContinuousOn (G z₀) (Set.Icc (0 : ℝ) 1) := by
      intro u hu
      have hpt : c + (u : ℂ) * (z₀ - c) ∈ Metric.ball c R := hK_sub (hmem_K₀ u hu)
      have hFc : ContinuousAt F (c + (u : ℂ) * (z₀ - c)) :=
        (hF.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hpt))
      have harg : ContinuousAt (fun t : ℝ => c + (t : ℂ) * (z₀ - c)) u :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hcomp : ContinuousAt (fun t : ℝ => F (c + (t : ℂ) * (z₀ - c))) u :=
        hFc.comp (f := fun t : ℝ => c + (t : ℂ) * (z₀ - c)) harg
      exact (hcomp.mul continuousAt_const).continuousWithinAt
    exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hG'_meas : AEStronglyMeasurable (G' z₀) μ := by
    have hcont : ContinuousOn (G' z₀) (Set.Ioc (0 : ℝ) 1) := by
      intro u hu
      have hpt : c + (u : ℂ) * (z₀ - c) ∈ Metric.ball c R :=
        hK_sub (hmem_K₀ u ⟨le_of_lt hu.1, hu.2⟩)
      have hFc : ContinuousAt F (c + (u : ℂ) * (z₀ - c)) :=
        (hF.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hpt))
      have hF'c : ContinuousAt (deriv F) (c + (u : ℂ) * (z₀ - c)) :=
        (hF'_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hpt))
      have harg : ContinuousAt (fun t : ℝ => c + (t : ℂ) * (z₀ - c)) u :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hcomp1 : ContinuousAt (fun t : ℝ => deriv F (c + (t : ℂ) * (z₀ - c))) u :=
        hF'c.comp (f := fun t : ℝ => c + (t : ℂ) * (z₀ - c)) harg
      have hcomp2 : ContinuousAt (fun t : ℝ => F (c + (t : ℂ) * (z₀ - c))) u :=
        hFc.comp (f := fun t : ℝ => c + (t : ℂ) * (z₀ - c)) harg
      exact (((hcomp1.mul Complex.continuous_ofReal.continuousAt).mul
        continuousAt_const).add hcomp2).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioc
  let B : ℝ := max M₁ 0 * rK + max M₀ 0
  have hbound_int : Integrable (fun _ : ℝ => B) μ :=
    integrable_const B
  have h_bound : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball z₀ ρ, ‖G' w u‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu w hw
    have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hu.1, hu.2⟩
    have hpt : c + (u : ℂ) * (w - c) ∈ Metric.closedBall c rK := hmem_K w hw u hu_cc
    have hw_dist : ‖w - z₀‖ < ρ := by simpa [Metric.mem_ball, Complex.dist_eq] using hw
    have hwc : ‖w - c‖ ≤ rK := by
      have htri : ‖w - c‖ ≤ ‖w - z₀‖ + ‖z₀ - c‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (w - z₀) (z₀ - c)
      dsimp [rK]
      linarith
    have h1 : ‖deriv F (c + (u : ℂ) * (w - c))‖ ≤ max M₁ 0 :=
      le_trans (hM₁ _ hpt) (le_max_left _ _)
    have h0 : ‖F (c + (u : ℂ) * (w - c))‖ ≤ max M₀ 0 :=
      le_trans (hM₀ _ hpt) (le_max_left _ _)
    have hu_norm : ‖(u : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg hu_cc.1]; exact hu_cc.2
    calc ‖G' w u‖
        ≤ ‖deriv F (c + (u : ℂ) * (w - c)) * (u : ℂ) * (w - c)‖ +
            ‖F (c + (u : ℂ) * (w - c))‖ := norm_add_le _ _
      _ = ‖deriv F (c + (u : ℂ) * (w - c))‖ * ‖(u : ℂ)‖ * ‖w - c‖ +
            ‖F (c + (u : ℂ) * (w - c))‖ := by rw [norm_mul, norm_mul]
      _ ≤ max M₁ 0 * 1 * rK + max M₀ 0 := by
            have ha : ‖deriv F (c + (u : ℂ) * (w - c))‖ * ‖(u : ℂ)‖ ≤ max M₁ 0 * 1 :=
              mul_le_mul h1 hu_norm (norm_nonneg _) (le_max_right _ _)
            have hb : ‖deriv F (c + (u : ℂ) * (w - c))‖ * ‖(u : ℂ)‖ * ‖w - c‖ ≤
                (max M₁ 0 * 1) * rK :=
              mul_le_mul ha hwc (norm_nonneg _) (by positivity)
            linarith
      _ = B := by dsimp [B]; ring
  have h_diff : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball z₀ ρ, HasDerivAt (G · u) (G' w u) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu w hw
    have hpt : c + (u : ℂ) * (w - c) ∈ Metric.ball c R :=
      hK_sub (hmem_K w hw u ⟨le_of_lt hu.1, hu.2⟩)
    have hFd : HasDerivAt F (deriv F (c + (u : ℂ) * (w - c))) (c + (u : ℂ) * (w - c)) :=
      (hF.differentiableAt (Metric.isOpen_ball.mem_nhds hpt)).hasDerivAt
    have hlin : HasDerivAt (fun x : ℂ => c + (u : ℂ) * (x - c)) (u : ℂ) w := by
      have h1 : HasDerivAt (fun x : ℂ => x - c) 1 w := (hasDerivAt_id w).sub_const c
      have h2 := h1.const_mul (u : ℂ)
      simpa using h2.const_add c
    have hcomp : HasDerivAt (fun x : ℂ => F (c + (u : ℂ) * (x - c)))
        (deriv F (c + (u : ℂ) * (w - c)) * (u : ℂ)) w :=
      HasDerivAt.comp w hFd hlin
    have hmul := hcomp.mul ((hasDerivAt_id w).sub_const c)
    have hmul' : HasDerivAt (G · u)
        (deriv F (c + (u : ℂ) * (w - c)) * (u : ℂ) * (w - c) + F (c + (u : ℂ) * (w - c)) * 1) w := by
      exact hmul
    refine hmul'.congr_deriv ?_
    dsimp [G']
    ring
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hρ_pos)
    hG_meas hG_int hG'_meas h_bound hbound_int h_diff).2
  have heval : (∫ u, G' z₀ u ∂μ) = F z₀ := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hd_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * F (c + (t : ℂ) * (z₀ - c))) (G' z₀ u) u := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hpt : c + (u : ℂ) * (z₀ - c) ∈ Metric.ball c R := hK_sub (hmem_K₀ u hu)
      have hFd : HasDerivAt F (deriv F (c + (u : ℂ) * (z₀ - c))) (c + (u : ℂ) * (z₀ - c)) :=
        (hF.differentiableAt (Metric.isOpen_ball.mem_nhds hpt)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => c + (t : ℂ) * (z₀ - c)) (z₀ - c) u := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
        have h2 := h1.mul_const (z₀ - c)
        simpa using h2.const_add c
      have hcomp : HasDerivAt (fun t : ℝ => F (c + (t : ℂ) * (z₀ - c)))
          (deriv F (c + (u : ℂ) * (z₀ - c)) * (z₀ - c)) u :=
        HasDerivAt.comp u hFd hlin
      have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
      have hprod := hid.mul hcomp
      convert hprod using 1
      dsimp [G']
      ring
    have hcont_u : ContinuousOn (G' z₀) (Set.uIcc (0 : ℝ) 1) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have hpt : c + (u : ℂ) * (z₀ - c) ∈ Metric.ball c R := hK_sub (hmem_K₀ u hu)
      have hFc : ContinuousAt F (c + (u : ℂ) * (z₀ - c)) :=
        (hF.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hpt))
      have hF'c : ContinuousAt (deriv F) (c + (u : ℂ) * (z₀ - c)) :=
        (hF'_diff.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds hpt))
      have harg : ContinuousAt (fun t : ℝ => c + (t : ℂ) * (z₀ - c)) u :=
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt
      have hcomp1 : ContinuousAt (fun t : ℝ => deriv F (c + (t : ℂ) * (z₀ - c))) u :=
        hF'c.comp (f := fun t : ℝ => c + (t : ℂ) * (z₀ - c)) harg
      have hcomp2 : ContinuousAt (fun t : ℝ => F (c + (t : ℂ) * (z₀ - c))) u :=
        hFc.comp (f := fun t : ℝ => c + (t : ℂ) * (z₀ - c)) harg
      exact (((hcomp1.mul Complex.continuous_ofReal.continuousAt).mul
        continuousAt_const).add hcomp2).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd_u hcont_u.intervalIntegrable
    simp only [Complex.ofReal_one, one_mul, add_sub_cancel, Complex.ofReal_zero, zero_mul,
      sub_zero] at hftc
    exact hftc
  rw [heval] at hres
  have hfun : (fun w => ∫ u in (0 : ℝ)..1, F (c + (u : ℂ) * (w - c)) * (w - c)) =
      (fun w => ∫ u, G w u ∂μ) := funext hG_eq
  rw [hfun]
  exact hres

lemma lm_exists_holomorphic_log {δ t : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (ht : 4 ≤ |t|) :
    let c : ℂ := (3 : ℂ) + (t : ℂ) * Complex.I
    let R₁ : ℝ := 5 / 2 - δ / 8
    let R₀ : ℝ := 5 / 2 - δ / 4
    ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (Metric.ball c R₁) ∧
      (∀ z ∈ Metric.ball c R₁, Complex.exp (g z) = riemannZeta z) ∧
      (∀ z ∈ Metric.closedBall c 1, ‖g z‖ ≤ 7) ∧
      (∀ z ∈ Metric.closedBall c R₀, (g z).re ≤ Real.log (8 * |t|)) := by
  intro c R₁ R₀
  have hR₁_pos : 0 < R₁ := by dsimp [R₁]; linarith
  have hR₀_lt : R₀ < R₁ := by dsimp [R₀, R₁]; linarith
  have hz_prop : ∀ z ∈ Metric.ball c R₁, (1 / 2 : ℝ) < z.re ∧ z ≠ 1 ∧ (3 / 2 : ℝ) ≤ |z.im| := by
    intro z hz
    have hd : ‖z - c‖ < R₁ := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
    have hre : |z.re - 3| ≤ ‖z - c‖ := by simpa [c] using Complex.abs_re_le_norm (z - c)
    have him : |z.im - t| ≤ ‖z - c‖ := by simpa [c] using Complex.abs_im_le_norm (z - c)
    have hre' := (abs_le.mp (le_trans hre hd.le)).1
    have him' := abs_le.mp (le_trans him hd.le)
    have him_ge : (3 / 2 : ℝ) ≤ |z.im| := by
      have htri : |t| - |z.im| ≤ |z.im - t| := by
        have := abs_sub_abs_le_abs_sub t z.im
        rwa [abs_sub_comm] at this
      dsimp [R₁] at hd
      linarith
    have hne1 : z ≠ 1 := by
      intro h1; rw [h1, Complex.one_im, abs_zero] at him_ge; linarith
    exact ⟨by dsimp [R₁] at hd hre'; linarith, hne1, him_ge⟩
  have hζ_diff : DifferentiableOn ℂ riemannZeta (Metric.ball c R₁) := fun z hz =>
    (differentiableAt_riemannZeta (hz_prop z hz).2.1).differentiableWithinAt
  have hζ_ne : ∀ z ∈ Metric.ball c R₁, riemannZeta z ≠ 0 := fun z hz =>
    lm_zeta_ne_zero_of_half_lt_re (hz_prop z hz).1 (hz_prop z hz).2.1
  have hζ_an : AnalyticOnNhd ℂ riemannZeta (Metric.ball c R₁) :=
    fun z hz => hζ_diff.analyticAt (Metric.isOpen_ball.mem_nhds hz)
  have hζ'_diff : DifferentiableOn ℂ (deriv riemannZeta) (Metric.ball c R₁) :=
    fun z hz => (hζ_an z hz).deriv.differentiableAt.differentiableWithinAt
  let F : ℂ → ℂ := fun z => deriv riemannZeta z / riemannZeta z
  have hF_diff : DifferentiableOn ℂ F (Metric.ball c R₁) :=
    hζ'_diff.div hζ_diff hζ_ne
  let g : ℂ → ℂ := fun z =>
    Complex.log (riemannZeta c) + ∫ u in (0 : ℝ)..1, F (c + (u : ℂ) * (z - c)) * (z - c)
  have hg_deriv : ∀ z ∈ Metric.ball c R₁, HasDerivAt g (F z) z := by
    intro z hz
    simpa [g] using (lm_ball_primitive hR₁_pos hF_diff z hz).const_add (Complex.log (riemannZeta c))
  have hg_diff : DifferentiableOn ℂ g (Metric.ball c R₁) :=
    fun z hz => (hg_deriv z hz).differentiableAt.differentiableWithinAt
  have hexp_eq : ∀ z ∈ Metric.ball c R₁, Complex.exp (g z) = riemannZeta z := by
    let h : ℂ → ℂ := fun z => riemannZeta z * Complex.exp (-g z)
    have hh_deriv : ∀ z ∈ Metric.ball c R₁, HasDerivAt h 0 z := by
      intro z hz
      have h1 : HasDerivAt riemannZeta (deriv riemannZeta z) z :=
        (hζ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt
      have h2 : HasDerivAt (fun w => Complex.exp (-g w))
          (Complex.exp (-g z) * (-F z)) z :=
        (hg_deriv z hz).neg.cexp
      have hprod := h1.mul h2
      convert hprod using 1
      have hne := hζ_ne z hz
      dsimp [F]
      field_simp [hne]
      ring
    have hh_const : ∀ z ∈ Metric.ball c R₁, h z = h c := by
      intro z hz
      exact (convex_ball c R₁).is_const_of_fderivWithin_eq_zero
        (fun w hw => (hh_deriv w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [(hh_deriv w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
            (Metric.isOpen_ball.uniqueDiffWithinAt hw)]
          simp)
        hz (Metric.mem_ball_self hR₁_pos)
    have hc_val : h c = 1 := by
      have hgc : g c = Complex.log (riemannZeta c) := by simp [g]
      have hne : riemannZeta c ≠ 0 := hζ_ne c (Metric.mem_ball_self hR₁_pos)
      dsimp [h]
      rw [hgc, Complex.exp_neg, Complex.exp_log hne, mul_inv_cancel₀ hne]
    intro z hz
    have hzeq : riemannZeta z * Complex.exp (-g z) = 1 := by
      have := hh_const z hz
      rwa [hc_val] at this
    calc Complex.exp (g z) = 1 * Complex.exp (g z) := (one_mul _).symm
      _ = (riemannZeta z * Complex.exp (-g z)) * Complex.exp (g z) := by rw [hzeq]
      _ = riemannZeta z * (Complex.exp (-g z) * Complex.exp (g z)) := by ring
      _ = riemannZeta z * Complex.exp (-g z + g z) := by rw [← Complex.exp_add]
      _ = riemannZeta z := by simp
  have hcb1_sub : Metric.closedBall c 1 ⊆ Metric.ball c R₁ :=
    Metric.closedBall_subset_ball (by dsimp [R₁]; linarith)
  have hlog_cb1 : ∀ z ∈ Metric.closedBall c 1, g z = Complex.log (riemannZeta z) := by
    have hre2 : ∀ z ∈ Metric.closedBall c 1, (2 : ℝ) ≤ z.re := by
      intro z hz
      have hd : ‖z - c‖ ≤ 1 := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
      have hre : |z.re - 3| ≤ ‖z - c‖ := by simpa [c] using Complex.abs_re_le_norm (z - c)
      linarith [(abs_le.mp (le_trans hre hd)).1]
    have hslit : ∀ z ∈ Metric.closedBall c 1, riemannZeta z ∈ Complex.slitPlane := by
      intro z hz
      have hsub := lm_zeta_sub_one_norm_le (hre2 z hz)
      have hre : |(riemannZeta z - 1).re| ≤ ‖riemannZeta z - 1‖ := Complex.abs_re_le_norm _
      have hpos : 0 < (riemannZeta z).re := by
        have := (abs_le.mp (le_trans hre hsub)).1
        simp only [Complex.sub_re, Complex.one_re] at this
        linarith
      exact Or.inl hpos
    have hlog_diff : DifferentiableOn ℂ (fun z => Complex.log (riemannZeta z))
        (Metric.closedBall c 1) := by
      intro z hz
      have h1 : DifferentiableAt ℂ riemannZeta z :=
        hζ_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (hcb1_sub hz))
      exact (Complex.differentiableAt_log (hslit z hz)).comp z h1 |>.differentiableWithinAt
    let d : ℂ → ℂ := fun z => g z - Complex.log (riemannZeta z)
    have hd_cont : ContinuousOn d (Metric.closedBall c 1) :=
      (hg_diff.continuousOn.mono hcb1_sub).sub hlog_diff.continuousOn
    have hd_int : ∀ z ∈ Metric.closedBall c 1, ∃ k : ℤ, d z = k * (2 * Real.pi * Complex.I) := by
      intro z hz
      have hne : riemannZeta z ≠ 0 := hζ_ne z (hcb1_sub hz)
      have hexp : Complex.exp (d z) = 1 := by
        dsimp [d]
        rw [Complex.exp_sub, hexp_eq z (hcb1_sub hz), Complex.exp_log hne, div_self hne]
      exact Complex.exp_eq_one_iff.mp hexp
    have hd_zero : ∀ z ∈ Metric.closedBall c 1, d z = 0 := by
      let S : Set ℂ := {z ∈ Metric.closedBall c 1 | d z = 0}
      have hcS : c ∈ S := ⟨Metric.mem_closedBall_self (by norm_num), by simp [d, g]⟩
      have hconn : IsPreconnected (Metric.closedBall c 1) :=
        (convex_closedBall c 1).isPreconnected
      have hopen : IsOpen (Subtype.val ⁻¹' S : Set (Metric.closedBall c 1)) := by
        rw [Metric.isOpen_iff]
        rintro ⟨z, hz⟩ hzd
        have hdz : d z = 0 := hzd.2
        have hcont_at : ContinuousAt (fun x : Metric.closedBall c 1 => d x.1) ⟨z, hz⟩ :=
          (continuousOn_iff_continuous_domRestrict.mp hd_cont).continuousAt
        have hball := Metric.continuousAt_iff.mp hcont_at 1 zero_lt_one
        rcases hball with ⟨ε, hε, hε_map⟩
        refine ⟨ε, hε, fun y hy => ?_⟩
        refine ⟨y.2, ?_⟩
        obtain ⟨k, hk⟩ := hd_int y.1 y.2
        have hlt : ‖d y.1 - d z‖ < 1 := by simpa [dist_eq_norm] using hε_map hy
        rw [hdz, sub_zero, hk, norm_mul, norm_mul, norm_mul, Complex.norm_intCast,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          Complex.norm_I, mul_one] at hlt
        have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
        have hk0 : k = 0 := by
          by_contra hk_ne
          have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
          nlinarith
        rw [hk, hk0, Int.cast_zero, zero_mul]
      have hclosed : IsClosed (Subtype.val ⁻¹' S : Set (Metric.closedBall c 1)) := by
        have hcont_r : Continuous (fun x : Metric.closedBall c 1 => d x.1) :=
          continuousOn_iff_continuous_domRestrict.mp hd_cont
        have heq : (Subtype.val ⁻¹' S : Set (Metric.closedBall c 1)) =
            (fun x : Metric.closedBall c 1 => d x.1) ⁻¹' {0} := by
          ext ⟨x, hx⟩
          simp only [Set.mem_preimage, Set.mem_singleton_iff, S, Set.mem_ofPred_eq, hx, true_and]
        rw [heq]
        exact isClosed_singleton.preimage hcont_r
      have : PreconnectedSpace (Metric.closedBall c 1) := Subtype.preconnectedSpace hconn
      have hclopen : IsClopen (Subtype.val ⁻¹' S : Set (Metric.closedBall c 1)) := ⟨hclosed, hopen⟩
      have huniv := isClopen_iff.mp hclopen
      rcases huniv with hemp | hall
      · exfalso
        have : (⟨c, Metric.mem_closedBall_self (by norm_num)⟩ : Metric.closedBall c 1) ∈
            (Subtype.val ⁻¹' S : Set (Metric.closedBall c 1)) := hcS
        rw [hemp] at this
        exact this
      · intro z hz
        have hmem : (⟨z, hz⟩ : Metric.closedBall c 1) ∈
            (Subtype.val ⁻¹' S : Set (Metric.closedBall c 1)) := by
          rw [hall]; trivial
        exact hmem.2
    intro z hz
    exact sub_eq_zero.mp (hd_zero z hz)
  refine ⟨g, hg_diff, hexp_eq, ?_, ?_⟩
  · intro z hz
    rw [hlog_cb1 z hz]
    have hre2 : (2 : ℝ) ≤ z.re := by
      have hd : ‖z - c‖ ≤ 1 := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
      have hre : |z.re - 3| ≤ ‖z - c‖ := by simpa [c] using Complex.abs_re_le_norm (z - c)
      linarith [(abs_le.mp (le_trans hre hd)).1]
    exact lm_log_norm_le_of_dist_one_le (lm_zeta_sub_one_norm_le hre2)
  · intro z hz
    have hz_ball : z ∈ Metric.ball c R₁ := Metric.closedBall_subset_ball hR₀_lt hz
    have hprop := hz_prop z hz_ball
    have hre_pos : 0 < z.re := by linarith [hprop.1]
    have hsub1 : (3 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have him : |z.im| ≤ ‖z - 1‖ := by simpa using Complex.abs_im_le_norm (z - 1)
      exact le_trans hprop.2.2 him
    have hz_norm : ‖z‖ ≤ 3 * |t| := by
      have hd : ‖z - c‖ ≤ R₀ := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
      have hc_norm : ‖c‖ ≤ 3 + |t| := by
        calc ‖(3 : ℂ) + (t : ℂ) * Complex.I‖
            ≤ ‖(3 : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 3 + |t| := by simp [Complex.norm_real]
      have htri : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by simpa using norm_add_le (z - c) c
      dsimp [R₀] at hd
      linarith
    have hzeta_le : ‖riemannZeta z‖ ≤ 8 * |t| := by
      have hmain := ZetaZeroDensityFoundation.riemannZeta_norm_le_of_re_pos hre_pos hprop.2.1
      have hinv1 : 1 / ‖z - 1‖ ≤ 2 / 3 := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3 / 2) hsub1
        linarith
      have hinv2 : ‖z‖ / z.re ≤ 6 * |t| := by
        rw [div_le_iff₀ hre_pos]
        nlinarith [hprop.1]
      linarith
    have hexp_norm : Real.exp (g z).re = ‖riemannZeta z‖ := by
      rw [← Complex.norm_exp, hexp_eq z hz_ball]
    have hexp_le : Real.exp (g z).re ≤ 8 * |t| := by
      rw [hexp_norm]; exact hzeta_le
    have hlog := Real.log_le_log (Real.exp_pos (g z).re) hexp_le
    rwa [Real.log_exp] at hlog

-- Part 2: Borel-Caratheodory, Hadamard Three-Circles, and Lindelof on Re = 1/2 + delta

lemma lm_borel_caratheodory {g : ℂ → ℂ} {c : ℂ} {r R₀ R₁ M : ℝ}
    (hr : 0 < r) (hrR₀ : r < R₀) (hR₀R₁ : R₀ < R₁) (hM : 0 ≤ M)
    (hg : DifferentiableOn ℂ g (Metric.ball c R₁))
    (hgc : ‖g c‖ ≤ 7)
    (hre : ∀ z ∈ Metric.closedBall c R₀, (g z).re ≤ M) :
    ∀ z ∈ Metric.closedBall c r, ‖g z‖ ≤ 7 + 2 * (M + 7) * r / (R₀ - r) := by
  set A : ℝ := M + 7
  have hA_pos : 0 < A := by dsimp [A]; linarith
  let g₀ : ℂ → ℂ := fun z => g z - g c
  have hg₀_re : ∀ z ∈ Metric.closedBall c R₀, (g₀ z).re ≤ A := by
    intro z hz
    have h1 := hre z hz
    have h2 : |(g c).re| ≤ ‖g c‖ := Complex.abs_re_le_norm (g c)
    have h3 : -(g c).re ≤ 7 := by linarith [(abs_le.mp (le_trans h2 hgc)).1]
    simp only [g₀, Complex.sub_re]
    dsimp [A]
    linarith
  have hden_ne : ∀ z ∈ Metric.closedBall c R₀, (2 * (A : ℂ)) - g₀ z ≠ 0 := by
    intro z hz h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre0
    linarith [hg₀_re z hz]
  let ψ : ℂ → ℂ := fun z => g₀ z / (2 * (A : ℂ) - g₀ z)
  have hψ_norm_le_one : ∀ z ∈ Metric.closedBall c R₀, ‖ψ z‖ ≤ 1 := by
    intro z hz
    have hne := hden_ne z hz
    dsimp [ψ]
    rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
    have hsq : ‖g₀ z‖ ^ 2 ≤ ‖2 * (A : ℂ) - g₀ z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have hre1 : (2 * (A : ℂ) - g₀ z).re = 2 * A - (g₀ z).re := by simp
      have him1 : (2 * (A : ℂ) - g₀ z).im = -(g₀ z).im := by simp
      rw [hre1, him1]
      nlinarith [hg₀_re z hz]
    nlinarith [norm_nonneg (g₀ z), norm_nonneg (2 * (A : ℂ) - g₀ z)]
  have hψ_diff_ball : DifferentiableOn ℂ ψ (Metric.ball c R₀) := by
    have hg₀_diff : DifferentiableOn ℂ g₀ (Metric.ball c R₀) :=
      (hg.mono (Metric.ball_subset_ball hR₀R₁.le)).sub (differentiableOn_const _)
    exact hg₀_diff.div ((differentiableOn_const _).sub hg₀_diff)
      (fun z hz => hden_ne z (Metric.ball_subset_closedBall hz))
  have hψ_cont_cb : ContinuousOn ψ (Metric.closedBall c R₀) := by
    have hg₀_cont : ContinuousOn g₀ (Metric.closedBall c R₀) :=
      (hg.continuousOn.mono (Metric.closedBall_subset_ball hR₀R₁)).sub continuousOn_const
    exact hg₀_cont.div (continuousOn_const.sub hg₀_cont) hden_ne
  let q : ℂ → ℂ := dslope ψ c
  have hq_diff : DifferentiableOn ℂ q (Metric.ball c R₀) :=
    (differentiableOn_dslope (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))).mpr
      hψ_diff_ball
  have hq_cont : ContinuousOn q (Metric.closedBall c R₀) := by
    intro z hz
    by_cases hzc : z = c
    · subst hzc
      exact (hq_diff.continuousOn.continuousAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by linarith)))).continuousWithinAt
    · have hne_nhds : ∀ᶠ w in 𝓝[Metric.closedBall c R₀] z, q w = (w - c)⁻¹ * (ψ w - ψ c) := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzc)] with w hw
        simp [q, dslope_of_ne, hw, slope_def_module, smul_eq_mul]
      have hc1 : ContinuousWithinAt (fun w => (w - c)⁻¹ * (ψ w - ψ c))
          (Metric.closedBall c R₀) z :=
        ((continuousWithinAt_id.sub continuousWithinAt_const).inv₀ (sub_ne_zero.mpr hzc)).mul
          ((hψ_cont_cb z hz).sub continuousWithinAt_const)
      exact hc1.congr_of_eventuallyEq hne_nhds (by
        simp [q, dslope_of_ne, hzc, slope_def_module, smul_eq_mul])
  have hq_dc : DiffContOnCl ℂ q (Metric.ball c R₀) := by
    refine ⟨hq_diff, ?_⟩
    rwa [closure_ball c (by linarith : R₀ ≠ 0)]
  have hR₀_pos : 0 < R₀ := by linarith
  have hq_bd : ∀ z ∈ Metric.closedBall c R₀, ‖q z‖ ≤ 1 / R₀ := by
    intro z hz
    have hfront : ∀ w ∈ frontier (Metric.ball c R₀), ‖q w‖ ≤ 1 / R₀ := by
      intro w hw
      have hsp : w ∈ Metric.sphere c R₀ := frontier_ball_subset_sphere hw
      rw [Metric.mem_sphere, Complex.dist_eq] at hsp
      have hwc : w ≠ c := by
        intro h; rw [h, sub_self, norm_zero] at hsp; linarith
      have hψc : ψ c = 0 := by simp [ψ, g₀]
      have hqw : q w = ψ w / (w - c) := by
        simp [q, dslope_of_ne, hwc, slope_def_module, hψc, div_eq_inv_mul]
      rw [hqw, norm_div, hsp]
      exact div_le_div_of_nonneg_right (hψ_norm_le_one w (Metric.sphere_subset_closedBall (by
        simpa [Metric.mem_sphere, Complex.dist_eq] using hsp))) (by linarith)
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hq_dc hfront
      (by rwa [closure_ball c (by linarith : R₀ ≠ 0)])
  intro z hz
  have hz_R₀ : z ∈ Metric.closedBall c R₀ := Metric.closedBall_subset_closedBall hrR₀.le hz
  have hψ_le : ‖ψ z‖ ≤ r / R₀ := by
    by_cases hzc : z = c
    · subst hzc; simp [ψ, g₀]; positivity
    · have hψc : ψ c = 0 := by simp [ψ, g₀]
      have hqz : q z = ψ z / (z - c) := by
        simp [q, dslope_of_ne, hzc, slope_def_module, hψc, div_eq_inv_mul]
      have hqle := hq_bd z hz_R₀
      rw [hqz, norm_div] at hqle
      have hzc_pos : 0 < ‖z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzc)
      have hzc_le : ‖z - c‖ ≤ r := by simpa [Metric.mem_closedBall, Complex.dist_eq] using hz
      have h1 : ‖ψ z‖ ≤ (1 / R₀) * ‖z - c‖ := (div_le_iff₀ hzc_pos).mp hqle
      calc ‖ψ z‖ ≤ (1 / R₀) * ‖z - c‖ := h1
        _ ≤ (1 / R₀) * r := mul_le_mul_of_nonneg_left hzc_le (by positivity)
        _ = r / R₀ := by ring
  have h1_add_ψ : 1 - r / R₀ ≤ ‖1 + ψ z‖ := by
    have hrev := norm_sub_norm_le (1 : ℂ) (-(ψ z))
    rw [sub_neg_eq_add, norm_one, norm_neg] at hrev
    linarith
  have h1_pos : 0 < 1 - r / R₀ := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hrR₀
  have h1_ne : (1 : ℂ) + ψ z ≠ 0 := by
    intro h; rw [h, norm_zero] at h1_add_ψ; linarith
  have hg₀_eq : g₀ z = 2 * (A : ℂ) * ψ z / (1 + ψ z) := by
    have hne := hden_ne z hz_R₀
    have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA_pos.ne'
    dsimp [ψ] at h1_ne ⊢
    field_simp [hne, h1_ne, hA_ne]
    ring
  have hg₀_norm : ‖g₀ z‖ ≤ 2 * A * r / (R₀ - r) := by
    rw [hg₀_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hA_pos.le]
    have hnum : 2 * A * ‖ψ z‖ ≤ 2 * A * (r / R₀) :=
      mul_le_mul_of_nonneg_left hψ_le (by positivity)
    have hdiv : 2 * A * ‖ψ z‖ / ‖1 + ψ z‖ ≤ 2 * A * (r / R₀) / (1 - r / R₀) :=
      div_le_div₀ (by positivity) hnum h1_pos h1_add_ψ
    have hsim : 2 * A * (r / R₀) / (1 - r / R₀) = 2 * A * r / (R₀ - r) := by
      have hR₀_ne : R₀ ≠ 0 := by linarith
      have hsub_ne : R₀ - r ≠ 0 := by linarith
      field_simp [hR₀_ne, hsub_ne]
    linarith
  have htri : ‖g z‖ ≤ ‖g c‖ + ‖g₀ z‖ := by
    simpa [g₀, add_sub_cancel] using norm_add_le (g c) (g z - g c)
  linarith

lemma lm_hadamard_three_circles {g : ℂ → ℂ} {c : ℂ} {r₁ r r₂ R₁ M₁ M₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁r : r₁ < r) (hrr₂ : r < r₂) (hr₂R₁ : r₂ < R₁)
    (hM₁ : 1 ≤ M₁) (hM₁₂ : M₁ ≤ M₂)
    (hg : DifferentiableOn ℂ g (Metric.ball c R₁))
    (hbd₁ : ∀ z ∈ Metric.sphere c r₁, ‖g z‖ ≤ M₁)
    (hbd₂ : ∀ z ∈ Metric.sphere c r₂, ‖g z‖ ≤ M₂) :
    let θ : ℝ := Real.log (r / r₁) / Real.log (r₂ / r₁)
    ∀ z ∈ Metric.sphere c r, ‖g z‖ ≤ (r₂ / r) * M₁ ^ (1 - θ) * M₂ ^ θ := by
  intro θ z hz
  have hM₁_pos : 0 < M₁ := by linarith
  have hM₂_pos : 0 < M₂ := by linarith
  have hr_pos : 0 < r := by linarith
  have hr₂_pos : 0 < r₂ := by linarith
  have hrat₂₁ : 1 < r₂ / r₁ := (one_lt_div hr₁).mpr (by linarith)
  have hrat_r1 : 1 < r / r₁ := (one_lt_div hr₁).mpr hr₁r
  have hrat₂r : 1 < r₂ / r := (one_lt_div hr_pos).mpr hrr₂
  have hlog₂₁_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos hrat₂₁
  have hMrat : 1 ≤ M₂ / M₁ := (one_le_div hM₁_pos).mpr hM₁₂
  set α : ℝ := Real.log (M₂ / M₁) / Real.log (r₂ / r₁)
  have hα_nn : 0 ≤ α := div_nonneg (Real.log_nonneg hMrat) hlog₂₁_pos.le
  set p : ℕ := Nat.floor α
  have hp_le : (p : ℝ) ≤ α := Nat.floor_le hα_nn
  have hα_lt : α < (p : ℝ) + 1 := Nat.lt_floor_add_one α
  let U : Set ℂ := Metric.ball c r₂ \ Metric.closedBall c r₁
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff Metric.isClosed_closedBall
  have hU_bdd : Bornology.IsBounded U := Metric.isBounded_ball.subset Set.sdiff_subset
  have hU_cl_sub : closure U ⊆ Metric.closedBall c r₂ \ Metric.ball c r₁ := by
    have h1 : closure U ⊆ Metric.closedBall c r₂ :=
      closure_minimal (Set.sdiff_subset.trans Metric.ball_subset_closedBall) Metric.isClosed_closedBall
    have h2 : closure U ⊆ (Metric.ball c r₁)ᶜ :=
      closure_minimal (fun w hw => fun hmem => hw.2 (Metric.ball_subset_closedBall hmem))
        Metric.isOpen_ball.isClosed_compl
    exact fun w hw => ⟨h1 hw, h2 hw⟩
  have hU_front : frontier U ⊆ Metric.sphere c r₁ ∪ Metric.sphere c r₂ := by
    intro w hw
    have hcl := hU_cl_sub hw.1
    have hnot_int : w ∉ U := by
      rw [← hU_open.interior_eq]
      exact hw.2
    have hle2 : dist w c ≤ r₂ := Metric.mem_closedBall.mp hcl.1
    have hge1 : r₁ ≤ dist w c := not_lt.mp (by simpa [Metric.mem_ball] using hcl.2)
    by_cases h1 : dist w c = r₁
    · exact Or.inl (Metric.mem_sphere.mpr h1)
    · by_cases h2 : dist w c = r₂
      · exact Or.inr (Metric.mem_sphere.mpr h2)
      · exfalso
        have hlt2 : dist w c < r₂ := lt_of_le_of_ne hle2 h2
        have hgt1 : r₁ < dist w c := lt_of_le_of_ne hge1 (Ne.symm h1)
        exact hnot_int ⟨Metric.mem_ball.mpr hlt2,
          fun hm => not_le.mpr hgt1 (Metric.mem_closedBall.mp hm)⟩
  have hz_mem_U : z ∈ U := by
    have hdist : dist z c = r := Metric.mem_sphere.mp hz
    exact ⟨Metric.mem_ball.mpr (by linarith),
      fun hm => by have := Metric.mem_closedBall.mp hm; linarith⟩
  let H : ℂ → ℂ := fun w => g w / (w - c) ^ p
  have hpow_ne : ∀ w ∈ Metric.closedBall c r₂ \ Metric.ball c r₁, (w - c) ^ p ≠ 0 := by
    intro w hw
    have hge1 : r₁ ≤ ‖w - c‖ := by
      have : ¬ dist w c < r₁ := by simpa [Metric.mem_ball] using hw.2
      rw [Complex.dist_eq] at this
      linarith
    exact pow_ne_zero p (norm_pos_iff.mp (by linarith))
  have hH_dc : DiffContOnCl ℂ H U := by
    constructor
    · have hU_sub : U ⊆ Metric.ball c R₁ :=
        Set.sdiff_subset.trans (Metric.ball_subset_ball hr₂R₁.le)
      exact (hg.mono hU_sub).div
        ((differentiableOn_id.sub (differentiableOn_const c)).pow p)
        (fun w hw => hpow_ne w (hU_cl_sub (subset_closure hw)))
    · have hcl_sub : closure U ⊆ Metric.ball c R₁ :=
        fun w hw => Metric.closedBall_subset_ball hr₂R₁ (hU_cl_sub hw).1
      exact (hg.continuousOn.mono hcl_sub).div
        (((continuousOn_id.sub continuousOn_const).pow p))
        (fun w hw => hpow_ne w (hU_cl_sub hw))
  set B : ℝ := max (M₁ / r₁ ^ p) (M₂ / r₂ ^ p)
  have hfront_bd : ∀ w ∈ frontier U, ‖H w‖ ≤ B := by
    intro w hw
    rcases hU_front hw with hsp1 | hsp2
    · have hd : ‖w - c‖ = r₁ := by simpa [Metric.mem_sphere, Complex.dist_eq] using hsp1
      dsimp [H]
      rw [norm_div, norm_pow, hd]
      exact le_trans (div_le_div_of_nonneg_right (hbd₁ w hsp1) (by positivity)) (le_max_left _ _)
    · have hd : ‖w - c‖ = r₂ := by simpa [Metric.mem_sphere, Complex.dist_eq] using hsp2
      dsimp [H]
      rw [norm_div, norm_pow, hd]
      exact le_trans (div_le_div_of_nonneg_right (hbd₂ w hsp2) (by positivity)) (le_max_right _ _)
  have hH_z : ‖H z‖ ≤ B :=
    Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hH_dc hfront_bd (subset_closure hz_mem_U)
  have hdz : ‖z - c‖ = r := by simpa [Metric.mem_sphere, Complex.dist_eq] using hz
  dsimp [H] at hH_z
  rw [norm_div, norm_pow, hdz] at hH_z
  have hgz : ‖g z‖ ≤ max (M₁ * (r / r₁) ^ p) (M₂ * (r / r₂) ^ p) := by
    have hmul := (div_le_iff₀ (pow_pos hr_pos p)).mp hH_z
    dsimp [B] at hmul
    rcases max_choice (M₁ / r₁ ^ p) (M₂ / r₂ ^ p) with hL | hR
    · rw [hL] at hmul
      have : M₁ / r₁ ^ p * r ^ p = M₁ * (r / r₁) ^ p := by rw [div_pow]; ring
      exact le_trans (by linarith) (le_max_left _ _)
    · rw [hR] at hmul
      have : M₂ / r₂ ^ p * r ^ p = M₂ * (r / r₂) ^ p := by rw [div_pow]; ring
      exact le_trans (by linarith) (le_max_right _ _)
  have hkey1 : M₁ * (r / r₁) ^ α = M₁ ^ (1 - θ) * M₂ ^ θ := by
    have hpow : (r / r₁) ^ α = (M₂ / M₁) ^ θ := by
      rw [Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity)]
      congr 1
      dsimp [α, θ]
      ring
    rw [hpow, Real.div_rpow hM₂_pos.le hM₁_pos.le]
    have hM1_pow : M₁ / M₁ ^ θ = M₁ ^ (1 - θ) := by
      rw [Real.rpow_sub hM₁_pos, Real.rpow_one]
    calc M₁ * (M₂ ^ θ / M₁ ^ θ) = (M₁ / M₁ ^ θ) * M₂ ^ θ := by ring
      _ = M₁ ^ (1 - θ) * M₂ ^ θ := by rw [hM1_pow]
  have hkey2 : M₂ * (r / r₂) ^ α = M₁ ^ (1 - θ) * M₂ ^ θ := by
    have hrr : r / r₂ = (r / r₁) / (r₂ / r₁) := by field_simp [hr₁.ne', hr₂_pos.ne']
    rw [hrr, Real.div_rpow (by positivity) (by positivity)]
    have hdenom : (r₂ / r₁) ^ α = M₂ / M₁ := by
      rw [Real.rpow_def_of_pos (by positivity)]
      dsimp [α]
      rw [mul_div_cancel₀ _ hlog₂₁_pos.ne', Real.exp_log (by positivity)]
    rw [hdenom]
    have hdiv : M₂ * ((r / r₁) ^ α / (M₂ / M₁)) = M₁ * (r / r₁) ^ α := by
      field_simp [hM₁_pos.ne', hM₂_pos.ne']
    rw [hdiv, hkey1]
  have hbranch1 : M₁ * (r / r₁) ^ p ≤ (r₂ / r) * M₁ ^ (1 - θ) * M₂ ^ θ := by
    have h1 : (r / r₁) ^ p ≤ (r / r₁) ^ α := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hrat_r1.le hp_le
    have h2 : M₁ * (r / r₁) ^ p ≤ M₁ ^ (1 - θ) * M₂ ^ θ := by
      calc M₁ * (r / r₁) ^ p ≤ M₁ * (r / r₁) ^ α := mul_le_mul_of_nonneg_left h1 hM₁_pos.le
        _ = M₁ ^ (1 - θ) * M₂ ^ θ := hkey1
    have hpos : 0 ≤ M₁ ^ (1 - θ) * M₂ ^ θ := by positivity
    nlinarith [hrat₂r]
  have hbranch2 : M₂ * (r / r₂) ^ p ≤ (r₂ / r) * M₁ ^ (1 - θ) * M₂ ^ θ := by
    have h1 : (r / r₂) ^ p = (r / r₂) ^ α * (r₂ / r) ^ (α - (p : ℝ)) := by
      have hinv : r₂ / r = (r / r₂)⁻¹ := by field_simp [hr_pos.ne', hr₂_pos.ne']
      rw [hinv, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        ← Real.rpow_add (by positivity), ← Real.rpow_natCast]
      congr 1; ring
    have h2 : (r₂ / r) ^ (α - (p : ℝ)) ≤ (r₂ / r) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hrat₂r.le (by linarith)
    rw [Real.rpow_one] at h2
    calc M₂ * (r / r₂) ^ p
        = (M₂ * (r / r₂) ^ α) * (r₂ / r) ^ (α - (p : ℝ)) := by rw [h1]; ring
      _ ≤ (M₂ * (r / r₂) ^ α) * (r₂ / r) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (r₂ / r) * M₁ ^ (1 - θ) * M₂ ^ θ := by rw [hkey2]; ring
  exact le_trans hgz (max_le hbranch1 hbranch2)

lemma lm_lindelof_strip {δ ε : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta (((1 : ℝ) / 2 + δ : ℝ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ ε := by
  set r₁ : ℝ := 1
  set r : ℝ := 5 / 2 - δ
  set r₂ : ℝ := 5 / 2 - δ / 2
  set R₀ : ℝ := 5 / 2 - δ / 4
  set R₁ : ℝ := 5 / 2 - δ / 8
  have hr₁r : r₁ < r := by dsimp [r₁, r]; linarith
  have hrr₂ : r < r₂ := by dsimp [r, r₂]; linarith
  have hr₂R₀ : r₂ < R₀ := by dsimp [r₂, R₀]; linarith
  have hR₀R₁ : R₀ < R₁ := by dsimp [R₀, R₁]; linarith
  set θ : ℝ := Real.log (r / r₁) / Real.log (r₂ / r₁)
  have hlog_r_pos : 0 < Real.log (r / r₁) := Real.log_pos (by dsimp [r, r₁]; linarith)
  have hlog_r₂_pos : 0 < Real.log (r₂ / r₁) := Real.log_pos (by dsimp [r₂, r₁]; linarith)
  have hθ_pos : 0 < θ := div_pos hlog_r_pos hlog_r₂_pos
  have hθ_lt : θ < 1 := (div_lt_one hlog_r₂_pos).mpr
    (Real.log_lt_log (by dsimp [r, r₁]; linarith) (by dsimp [r, r₂, r₁]; linarith))
  -- Constant for Borel-Caratheodory on closedBall c r₂
  set K_bc : ℝ := 7 + 2 * (1 + 7) * r₂ / (R₀ - r₂)
  have hK_bc_ge : 7 ≤ K_bc := by
    have : 0 ≤ 2 * (1 + 7) * r₂ / (R₀ - r₂) := by
      have : 0 < r₂ := by dsimp [r₂]; linarith
      have : 0 < R₀ - r₂ := by linarith
      positivity
    dsimp [K_bc]
    linarith
  set A' : ℝ := (r₂ / r) * (7 : ℝ) ^ (1 - θ) * (K_bc * 3) ^ θ
  have hA'_pos : 0 < A' := by
    have : 0 < r := by dsimp [r]; linarith
    have : 0 < r₂ := by dsimp [r₂]; linarith
    positivity
  set L₀ : ℝ := (A' / ε) ^ (1 / (1 - θ)) + 1
  have hL₀_pos : 0 < L₀ := by positivity
  set K_exp : ℝ := Real.exp (A' * L₀ ^ θ)
  set C : ℝ := max 15 K_exp
  refine ⟨C, by positivity, fun t => ?_⟩
  set s : ℂ := (((1 : ℝ) / 2 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I
  by_cases ht : |t| < 4
  · -- Small |t| < 4: direct Euler-Maclaurin bound gives ‖ζ(s)‖ ≤ 15
    have hs_re : s.re = 1 / 2 + δ := by simp [s]
    have hs_im : s.im = t := by simp [s]
    have hs_re_pos : 0 < s.re := by linarith
    have hs_ne1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs_re; linarith
    have hsub1 : (1 / 4 : ℝ) ≤ ‖s - 1‖ := by
      have hre : |s.re - 1| ≤ ‖s - 1‖ := by simpa using Complex.abs_re_le_norm (s - 1)
      have h1 : 1 / 4 ≤ |s.re - 1| := by
        rw [abs_of_neg (by linarith)]; linarith
      linarith
    have hs_norm : ‖s‖ ≤ 5 := by
      calc ‖s‖ ≤ ‖(((1 : ℝ) / 2 + δ : ℝ) : ℂ)‖ + ‖(t : ℂ) * Complex.I‖ := norm_add_le _ _
        _ = |(1 : ℝ) / 2 + δ| + |t| := by
            rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_I, mul_one]
        _ = (1 : ℝ) / 2 + δ + |t| := by rw [abs_of_pos (by linarith)]
        _ ≤ 5 := by linarith
    have hmain := ZetaZeroDensityFoundation.riemannZeta_norm_le_of_re_pos hs_re_pos hs_ne1
    have hinv1 : 1 / ‖s - 1‖ ≤ 4 := by
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) hsub1
      linarith
    have hinv2 : ‖s‖ / s.re ≤ 10 := by
      rw [div_le_iff₀ hs_re_pos]; nlinarith
    have h15 : ‖riemannZeta s‖ ≤ 15 := by linarith
    have hpow1 : (1 : ℝ) ≤ (1 + |t|) ^ ε :=
      Real.one_le_rpow (by linarith [abs_nonneg t]) hε.le
    have hC15 : 15 ≤ C := le_max_left 15 K_exp
    calc ‖riemannZeta s‖ ≤ 15 := h15
      _ ≤ C * 1 := by linarith
      _ ≤ C * (1 + |t|) ^ ε := mul_le_mul_of_nonneg_left hpow1 (by positivity)
  · -- Large |t| ≥ 4: Borel-Caratheodory + Hadamard Three-Circles
    push Not at ht
    set c : ℂ := (3 : ℂ) + (t : ℂ) * Complex.I
    obtain ⟨g, hg_diff, hg_exp, hg_cb1, hg_re⟩ := lm_exists_holomorphic_log hδ0 hδ1 ht
    have hlog8_ge1 : (1 : ℝ) ≤ Real.log (8 * |t|) := by
      have h1 : Real.exp 1 ≤ 8 * |t| := by
        have := Real.exp_one_lt_d9
        linarith
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    have hgc : ‖g c‖ ≤ 7 := hg_cb1 c (Metric.mem_closedBall_self (by norm_num))
    have hbc := lm_borel_caratheodory (r := r₂) (R₀ := R₀) (R₁ := R₁) (M := Real.log (8 * |t|))
      (by dsimp [r₂]; linarith) hr₂R₀ hR₀R₁ (by linarith) hg_diff hgc hg_re
    have hM₂_bd : ∀ z ∈ Metric.sphere c r₂, ‖g z‖ ≤ K_bc * Real.log (8 * |t|) := by
      intro z hz
      have h1 := hbc z (Metric.sphere_subset_closedBall hz)
      have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith
      have hsub_pos : 0 < R₀ - r₂ := by linarith
      have h2 : 7 + 2 * (Real.log (8 * |t|) + 7) * r₂ / (R₀ - r₂) ≤
          (7 + 2 * (1 + 7) * r₂ / (R₀ - r₂)) * Real.log (8 * |t|) := by
        have hlin : (Real.log (8 * |t|) + 7) ≤ (1 + 7) * Real.log (8 * |t|) := by linarith
        have hdiv : 2 * (Real.log (8 * |t|) + 7) * r₂ / (R₀ - r₂) ≤
            2 * ((1 + 7) * Real.log (8 * |t|)) * r₂ / (R₀ - r₂) := by
          apply div_le_div_of_nonneg_right _ hsub_pos.le
          nlinarith
        have hmul : 2 * ((1 + 7) * Real.log (8 * |t|)) * r₂ / (R₀ - r₂) =
            (2 * (1 + 7) * r₂ / (R₀ - r₂)) * Real.log (8 * |t|) := by ring
        nlinarith
      exact h1.trans h2
    have hM₁₂ : (7 : ℝ) ≤ K_bc * Real.log (8 * |t|) := by nlinarith
    have hs_sphere : s ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, Complex.dist_eq]
      have hsub : s - c = (-((r : ℝ)) : ℂ) := by
        apply Complex.ext
        · simp [s, c, r]; ring
        · simp [s, c]
      rw [hsub, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by dsimp [r]; linarith)]
    have hhad := lm_hadamard_three_circles (r₁ := r₁) (r := r) (r₂ := r₂) (R₁ := R₁)
      (M₁ := 7) (M₂ := K_bc * Real.log (8 * |t|))
      (by norm_num) hr₁r hrr₂ (lt_trans hr₂R₀ hR₀R₁) (by norm_num) hM₁₂
      hg_diff (fun z hz => hg_cb1 z (Metric.sphere_subset_closedBall hz)) hM₂_bd s hs_sphere
    have hs_ball : s ∈ Metric.ball c R₁ :=
      Metric.sphere_subset_closedBall hs_sphere |> Metric.closedBall_subset_ball (by linarith)
    have hlog8_le : Real.log (8 * |t|) ≤ 3 * Real.log (1 + |t|) := by
      have h8 : 8 * |t| ≤ (1 + |t|) ^ 3 := by
        have hsq : 16 ≤ |t| ^ 2 := by nlinarith
        nlinarith [sq_nonneg |t|]
      have h1 := Real.log_le_log (by linarith) h8
      rwa [Real.log_pow, Nat.cast_ofNat] at h1
    set L : ℝ := Real.log (1 + |t|)
    have hL_pos : 0 < L := Real.log_pos (by linarith)
    have hgs_le : ‖g s‖ ≤ A' * L ^ θ := by
      have h1 : (K_bc * Real.log (8 * |t|)) ^ θ ≤ (K_bc * (3 * L)) ^ θ :=
        Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hlog8_le (by linarith)) hθ_pos.le
      have h2 : (K_bc * (3 * L)) ^ θ = (K_bc * 3) ^ θ * L ^ θ := by
        rw [show K_bc * (3 * L) = (K_bc * 3) * L by ring,
          Real.mul_rpow (by positivity) hL_pos.le]
      have hcoeff_nn : 0 ≤ (r₂ / r) * (7 : ℝ) ^ (1 - θ) := by
        have : 0 < r := by dsimp [r]; linarith
        have : 0 < r₂ := by dsimp [r₂]; linarith
        positivity
      calc ‖g s‖ ≤ (r₂ / r) * (7 : ℝ) ^ (1 - θ) * (K_bc * Real.log (8 * |t|)) ^ θ := hhad
        _ ≤ (r₂ / r) * (7 : ℝ) ^ (1 - θ) * ((K_bc * 3) ^ θ * L ^ θ) := by
            rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hcoeff_nn
        _ = A' * L ^ θ := by dsimp [A']; ring
    have hAL_le : A' * L ^ θ ≤ A' * L₀ ^ θ + ε * L := by
      by_cases hL : L ≤ L₀
      · have h1 : A' * L ^ θ ≤ A' * L₀ ^ θ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hL_pos.le hL hθ_pos.le) hA'_pos.le
        linarith [mul_pos hε hL_pos]
      · push Not at hL
        have hL_ge : (A' / ε) ^ (1 / (1 - θ)) ≤ L := by dsimp [L₀] at hL; linarith
        have h1mθ_pos : 0 < 1 - θ := by linarith
        have hpow := Real.rpow_le_rpow (by positivity) hL_ge h1mθ_pos.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1mθ_pos.ne', Real.rpow_one] at hpow
        have hmul : A' ≤ ε * L ^ (1 - θ) := by
          have h1 := (div_le_iff₀ hε).mp hpow
          linarith
        have h3 : A' * L ^ θ ≤ ε * L := by
          calc A' * L ^ θ ≤ (ε * L ^ (1 - θ)) * L ^ θ :=
                mul_le_mul_of_nonneg_right hmul (by positivity)
            _ = ε * (L ^ (1 - θ) * L ^ θ) := by ring
            _ = ε * L ^ ((1 - θ) + θ) := by rw [← Real.rpow_add hL_pos]
            _ = ε * L := by rw [sub_add_cancel, Real.rpow_one]
        linarith [show 0 ≤ A' * L₀ ^ θ by positivity]
    have hre_le : (g s).re ≤ A' * L₀ ^ θ + ε * L :=
      le_trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm (g s))) (hgs_le.trans hAL_le)
    have hnorm_zeta : ‖riemannZeta s‖ = Real.exp (g s).re := by
      rw [← hg_exp s hs_ball, Complex.norm_exp]
    rw [hnorm_zeta]
    calc Real.exp (g s).re
        ≤ Real.exp (A' * L₀ ^ θ + ε * L) := Real.exp_le_exp.mpr hre_le
      _ = K_exp * Real.exp (ε * L) := by rw [Real.exp_add]
      _ = K_exp * (1 + |t|) ^ ε := by
          congr 1
          rw [Real.rpow_def_of_pos (by linarith [abs_nonneg t]), mul_comm]
      _ ≤ C * (1 + |t|) ^ ε :=
          mul_le_mul_of_nonneg_right (le_max_right 15 K_exp) (by positivity)

-- Part 3: Mellin transform lm_M, rapid decay, and Mellin inversion

def lm_phi (y : ℝ) : ℝ := gmBump (Real.exp y) ^ 2

lemma lm_phi_contDiff : ContDiff ℝ (⊤ : ℕ∞) lm_phi :=
  (gmBump_contDiff.comp Real.contDiff_exp).pow 2

lemma lm_phi_eq_zero_of_abs_ge {y : ℝ} (hy : 1 ≤ |y|) : lm_phi y = 0 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hnot : Real.exp y ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := by
    intro hmem
    rcases le_or_gt 0 y with hy0 | hy0
    · rw [abs_of_nonneg hy0] at hy
      have : Real.exp 1 ≤ Real.exp y := Real.exp_le_exp.mpr hy
      linarith [hmem.2]
    · rw [abs_of_neg hy0] at hy
      have h1 : Real.exp y ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      rw [Real.exp_neg] at h1
      have h2 : (Real.exp 1)⁻¹ < 1 / 2 := by
        rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith
      linarith [hmem.1]
  simp [lm_phi, gmBump_eq_zero_of_not_mem_Ioo hnot]

def lm_M (s : ℂ) : ℂ :=
  ∫ y : ℝ, ((lm_phi y : ℝ) : ℂ) * Complex.exp (s * (y : ℂ))

lemma lm_M_eq_intervalIntegral (s : ℂ) :
    lm_M s = ∫ y in (-2 : ℝ)..2, ((lm_phi y : ℝ) : ℂ) * Complex.exp (s * (y : ℂ)) := by
  unfold lm_M
  rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  symm
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
  have habs : 1 ≤ |y| := by
    by_contra hlt
    push Not at hlt
    have h := abs_lt.mp hlt
    exact hy ⟨by linarith, by linarith⟩
  simp [lm_phi_eq_zero_of_abs_ge habs]

lemma lm_M_differentiable : Differentiable ℂ lm_M := by
  intro s₀
  let μ : Measure ℝ := volume.restrict (Set.Ioc (-2 : ℝ) 2)
  let F : ℂ → ℝ → ℂ := fun s y => ((lm_phi y : ℝ) : ℂ) * Complex.exp (s * (y : ℂ))
  let F' : ℂ → ℝ → ℂ := fun s y => ((lm_phi y : ℝ) : ℂ) * Complex.exp (s * (y : ℂ)) * (y : ℂ)
  have hM_eq : lm_M = fun s => ∫ y, F s y ∂μ := by
    ext s
    rw [lm_M_eq_intervalIntegral, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) μ :=
    Filter.Eventually.of_forall fun s =>
      ((Complex.continuous_ofReal.comp lm_phi_contDiff.continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hF_int : Integrable (F s₀) μ := by
    have hcont : Continuous (F s₀) :=
      (Complex.continuous_ofReal.comp lm_phi_contDiff.continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF'_meas : AEStronglyMeasurable (F' s₀) μ :=
    (((Complex.continuous_ofReal.comp lm_phi_contDiff.continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).mul
        Complex.continuous_ofReal).aestronglyMeasurable
  let B : ℝ := 2 * Real.exp (2 * (‖s₀‖ + 1))
  have hbound_int : Integrable (fun _ : ℝ => B) μ := integrable_const B
  have h_bound : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball s₀ 1, ‖F' s y‖ ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy s hs
    have hy_abs : |y| ≤ 2 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
    have hs_norm : ‖s‖ ≤ ‖s₀‖ + 1 := by
      have hd : ‖s - s₀‖ < 1 := by simpa [Metric.mem_ball, Complex.dist_eq] using hs
      have htri : ‖s‖ ≤ ‖s - s₀‖ + ‖s₀‖ := by simpa using norm_add_le (s - s₀) s₀
      linarith
    have hphi_le : |lm_phi y| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := gmBump_le_one (Real.exp y)
      have h0 := gmBump_nonneg (Real.exp y)
      dsimp [lm_phi]
      nlinarith
    have hexp_le : ‖Complex.exp (s * (y : ℂ))‖ ≤ Real.exp (2 * (‖s₀‖ + 1)) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre : |(s * (y : ℂ)).re| ≤ ‖s * (y : ℂ)‖ := Complex.abs_re_le_norm _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at hre
      have : ‖s‖ * |y| ≤ (‖s₀‖ + 1) * 2 := mul_le_mul hs_norm hy_abs (abs_nonneg y) (by positivity)
      linarith [le_abs_self (s * (y : ℂ)).re]
    dsimp [F']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs]
    calc |lm_phi y| * ‖Complex.exp (s * (y : ℂ))‖ * |y|
        ≤ 1 * Real.exp (2 * (‖s₀‖ + 1)) * 2 := by
          have ha : |lm_phi y| * ‖Complex.exp (s * (y : ℂ))‖ ≤ 1 * Real.exp (2 * (‖s₀‖ + 1)) :=
            mul_le_mul hphi_le hexp_le (norm_nonneg _) zero_le_one
          exact mul_le_mul ha hy_abs (abs_nonneg y) (by positivity)
      _ = B := by dsimp [B]; ring
  have h_diff : ∀ᵐ y ∂μ, ∀ s ∈ Metric.ball s₀ 1, HasDerivAt (F · y) (F' s y) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _ s _
    have h1 : HasDerivAt (fun z : ℂ => z * (y : ℂ)) (y : ℂ) s := by
      simpa using (hasDerivAt_id s).mul_const (y : ℂ)
    have h2 := h1.cexp.const_mul ((lm_phi y : ℝ) : ℂ)
    convert h2 using 1
    dsimp [F']
    ring
  rw [hM_eq]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ zero_lt_one)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

lemma lm_M_one_add_I_eq_gmHhat (τ : ℝ) :
    lm_M (1 + (τ : ℂ) * Complex.I) = gmHhat τ 0 := by
  have hhat : gmHhat τ 0 = ∫ u : ℝ, gmH τ u := by
    unfold gmHhat gmFourier
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp
  rw [hhat]
  have hIoi : (∫ u : ℝ, gmH τ u) =
      ∫ u in Set.Ioi (0 : ℝ), ((gmBump u ^ 2 : ℝ) : ℂ) *
        Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ)) := by
    have h1 : (∫ u : ℝ, gmH τ u) = ∫ u in Set.Ioi (0 : ℝ), gmH τ u := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_
      have hnot : ¬ (0 < u) := hu
      simp [gmH, hnot]
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
    have hpos : 0 < u := hu
    simp [gmH, hpos]
  rw [hIoi]
  have himg : Set.Ioi (0 : ℝ) = Real.exp '' Set.univ := by
    ext u
    simp [Real.range_exp]
  rw [himg, MeasureTheory.integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun y _ => Real.hasDerivAt_exp y |>.hasDerivWithinAt) Real.exp_injective.injOn]
  rw [MeasureTheory.setIntegral_univ]
  unfold lm_M lm_phi
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [abs_of_pos (Real.exp_pos y), Real.log_exp, Complex.real_smul, Complex.ofReal_exp]
  have hexp : Complex.exp ((1 + (τ : ℂ) * Complex.I) * (y : ℂ)) =
      Complex.exp (y : ℂ) * Complex.exp ((τ : ℂ) * Complex.I * (y : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]
  ring

lemma lm_ibp_exp_I (f : ℝ → ℂ) (v : ℝ) (hv : v ≠ 0)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hsupp : ∀ y : ℝ, 1 ≤ |y| → f y = 0) :
    ∫ y : ℝ, f y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) =
      -(1 / (Complex.I * (v : ℂ))) *
        ∫ y : ℝ, deriv f y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) := by
  have hsupp_d : ∀ y : ℝ, 3 / 2 ≤ |y| → deriv f y = 0 := by
    intro y hy
    have hev : f =ᶠ[𝓝 y] (fun _ => (0 : ℂ)) := by
      have hopen : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds (by linarith : (1 : ℝ) < |y|)] with x hx
      exact hsupp x hx.le
    rw [hev.deriv_eq, deriv_const]
  have hL : (∫ y : ℝ, f y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))) =
      ∫ y in (-2 : ℝ)..2, f y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have habs : 1 ≤ |y| := by
      by_contra hlt; push Not at hlt; have h := abs_lt.mp hlt; exact hy ⟨by linarith, by linarith⟩
    simp [hsupp y habs]
  have hR : (∫ y : ℝ, deriv f y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))) =
      ∫ y in (-2 : ℝ)..2, deriv f y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
    have habs : 3 / 2 ≤ |y| := by
      by_contra hlt; push Not at hlt; have h := abs_lt.mp hlt; exact hy ⟨by linarith, by linarith⟩
    simp [hsupp_d y habs]
  rw [hL, hR]
  have hIv : Complex.I * (v : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hv)
  let E : ℝ → ℂ := fun y => Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) / (Complex.I * (v : ℂ))
  have hE_deriv : ∀ y ∈ Set.uIcc (-2 : ℝ) 2,
      HasDerivAt E (Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (v : ℂ) * (t : ℂ)) (Complex.I * (v : ℂ)) y := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I * (v : ℂ))
    have h2 := h1.cexp.div_const (Complex.I * (v : ℂ))
    convert h2 using 1
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv
    field_simp [hIv, hvC]
  have hf_deriv : ∀ y ∈ Set.uIcc (-2 : ℝ) 2, HasDerivAt f (deriv f y) y := fun y _ =>
    (hf.differentiable (by decide)).differentiableAt.hasDerivAt
  have hcont_f' : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
  have hcont_E' : Continuous (fun y : ℝ => Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hf_deriv hE_deriv
    (hcont_f'.intervalIntegrable _ _) (hcont_E'.intervalIntegrable _ _)
  have hf2 : f 2 = 0 := hsupp 2 (by norm_num)
  have hfm2 : f (-2) = 0 := hsupp (-2) (by norm_num)
  rw [hf2, hfm2, zero_mul, zero_mul, sub_zero] at hibp
  rw [hibp]
  have hpull : (∫ y in (-2 : ℝ)..2, deriv f y * E y) =
      (1 / (Complex.I * (v : ℂ))) *
        ∫ y in (-2 : ℝ)..2, deriv f y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp [E]
    ring
  rw [hpull]
  ring

lemma lm_M_decay :
    ∃ C_M : ℝ, 0 < C_M ∧ ∀ σ ∈ Set.Icc (0 : ℝ) 3, ∀ v : ℝ,
      ‖lm_M ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤ C_M / (1 + |v|) ^ 3 := by
  have hK : IsCompact (Set.Icc (-2 : ℝ) 2) := isCompact_Icc
  have hc0 : Continuous lm_phi := lm_phi_contDiff.continuous
  have hcd1 : ContDiff ℝ (⊤ : ℕ∞) (deriv lm_phi) := (contDiff_infty_iff_deriv.mp lm_phi_contDiff).2
  have hcd2 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv lm_phi)) := (contDiff_infty_iff_deriv.mp hcd1).2
  have hcd3 : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv (deriv lm_phi))) := (contDiff_infty_iff_deriv.mp hcd2).2
  have hc1 : Continuous (deriv lm_phi) := hcd1.continuous
  have hc2 : Continuous (deriv (deriv lm_phi)) := hcd2.continuous
  have hc3 : Continuous (deriv (deriv (deriv lm_phi))) := hcd3.continuous
  obtain ⟨B₀, hB₀⟩ := hK.exists_bound_of_continuousOn hc0.continuousOn
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hc1.continuousOn
  obtain ⟨B₂, hB₂⟩ := hK.exists_bound_of_continuousOn hc2.continuousOn
  obtain ⟨B₃, hB₃⟩ := hK.exists_bound_of_continuousOn hc3.continuousOn
  set B : ℝ := max (max (max B₀ B₁) (max B₂ B₃)) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB0 : ∀ y ∈ Set.Icc (-2 : ℝ) 2, |lm_phi y| ≤ B := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hB₀ y hy)
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _))
  have hB1 : ∀ y ∈ Set.Icc (-2 : ℝ) 2, |deriv lm_phi y| ≤ B := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hB₁ y hy)
      (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _))
  have hB2 : ∀ y ∈ Set.Icc (-2 : ℝ) 2, |deriv (deriv lm_phi) y| ≤ B := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hB₂ y hy)
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _))
  have hB3 : ∀ y ∈ Set.Icc (-2 : ℝ) 2, |deriv (deriv (deriv lm_phi)) y| ≤ B := fun y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hB₃ y hy)
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _))
  set C₀ : ℝ := 4 * (64 * B * Real.exp 6)
  refine ⟨8 * C₀, by positivity, fun σ hσ v => ?_⟩
  let f₀ : ℝ → ℂ := fun y => ((lm_phi y * Real.exp (σ * y) : ℝ) : ℂ)
  have hM_eq_f₀ : lm_M ((σ : ℂ) + (v : ℂ) * Complex.I) =
      ∫ y : ℝ, f₀ y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) := by
    unfold lm_M
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp [f₀]
    rw [Complex.ofReal_mul, Complex.ofReal_exp]
    have hexp : Complex.exp (((σ : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ)) =
        Complex.exp ((σ : ℂ) * (y : ℂ)) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp, Complex.ofReal_mul]
    ring
  have hf₀_cd : ContDiff ℝ (⊤ : ℕ∞) f₀ :=
    Complex.ofRealCLM.contDiff.comp (lm_phi_contDiff.mul
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)))
  have hf₀_supp : ∀ y : ℝ, 1 ≤ |y| → f₀ y = 0 := fun y hy => by
    simp [f₀, lm_phi_eq_zero_of_abs_ge hy]
  have hbound0 : ‖lm_M ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤ C₀ := by
    rw [lm_M_eq_intervalIntegral]
    have hnorm : ∀ y ∈ Set.uIcc (-2 : ℝ) 2,
        ‖((lm_phi y : ℝ) : ℂ) * Complex.exp (((σ : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ))‖ ≤
          64 * B * Real.exp 6 := by
      intro y hy
      rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hy
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (((σ : ℂ) + (v : ℂ) * Complex.I) * (y : ℂ)).re = σ * y := by simp
      rw [hre]
      have hsy : σ * y ≤ 6 := by nlinarith [hσ.1, hσ.2, hy.1, hy.2]
      have hexp : Real.exp (σ * y) ≤ Real.exp 6 := Real.exp_le_exp.mpr hsy
      have h1 : |lm_phi y| * Real.exp (σ * y) ≤ B * Real.exp 6 :=
        mul_le_mul (hB0 y hy) hexp (Real.exp_pos _).le hB_pos.le
      nlinarith [Real.exp_pos 6]
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-2 : ℝ)) (b := 2)
      (C := 64 * B * Real.exp 6) (fun y hy => hnorm y (Set.uIoc_subset_uIcc hy))
    have hlen : |(2 : ℝ) - (-2 : ℝ)| = 4 := by norm_num
    rw [hlen] at hle
    dsimp [C₀]
    linarith
  by_cases hv : v = 0
  · subst hv
    simp only [abs_zero, add_zero, one_pow, div_one]
    linarith [show 0 < C₀ by positivity]
  · have hstep1 := lm_ibp_exp_I f₀ v hv hf₀_cd hf₀_supp
    have hf1_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv f₀) := (contDiff_infty_iff_deriv.mp hf₀_cd).2
    have hderiv_supp : ∀ g : ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) g → (∀ y : ℝ, 1 ≤ |y| → g y = 0) →
        ∀ y : ℝ, 1 ≤ |y| → deriv g y = 0 := by
      intro g hg hg_supp y hy
      by_cases hy' : 1 < |y|
      · have hev : g =ᶠ[𝓝 y] (fun _ => (0 : ℂ)) := by
          have hopen : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hopen.mem_nhds hy'] with x hx
          exact hg_supp x hx.le
        rw [hev.deriv_eq, deriv_const]
      · have hcont : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg).2.continuous
        have heq1 : |y| = 1 := le_antisymm (not_lt.mp hy') hy
        rcases eq_or_eq_neg_of_abs_eq heq1 with rfl | rfl
        · have hlim : Tendsto (fun n : ℕ => deriv g (1 + 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv g 1)) := by
            have harg : Tendsto (fun n : ℕ => (1 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
              tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            rw [add_zero] at harg
            exact hcont.continuousAt.tendsto.comp harg
          have hzero : ∀ n : ℕ, deriv g (1 + 1 / ((n : ℝ) + 1)) = 0 := fun n => by
            have hgt : (1 : ℝ) < |1 + 1 / ((n : ℝ) + 1)| := by
              rw [abs_of_pos (by positivity)]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
            have hev : g =ᶠ[𝓝 (1 + 1 / ((n : ℝ) + 1))] (fun _ => (0 : ℂ)) := by
              have hopen : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
              filter_upwards [hopen.mem_nhds hgt] with x hx
              exact hg_supp x hx.le
            rw [hev.deriv_eq, deriv_const]
          simp_rw [hzero] at hlim
          exact tendsto_nhds_unique hlim tendsto_const_nhds
        · have hlim : Tendsto (fun n : ℕ => deriv g (-1 - 1 / ((n : ℝ) + 1))) atTop (𝓝 (deriv g (-1))) := by
            have harg : Tendsto (fun n : ℕ => (-1 : ℝ) - 1 / ((n : ℝ) + 1)) atTop (𝓝 (-1 - 0)) :=
              tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
                (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
            rw [sub_zero] at harg
            exact hcont.continuousAt.tendsto.comp harg
          have hzero : ∀ n : ℕ, deriv g (-1 - 1 / ((n : ℝ) + 1)) = 0 := fun n => by
            have hgt : (1 : ℝ) < |-1 - 1 / ((n : ℝ) + 1)| := by
              rw [abs_of_neg (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])]
              linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
            have hev : g =ᶠ[𝓝 (-1 - 1 / ((n : ℝ) + 1))] (fun _ => (0 : ℂ)) := by
              have hopen : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
              filter_upwards [hopen.mem_nhds hgt] with x hx
              exact hg_supp x hx.le
            rw [hev.deriv_eq, deriv_const]
          simp_rw [hzero] at hlim
          exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hf1_supp : ∀ y : ℝ, 1 ≤ |y| → deriv f₀ y = 0 := hderiv_supp f₀ hf₀_cd hf₀_supp
    have hstep2 := lm_ibp_exp_I (deriv f₀) v hv hf1_cd hf1_supp
    have hf2_cd : ContDiff ℝ (⊤ : ℕ∞) (deriv (deriv f₀)) := (contDiff_infty_iff_deriv.mp hf1_cd).2
    have hf2_supp : ∀ y : ℝ, 1 ≤ |y| → deriv (deriv f₀) y = 0 := hderiv_supp (deriv f₀) hf1_cd hf1_supp
    have hstep3 := lm_ibp_exp_I (deriv (deriv f₀)) v hv hf2_cd hf2_supp
    -- Compute deriv^3 f₀ explicitly
    have hd1 : deriv f₀ = fun y => (((deriv lm_phi y + σ * lm_phi y) * Real.exp (σ * y) : ℝ) : ℂ) := by
      ext y
      have h1 : HasDerivAt lm_phi (deriv lm_phi y) y :=
        (lm_phi_contDiff.differentiable (by decide)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => Real.exp (σ * x)) (Real.exp (σ * y) * σ) y := by
        simpa using ((hasDerivAt_id y).const_mul σ).exp
      have h3 := (h1.mul h2).ofReal_comp
      convert h3.deriv using 1
      push_cast; ring
    have hd2 : deriv (deriv f₀) = fun y =>
        (((deriv (deriv lm_phi) y + 2 * σ * deriv lm_phi y + σ ^ 2 * lm_phi y) *
          Real.exp (σ * y) : ℝ) : ℂ) := by
      rw [hd1]
      ext y
      have h1 : HasDerivAt lm_phi (deriv lm_phi y) y :=
        (lm_phi_contDiff.differentiable (by decide)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (deriv lm_phi) (deriv (deriv lm_phi) y) y :=
        (hcd1.differentiable (by decide)).differentiableAt.hasDerivAt
      have h3 : HasDerivAt (fun x : ℝ => Real.exp (σ * x)) (Real.exp (σ * y) * σ) y := by
        simpa using ((hasDerivAt_id y).const_mul σ).exp
      have h4 := ((h2.add (h1.const_mul σ)).mul h3).ofReal_comp
      convert h4.deriv using 1
      simp only [Pi.add_apply]; push_cast; ring
    have hd3 : deriv (deriv (deriv f₀)) = fun y =>
        (((deriv (deriv (deriv lm_phi)) y + 3 * σ * deriv (deriv lm_phi) y +
          3 * σ ^ 2 * deriv lm_phi y + σ ^ 3 * lm_phi y) * Real.exp (σ * y) : ℝ) : ℂ) := by
      rw [hd2]
      ext y
      have h1 : HasDerivAt lm_phi (deriv lm_phi y) y :=
        (lm_phi_contDiff.differentiable (by decide)).differentiableAt.hasDerivAt
      have h2 : HasDerivAt (deriv lm_phi) (deriv (deriv lm_phi) y) y :=
        (hcd1.differentiable (by decide)).differentiableAt.hasDerivAt
      have h3 : HasDerivAt (deriv (deriv lm_phi)) (deriv (deriv (deriv lm_phi)) y) y :=
        (hcd2.differentiable (by decide)).differentiableAt.hasDerivAt
      have h4 : HasDerivAt (fun x : ℝ => Real.exp (σ * x)) (Real.exp (σ * y) * σ) y := by
        simpa using ((hasDerivAt_id y).const_mul σ).exp
      have h5 := (((h3.add (h2.const_mul (2 * σ))).add (h1.const_mul (σ ^ 2))).mul h4).ofReal_comp
      convert h5.deriv using 1
      simp only [Pi.add_apply]; push_cast; ring
    have hbound3 : ‖lm_M ((σ : ℂ) + (v : ℂ) * Complex.I)‖ ≤ C₀ / |v| ^ 3 := by
      rw [hM_eq_f₀, hstep1, hstep2, hstep3]
      have hfactor : -(1 / (Complex.I * (v : ℂ))) * (-(1 / (Complex.I * (v : ℂ))) *
          (-(1 / (Complex.I * (v : ℂ))) *
            ∫ y : ℝ, deriv (deriv (deriv f₀)) y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)))) =
          (-(1 / (Complex.I * (v : ℂ)))) ^ 3 *
            ∫ y : ℝ, deriv (deriv (deriv f₀)) y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) := by
        ring
      rw [hfactor, norm_mul, norm_pow, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I,
        one_mul, Complex.norm_real, Real.norm_eq_abs, one_div, inv_pow]
      have hint_eq : (∫ y : ℝ, deriv (deriv (deriv f₀)) y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))) =
          ∫ y in (-2 : ℝ)..2, deriv (deriv (deriv f₀)) y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
        symm
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
        have habs : 3 / 2 ≤ |y| := by
          by_contra hlt; push Not at hlt; have h := abs_lt.mp hlt; exact hy ⟨by linarith, by linarith⟩
        have hev : deriv (deriv f₀) =ᶠ[𝓝 y] (fun _ => (0 : ℂ)) := by
          have hopen : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
          filter_upwards [hopen.mem_nhds (by linarith : (1 : ℝ) < |y|)] with x hx
          exact hf2_supp x hx.le
        rw [hev.deriv_eq, deriv_const, zero_mul]
      rw [hint_eq]
      have hbd_int : ∀ y ∈ Set.uIcc (-2 : ℝ) 2,
          ‖deriv (deriv (deriv f₀)) y * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))‖ ≤
            64 * B * Real.exp 6 := by
        intro y hy
        rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 2)] at hy
        rw [norm_mul, Complex.norm_exp]
        have him_re : (Complex.I * (v : ℂ) * (y : ℂ)).re = 0 := by simp
        rw [him_re, Real.exp_zero, mul_one, hd3, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (σ * y) ≤ Real.exp 6 := Real.exp_le_exp.mpr (by nlinarith [hσ.1, hσ.2, hy.1, hy.2])
        have hsum : |deriv (deriv (deriv lm_phi)) y + 3 * σ * deriv (deriv lm_phi) y +
            3 * σ ^ 2 * deriv lm_phi y + σ ^ 3 * lm_phi y| ≤ 64 * B := by
          have h1 := abs_add_le (deriv (deriv (deriv lm_phi)) y + 3 * σ * deriv (deriv lm_phi) y +
            3 * σ ^ 2 * deriv lm_phi y) (σ ^ 3 * lm_phi y)
          have h2 := abs_add_le (deriv (deriv (deriv lm_phi)) y + 3 * σ * deriv (deriv lm_phi) y)
            (3 * σ ^ 2 * deriv lm_phi y)
          have h3 := abs_add_le (deriv (deriv (deriv lm_phi)) y) (3 * σ * deriv (deriv lm_phi) y)
          rw [abs_mul, abs_of_nonneg (by nlinarith [hσ.1] : 0 ≤ σ ^ 3)] at h1
          rw [abs_mul, abs_of_nonneg (by nlinarith [hσ.1] : 0 ≤ 3 * σ ^ 2)] at h2
          rw [abs_mul, abs_of_nonneg (by nlinarith [hσ.1] : 0 ≤ 3 * σ)] at h3
          have hσ1 : σ ≤ 3 := hσ.2
          have hσ2 : σ ^ 2 ≤ 9 := by nlinarith [hσ.1, hσ.2]
          have hσ3 : σ ^ 3 ≤ 27 := by nlinarith [hσ.1, hσ.2]
          nlinarith [hB0 y hy, hB1 y hy, hB2 y hy, hB3 y hy, abs_nonneg (lm_phi y),
            abs_nonneg (deriv lm_phi y), abs_nonneg (deriv (deriv lm_phi) y)]
        exact mul_le_mul hsum hexp (Real.exp_pos _).le (by positivity)
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-2 : ℝ)) (b := 2)
        (C := 64 * B * Real.exp 6) (fun y hy => hbd_int y (Set.uIoc_subset_uIcc hy))
      have hlen : |(2 : ℝ) - (-2 : ℝ)| = 4 := by norm_num
      rw [hlen] at hle
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by dsimp [C₀]; linarith) (by positivity)
    have hpoly : (1 + |v|) ^ 3 ≤ 4 * (1 + |v| ^ 3) := by
      have : 0 ≤ 3 * (|v| - 1) ^ 2 * (|v| + 1) := by positivity
      linarith
    have hcomb : ‖lm_M ((σ : ℂ) + (v : ℂ) * Complex.I)‖ * (1 + |v| ^ 3) ≤ 2 * C₀ := by
      have h1 : ‖lm_M ((σ : ℂ) + (v : ℂ) * Complex.I)‖ * |v| ^ 3 ≤ C₀ :=
        (le_div_iff₀ (pow_pos (abs_pos.mpr hv) 3)).mp hbound3
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    have h1 := mul_le_mul_of_nonneg_left hpoly (norm_nonneg (lm_M ((σ : ℂ) + (v : ℂ) * Complex.I)))
    nlinarith

lemma lm_integrable_inv_one_add_abs_sq :
    Integrable (fun v : ℝ => (1 : ℝ) / (1 + |v|) ^ 2) := by
  have hcont : Continuous (fun v : ℝ => (1 : ℝ) / (1 + |v|) ^ 2) :=
    continuous_const.div ((continuous_const.add continuous_abs).pow 2)
      (fun v => (pow_pos (by linarith [abs_nonneg v] : (0 : ℝ) < 1 + |v|) 2).ne')
  refine integrable_inv_one_add_sq.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity), one_div]
  refine inv_anti₀ (by positivity) ?_
  have hsq : |v| ^ 2 = v ^ 2 := sq_abs v
  nlinarith [abs_nonneg v]

lemma lm_integral_inv_one_add_abs_sq_le :
    (∫ v : ℝ, (1 : ℝ) / (1 + |v|) ^ 2) ≤ Real.pi := by
  rw [← integral_univ_inv_one_add_sq]
  refine integral_mono lm_integrable_inv_one_add_abs_sq integrable_inv_one_add_sq fun v => ?_
  rw [one_div]
  refine inv_anti₀ (by positivity) ?_
  have hsq : |v| ^ 2 = v ^ 2 := sq_abs v
  nlinarith [abs_nonneg v]

def lm_g2 (z : ℝ) : ℂ := ((lm_phi z * Real.exp (2 * z) : ℝ) : ℂ)

lemma lm_fourier_g2_eq (ξ : ℝ) :
    𝓕 lm_g2 ξ = lm_M ((2 : ℂ) + (-(2 * Real.pi * ξ) : ℝ) * Complex.I) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold lm_M
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only [lm_g2]
  rw [smul_eq_mul, Complex.ofReal_mul (lm_phi z), Complex.ofReal_exp]
  have hexp : Complex.exp (((2 : ℂ) + ((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I) * (z : ℂ)) =
      Complex.exp (((-2 * Real.pi * z * ξ : ℝ) : ℂ) * Complex.I) * Complex.exp ((2 * z : ℝ) : ℂ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  ring

set_option maxHeartbeats 800000 in
lemma lm_mellin_pointwise (y : ℝ) :
    ((lm_phi y * Real.exp (2 * y) : ℝ) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ v : ℝ, lm_M ((2 : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (-(v : ℂ) * Complex.I * (y : ℂ)) := by
  have hg₂_cont : Continuous lm_g2 :=
    Complex.continuous_ofReal.comp (lm_phi_contDiff.continuous.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hg₂_supp : HasCompactSupport lm_g2 := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro z hz
    by_contra hnot
    have habs : 1 ≤ |z| := by
      by_contra hlt; push Not at hlt; have h := abs_lt.mp hlt
      exact hnot ⟨h.1.le, h.2.le⟩
    exact hz (by simp [lm_g2, lm_phi_eq_zero_of_abs_ge habs])
  have hg₂_int : Integrable lm_g2 := hg₂_cont.integrable_of_hasCompactSupport hg₂_supp
  obtain ⟨C_M, hCM, hdecay⟩ := lm_M_decay
  have hFg₂_int : Integrable (𝓕 lm_g2) := by
    rw [funext lm_fourier_g2_eq]
    have hcont : Continuous (fun ξ : ℝ => lm_M ((2 : ℂ) + (-(2 * Real.pi * ξ) : ℝ) * Complex.I)) :=
      lm_M_differentiable.continuous.comp
        (continuous_const.add ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).neg)).mul continuous_const))
    have hdom : Integrable (fun ξ : ℝ => C_M * ((1 : ℝ) / (1 + |ξ|) ^ 2)) :=
      lm_integrable_inv_one_add_abs_sq.const_mul C_M
    refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
    have h1 := hdecay 2 (by norm_num) (-(2 * Real.pi * ξ))
    have habs : |-(2 * Real.pi * ξ)| = 2 * Real.pi * |ξ| := by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [habs] at h1
    have hge : 1 + |ξ| ≤ 1 + 2 * Real.pi * |ξ| := by
      have : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
      nlinarith [abs_nonneg ξ]
    have hpow : (1 + |ξ|) ^ 2 ≤ (1 + 2 * Real.pi * |ξ|) ^ 3 := by
      have hsq : (1 + |ξ|) ^ 2 ≤ (1 + 2 * Real.pi * |ξ|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hge 2
      have hge1 : 1 ≤ 1 + 2 * Real.pi * |ξ| := by
        nlinarith [Real.pi_pos, abs_nonneg ξ]
      nlinarith [sq_nonneg (1 + 2 * Real.pi * |ξ|)]
    calc ‖lm_M ((2 : ℂ) + ((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I)‖
        ≤ C_M / (1 + 2 * Real.pi * |ξ|) ^ 3 := h1
      _ ≤ C_M / (1 + |ξ|) ^ 2 := div_le_div_of_nonneg_left hCM.le (by positivity) hpow
      _ = C_M * (1 / (1 + |ξ|) ^ 2) := by ring
  have hinv : 𝓕⁻ (𝓕 lm_g2) y = lm_g2 y :=
    hg₂_int.fourierInv_fourier_eq hFg₂_int hg₂_cont.continuousAt
  have h1 : lm_g2 y =
      ∫ ξ : ℝ, Complex.exp (((-2 * Real.pi * ξ * (-y) : ℝ) : ℂ) * Complex.I) • 𝓕 lm_g2 ξ := by
    rw [← hinv, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  have h2 : (∫ ξ : ℝ, Complex.exp (((-2 * Real.pi * ξ * (-y) : ℝ) : ℂ) * Complex.I) • 𝓕 lm_g2 ξ) =
      ∫ ξ : ℝ, lm_M ((2 : ℂ) + (-(2 * Real.pi * ξ) : ℝ) * Complex.I) *
        Complex.exp (((-2 * Real.pi * ξ * (-y) : ℝ) : ℂ) * Complex.I) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [smul_eq_mul, lm_fourier_g2_eq, mul_comm]
  have h3 : (∫ ξ : ℝ, lm_M ((2 : ℂ) + (-(2 * Real.pi * ξ) : ℝ) * Complex.I) *
        Complex.exp (((-2 * Real.pi * ξ * (-y) : ℝ) : ℂ) * Complex.I)) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ v : ℝ, lm_M ((2 : ℂ) + (-(2 * Real.pi * (-(1 / (2 * Real.pi)) * v)) : ℝ) * Complex.I) *
          Complex.exp (((-2 * Real.pi * (-(1 / (2 * Real.pi)) * v) * (-y) : ℝ) : ℂ) * Complex.I) := by
    have hsub := Measure.integral_comp_mul_left
      (g := fun ξ : ℝ => lm_M ((2 : ℂ) + (-(2 * Real.pi * ξ) : ℝ) * Complex.I) *
        Complex.exp (((-2 * Real.pi * ξ * (-y) : ℝ) : ℂ) * Complex.I))
      (-(1 / (2 * Real.pi) : ℝ))
    have habs_inv : |(-(1 / (2 * Real.pi) : ℝ))⁻¹| = 2 * Real.pi := by
      rw [inv_neg, abs_neg, one_div, inv_inv, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [habs_inv, Complex.real_smul] at hsub
    have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    rw [hsub, Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc, one_div_mul_cancel hpi_ne, one_mul]
  have h4 : (1 / (2 * Real.pi : ℂ)) *
        (∫ v : ℝ, lm_M ((2 : ℂ) + (-(2 * Real.pi * (-(1 / (2 * Real.pi)) * v)) : ℝ) * Complex.I) *
          Complex.exp (((-2 * Real.pi * (-(1 / (2 * Real.pi)) * v) * (-y) : ℝ) : ℂ) * Complex.I)) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ v : ℝ, lm_M ((2 : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (-(v : ℂ) * Complex.I * (y : ℂ)) := by
    apply congrArg ((1 / (2 * Real.pi : ℂ)) * ·)
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    have hv1 : -(2 * Real.pi * (-(1 / (2 * Real.pi)) * v)) = v := by
      field_simp [Real.pi_pos.ne']
    have hv2 : -2 * Real.pi * (-(1 / (2 * Real.pi)) * v) * (-y) = -v * y := by
      field_simp [Real.pi_pos.ne']
    rw [hv1, hv2]
    have harg : ((-v * y : ℝ) : ℂ) * Complex.I = -(v : ℂ) * Complex.I * (y : ℂ) := by
      push_cast; ring
    rw [harg]
  change lm_g2 y = _
  exact h1.trans (h2.trans (h3.trans h4))

set_option maxHeartbeats 800000 in
lemma lm_mellin_inversion {N : ℕ} (hN : 2 ≤ N) (τ : ℝ) :
    gmSmoothW N τ =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ u : ℝ, lm_M ((2 : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((2 : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
          riemannZeta ((2 : ℂ) + (u : ℂ) * Complex.I) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  -- Express gmSmoothW N τ as a tsum over all n : ℕ (shifted by n + 1)
  have hW_tsum : gmSmoothW N τ =
      ∑' k : ℕ, ((gmBump (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ)) := by
    have hzero : ∀ k : ℕ, k ∉ Finset.range (3 * N) →
        ((gmBump (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ)) = 0 := by
      intro k hk
      rw [Finset.mem_range, not_lt] at hk
      have hge : (5 / 2 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (N : ℝ) := by
        rw [le_div_iff₀ hN_pos]
        have hk' : (3 * N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        push_cast
        linarith
      have hnot : ((k + 1 : ℕ) : ℝ) / (N : ℝ) ∉ Set.Ioo (1 / 2 : ℝ) (5 / 2) := fun h => by linarith [h.2]
      rw [gmBump_eq_zero_of_not_mem_Ioo hnot]
      simp
    rw [tsum_eq_sum hzero]
    unfold gmSmoothW
    refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
    · intro n hn
      rw [Finset.mem_Icc] at hn
      rw [Finset.mem_range]; omega
    · intro n₁ hn₁ n₂ hn₂ heq
      rw [Finset.mem_Icc] at hn₁ hn₂; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro n hn
      rw [Finset.mem_Icc] at hn
      have : n - 1 + 1 = n := by omega
      simp [this]
  -- Rewrite each term k using lm_mellin_pointwise at y = log ((k + 1) / N)
  have hterm : ∀ k : ℕ,
      ((gmBump (((k + 1 : ℕ) : ℝ) / (N : ℝ)) ^ 2 : ℝ) : ℂ) *
        Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ)) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ v : ℝ, lm_M ((2 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
          ((1 : ℂ) / ((k : ℂ) + 1) ^ ((2 : ℂ) + ((v - τ : ℝ) : ℂ) * Complex.I)) := by
    intro k
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    set x : ℝ := ((k + 1 : ℕ) : ℝ) / (N : ℝ)
    have hx_pos : 0 < x := div_pos hk_pos hN_pos
    have hpt := lm_mellin_pointwise (Real.log x)
    have hphi_eq : lm_phi (Real.log x) = gmBump x ^ 2 := by
      simp [lm_phi, Real.exp_log hx_pos]
    have hexp2 : Real.exp (2 * Real.log x) = x ^ 2 := by
      rw [mul_comm, Real.exp_mul, Real.exp_log hx_pos, Real.rpow_two]
    rw [hphi_eq, hexp2] at hpt
    have hx_ne : ((x : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hx_pos.ne')
    have hmul := congrArg (fun z : ℂ =>
      z * ((x : ℂ) ^ 2)⁻¹ * Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ))) hpt
    have hlhs : ((gmBump x ^ 2 * x ^ 2 : ℝ) : ℂ) * ((x : ℂ) ^ 2)⁻¹ = ((gmBump x ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [mul_assoc, mul_inv_cancel₀ hx_ne, mul_one]
    rw [hlhs] at hmul
    rw [hmul]
    have hpull : (1 / (2 * Real.pi : ℂ)) *
        (∫ v : ℝ, lm_M ((2 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (-(v : ℂ) * Complex.I * (Real.log x : ℂ))) *
        ((x : ℂ) ^ 2)⁻¹ * Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ)) =
        (1 / (2 * Real.pi : ℂ)) *
          ∫ v : ℝ, lm_M ((2 : ℂ) + (v : ℂ) * Complex.I) *
            Complex.exp (-(v : ℂ) * Complex.I * (Real.log x : ℂ)) *
            ((x : ℂ) ^ 2)⁻¹ * Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ)) := by
      rw [mul_assoc (1 / (2 * Real.pi : ℂ)), mul_assoc (1 / (2 * Real.pi : ℂ))]
      congr 1
      rw [← integral_mul_const, ← integral_mul_const]
    rw [hpull]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    have hlogx : Real.log x = Real.log ((k + 1 : ℕ) : ℝ) - Real.log (N : ℝ) :=
      Real.log_div hk_pos.ne' hN_pos.ne'
    have hx_inv : ((x : ℂ) ^ 2)⁻¹ =
        Complex.exp ((2 : ℂ) * (Real.log (N : ℝ) : ℂ)) *
          Complex.exp (-(2 : ℂ) * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ)) := by
      have h1 : Complex.exp ((2 : ℂ) * (Real.log (N : ℝ) : ℂ)) = ((N : ℝ) : ℂ) ^ 2 := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
          mul_comm, Real.exp_mul, Real.exp_log hN_pos, Real.rpow_two, Complex.ofReal_pow]
      have h2 : Complex.exp (-(2 : ℂ) * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ)) =
          ((((k + 1 : ℕ) : ℝ) : ℂ) ^ 2)⁻¹ := by
        rw [neg_mul, Complex.exp_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
          ← Complex.ofReal_exp, mul_comm, Real.exp_mul, Real.exp_log hk_pos, Real.rpow_two,
          Complex.ofReal_pow]
      rw [h1, h2]
      dsimp [x]
      push_cast
      have hNne : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hkne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast hk_pos.ne'
      field_simp [hNne, hkne]
    have hcpow : (1 : ℂ) / ((k : ℂ) + 1) ^ ((2 : ℂ) + ((v - τ : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((2 : ℂ) + ((v - τ : ℝ) : ℂ) * Complex.I) * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ)) := by
      have hkne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast hk_pos.ne'
      rw [Complex.cpow_def_of_ne_zero hkne, one_div, ← Complex.exp_neg]
      have hlogk : Complex.log ((k : ℂ) + 1) = (Real.log ((k + 1 : ℕ) : ℝ) : ℂ) := by
        rw [show ((k : ℂ) + 1) = (((k + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_log hk_pos.le]
      rw [hlogk]
      congr 1; ring
    dsimp only
    rw [hlogx, hx_inv, hcpow]
    have hcombine :
        Complex.exp (-(v : ℂ) * Complex.I * ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (N : ℝ) : ℝ) : ℂ)) *
          (Complex.exp ((2 : ℂ) * (Real.log (N : ℝ) : ℂ)) *
            Complex.exp (-(2 : ℂ) * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ))) *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ)) =
        Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
          Complex.exp (-((2 : ℂ) + ((v - τ : ℝ) : ℂ) * Complex.I) * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc lm_M ((2 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (-(v : ℂ) * Complex.I * ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (N : ℝ) : ℝ) : ℂ)) *
          (Complex.exp ((2 : ℂ) * (Real.log (N : ℝ) : ℂ)) *
            Complex.exp (-(2 : ℂ) * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ))) *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ))
        = lm_M ((2 : ℂ) + (v : ℂ) * Complex.I) *
            (Complex.exp (-(v : ℂ) * Complex.I * ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (N : ℝ) : ℝ) : ℂ)) *
            (Complex.exp ((2 : ℂ) * (Real.log (N : ℝ) : ℂ)) *
              Complex.exp (-(2 : ℂ) * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ))) *
            Complex.exp ((τ : ℂ) * Complex.I * (Real.log ((k + 1 : ℕ) : ℝ) : ℂ))) := by ring
      _ = _ := by rw [hcombine]; ring
  rw [hW_tsum]
  simp_rw [hterm]
  rw [tsum_mul_left]
  congr 1
  -- Swap tsum and integral via integral_tsum
  obtain ⟨C_M, hCM, hdecay⟩ := lm_M_decay
  let F : ℕ → ℝ → ℂ := fun k v =>
    lm_M ((2 : ℂ) + (v : ℂ) * Complex.I) *
      Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
      ((1 : ℂ) / ((k : ℂ) + 1) ^ ((2 : ℂ) + ((v - τ : ℝ) : ℂ) * Complex.I))
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k => by
    have hc1 : Continuous (fun v : ℝ => lm_M ((2 : ℂ) + (v : ℂ) * Complex.I)) :=
      lm_M_differentiable.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hc2 : Continuous (fun v : ℝ => Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) *
        (Real.log (N : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).mul continuous_const)
    have hkne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < (k : ℝ) + 1).ne'
    have hc3 : Continuous (fun v : ℝ => (1 : ℂ) / ((k : ℂ) + 1) ^ ((2 : ℂ) + ((v - τ : ℝ) : ℂ) * Complex.I)) :=
      continuous_const.div
        (Continuous.const_cpow (continuous_const.add
          ((Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)).mul continuous_const))
          (Or.inl hkne))
        (fun v => by rw [Complex.cpow_def_of_ne_zero hkne]; exact Complex.exp_ne_zero _)
    exact ((hc1.mul hc2).mul hc3).aestronglyMeasurable
  have hF_norm : ∀ k : ℕ, ∀ v : ℝ,
      ‖F k v‖ ≤ (C_M * (N : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2)) * (1 / (1 + |v|) ^ 2) := by
    intro k v
    have hM := hdecay 2 (by norm_num) v
    have hNexp : ‖Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ))‖ = (N : ℝ) ^ 2 := by
      rw [Complex.norm_exp]
      have hre : (((2 : ℂ) + (v : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)).re = 2 * Real.log (N : ℝ) :=
        by simpa using lm_re_add_mul_I_mul_ofReal 2 v (Real.log (N : ℝ))
      rw [hre, mul_comm, Real.exp_mul, Real.exp_log hN_pos, Real.rpow_two]
    have hcp : ‖(1 : ℂ) / ((k : ℂ) + 1) ^ ((2 : ℂ) + ((v - τ : ℝ) : ℂ) * Complex.I)‖ =
        1 / ((k + 1 : ℝ) ^ 2) := by
      have hk_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      rw [norm_div, norm_one, show ((k : ℂ) + 1) = ((k + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
      have hre : ((2 : ℂ) + ((v - τ : ℝ) : ℂ) * Complex.I).re = 2 := by simp
      rw [hre, Real.rpow_two]
    have hpow : (1 + |v|) ^ 2 ≤ (1 + |v|) ^ 3 := by
      nlinarith [show 1 ≤ 1 + |v| by linarith [abs_nonneg v], sq_nonneg (1 + |v|)]
    dsimp [F]
    rw [norm_mul, norm_mul, hNexp, hcp]
    calc ‖lm_M ((2 : ℂ) + (v : ℂ) * Complex.I)‖ * (N : ℝ) ^ 2 * (1 / (k + 1 : ℝ) ^ 2)
        ≤ (C_M / (1 + |v|) ^ 3) * (N : ℝ) ^ 2 * (1 / (k + 1 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hM (by positivity)) (by positivity)
      _ ≤ (C_M / (1 + |v|) ^ 2) * (N : ℝ) ^ 2 * (1 / (k + 1 : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hCM.le (by positivity) hpow) (by positivity)) (by positivity)
      _ = (C_M * (N : ℝ) ^ 2 / (k + 1 : ℝ) ^ 2) * (1 / (1 + |v|) ^ 2) := by ring
  have hlintegral_ne_top : (∑' k : ℕ, ∫⁻ v : ℝ, ‖F k v‖ₑ) ≠ ⊤ := by
    have hI_lt : (∫⁻ v : ℝ, ENNReal.ofReal (1 / (1 + |v|) ^ 2)) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => by positivity)).mp
        lm_integrable_inv_one_add_abs_sq.hasFiniteIntegral
    have hterm_le : ∀ k : ℕ, (∫⁻ v : ℝ, ‖F k v‖ₑ) ≤
        ENNReal.ofReal (C_M * (N : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2)) *
          ∫⁻ v : ℝ, ENNReal.ofReal (1 / (1 + |v|) ^ 2) := by
      intro k
      calc ∫⁻ v : ℝ, ‖F k v‖ₑ
          ≤ ∫⁻ v : ℝ, ENNReal.ofReal ((C_M * (N : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2)) *
              (1 / (1 + |v|) ^ 2)) := by
            refine lintegral_mono fun v => ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (hF_norm k v)
        _ = ∫⁻ v : ℝ, ENNReal.ofReal (C_M * (N : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2)) *
              ENNReal.ofReal (1 / (1 + |v|) ^ 2) := by
            congr 1; ext v; exact ENNReal.ofReal_mul (by positivity)
        _ = ENNReal.ofReal (C_M * (N : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2)) *
              ∫⁻ v : ℝ, ENNReal.ofReal (1 / (1 + |v|) ^ 2) := by
            have hmeas : Measurable (fun v : ℝ => (1 : ℝ) / (1 + |v|) ^ 2) :=
              (continuous_const.div ((continuous_const.add continuous_abs).pow 2)
                (fun v => (pow_pos (by linarith [abs_nonneg v] : (0 : ℝ) < 1 + |v|) 2).ne')).measurable
            exact lintegral_const_mul _ hmeas.ennreal_ofReal
    have hsum_real : Summable (fun k : ℕ => C_M * (N : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2)) := by
      have h := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
        (add_left_injective 1)
      have h1 : Summable (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℝ) ^ 2)) :=
        h.congr fun k => by simp [Function.comp, one_div]
      exact (h1.mul_left (C_M * (N : ℝ) ^ 2)).congr fun k => by ring
    have hsum_enn : (∑' k : ℕ, ENNReal.ofReal (C_M * (N : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_real]
      exact ENNReal.ofReal_lt_top
    have htot : (∑' k : ℕ, ∫⁻ v : ℝ, ‖F k v‖ₑ) ≤
        (∑' k : ℕ, ENNReal.ofReal (C_M * (N : ℝ) ^ 2 / ((k + 1 : ℝ) ^ 2))) *
          ∫⁻ v : ℝ, ENNReal.ofReal (1 / (1 + |v|) ^ 2) := by
      rw [← ENNReal.tsum_mul_right]
      exact tsum_le_tsum hterm_le
    exact ne_of_lt (lt_of_le_of_lt htot (ENNReal.mul_lt_top hsum_enn hI_lt))
  rw [← integral_tsum hF_meas hlintegral_ne_top]
  have hzeta_sum : ∀ v : ℝ, (∑' k : ℕ, F k v) =
      lm_M ((2 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
        riemannZeta ((2 : ℂ) + ((v - τ : ℝ) : ℂ) * Complex.I) := by
    intro v
    dsimp [F]
    rw [tsum_mul_left]
    congr 1
    have hre : (1 : ℝ) < ((2 : ℂ) + ((v - τ : ℝ) : ℂ) * Complex.I).re := by simp
    exact (zeta_eq_tsum_one_div_nat_add_one_cpow hre).symm
  simp_rw [hzeta_sum]
  -- Shift v = u + τ
  have hshift := integral_add_right_eq_self (μ := volume)
    (fun u : ℝ => lm_M ((2 : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 : ℂ) + ((u + τ : ℝ) : ℂ) * Complex.I) * (Real.log (N : ℝ) : ℂ)) *
      riemannZeta ((2 : ℂ) + (u : ℂ) * Complex.I)) (-τ)
  rw [← hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  dsimp only
  have h1 : a + -τ + τ = a := by ring
  have h2 : a + -τ = a - τ := by ring
  rw [h1, h2]


end
end GMProof
