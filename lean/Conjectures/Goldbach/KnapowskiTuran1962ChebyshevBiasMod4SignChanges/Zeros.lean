import Conjectures.Goldbach.KnapowskiTuran1962ChebyshevBiasMod4SignChanges.Character

/-!
Adapted from Pedro Bessa's Littlewood sign changes proof in open-math-agents,
proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean at
5ae6bc7d9f7b5f37d71c45f3ae45f00c32ac5bd5. Copyright Guillaume Baud and
Left to Solve contributors. SPDX-License-Identifier: Apache-2.0.
Split into modules and adapted to version 4.36.0 and the frozen statement.
See the Apache License, Version 2.0 in the repository root.
-/

open Complex Real Filter Finset MeasureTheory Topology
open scoped ComplexConjugate

namespace GoldbachChebyshevModFour

lemma harnack_zero_lower_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) (hF0 : F 0 ≠ 0)
    {ρ r M : ℝ} (hr0 : 0 < r) (hrρ : r < ρ) {w : ℂ} (hw_norm : ‖w‖ = r) (hFw : F w ≠ 0)
    (hFsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, F z ≠ 0)
    (_hM1 : 1 ≤ M) (hFM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖F z‖ ≤ M) :
    ((ρ + r) / (ρ - r)) * Real.log ‖F w‖ - (2 * r / (ρ - r)) * Real.log M ≤
      Real.log ‖F 0‖ +
        ∑ᶠ u, (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) u : ℝ) * Real.log (ρ / ‖u‖) := by
  have hρ : 0 < ρ := hr0.trans hrρ
  have hF_an : AnalyticOnNhd ℂ F (Metric.closedBall (0 : ℂ) ρ) :=
    (hF.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hF_ord_ne_top : ∀ u : Metric.closedBall (0 : ℂ) ρ, meromorphicOrderAt F u ≠ ⊤ := by
    have h0_mem : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) ρ := Metric.mem_closedBall_self hρ.le
    have hnot : ∃ u : Metric.closedBall (0 : ℂ) ρ, meromorphicOrderAt F u ≠ ⊤ :=
      ⟨⟨0, h0_mem⟩, by
        rw [(hF_an 0 h0_mem).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hF0]
        exact WithTop.coe_ne_top⟩
    exact (hF_an.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
      (Metric.isConnected_closedBall hρ.le)).mp hnot
  obtain ⟨h, D⟩ := hF_an.meromorphicOn.exists_ecanonicalDecomp hF_ord_ne_top
  have hdiv_sph : MeromorphicOn.divisor F (Metric.sphere (0 : ℂ) ρ) = 0 := by
    ext z
    by_cases hz : z ∈ Metric.sphere (0 : ℂ) ρ
    · rw [MeromorphicOn.divisor_apply (hF_an.meromorphicOn.mono_set Metric.sphere_subset_closedBall) hz,
        (hF_an z (Metric.sphere_subset_closedBall hz)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hFsphere z hz)]
      simp
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz]
  have hlog_h_sph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, Real.log ‖h z‖ = Real.log ‖F z‖ := by
    intro z hz
    have hord : meromorphicOrderAt F z = 0 :=
      (hF_an z (Metric.sphere_subset_closedBall hz)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr (hFsphere z hz)
    have heq := D.log_norm_eq (Metric.sphere_subset_closedBall hz) hord hρ
    rw [hdiv_sph] at heq
    have hsum0 : ∑ᶠ i, (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i : ℝ) *
        Real.log ‖Complex.canonicalFactor ρ i z‖ = 0 := by
      refine finsum_eq_zero_of_forall_eq_zero fun i ↦ ?_
      by_cases hi : MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i = 0
      · simp [hi]
      · have hi_mem : i ∈ Metric.ball (0 : ℂ) ρ :=
          (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ)).supportWithinDomain hi
        rw [Complex.norm_canonicalFactor_eval_circle_eq_one hi_mem hz, Real.log_one, mul_zero]
    rw [hsum0, (hF_an z (Metric.sphere_subset_closedBall hz)).meromorphicTrailingCoeffAt_of_ne_zero
      (hFsphere z hz)] at heq
    simpa using heq
  let u : ℂ → ℝ := fun z ↦ Real.log M - Real.log ‖h z‖
  have hu_harm : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall (0 : ℂ) ρ) := by
    intro z hz
    have h1 : InnerProductSpace.HarmonicAt (fun _ : ℂ ↦ Real.log M) z :=
      InnerProductSpace.harmonicAt_const (Real.log M)
    have h2 : InnerProductSpace.HarmonicAt (fun x ↦ Real.log ‖h x‖) z :=
      (D.analyticOnNhd z hz).harmonicAt_log_norm (D.ne_zero z hz)
    exact h1.sub h2
  have hu_sph_nn : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, 0 ≤ u z := by
    intro z hz
    dsimp only [u]
    rw [hlog_h_sph z hz]
    exact sub_nonneg.mpr (Real.log_le_log (norm_pos_iff.mpr (hFsphere z hz)) (hFM z hz))
  have hw_ball : w ∈ Metric.ball (0 : ℂ) ρ := by rw [mem_ball_zero_iff, hw_norm]; exact hrρ
  have hpois := hu_harm.circleAverage_re_herglotzRieszKernel_smul hw_ball
  have hmvp : Real.circleAverage u (0 : ℂ) ρ = u 0 := by
    have hu_harm' : InnerProductSpace.HarmonicOnNhd u (Metric.closedBall (0 : ℂ) |ρ|) := by
      rwa [abs_of_pos hρ]
    exact hu_harm'.circleAverage_eq
  have hu_cont : ContinuousOn u (Metric.sphere (0 : ℂ) |ρ|) := by
    rw [abs_of_pos hρ]
    exact fun z hz ↦ (hu_harm z (Metric.sphere_subset_closedBall hz)).1.continuousAt.continuousWithinAt
  have hkern_cont : ContinuousOn (Complex.re ∘ herglotzRieszKernel 0 w) (Metric.sphere (0 : ℂ) |ρ|) := by
    rw [abs_of_pos hρ]
    intro z hz
    have hzw : z - w ≠ 0 := by
      intro h0
      have : z = w := sub_eq_zero.mp h0
      rw [this, mem_sphere_zero_iff_norm, hw_norm] at hz; linarith
    have hi : ContinuousAt (fun x : ℂ ↦ x) z := continuousAt_id
    have hw : ContinuousAt (fun _ : ℂ ↦ w) z := continuousAt_const
    have hquot : ContinuousAt (fun x : ℂ ↦ (x + w) / (x - w)) z :=
      (hi.add hw).div (hi.sub hw) hzw
    have hc : ContinuousAt (fun x ↦ ((x + w) / (x - w)).re) z :=
      Complex.continuous_re.continuousAt.comp hquot
    simpa [Function.comp_def, herglotzRieszKernel_def] using hc.continuousWithinAt
  have hharnack : ((ρ - r) / (ρ + r)) * u 0 ≤ u w := by
    rw [← hpois, ← hmvp, ← smul_eq_mul, ← Real.circleAverage_smul]
    refine Real.circleAverage_mono ((hu_cont.circleIntegrable').smul _)
      ((hkern_cont.smul hu_cont).circleIntegrable') fun z hz ↦ ?_
    rw [abs_of_pos hρ] at hz
    simp only [Pi.smul_apply, smul_eq_mul]
    have hk := re_herglotzRieszKernel_ge hw_ball hz
    rw [hw_norm] at hk
    exact mul_le_mul_of_nonneg_right hk (hu_sph_nn z hz)
  have hrear : ((ρ + r) / (ρ - r)) * Real.log ‖h w‖ - (2 * r / (ρ - r)) * Real.log M ≤ Real.log ‖h 0‖ := by
    have hpos1 : 0 < ρ - r := sub_pos.mpr hrρ
    have hpos2 : 0 < ρ + r := by linarith
    have hmul : u 0 ≤ ((ρ + r) / (ρ - r)) * u w := by
      have h1 := mul_le_mul_of_nonneg_left hharnack (show 0 ≤ (ρ + r) / (ρ - r) by positivity)
      have hcancel : ((ρ + r) / (ρ - r)) * (((ρ - r) / (ρ + r)) * u 0) = u 0 := by field_simp
      rwa [hcancel] at h1
    dsimp only [u] at hmul
    have hcoef : ((ρ + r) / (ρ - r)) - 1 = 2 * r / (ρ - r) := by field_simp; ring
    linarith [show ((ρ + r) / (ρ - r)) * (Real.log M - Real.log ‖h w‖) =
      (1 + 2 * r / (ρ - r)) * Real.log M - ((ρ + r) / (ρ - r)) * Real.log ‖h w‖ by
      rw [← hcoef]; ring]
  have hhw_ge : Real.log ‖F w‖ ≤ Real.log ‖h w‖ := by
    have hordw : meromorphicOrderAt F w = 0 :=
      (hF_an w (Metric.ball_subset_closedBall hw_ball)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hFw
    have heq := D.log_norm_eq (Metric.ball_subset_closedBall hw_ball) hordw hρ
    rw [hdiv_sph,
      (hF_an w (Metric.ball_subset_closedBall hw_ball)).meromorphicTrailingCoeffAt_of_ne_zero hFw] at heq
    have hsum_nn : 0 ≤ ∑ᶠ i, (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i : ℝ) *
        Real.log ‖Complex.canonicalFactor ρ i w‖ := by
      refine finsum_nonneg fun i ↦ ?_
      by_cases hi : MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i = 0
      · simp [hi]
      · have hi_mem : i ∈ Metric.ball (0 : ℂ) ρ :=
          (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ)).supportWithinDomain hi
        have hwi : w ≠ i := by
          rintro rfl
          have : MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) w = 0 := by
            rw [MeromorphicOn.divisor_apply (hF_an.meromorphicOn.mono_set Metric.ball_subset_closedBall) hw_ball,
              hordw]; simp
          exact hi this
        have hdiv_nn : (0 : ℤ) ≤ MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i :=
          MeromorphicOn.AnalyticOnNhd.divisor_nonneg (hF_an.mono Metric.ball_subset_closedBall) i
        have hdiv_nnR : (0 : ℝ) ≤ (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i : ℝ) := by
          exact_mod_cast hdiv_nn
        have hlog_nn : 0 ≤ Real.log ‖Complex.canonicalFactor ρ i w‖ :=
          Real.log_nonneg (one_le_norm_canonicalFactor hi_mem (Metric.ball_subset_closedBall hw_ball) hwi)
        exact mul_nonneg hdiv_nnR hlog_nn
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, Int.cast_zero, zero_mul,
      finsum_zero, sub_zero] at heq
    linarith
  have hh0_eq : Real.log ‖h 0‖ =
      Real.log ‖F 0‖ +
        ∑ᶠ i, (MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i : ℝ) * Real.log (ρ / ‖i‖) := by
    have hord0 : meromorphicOrderAt F 0 = 0 :=
      (hF_an 0 (Metric.mem_closedBall_self hρ.le)).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hF0
    have heq := D.log_norm_eq (Metric.mem_closedBall_self hρ.le) hord0 hρ
    rw [hdiv_sph,
      (hF_an 0 (Metric.mem_closedBall_self hρ.le)).meromorphicTrailingCoeffAt_of_ne_zero hF0] at heq
    simp only [Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, Int.cast_zero, zero_mul,
      finsum_zero, sub_zero] at heq
    rw [heq, add_comm]
    congr 1
    refine finsum_congr fun i ↦ ?_
    by_cases hi : MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) i = 0
    · simp [hi]
    · have hi_ne0 : i ≠ 0 := by
        rintro rfl
        have : MeromorphicOn.divisor F (Metric.ball (0 : ℂ) ρ) 0 = 0 := by
          rw [MeromorphicOn.divisor_apply (hF_an.meromorphicOn.mono_set Metric.ball_subset_closedBall)
            (Metric.mem_ball_self hρ), hord0]; simp
        exact hi this
      have hcf0 : ‖Complex.canonicalFactor ρ i 0‖ = ρ / ‖i‖ := by
        rw [Complex.canonicalFactor_apply, mul_zero, sub_zero, zero_sub, mul_neg, norm_div,
          norm_neg, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
        have hi0 : ‖i‖ ≠ 0 := norm_ne_zero_iff.mpr hi_ne0
        field_simp [hρ.ne', hi0]
      rw [hcf0]
  have hpos_coef : 0 ≤ (ρ + r) / (ρ - r) := by
    have : 0 < ρ - r := sub_pos.mpr hrρ
    positivity
  linarith [mul_le_mul_of_nonneg_left hhw_ge hpos_coef, hh0_eq]

noncomputable def g₄ (s : ℂ) : ℂ := ξ₄ (1 / 2 + s)

lemma differentiable_g₄ : Differentiable ℂ g₄ :=
  differentiable_ξ₄.comp (differentiable_const _ |>.add differentiable_id)

lemma g₄_neg (s : ℂ) : g₄ (-s) = g₄ s := by
  dsimp only [g₄]
  rw [show (1 : ℂ) / 2 + -s = 1 - (1 / 2 + s) by ring, ξ₄_one_sub]

lemma g₄_zero_ne_zero : g₄ 0 ≠ 0 := by simpa [g₄] using ξ₄_half_ne_zero

lemma iteratedDeriv_g₄_odd (k : ℕ) : iteratedDeriv (2 * k + 1) g₄ 0 = 0 := by
  have hcomp : (fun s ↦ g₄ (-s)) = g₄ := funext g₄_neg
  have h := congrArg (fun f ↦ iteratedDeriv (2 * k + 1) f 0) hcomp
  rw [iteratedDeriv_comp_neg (2 * k + 1) g₄ 0, neg_zero] at h
  have hneg : ((-1 : ℂ) ^ (2 * k + 1)) = -1 := by simp [pow_add, pow_mul]
  rw [smul_eq_mul, hneg, neg_one_mul] at h
  exact CharZero.eq_neg_self_iff.mp h.symm

noncomputable def F_half (z : ℂ) : ℂ :=
  ∑' n : ℕ, (((2 * n).factorial : ℂ)⁻¹ * iteratedDeriv (2 * n) g₄ 0) * z ^ n

lemma F_half_sq (s : ℂ) : F_half (s ^ 2) = g₄ s := by
  have htsum := Complex.hasSum_taylorSeries_on_ball (c := (0 : ℂ)) (r := ‖s‖ + 1)
    differentiable_g₄.differentiableOn (by rw [mem_ball_zero_iff]; linarith)
  let a : ℕ → ℂ := fun m ↦ ((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s ^ m
  have hsum : HasSum a (g₄ s) := by
    refine htsum.congr_fun fun m ↦ ?_
    simp only [a, sub_zero, smul_eq_mul]; ring
  have heven : Summable (fun n : ℕ ↦ a (2 * n)) :=
    hsum.summable.comp_injective (fun _ _ h ↦ by omega)
  have hpartial : ∀ N : ℕ, ∑ m ∈ Finset.range (2 * N), a m = ∑ n ∈ Finset.range N, a (2 * n) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
      have hodd0 : a (2 * N + 1) = 0 := by simp [a, iteratedDeriv_g₄_odd]
      rw [hodd0, add_zero]
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N), a m) atTop (𝓝 (g₄ s)) :=
    hsum.tendsto_sum_nat.comp (tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) (fun b ↦ ⟨b, by omega⟩))
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N, a (2 * n)) atTop (𝓝 (∑' n : ℕ, a (2 * n))) :=
    heven.hasSum.tendsto_sum_nat
  have heq : ∑' n : ℕ, a (2 * n) = g₄ s := tendsto_nhds_unique hlim2 (hlim1.congr hpartial)
  unfold F_half
  simpa [a, pow_mul] using heq

lemma differentiable_F_half : Differentiable ℂ F_half := by
  intro z
  let R : ℝ := ‖z‖ + 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let s₀ : ℂ := ((Real.sqrt (2 * R) : ℝ) : ℂ)
  have htsum := Complex.hasSum_taylorSeries_on_ball (c := (0 : ℂ)) (r := ‖s₀‖ + 1)
    differentiable_g₄.differentiableOn (by rw [mem_ball_zero_iff]; linarith)
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m‖ ≤ M := by
    have hsum : HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m) (g₄ s₀) := by
      refine htsum.congr_fun fun m ↦ ?_
      simp only [sub_zero, smul_eq_mul]; ring
    have hnorm : Tendsto (fun m : ℕ ↦ ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m‖) atTop (𝓝 0) := by
      simpa using hsum.summable.tendsto_atTop_zero.norm
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hnorm.eventually (Metric.ball_mem_nhds 0 zero_lt_one))
    let a : ℕ → ℝ := fun m ↦ ‖((m.factorial : ℂ)⁻¹ * iteratedDeriv m g₄ 0) * s₀ ^ m‖
    let M₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ a
    refine ⟨max 1 M₀, by positivity, fun m ↦ ?_⟩
    by_cases hm : m ≤ N
    · exact (Finset.le_sup' a (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans (le_max_right 1 M₀)
    · have hlt := hN m (by omega)
      rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hlt
      exact hlt.le.trans (le_max_left 1 M₀)
  obtain ⟨M, hM0, hM⟩ := hbdd
  have hdiff_ball : DifferentiableOn ℂ F_half (Metric.ball (0 : ℂ) R) := by
    refine differentiableOn_tsum_of_summable_norm (u := fun n : ℕ ↦ M * (1 / 2 : ℝ) ^ n)
      ((summable_geometric_two).mul_left M) (fun n ↦ ?_) Metric.isOpen_ball (fun n w hw ↦ ?_)
    · exact ((differentiable_pow n).const_mul _).differentiableOn
    · rw [mem_ball_zero_iff] at hw
      have hs0_sq : ‖s₀‖ ^ 2 = 2 * R := by
        dsimp only [s₀]
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      have hpow_eq : ‖s₀ ^ (2 * n)‖ = (2 * R) ^ n := by rw [norm_pow, pow_mul, hs0_sq]
      have h2R_pos : 0 < (2 * R) ^ n := by positivity
      have hMn := hM (2 * n)
      rw [norm_mul, hpow_eq] at hMn
      rw [norm_mul, norm_pow]
      have hcoef : ‖((2 * n).factorial : ℂ)⁻¹ * iteratedDeriv (2 * n) g₄ 0‖ ≤ M / (2 * R) ^ n :=
        (le_div_iff₀ h2R_pos).mpr hMn
      calc ‖((2 * n).factorial : ℂ)⁻¹ * iteratedDeriv (2 * n) g₄ 0‖ * ‖w‖ ^ n
          ≤ (M / (2 * R) ^ n) * R ^ n :=
            mul_le_mul hcoef (pow_le_pow_left₀ (norm_nonneg _) hw.le n) (pow_nonneg (norm_nonneg _) n) (by positivity)
        _ = M * (R / (2 * R)) ^ n := by rw [div_pow]; ring
        _ = M * (1 / 2 : ℝ) ^ n := by congr 2; field_simp [hR_pos.ne']
  exact hdiff_ball.differentiableAt (Metric.isOpen_ball.mem_nhds (by
    rw [mem_ball_zero_iff]; dsimp [R]; linarith))

lemma F_half_zero_ne_zero : F_half 0 ≠ 0 := by
  have := F_half_sq 0
  rw [zero_pow two_ne_zero] at this
  rw [this]; exact g₄_zero_ne_zero

lemma norm_complex_Gamma_le_real_Gamma {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  calc ‖∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) • (x : ℂ) ^ (z - 1)‖
      ≤ ∫ x in Set.Ioi (0 : ℝ), ‖Real.exp (-x) • (x : ℂ) ^ (z - 1)‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x in Set.Ioi (0 : ℝ), Real.exp (-x) * x ^ (z.re - 1) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 < x := hx
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
          Complex.norm_cpow_eq_rpow_re_of_pos hx0]
        simp

lemma real_Gamma_le_four_add_factorial {x : ℝ} {N : ℕ} (hx1 : (3 : ℝ) / 4 ≤ x) (hx2 : x ≤ (N : ℝ) + 1) :
    Real.Gamma x ≤ 4 + (N.factorial : ℝ) := by
  have hx0 : 0 < x := by linarith
  rw [Real.Gamma_eq_integral hx0]
  have hint := Real.GammaIntegral_convergent hx0
  have hsub1 : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have hsub2 : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi zero_le_one
  have hUnion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases h : t ≤ 1; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht); exact ht; exact zero_lt_one.trans ht
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  rw [hUnion, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
    (hint.mono_set hsub1) (hint.mono_set hsub2)]
  have hI1 : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1) ≤ 4 := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(1 : ℝ) / 4)) (Set.Ioc (0 : ℝ) 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    calc ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (x - 1)
        ≤ ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-(1 : ℝ) / 4) := by
          refine setIntegral_mono_on (hint.mono_set hsub1) hdom measurableSet_Ioc fun t ht ↦ ?_
          have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          have hrpow : t ^ (x - 1) ≤ t ^ (-(1 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (by linarith)
          calc Real.exp (-t) * t ^ (x - 1) ≤ 1 * t ^ (x - 1) :=
                mul_le_mul_of_nonneg_right hexp (Real.rpow_nonneg ht.1.le _)
            _ = t ^ (x - 1) := one_mul _
            _ ≤ t ^ (-(1 : ℝ) / 4) := hrpow
      _ = ∫ t in (0 : ℝ)..1, t ^ (-(1 : ℝ) / 4) := (intervalIntegral.integral_of_le zero_le_one).symm
      _ = 4 / 3 := by rw [integral_rpow (Or.inl (by norm_num))]; norm_num
      _ ≤ 4 := by norm_num
  have hI2 : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) ≤ (N.factorial : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hintN := Real.GammaIntegral_convergent hNpos
    have hGe : Real.Gamma ((N : ℝ) + 1) = (N.factorial : ℝ) := Real.Gamma_nat_eq_factorial N
    rw [← hGe, Real.Gamma_eq_integral hNpos]
    calc ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1)
        ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (((N : ℝ) + 1) - 1) := by
          refine setIntegral_mono_on (hint.mono_set hsub2)
            (hintN.mono_set hsub2) measurableSet_Ioi fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (Real.exp_pos _).le
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (((N : ℝ) + 1) - 1) := by
          refine setIntegral_mono_set hintN ?_ hsub2.eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
  linarith

lemma real_Gamma_ge_half_factorial {x : ℝ} {k : ℕ} (hk : 2 ≤ k) (hx : (k : ℝ) + 1 ≤ x) :
    (k.factorial : ℝ) / 2 ≤ Real.Gamma x := by
  have hx0 : 0 < x := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hint_x := Real.GammaIntegral_convergent hx0
  have hint_k := Real.GammaIntegral_convergent hk0
  have hsub1 : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ht.1
  have hsub2 : Set.Ioi (1 : ℝ) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi zero_le_one
  have hUnion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases h : t ≤ 1; exact Or.inl ⟨ht, h⟩; exact Or.inr (lt_of_not_ge h)
    · rintro (⟨ht, _⟩ | ht); exact ht; exact zero_lt_one.trans ht
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
  have hsplit_k : (k.factorial : ℝ) =
      (∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1)) +
      (∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1)) := by
    rw [← Real.Gamma_nat_eq_factorial k, Real.Gamma_eq_integral hk0, hUnion,
      MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
        (hint_k.mono_set hsub1) (hint_k.mono_set hsub2)]
  have hI1_le : ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1) ≤ 1 := by
    calc ∫ t in Set.Ioc (0 : ℝ) 1, Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1)
        ≤ ∫ _t in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := by
          refine setIntegral_mono_on (hint_k.mono_set hsub1)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
            measurableSet_Ioc fun t ht ↦ ?_
          have h1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [ht.1])
          have h2 : t ^ (((k : ℝ) + 1) - 1) ≤ 1 :=
            Real.rpow_le_one ht.1.le ht.2 (by linarith [Nat.cast_nonneg (α := ℝ) k])
          nlinarith [Real.exp_pos (-t), Real.rpow_nonneg ht.1.le (((k : ℝ) + 1) - 1)]
      _ = 1 := by simp
  have hI2_le : ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1) ≤ Real.Gamma x := by
    rw [Real.Gamma_eq_integral hx0]
    calc ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (((k : ℝ) + 1) - 1)
        ≤ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-t) * t ^ (x - 1) := by
          refine setIntegral_mono_on (hint_k.mono_set hsub2)
            (hint_x.mono_set hsub2) measurableSet_Ioi fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) (Real.exp_pos _).le
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (x - 1) := by
          refine setIntegral_mono_set hint_x ?_ hsub2.eventuallySubset
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
  have hfac2 : (2 : ℝ) ≤ (k.factorial : ℝ) := by
    have : 2 ≤ k.factorial := (show 2 = Nat.factorial 2 by decide) ▸ Nat.factorial_le hk
    exact_mod_cast this
  linarith

lemma norm_F_half_upper :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ ρ : ℝ, 16 ≤ ρ → ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖F_half z‖ ≤ Real.exp ((Real.sqrt ρ / 2) * Real.log (Real.sqrt ρ) + C_up * Real.sqrt ρ) := by
  refine ⟨10, by norm_num, fun ρ hρ z hz ↦ ?_⟩
  have hρ_pos : 0 < ρ := by linarith
  let r₀ : ℝ := Real.sqrt ρ
  have hr₀_ge4 : 4 ≤ r₀ := by
    have : (4 : ℝ) = Real.sqrt 16 := by norm_num
    rw [this]; exact Real.sqrt_le_sqrt hρ
  have hr₀_pos : 0 < r₀ := by linarith
  obtain ⟨s₀, hs₀⟩ := IsAlgClosed.exists_eq_mul_self z
  let s : ℂ := if 0 ≤ s₀.re then s₀ else -s₀
  have hs_sq : s ^ 2 = z := by
    dsimp only [s]; split_ifs <;> [simpa [sq] using hs₀.symm; simpa [sq] using hs₀.symm]
  have hs_re_nn : 0 ≤ s.re := by dsimp only [s]; split_ifs with h; exact h; simp; linarith
  have hs_norm : ‖s‖ ≤ r₀ := by
    rw [mem_closedBall_zero_iff] at hz
    have hsq : ‖s‖ ^ 2 ≤ r₀ ^ 2 := by rw [← norm_pow, hs_sq, Real.sq_sqrt hρ_pos.le]; exact hz
    nlinarith [norm_nonneg s, hr₀_pos]
  have hs_re_le : s.re ≤ r₀ := (Complex.re_le_norm s).trans hs_norm
  rw [← hs_sq, F_half_sq, g₄, ξ₄_eq_mul_L₄_of_re_gt (by simp; linarith), Complex.Gammaℝ_def]
  have h2_bd : ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + s)‖ ≤ Real.exp r₀ := by
    have h2eq : (2 : ℂ) ^ ((1 : ℂ) / 2 + s) = ((2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + s) := by norm_num
    rw [h2eq, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [add_re, div_ofNat_re, one_re]
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply Real.exp_le_exp.mpr
    have hlog2 : Real.log 2 ≤ 7 / 10 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hpi_bd : ‖(Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + s + 1) / 2)‖ ≤ 1 := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    have hexp_le : (-((1 : ℂ) / 2 + s + 1) / 2).re ≤ 0 := by
      simp only [div_ofNat_re, neg_re, add_re, one_re]; linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) hexp_le
  have hL_bd : ‖L₄ (1 / 2 + s)‖ ≤ 3 * r₀ := by
    have h1 := norm_L₄_le (s := 1 / 2 + s) (by simp; linarith)
    have hnorm : ‖(1 : ℂ) / 2 + s‖ ≤ 1 / 2 + r₀ := by
      calc ‖(1 : ℂ) / 2 + s‖ ≤ ‖(1 : ℂ) / 2‖ + ‖s‖ := norm_add_le _ _
        _ ≤ 1 / 2 + r₀ := by norm_num; linarith
    linarith
  let N : ℕ := ⌈r₀ / 2 + 3 / 4⌉₊
  have hN_ge : r₀ / 2 + 3 / 4 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ r₀ / 2 + 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ r₀ / 2 + 3 / 4 by positivity)
    linarith
  have hN_pos : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ (N : ℝ) by linarith)
  have hG_re : ((1 / 2 + s + 1) / 2 : ℂ).re = (3 / 2 + s.re) / 2 := by
    simp only [div_ofNat_re, add_re, one_re]; ring
  have hG_bd : ‖Complex.Gamma (((1 : ℂ) / 2 + s + 1) / 2)‖ ≤ 5 * (N : ℝ) ^ N := by
    have hre1 : (3 : ℝ) / 4 ≤ (((1 : ℂ) / 2 + s + 1) / 2).re := by rw [hG_re]; linarith
    have hre2 : (((1 : ℂ) / 2 + s + 1) / 2).re ≤ (N : ℝ) + 1 := by rw [hG_re]; linarith
    calc ‖Complex.Gamma (((1 : ℂ) / 2 + s + 1) / 2)‖
        ≤ Real.Gamma (((1 : ℂ) / 2 + s + 1) / 2).re := norm_complex_Gamma_le_real_Gamma (by linarith)
      _ ≤ 4 + (N.factorial : ℝ) := real_Gamma_le_four_add_factorial hre1 hre2
      _ ≤ 4 + (N : ℝ) ^ N := by
          have : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
          linarith [show (N.factorial : ℝ) ≤ (N : ℝ) ^ N by exact_mod_cast this]
      _ ≤ 5 * (N : ℝ) ^ N := by
          have h1 : (1 : ℝ) ≤ (N : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast hN_pos)
          linarith
  have hprod : ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + s) *
      ((Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + s + 1) / 2) * Complex.Gamma (((1 : ℂ) / 2 + s + 1) / 2)) *
      L₄ (1 / 2 + s)‖ ≤ Real.exp r₀ * (5 * (N : ℝ) ^ N) * (3 * r₀) := by
    rw [norm_mul, norm_mul, norm_mul]
    have hmid : ‖(Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + s + 1) / 2)‖ *
        ‖Complex.Gamma (((1 : ℂ) / 2 + s + 1) / 2)‖ ≤ 5 * (N : ℝ) ^ N := by
      calc _ ≤ 1 * (5 * (N : ℝ) ^ N) := mul_le_mul hpi_bd hG_bd (norm_nonneg _) zero_le_one
        _ = 5 * (N : ℝ) ^ N := one_mul _
    exact mul_le_mul (mul_le_mul h2_bd hmid (by positivity) (Real.exp_pos _).le) hL_bd
      (norm_nonneg _) (by positivity)
  refine hprod.trans ?_
  have hlogN : Real.log (N : ℝ) ≤ Real.log r₀ := Real.log_le_log (by positivity) (by linarith)
  have hlog_r₀_le : Real.log r₀ ≤ r₀ := by linarith [Real.log_le_sub_one_of_pos hr₀_pos]
  have h15 : 15 * r₀ ≤ Real.exp (4 * r₀) := by
    have h2 : (4 * r₀) ^ 2 / 2 ≤ Real.exp (4 * r₀) := by
      have := Real.sum_le_exp_of_nonneg (show 0 ≤ 4 * r₀ by positivity) 3
      simp [Finset.sum_range_succ, Nat.factorial] at this
      linarith
    nlinarith
  have hpowN : (N : ℝ) ^ N ≤ Real.exp ((r₀ / 2) * Real.log r₀ + 2 * r₀) := by
    rw [← Real.exp_log (show 0 < (N : ℝ) ^ N by positivity), Real.log_pow]
    apply Real.exp_le_exp.mpr
    calc (N : ℝ) * Real.log (N : ℝ)
        ≤ (r₀ / 2 + 2) * Real.log r₀ :=
          mul_le_mul hN_le hlogN (Real.log_nonneg (by exact_mod_cast hN_pos)) (by positivity)
      _ = (r₀ / 2) * Real.log r₀ + 2 * Real.log r₀ := by ring
      _ ≤ (r₀ / 2) * Real.log r₀ + 2 * r₀ := by linarith
  calc Real.exp r₀ * (5 * (N : ℝ) ^ N) * (3 * r₀)
      = Real.exp r₀ * (15 * r₀) * (N : ℝ) ^ N := by ring
    _ ≤ Real.exp r₀ * Real.exp (4 * r₀) * Real.exp ((r₀ / 2) * Real.log r₀ + 2 * r₀) := by gcongr
    _ = Real.exp ((r₀ / 2) * Real.log r₀ + 7 * r₀) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp ((r₀ / 2) * Real.log r₀ + 10 * r₀) := by apply Real.exp_le_exp.mpr; linarith

lemma log_norm_F_half_lower :
    ∃ C_lo : ℝ, 0 < C_lo ∧ ∀ R : ℝ, 10 ≤ R →
      F_half ((R ^ 2 : ℝ) : ℂ) ≠ 0 ∧
      (R / 2) * Real.log R - C_lo * R ≤ Real.log ‖F_half ((R ^ 2 : ℝ) : ℂ)‖ := by
  refine ⟨10, by norm_num, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := by linarith
  have hsq : ((R ^ 2 : ℝ) : ℂ) = (R : ℂ) ^ 2 := by push_cast; rfl
  rw [hsq, F_half_sq, g₄, ξ₄_eq_mul_L₄_of_re_gt (by simp; linarith), Complex.Gammaℝ_def]
  have hL_ge : (1 : ℝ) / 2 ≤ ‖L₄ (1 / 2 + (R : ℂ))‖ := by
    have h1 := L₄_real_ge_half (σ := 1 / 2 + R) (by linarith)
    have hcast : ((1 / 2 + R : ℝ) : ℂ) = 1 / 2 + (R : ℂ) := by push_cast; rfl
    rw [hcast] at h1
    exact h1.trans (Complex.re_le_norm _)
  have hL_ne : L₄ (1 / 2 + (R : ℂ)) ≠ 0 := by intro h0; rw [h0, norm_zero] at hL_ge; linarith
  have h2_ge : (1 : ℝ) ≤ ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ))‖ := by
    have h2eq : (2 : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ)) = ((2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ)) := by norm_num
    rw [h2eq, Complex.norm_cpow_eq_rpow_re_of_pos (by norm_num : (0 : ℝ) < 2)]
    simp only [add_re, div_ofNat_re, one_re, ofReal_re]
    exact Real.one_le_rpow (by norm_num) (by linarith)
  have hpi_eq : ‖(Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)‖ =
      Real.pi ^ (-(3 / 2 + R) / 2) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1; simp only [div_ofNat_re, neg_re, add_re, one_re, ofReal_re]; ring
  have hG_real : ‖Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)‖ =
      Real.Gamma ((3 / 2 + R) / 2) := by
    have hcast : (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2) = (((3 / 2 + R) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le]
  let k : ℕ := ⌊R / 2⌋₊ - 1
  have hk_ge2 : 2 ≤ k := by
    have h5 : 5 ≤ ⌊R / 2⌋₊ := Nat.le_floor (by norm_num; linarith)
    omega
  have hk_ge_R : R / 2 - 2 ≤ (k : ℝ) := by
    have hfl : R / 2 - 1 < (⌊R / 2⌋₊ : ℝ) := Nat.sub_one_lt_floor (R / 2)
    have h1 : 1 ≤ ⌊R / 2⌋₊ := by have : 5 ≤ ⌊R / 2⌋₊ := Nat.le_floor (by norm_num; linarith); omega
    have hsub : (k : ℝ) = (⌊R / 2⌋₊ : ℝ) - 1 := by dsimp [k]; rw [Nat.cast_sub h1]; simp
    linarith
  have hk_le_R : (k : ℝ) + 1 ≤ (3 / 2 + R) / 2 := by
    have hfl : (⌊R / 2⌋₊ : ℝ) ≤ R / 2 := Nat.floor_le (by positivity)
    have h1 : 1 ≤ ⌊R / 2⌋₊ := by have : 5 ≤ ⌊R / 2⌋₊ := Nat.le_floor (by norm_num; linarith); omega
    have hsub : (k : ℝ) = (⌊R / 2⌋₊ : ℝ) - 1 := by dsimp [k]; rw [Nat.cast_sub h1]; simp
    linarith
  have hG_ge : (k.factorial : ℝ) / 2 ≤ ‖Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)‖ := by
    rw [hG_real]; exact real_Gamma_ge_half_factorial hk_ge2 hk_le_R
  have hG_ne : Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hG_ge
    have : (0 : ℝ) < (k.factorial : ℝ) / 2 := by positivity
    linarith
  refine ⟨?_, ?_⟩
  · refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero ?_ hG_ne)) hL_ne
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
    · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
  · have hnorm_ge : Real.pi ^ (-(3 / 2 + R) / 2) * ((k.factorial : ℝ) / 2) * (1 / 2) ≤
        ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ)) *
          ((Real.pi : ℂ) ^ (-((1 : ℂ) / 2 + (R : ℂ) + 1) / 2) *
            Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)) *
          L₄ (1 / 2 + (R : ℂ))‖ := by
      rw [norm_mul, norm_mul, norm_mul, hpi_eq]
      have hmid : Real.pi ^ (-(3 / 2 + R) / 2) * ((k.factorial : ℝ) / 2) ≤
          ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ))‖ *
            (Real.pi ^ (-(3 / 2 + R) / 2) * ‖Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)‖) := by
        calc Real.pi ^ (-(3 / 2 + R) / 2) * ((k.factorial : ℝ) / 2)
            = 1 * (Real.pi ^ (-(3 / 2 + R) / 2) * ((k.factorial : ℝ) / 2)) := (one_mul _).symm
          _ ≤ ‖(2 : ℂ) ^ ((1 : ℂ) / 2 + (R : ℂ))‖ *
                (Real.pi ^ (-(3 / 2 + R) / 2) * ‖Complex.Gamma (((1 : ℂ) / 2 + (R : ℂ) + 1) / 2)‖) :=
              mul_le_mul h2_ge (mul_le_mul_of_nonneg_left hG_ge (Real.rpow_nonneg Real.pi_pos.le _))
                (by positivity) (by positivity)
      exact mul_le_mul hmid hL_ge (by positivity) (by positivity)
    have hlog_ge := Real.log_le_log (by positivity) hnorm_ge
    refine le_trans ?_ hlog_ge
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow Real.pi_pos, Real.log_div (by positivity) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_one]
    have hstirl := Stirling.le_log_factorial_stirling (n := k) (by omega)
    have hlog_k_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
    have hlog_2pi_nn : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hk_stirl : (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) ≤ Real.log (k.factorial : ℝ) := by linarith
    have hk_ge_quarter : R / 4 ≤ (k : ℝ) := by linarith
    have hlogk_ge : Real.log R - Real.log 4 ≤ Real.log (k : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hk_ge_quarter
      rw [Real.log_div hR_pos.ne' (by norm_num)] at h1
      exact h1
    have hlogR_le : Real.log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hR_pos]
    have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    have hlog4_le : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
    have hlogpi_le : Real.log Real.pi ≤ 2 :=
      (Real.log_le_log Real.pi_pos Real.pi_lt_four.le).trans hlog4_le
    have hlogpi_nn : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hklogk : (R / 2) * Real.log R - 4 * R ≤ (k : ℝ) * Real.log (k : ℝ) := by
      have h1 : (R / 2 - 2) * (Real.log R - Real.log 4) ≤ (k : ℝ) * Real.log (k : ℝ) := by
        by_cases hneg : Real.log R - Real.log 4 ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg).trans (mul_nonneg (by positivity) hlog_k_nn)
        · push Not at hneg
          exact mul_le_mul hk_ge_R hlogk_ge hneg.le (by positivity)
      nlinarith
    have hk_le : (k : ℝ) ≤ R / 2 := by linarith
    nlinarith

lemma F_half_zeros_equiv (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0) :
    (∀ u : ℂ, F_half u = 0 ↔ ∃ γ : ℝ, 0 < γ ∧ u = -((γ ^ 2 : ℝ) : ℂ) ∧ L₄ (1 / 2 + (γ : ℂ) * Complex.I) = 0) ∧
    (∀ γ : ℝ, 0 < γ →
      analyticOrderAt F_half (-((γ ^ 2 : ℝ) : ℂ)) = analyticOrderAt L₄ (1 / 2 + (γ : ℂ) * Complex.I)) := by
  have hξ_zero_iff : ∀ s : ℂ, ξ₄ s = 0 ↔ s.re = 1 / 2 ∧ L₄ s = 0 := by
    intro s
    constructor
    · intro h0
      have hre : s.re = 1 / 2 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1s : 1 / 2 < (1 - s).re := by simp; linarith
          have hξ1 : ξ₄ (1 - s) = 0 := by rw [ξ₄_one_sub, h0]
          rw [ξ₄_eq_mul_L₄_of_re_gt (by linarith)] at hξ1
          have h2 : (2 : ℂ) ^ (1 - s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
          have hG : Complex.Gammaℝ (1 - s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
          exact hzf (1 - s) h1s ((mul_eq_zero.mp hξ1).resolve_left (mul_ne_zero h2 hG))
        · rw [ξ₄_eq_mul_L₄_of_re_gt (by linarith)] at h0
          have h2 : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
          have hG : Complex.Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
          exact hzf s hgt ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero h2 hG))
      refine ⟨hre, ?_⟩
      rw [ξ₄_eq_mul_L₄_of_re_gt (by linarith)] at h0
      have h2 : (2 : ℂ) ^ s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
      have hG : Complex.Gammaℝ (s + 1) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
      exact (mul_eq_zero.mp h0).resolve_left (mul_ne_zero h2 hG)
    · rintro ⟨hre, hL0⟩
      rw [ξ₄_eq_mul_L₄_of_re_gt (by linarith), hL0, mul_zero]
  constructor
  · intro u
    constructor
    · intro hu0
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self u
      have hs2 : s ^ 2 = u := by simpa [sq] using hs.symm
      rw [← hs2, F_half_sq, g₄, hξ_zero_iff] at hu0
      have hsre : s.re = 0 := by have := hu0.1; simp at this; linarith
      have hs_eq : s = (s.im : ℂ) * Complex.I := by apply Complex.ext <;> simp [hsre]
      have hsim_ne : s.im ≠ 0 := by
        intro him0
        have hs0 : s = 0 := by rw [hs_eq, him0, Complex.ofReal_zero, zero_mul]
        rw [hs0, add_zero] at hu0
        exact ξ₄_half_ne_zero ((hξ_zero_iff _).mpr hu0)
      refine ⟨|s.im|, abs_pos.mpr hsim_ne, ?_, ?_⟩
      · have hsq1 : s ^ 2 = -((s.im ^ 2 : ℝ) : ℂ) := by
          conv_lhs => rw [hs_eq]
          rw [mul_pow, Complex.I_sq]; push_cast; ring
        rw [← hs2, hsq1, sq_abs]
      · rcases le_or_gt 0 s.im with hge | hlt
        · rw [abs_of_nonneg hge, ← hs_eq]; exact hu0.2
        · rw [abs_of_neg hlt]
          have hconj : (1 : ℂ) / 2 + ((-s.im : ℝ) : ℂ) * Complex.I = conj (1 / 2 + s) := by
            apply Complex.ext <;> simp [hsre]
          rw [hconj, L₄_conj, hu0.2, map_zero]
    · rintro ⟨γ, _, rfl, hL0⟩
      have hsq : ((γ : ℂ) * Complex.I) ^ 2 = -((γ ^ 2 : ℝ) : ℂ) := by
        rw [mul_pow, Complex.I_sq]; push_cast; ring
      rw [← hsq, F_half_sq, g₄, hξ_zero_iff]
      exact ⟨by simp, hL0⟩
  · intro γ hγ
    let u₀ : ℂ := -((γ ^ 2 : ℝ) : ℂ)
    let s₀ : ℂ := (γ : ℂ) * Complex.I
    have hs₀_sq : s₀ ^ 2 = u₀ := by dsimp [s₀, u₀]; rw [mul_pow, Complex.I_sq]; push_cast; ring
    have h1 : analyticOrderAt g₄ s₀ = analyticOrderAt L₄ (1 / 2 + s₀) := by
      let W : ℂ → ℂ := fun s ↦ (2 : ℂ) ^ (1 / 2 + s) * Complex.Gammaℝ (1 / 2 + s + 1)
      have hW_an : AnalyticAt ℂ W s₀ := by
        have hdiff : DifferentiableOn ℂ W {s : ℂ | -1 < s.re} := by
          intro z hz
          have hre : -1 < z.re := hz
          have hd1 : DifferentiableAt ℂ (fun w : ℂ ↦ (2 : ℂ) ^ (1 / 2 + w)) z :=
            (differentiableAt_const _ |>.add differentiableAt_id).const_cpow (Or.inl (by norm_num))
          have hG_re : 0 < ((1 / 2 + z + 1) / 2 : ℂ).re := by
            simp only [div_ofNat_re, add_re, one_re]; linarith
          have hd2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gammaℝ (1 / 2 + w + 1)) z := by
            have hGamma : DifferentiableAt ℂ Complex.Gamma ((1 / 2 + z + 1) / 2) :=
              Complex.differentiableAt_Gamma _ (fun m hm ↦ by
                have := congrArg Complex.re hm; simp at this; linarith)
            have hlin : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 + w + 1) / 2) z := by fun_prop
            have hpi : DifferentiableAt ℂ (fun w : ℂ ↦ (Real.pi : ℂ) ^ (-(1 / 2 + w + 1) / 2)) z :=
              (((differentiableAt_const _ |>.add differentiableAt_id |>.add_const _).neg.div_const _).const_cpow
                (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')))
            have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma ((1 / 2 + w + 1) / 2)) z :=
              DifferentiableAt.comp z hGamma hlin
            have hmul := hpi.mul hcomp
            exact hmul
          exact (hd1.mul hd2).differentiableWithinAt
        exact (hdiff.analyticOnNhd (isOpen_lt continuous_const continuous_re)) s₀ (by simp [s₀])
      have hW_ne : W s₀ ≠ 0 :=
        mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))
          (Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s₀]; norm_num))
      have hge : g₄ =ᶠ[𝓝 s₀] fun s ↦ W s * L₄ (1 / 2 + s) := by
        have hU : IsOpen {z : ℂ | (-1 : ℝ) < z.re} := isOpen_lt continuous_const continuous_re
        filter_upwards [hU.mem_nhds (show s₀ ∈ {z : ℂ | (-1 : ℝ) < z.re} from by simp [s₀])]
          with s hs
        dsimp only [g₄, W]
        exact ξ₄_eq_mul_L₄_of_re_gt (by simp; linarith)
      have hLshift_an : AnalyticAt ℂ (fun s ↦ L₄ (1 / 2 + s)) s₀ :=
        ((differentiable_L₄.comp (differentiable_const _ |>.add differentiable_id)).differentiableOn.analyticOnNhd
          isOpen_univ) s₀ (Set.mem_univ _)
      have hmul_ord : analyticOrderAt (fun s ↦ W s * L₄ (1 / 2 + s)) s₀ =
          analyticOrderAt W s₀ + analyticOrderAt (fun s ↦ L₄ (1 / 2 + s)) s₀ :=
        analyticOrderAt_mul hW_an hLshift_an
      rw [analyticOrderAt_congr hge, hmul_ord, hW_an.analyticOrderAt_eq_zero.mpr hW_ne, zero_add]
      have hL_an : AnalyticAt ℂ L₄ (1 / 2 + s₀) :=
        (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ) _ (Set.mem_univ _)
      have hL_ne_top : analyticOrderAt L₄ (1 / 2 + s₀) ≠ ⊤ := by
        intro htop
        have h0 := (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
          isPreconnected_univ (Set.mem_univ _) (analyticOrderAt_eq_top.mp htop)
        exact L₄_real_ne_zero zero_lt_one (h0 (Set.mem_univ 1))
      lift analyticOrderAt L₄ (1 / 2 + s₀) to ℕ using hL_ne_top with m hm
      rw [hLshift_an.analyticOrderAt_eq_natCast]
      have hm' := hL_an.analyticOrderAt_eq_natCast.mp hm.symm
      obtain ⟨q, hq_an, hq_ne, hq_eq⟩ := hm'
      refine ⟨fun s ↦ q (1 / 2 + s), hq_an.comp (by fun_prop), hq_ne, ?_⟩
      have hcont : ContinuousAt (fun s : ℂ ↦ 1 / 2 + s) s₀ := by fun_prop
      filter_upwards [hcont.tendsto.eventually hq_eq] with s hs
      simpa [add_sub_add_left_eq_sub] using hs
    have hF_an : AnalyticAt ℂ F_half u₀ :=
      (differentiable_F_half.differentiableOn.analyticOnNhd isOpen_univ) u₀ (Set.mem_univ _)
    have hF_ne_top : analyticOrderAt F_half u₀ ≠ ⊤ := by
      intro htop
      have h0 := (differentiable_F_half.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (Set.mem_univ _) (analyticOrderAt_eq_top.mp htop)
      exact F_half_zero_ne_zero (h0 (Set.mem_univ 0))
    lift analyticOrderAt F_half u₀ to ℕ using hF_ne_top with m hm
    have h2 : analyticOrderAt g₄ s₀ = (m : ℕ∞) := by
      obtain ⟨q, hq_an, hq_ne, hq_eq⟩ := hF_an.analyticOrderAt_eq_natCast.mp hm.symm
      have hg_an : AnalyticAt ℂ g₄ s₀ :=
        (differentiable_g₄.differentiableOn.analyticOnNhd isOpen_univ) s₀ (Set.mem_univ _)
      rw [hg_an.analyticOrderAt_eq_natCast]
      refine ⟨fun s ↦ (s + s₀) ^ m * q (s ^ 2), ?_, ?_, ?_⟩
      · have hsq_an : AnalyticAt ℂ (fun s : ℂ ↦ s ^ 2) s₀ := by fun_prop
        have hq_comp : AnalyticAt ℂ (fun s : ℂ ↦ q (s ^ 2)) s₀ := by
          rw [← hs₀_sq] at hq_an
          exact AnalyticAt.comp (g := q) (f := fun s : ℂ ↦ s ^ 2) hq_an hsq_an
        exact ((by fun_prop : AnalyticAt ℂ (fun s : ℂ ↦ (s + s₀) ^ m) s₀).mul hq_comp)
      · refine mul_ne_zero (pow_ne_zero m ?_) (by rw [hs₀_sq]; exact hq_ne)
        dsimp only [s₀]; intro h0; have := congrArg Complex.im h0; simp at this; linarith
      · have hcont : ContinuousAt (fun s : ℂ ↦ s ^ 2) s₀ := by fun_prop
        rw [← hs₀_sq] at hq_eq
        filter_upwards [hcont.tendsto.eventually hq_eq] with s hs
        rw [← F_half_sq s, hs]
        have hfact : s ^ 2 - s₀ ^ 2 = (s - s₀) * (s + s₀) := by ring
        rw [hfact, mul_pow, smul_eq_mul, smul_eq_mul]; ring
    rw [← hm, ← h1, h2]

/- Helper lemmas for Pillar 2 (kept modular so compilation stays fast) -/

lemma F_half_an_closedBall (R : ℝ) : AnalyticOnNhd ℂ F_half (Metric.closedBall (0 : ℂ) R) :=
  (differentiable_F_half.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)

lemma F_half_analyticOrderAt_ne_top (u : ℂ) : analyticOrderAt F_half u ≠ ⊤ := by
  intro htop
  have h0 := (differentiable_F_half.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ _) (analyticOrderAt_eq_top.mp htop)
  exact F_half_zero_ne_zero (h0 (Set.mem_univ 0))

lemma enat_map_cast_untop₀ (n : ℕ) : (ENat.map Nat.cast (n : ℕ∞)).untop₀ = (n : ℤ) := by
  simp

lemma exists_zero_finset (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0) {T : ℝ} (hT : 0 < T) :
    ∃ Z : Finset ℝ, ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0 := by
  classical
  obtain ⟨hz_iff, _⟩ := F_half_zeros_equiv hzf
  have hfin := (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (T ^ 2))).finiteSupport
    (isCompact_closedBall (0 : ℂ) (T ^ 2))
  refine ⟨hfin.toFinset.image (fun u ↦ Real.sqrt ‖u‖) |>.filter
    (fun g ↦ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0), fun g ↦ ?_⟩
  simp only [Finset.mem_filter, Finset.mem_image, Set.Finite.mem_toFinset, Function.mem_support]
  constructor
  · exact fun h ↦ h.2
  · rintro ⟨hg0, hgT, hL0⟩
    refine ⟨⟨-((g ^ 2 : ℝ) : ℂ), ?_, ?_⟩, hg0, hgT, hL0⟩
    · have hmem : -((g ^ 2 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (T ^ 2) := by
        rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg g)]
        nlinarith
      have hF0 : F_half (-((g ^ 2 : ℝ) : ℂ)) = 0 := (hz_iff _).mpr ⟨g, hg0, rfl, hL0⟩
      have hne0 : analyticOrderAt F_half (-((g ^ 2 : ℝ) : ℂ)) ≠ 0 :=
        fun h0 ↦ ((F_half_an_closedBall (T ^ 2) _ hmem).analyticOrderAt_eq_zero.mp h0) hF0
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall (T ^ 2)) hmem]
      cases h : analyticOrderAt F_half (-((g ^ 2 : ℝ) : ℂ)) with
      | top => exact absurd h (F_half_analyticOrderAt_ne_top _)
      | coe n =>
        rw [enat_map_cast_untop₀]
        exact_mod_cast (fun hn : n = 0 ↦ hne0 (by rw [h, hn]; rfl))
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg g), Real.sqrt_sq hg0.le]

lemma F_half_divisor_weighted_sum (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0)
    {t : ℝ} (ht : 0 < t) {Z : Finset ℝ}
    (hZ : ∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ t ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0)
    (φ : ℝ → ℝ) :
    (∑ᶠ u, (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2)) u : ℝ) * φ ‖u‖) =
      ∑ g ∈ Z, ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) * φ (g ^ 2) := by
  classical
  obtain ⟨hz_iff, hord_eq⟩ := F_half_zeros_equiv hzf
  have hfin := (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2))).finiteSupport
    (isCompact_closedBall (0 : ℂ) (t ^ 2))
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (fun u hu ↦ by
    rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
    intro h0
    rw [Function.mem_support, h0, Int.cast_zero, zero_mul] at hu
    exact hu rfl)]
  symm
  refine Finset.sum_bij (fun g _ ↦ -((g ^ 2 : ℝ) : ℂ)) ?_ ?_ ?_ ?_
  · intro g hg
    obtain ⟨hg0, hgt, hL0⟩ := (hZ g).mp hg
    simp only [Set.Finite.mem_toFinset, Function.mem_support]
    have hmem : -((g ^ 2 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (t ^ 2) := by
      rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg g)]
      nlinarith
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall (t ^ 2)) hmem]
    have hF0 : F_half (-((g ^ 2 : ℝ) : ℂ)) = 0 := (hz_iff _).mpr ⟨g, hg0, rfl, hL0⟩
    have hne0 : analyticOrderAt F_half (-((g ^ 2 : ℝ) : ℂ)) ≠ 0 :=
      fun h0 ↦ ((F_half_an_closedBall (t ^ 2) _ hmem).analyticOrderAt_eq_zero.mp h0) hF0
    cases h : analyticOrderAt F_half (-((g ^ 2 : ℝ) : ℂ)) with
    | top => exact absurd h (F_half_analyticOrderAt_ne_top _)
    | coe n =>
      rw [enat_map_cast_untop₀]
      exact_mod_cast (fun hn : n = 0 ↦ hne0 (by rw [h, hn]; rfl))
  · intro g₁ hg₁ g₂ hg₂ heq
    have h1 := ((hZ g₁).mp hg₁).1
    have h2 := ((hZ g₂).mp hg₂).1
    have hre := congrArg Complex.re heq
    simp only [neg_re, ofReal_re, neg_inj] at hre
    nlinarith
  · intro u hu
    simp only [Set.Finite.mem_toFinset, Function.mem_support] at hu
    have hu_mem : u ∈ Metric.closedBall (0 : ℂ) (t ^ 2) :=
      (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2))).supportWithinDomain hu
    have hFu0 : F_half u = 0 := by
      by_contra hne
      rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall (t ^ 2)) hu_mem,
        (F_half_an_closedBall (t ^ 2) u hu_mem).analyticOrderAt_eq_zero.mpr hne] at hu
      simp at hu
    obtain ⟨g, hg0, rfl, hL0⟩ := (hz_iff u).mp hFu0
    refine ⟨g, (hZ g).mpr ⟨hg0, ?_, hL0⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg g)] at hu_mem
    nlinarith
  · intro g hg
    obtain ⟨hg0, hgt, _⟩ := (hZ g).mp hg
    have hmem : -((g ^ 2 : ℝ) : ℂ) ∈ Metric.closedBall (0 : ℂ) (t ^ 2) := by
      rw [mem_closedBall_zero_iff, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg g)]
      nlinarith
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall (t ^ 2)) hmem,
      norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg g)]
    cases h : analyticOrderAt F_half (-((g ^ 2 : ℝ) : ℂ)) with
    | top => exact absurd h (F_half_analyticOrderAt_ne_top _)
    | coe n =>
      rw [enat_map_cast_untop₀, ← hord_eq g hg0, h]
      simp

lemma summable_succ_mul_half_pow : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j) := by
  refine Summable.of_nonneg_of_le (fun j ↦ by positivity) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)).mul_left 2)
  have h1 : (1 : ℝ) + (j : ℝ) * (1 / 2 : ℝ) ≤ (1 + (1 / 2 : ℝ)) ^ j :=
    one_add_mul_le_pow (by norm_num) j
  have h2 : ((j + 1 : ℕ) : ℝ) ≤ 2 * (3 / 2 : ℝ) ^ j := by
    push_cast; norm_num at h1; linarith
  calc ((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j
      ≤ (2 * (3 / 2 : ℝ) ^ j) * (1 / 2 : ℝ) ^ j :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 * ((3 / 2 : ℝ) * (1 / 2 : ℝ)) ^ j := by rw [mul_pow]; ring
    _ = 2 * (3 / 4 : ℝ) ^ j := by norm_num

lemma pillar2_zero_sum_bound (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0) :
    ∃ C_sum : ℝ, ∀ (T : ℝ) (Z : Finset ℝ), 2 ≤ T →
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0) →
      ∑ g ∈ Z, ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) / (1 / 4 + g ^ 2) ≤ C_sum := by
  classical
  obtain ⟨C_up, hCup_pos, hF_upper⟩ := norm_F_half_upper
  let c₀ : ℝ := max 0 (-Real.log ‖F_half 0‖)
  let C₁ : ℝ := (2 + 4 * C_up + 2 * c₀ + 10) / Real.log 4
  have hc0_nn : 0 ≤ c₀ := le_max_left _ _
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  have hN_up : ∀ (t : ℝ) (Z : Finset ℝ), 2 ≤ t →
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ t ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0) →
      (∑ g ∈ Z, ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ)) ≤ C₁ * t * Real.log t := by
    intro t Z ht hZ
    have ht0 : 0 < t := by linarith
    have h4t2 : 16 ≤ 4 * t ^ 2 := by nlinarith
    have hsqrt4 : Real.sqrt (4 * t ^ 2) = 2 * t := by
      rw [show 4 * t ^ 2 = (2 * t) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    let M : ℝ := Real.exp (t * Real.log (2 * t) + C_up * (2 * t))
    have hM1 : 1 ≤ M := Real.one_le_exp (by
      have : 0 ≤ Real.log (2 * t) := Real.log_nonneg (by linarith); positivity)
    have hFM : ∀ z ∈ Metric.sphere (0 : ℂ) |4 * t ^ 2|, ‖F_half z‖ ≤ M := by
      intro z hz
      rw [abs_of_pos (by positivity)] at hz
      have hle := hF_upper (4 * t ^ 2) h4t2 z (Metric.sphere_subset_closedBall hz)
      rw [hsqrt4] at hle
      simpa [M, show 2 * t / 2 = t by ring] using hle
    have hjens := (F_half_an_closedBall |4 * t ^ 2|).sum_divisor_le (c := 0) (r := t ^ 2) (R := 4 * t ^ 2) (M := M)
      (by rw [abs_of_pos (by positivity)]; positivity)
      (by rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]; nlinarith)
      hM1 F_half_zero_ne_zero hFM
    rw [abs_of_pos (by positivity)] at hjens
    have hdiv_cast : ((∑ᶠ u, MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2)) u : ℤ) : ℝ) =
        ∑ᶠ u, (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2)) u : ℝ) :=
      map_finsum (Int.castRingHom ℝ)
        ((MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (t ^ 2))).finiteSupport
          (isCompact_closedBall _ _))
    have hsum_eq := F_half_divisor_weighted_sum hzf ht0 hZ (fun _ ↦ 1)
    simp only [mul_one] at hsum_eq
    rw [← hsum_eq, ← hdiv_cast]
    refine hjens.trans ?_
    have h4rat : 4 * t ^ 2 / t ^ 2 = 4 := by field_simp
    rw [h4rat, Real.log_div (by positivity) (norm_pos_iff.mpr F_half_zero_ne_zero).ne', Real.log_exp]
    dsimp only [C₁]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hlog4_pos.le
    have hlog2t : Real.log (2 * t) ≤ 2 * Real.log t := by
      rw [Real.log_mul (by norm_num) ht0.ne']
      linarith [Real.log_le_log (by norm_num) ht]
    have hlogt_ge : (1 : ℝ) / 2 ≤ Real.log t := by
      linarith [Real.log_le_log (by norm_num) ht, Real.log_two_gt_d9]
    have hc0_ge : -Real.log ‖F_half 0‖ ≤ c₀ := le_max_right _ _
    have htlog_ge1 : 1 ≤ t * Real.log t := by nlinarith
    have hbd1 : t * Real.log (2 * t) ≤ 2 * t * Real.log t := by nlinarith
    have hbd2 : C_up * (2 * t) ≤ 4 * C_up * t * Real.log t := by
      have : 2 * t ≤ 4 * t * Real.log t := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hCup_pos.le]
    have hbd3 : c₀ ≤ 2 * c₀ * t * Real.log t := by
      nlinarith [mul_le_mul_of_nonneg_left htlog_ge1 hc0_nn]
    nlinarith
  obtain ⟨Z₁, hZ₁⟩ := exists_zero_finset hzf (by norm_num : (0 : ℝ) < 2)
  let C_small : ℝ := ∑ g ∈ Z₁, ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) / (1 / 4 + g ^ 2)
  have hsum_dyad : Summable (fun j : ℕ ↦ (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) / (2 ^ j : ℝ) ^ 2) := by
    refine (summable_succ_mul_half_pow.mul_left (2 * C₁ * Real.log 2)).congr fun j ↦ ?_
    have hpow : (2 ^ (j + 1) : ℝ) / (2 ^ j : ℝ) ^ 2 = 2 * (1 / 2 : ℝ) ^ j := by
      rw [pow_succ, sq, one_div, inv_pow]; field_simp
    calc (2 * C₁ * Real.log 2) * (((j + 1 : ℕ) : ℝ) * (1 / 2 : ℝ) ^ j)
        = C₁ * (2 * (1 / 2 : ℝ) ^ j) * (((j + 1 : ℕ) : ℝ) * Real.log 2) := by ring
      _ = C₁ * ((2 ^ (j + 1) : ℝ) / (2 ^ j : ℝ) ^ 2) * (((j + 1 : ℕ) : ℝ) * Real.log 2) := by rw [← hpow]
      _ = (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) / (2 ^ j : ℝ) ^ 2 := by ring
  refine ⟨C_small + ∑' j : ℕ, (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) / (2 ^ j : ℝ) ^ 2,
    fun T Z hT hZ ↦ ?_⟩
  let w (g : ℝ) : ℝ := ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ)
  have hw_nn : ∀ g, 0 ≤ w g := fun _ ↦ Nat.cast_nonneg _
  rw [← Finset.sum_filter_add_sum_filter_not Z (fun g ↦ g ≤ 2)]
  have hpart1 : ∑ g ∈ Z.filter (fun g ↦ g ≤ 2), w g / (1 / 4 + g ^ 2) ≤ C_small := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ ↦ div_nonneg (hw_nn g) (by positivity))
    intro g hg
    obtain ⟨hgZ, hg2⟩ := Finset.mem_filter.mp hg
    exact (hZ₁ g).mpr ⟨((hZ g).mp hgZ).1, hg2, ((hZ g).mp hgZ).2.2⟩
  let K : ℕ := Nat.log 2 ⌈T⌉₊ + 2
  have hpart2 : ∑ g ∈ Z.filter (fun g ↦ ¬ g ≤ 2), w g / (1 / 4 + g ^ 2) ≤
      ∑ j ∈ Finset.range K, (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) / (2 ^ j : ℝ) ^ 2 := by
    have hcover : Z.filter (fun g ↦ ¬ g ≤ 2) ⊆
        (Finset.range K).biUnion (fun j ↦ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ))) := by
      intro g hg
      obtain ⟨hgZ, hng2⟩ := Finset.mem_filter.mp hg
      push Not at hng2
      obtain ⟨_, hgT, _⟩ := (hZ g).mp hgZ
      rw [Finset.mem_biUnion]
      let j : ℕ := Nat.log 2 ⌊g⌋₊
      have hfl_ge2 : 2 ≤ ⌊g⌋₊ := Nat.le_floor (by norm_num; linarith)
      have hj_lt : j < K := by
        have hfl_le : ⌊g⌋₊ ≤ ⌈T⌉₊ := Nat.floor_le_of_le (hgT.trans (Nat.le_ceil T))
        have := Nat.log_mono_right (b := 2) hfl_le
        dsimp [j, K]; omega
      have hpow1 : (2 ^ j : ℝ) ≤ (⌊g⌋₊ : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : ⌊g⌋₊ ≠ 0)
      have hpow2 : (⌊g⌋₊ : ℝ) + 1 ≤ (2 ^ (j + 1) : ℝ) := by
        have : ⌊g⌋₊ < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊g⌋₊
        exact_mod_cast this
      by_cases heq : (2 ^ j : ℝ) = g
      · have hj1 : 1 ≤ j := by
          by_contra h0; push Not at h0
          have : j = 0 := by omega
          rw [this, pow_zero] at heq; linarith
        refine ⟨j - 1, Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hgZ, ?_, ?_⟩⟩
        · rw [← heq]
          exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega : j - 1 < j)
        · rw [show j - 1 + 1 = j by omega, heq]
      · refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨hgZ, ?_, ?_⟩⟩
        · exact lt_of_le_of_ne (hpow1.trans (Nat.floor_le (by linarith))) heq
        · linarith [Nat.lt_floor_add_one g]
    have hdisj_shells : Set.PairwiseDisjoint (Finset.range K : Set ℕ)
        (fun j ↦ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ))) := by
      intro j₁ _ j₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro g h1 h2
      have ha := (Finset.mem_filter.mp h1).2
      have hb := (Finset.mem_filter.mp h2).2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (2 ^ (j₁ + 1) : ℝ) ≤ (2 ^ j₂ : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
        linarith
      · have : (2 ^ (j₂ + 1) : ℝ) ≤ (2 ^ j₁ : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
        linarith
    calc ∑ g ∈ Z.filter (fun g ↦ ¬ g ≤ 2), w g / (1 / 4 + g ^ 2)
        ≤ ∑ g ∈ (Finset.range K).biUnion (fun j ↦ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ))),
            w g / (1 / 4 + g ^ 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcover (fun g _ _ ↦ div_nonneg (hw_nn g) (by positivity))
      _ = ∑ j ∈ Finset.range K, ∑ g ∈ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ)),
            w g / (1 / 4 + g ^ 2) := Finset.sum_biUnion hdisj_shells
      _ ≤ ∑ j ∈ Finset.range K, (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) / (2 ^ j : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          obtain ⟨Zj, hZj⟩ := exists_zero_finset hzf (show (0 : ℝ) < (2 ^ (j + 1) : ℝ) by positivity)
          have hsub_Zj : Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ)) ⊆ Zj := by
            intro g hg
            obtain ⟨hgZ, _, hgle⟩ := Finset.mem_filter.mp hg
            exact (hZj g).mpr ⟨((hZ g).mp hgZ).1, hgle, ((hZ g).mp hgZ).2.2⟩
          have hstep1 : ∑ g ∈ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ)),
              w g / (1 / 4 + g ^ 2) ≤ (∑ g ∈ Zj, w g) / (2 ^ j : ℝ) ^ 2 := by
            rw [Finset.sum_div]
            calc _ ≤ ∑ g ∈ Z.filter (fun g ↦ (2 ^ j : ℝ) < g ∧ g ≤ (2 ^ (j + 1) : ℝ)),
                  w g / (2 ^ j : ℝ) ^ 2 := by
                  refine Finset.sum_le_sum fun g hg ↦ ?_
                  have hgt := (Finset.mem_filter.mp hg).2.1
                  refine div_le_div_of_nonneg_left (hw_nn g) (by positivity) ?_
                  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) j]
              _ ≤ ∑ g ∈ Zj, w g / (2 ^ j : ℝ) ^ 2 :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub_Zj (fun g _ _ ↦ div_nonneg (hw_nn g) (by positivity))
          have h2j1 : (2 : ℝ) ≤ (2 ^ (j + 1) : ℝ) := by
            have : 2 ≤ 2 ^ (j + 1) := (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
            exact_mod_cast this
          have hup := hN_up (2 ^ (j + 1) : ℝ) Zj h2j1 hZj
          rw [Real.log_pow] at hup
          exact hstep1.trans (div_le_div_of_nonneg_right hup (by positivity))
  have htail : ∑ j ∈ Finset.range K, (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) / (2 ^ j : ℝ) ^ 2 ≤
      ∑' j : ℕ, (C₁ * (2 ^ (j + 1) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) / (2 ^ j : ℝ) ^ 2 :=
    hsum_dyad.sum_le_tsum (Finset.range K) (fun j _ ↦ by
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity)
  linarith

lemma pillar2_zero_count_lower (hzf : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0) (A : ℝ) :
    ∃ (T : ℝ) (Z : Finset ℝ), 2 ≤ T ∧
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ T ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0) ∧
      A * T < ∑ g ∈ Z.filter (fun g ↦ 1 ≤ g ∧ g ≤ T / 2),
        ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) := by
  classical
  obtain ⟨C_up, hCup_pos, hF_upper⟩ := norm_F_half_upper
  obtain ⟨C_lo, hClo_pos, hF_lower⟩ := log_norm_F_half_lower
  by_contra hno
  push Not at hno
  let A' : ℝ := max A 1
  have hA'_pos : 0 < A' := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hN_lin : ∀ (t : ℝ) (Z : Finset ℝ), 1 ≤ t →
      (∀ g : ℝ, g ∈ Z ↔ 0 < g ∧ g ≤ t ∧ L₄ (1 / 2 + (g : ℂ) * Complex.I) = 0) →
      ∑ g ∈ Z.filter (fun g ↦ 1 ≤ g), ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) ≤
        2 * A' * t := by
    intro t Z ht hZ
    obtain ⟨Z2, hZ2⟩ := exists_zero_finset hzf (by linarith : (0 : ℝ) < 2 * t)
    have hle := hno (2 * t) Z2 (by linarith) hZ2
    have hsub : Z.filter (fun g ↦ 1 ≤ g) ⊆ Z2.filter (fun g ↦ 1 ≤ g ∧ g ≤ 2 * t / 2) := by
      intro g hg
      obtain ⟨hgZ, hg1⟩ := Finset.mem_filter.mp hg
      obtain ⟨hg0, hgt, hL0⟩ := (hZ g).mp hgZ
      exact Finset.mem_filter.mpr ⟨(hZ2 g).mpr ⟨hg0, by linarith, hL0⟩, hg1, by linarith⟩
    calc _ ≤ ∑ g ∈ Z2.filter (fun g ↦ 1 ≤ g ∧ g ≤ 2 * t / 2),
            ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.cast_nonneg _)
      _ ≤ A * (2 * t) := hle
      _ ≤ A' * (2 * t) := mul_le_mul_of_nonneg_right (le_max_left A 1) (by linarith)
      _ = 2 * A' * t := by ring
  obtain ⟨Z_small, hZ_small⟩ := exists_zero_finset hzf zero_lt_one
  let w (g : ℝ) : ℝ := ((analyticOrderAt L₄ (1 / 2 + (g : ℂ) * Complex.I)).toNat : ℝ)
  have hw_nn : ∀ g, 0 ≤ w g := fun _ ↦ Nat.cast_nonneg _
  let N_small : ℝ := ∑ g ∈ Z_small, w g
  let L_small : ℝ := ∑ g ∈ Z_small, w g * |Real.log g|
  have hsum_k : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) := by
    refine summable_succ_mul_half_pow.congr fun k ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  let S_dyad : ℝ := ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)
  have hcontra : ∀ R : ℝ, 10 ≤ R →
      (1 / 5) * R * Real.log R ≤
        (2 * C_lo + C_up + 1 + 12 * A' * Real.log 2 * S_dyad) * R +
        (2 * N_small) * Real.log (3 * R) + (Real.log ‖F_half 0‖ + 2 * L_small) := by
    intro R hR
    have hR_pos : 0 < R := by linarith
    have hfin_supp := (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (9 * R ^ 2))).finiteSupport
      (isCompact_closedBall (0 : ℂ) (9 * R ^ 2))
    have hinf_Ioo : (Set.Ioo (89 / 10 * R ^ 2) (9 * R ^ 2)).Infinite := Set.Ioo_infinite (by nlinarith)
    have hfin_norms : ((fun u : ℂ ↦ ‖u‖) '' (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (9 * R ^ 2))).support).Finite :=
      hfin_supp.image _
    obtain ⟨ρ, hρ_mem, hρ_avoid⟩ := (hinf_Ioo.sdiff hfin_norms).nonempty
    have hρ_gt : 89 / 10 * R ^ 2 < ρ := hρ_mem.1
    have hρ_lt : ρ < 9 * R ^ 2 := hρ_mem.2
    have hρ_pos : 0 < ρ := by nlinarith
    have hρ_ge16 : 16 ≤ ρ := by nlinarith
    have hsqrt_le : Real.sqrt ρ ≤ 3 * R := by rw [Real.sqrt_le_left (by positivity)]; nlinarith
    have hFsph : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, F_half z ≠ 0 := by
      intro z hz hFz0
      rw [mem_sphere_zero_iff_norm] at hz
      have hmem_cb : z ∈ Metric.closedBall (0 : ℂ) (9 * R ^ 2) := by
        rw [mem_closedBall_zero_iff, hz]; linarith
      have hne0 : analyticOrderAt F_half z ≠ 0 :=
        fun h0 ↦ ((F_half_an_closedBall (9 * R ^ 2) z hmem_cb).analyticOrderAt_eq_zero.mp h0) hFz0
      have hsupp : z ∈ (MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (9 * R ^ 2))).support := by
        rw [Function.mem_support, MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall (9 * R ^ 2)) hmem_cb]
        cases h : analyticOrderAt F_half z with
        | top => exact absurd h (F_half_analyticOrderAt_ne_top _)
        | coe n =>
          rw [enat_map_cast_untop₀]
          exact_mod_cast (fun hn : n = 0 ↦ hne0 (by rw [h, hn]; rfl))
      exact hρ_avoid ⟨z, hsupp, hz⟩
    let M : ℝ := Real.exp ((3 * R / 2) * Real.log (3 * R) + C_up * (3 * R))
    have hM1 : 1 ≤ M := Real.one_le_exp (by
      have : 0 ≤ Real.log (3 * R) := Real.log_nonneg (by linarith); positivity)
    have hFM : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖F_half z‖ ≤ M := by
      intro z hz
      have hle := hF_upper ρ hρ_ge16 z (Metric.sphere_subset_closedBall hz)
      refine hle.trans (Real.exp_le_exp.mpr ?_)
      have h1 : Real.log (Real.sqrt ρ) ≤ Real.log (3 * R) :=
        Real.log_le_log (Real.sqrt_pos.mpr hρ_pos) hsqrt_le
      have hnn : 0 ≤ Real.log (Real.sqrt ρ) := Real.log_nonneg (by
        rw [Real.le_sqrt zero_le_one hρ_pos.le]; nlinarith)
      nlinarith [mul_le_mul hsqrt_le h1 hnn (by positivity)]
    obtain ⟨hFR_ne, hFR_lo⟩ := hF_lower R hR
    have hharn := harnack_zero_lower_bound differentiable_F_half F_half_zero_ne_zero
      (r := R ^ 2) (ρ := ρ) (M := M) (by positivity) (by nlinarith)
      (w := ((R ^ 2 : ℝ) : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg R)])
      hFR_ne hFsph hM1 hFM
    have hLHS : (1 / 5) * R * Real.log R - (2 * C_lo + C_up + 1) * R ≤
        ((ρ + R ^ 2) / (ρ - R ^ 2)) * Real.log ‖F_half ((R ^ 2 : ℝ) : ℂ)‖ -
          (2 * R ^ 2 / (ρ - R ^ 2)) * Real.log M := by
      have hden_pos : 0 < ρ - R ^ 2 := by nlinarith
      have hcoef1_ge : (5 : ℝ) / 4 ≤ (ρ + R ^ 2) / (ρ - R ^ 2) := by
        rw [div_le_div_iff₀ (by norm_num) hden_pos]; nlinarith
      have hcoef1_le : (ρ + R ^ 2) / (ρ - R ^ 2) ≤ 2 := by rw [div_le_iff₀ hden_pos]; nlinarith
      have hcoef2_le : 2 * R ^ 2 / (ρ - R ^ 2) ≤ 26 / 100 := by rw [div_le_iff₀ hden_pos]; nlinarith
      have hlogM_eq : Real.log M = (3 * R / 2) * Real.log (3 * R) + C_up * (3 * R) := Real.log_exp _
      have hlog3R : Real.log (3 * R) ≤ Real.log R + 2 := by
        rw [Real.log_mul (by norm_num) hR_pos.ne']
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      have hlogM_le : Real.log M ≤ (3 / 2) * R * Real.log R + (3 + 3 * C_up) * R := by
        rw [hlogM_eq]; nlinarith
      have hlogM_nn : 0 ≤ Real.log M := Real.log_nonneg hM1
      have hlogR_nn : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
      have hterm1 : (5 / 4) * ((R / 2) * Real.log R) - 2 * C_lo * R ≤
          ((ρ + R ^ 2) / (ρ - R ^ 2)) * Real.log ‖F_half ((R ^ 2 : ℝ) : ℂ)‖ := by
        have h1 := mul_le_mul_of_nonneg_left hFR_lo (show 0 ≤ (ρ + R ^ 2) / (ρ - R ^ 2) by positivity)
        nlinarith [mul_le_mul_of_nonneg_right hcoef1_ge (show 0 ≤ (R / 2) * Real.log R by positivity),
          mul_le_mul_of_nonneg_right hcoef1_le (show 0 ≤ C_lo * R by positivity)]
      have hterm2 : (2 * R ^ 2 / (ρ - R ^ 2)) * Real.log M ≤
          (26 / 100) * ((3 / 2) * R * Real.log R + (3 + 3 * C_up) * R) :=
        mul_le_mul hcoef2_le hlogM_le hlogM_nn (by norm_num)
      nlinarith
    obtain ⟨Zρ, hZρ⟩ := exists_zero_finset hzf (Real.sqrt_pos.mpr hρ_pos)
    have hzero_sum_eq : ∑ᶠ u, (MeromorphicOn.divisor F_half (Metric.ball (0 : ℂ) ρ) u : ℝ) * Real.log (ρ / ‖u‖) =
        2 * ∑ g ∈ Zρ, w g * Real.log (Real.sqrt ρ / g) := by
      have hdiv_eq : ∀ u : ℂ, MeromorphicOn.divisor F_half (Metric.ball (0 : ℂ) ρ) u =
          MeromorphicOn.divisor F_half (Metric.closedBall (0 : ℂ) (Real.sqrt ρ ^ 2)) u := by
        intro u
        rw [Real.sq_sqrt hρ_pos.le]
        by_cases hub : u ∈ Metric.ball (0 : ℂ) ρ
        · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ((F_half_an_closedBall ρ).mono Metric.ball_subset_closedBall) hub,
            MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall ρ) (Metric.ball_subset_closedBall hub)]
        · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hub]
          by_cases hucb : u ∈ Metric.closedBall (0 : ℂ) ρ
          · have husph : u ∈ Metric.sphere (0 : ℂ) ρ := by
              rw [mem_ball_zero_iff, not_lt] at hub
              rw [mem_closedBall_zero_iff] at hucb
              rw [mem_sphere_zero_iff_norm]; linarith
            rw [MeromorphicOn.AnalyticOnNhd.divisor_apply (F_half_an_closedBall ρ) hucb,
              (F_half_an_closedBall ρ u hucb).analyticOrderAt_eq_zero.mpr (hFsph u husph)]
            simp
          · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hucb]
      simp_rw [hdiv_eq]
      rw [F_half_divisor_weighted_sum hzf (Real.sqrt_pos.mpr hρ_pos) hZρ (fun x ↦ Real.log (ρ / x)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hg0 := ((hZρ g).mp hg).1
      have hlog2 : Real.log (ρ / g ^ 2) = 2 * Real.log (Real.sqrt ρ / g) := by
        rw [show ρ / g ^ 2 = (Real.sqrt ρ / g) ^ 2 by rw [div_pow, Real.sq_sqrt hρ_pos.le], Real.log_pow]
        norm_num
      rw [hlog2]; ring
    have hRHS : ∑ᶠ u, (MeromorphicOn.divisor F_half (Metric.ball (0 : ℂ) ρ) u : ℝ) * Real.log (ρ / ‖u‖) ≤
        2 * (N_small * Real.log (3 * R) + L_small) + 12 * A' * Real.log 2 * S_dyad * R := by
      rw [hzero_sum_eq, ← Finset.sum_filter_add_sum_filter_not Zρ (fun g ↦ 1 ≤ g)]
      have hsmall_bd : ∑ g ∈ Zρ.filter (fun g ↦ ¬ 1 ≤ g), w g * Real.log (Real.sqrt ρ / g) ≤
          N_small * Real.log (3 * R) + L_small := by
        have hsub_sm : Zρ.filter (fun g ↦ ¬ 1 ≤ g) ⊆ Z_small := by
          intro g hg
          obtain ⟨hgZ, hng1⟩ := Finset.mem_filter.mp hg
          push Not at hng1
          exact (hZ_small g).mpr ⟨((hZρ g).mp hgZ).1, hng1.le, ((hZρ g).mp hgZ).2.2⟩
        have hlog3R_nn : 0 ≤ Real.log (3 * R) := Real.log_nonneg (by linarith)
        calc ∑ g ∈ Zρ.filter (fun g ↦ ¬ 1 ≤ g), w g * Real.log (Real.sqrt ρ / g)
            ≤ ∑ g ∈ Zρ.filter (fun g ↦ ¬ 1 ≤ g), (w g * Real.log (3 * R) + w g * |Real.log g|) := by
              refine Finset.sum_le_sum fun g hg ↦ ?_
              have hg0 := ((hZρ g).mp (Finset.mem_filter.mp hg).1).1
              rw [Real.log_div (Real.sqrt_pos.mpr hρ_pos).ne' hg0.ne']
              have h1 := Real.log_le_log (Real.sqrt_pos.mpr hρ_pos) hsqrt_le
              have h2 : -Real.log g ≤ |Real.log g| := neg_le_abs _
              nlinarith [hw_nn g]
          _ ≤ ∑ g ∈ Z_small, (w g * Real.log (3 * R) + w g * |Real.log g|) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_sm (fun g _ _ ↦ by positivity [hw_nn g])
          _ = N_small * Real.log (3 * R) + L_small := by rw [Finset.sum_add_distrib, ← Finset.sum_mul]
      let K : ℕ := Nat.log 2 ⌈Real.sqrt ρ⌉₊ + 2
      have hbig_bd : ∑ g ∈ Zρ.filter (fun g ↦ 1 ≤ g), w g * Real.log (Real.sqrt ρ / g) ≤
          6 * A' * Real.log 2 * S_dyad * R := by
        let shell (k : ℕ) := Zρ.filter (fun g ↦ 1 ≤ g ∧ Real.sqrt ρ / (2 ^ (k + 1) : ℝ) < g ∧ g ≤ Real.sqrt ρ / (2 ^ k : ℝ))
        have hcover : Zρ.filter (fun g ↦ 1 ≤ g) ⊆ (Finset.range K).biUnion shell := by
          intro g hg
          obtain ⟨hgZ, hg1⟩ := Finset.mem_filter.mp hg
          obtain ⟨hg0, hg_le, _⟩ := (hZρ g).mp hgZ
          rw [Finset.mem_biUnion]
          let q : ℝ := Real.sqrt ρ / g
          have hq1 : 1 ≤ q := (one_le_div hg0).mpr hg_le
          let k : ℕ := Nat.log 2 ⌊q⌋₊
          have hfl_ge1 : 1 ≤ ⌊q⌋₊ := Nat.le_floor (by simpa using hq1)
          have hk_lt : k < K := by
            have hq_le : q ≤ Real.sqrt ρ := div_le_self (Real.sqrt_nonneg _) hg1
            have hfl_le : ⌊q⌋₊ ≤ ⌈Real.sqrt ρ⌉₊ := Nat.floor_le_of_le (hq_le.trans (Nat.le_ceil _))
            have := Nat.log_mono_right (b := 2) hfl_le
            dsimp [k, K]; omega
          have hpow1 : (2 ^ k : ℝ) ≤ q :=
            (show (2 ^ k : ℝ) ≤ (⌊q⌋₊ : ℝ) by exact_mod_cast Nat.pow_log_le_self 2 (by omega)).trans
              (Nat.floor_le (by linarith))
          have hpow2 : q < (2 ^ (k + 1) : ℝ) := by
            have h1 : ⌊q⌋₊ < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊q⌋₊
            have h2 : (⌊q⌋₊ : ℝ) + 1 ≤ (2 ^ (k + 1) : ℝ) := by exact_mod_cast h1
            linarith [Nat.lt_floor_add_one q]
          refine ⟨k, Finset.mem_range.mpr hk_lt, Finset.mem_filter.mpr ⟨hgZ, hg1, ?_, ?_⟩⟩
          · rw [div_lt_iff₀ (by positivity)]
            have := (div_lt_iff₀ hg0).mp hpow2
            linarith
          · rw [le_div_iff₀ (by positivity)]
            have := (le_div_iff₀ hg0).mp hpow1
            linarith
        have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) shell := by
          intro k₁ _ k₂ _ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]
          intro g hg1 hg2
          have h1 := (Finset.mem_filter.mp hg1).2
          have h2 := (Finset.mem_filter.mp hg2).2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hpow : (2 ^ (k₁ + 1) : ℝ) ≤ (2 ^ k₂ : ℝ) := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
            have hdiv : Real.sqrt ρ / (2 ^ k₂ : ℝ) ≤ Real.sqrt ρ / (2 ^ (k₁ + 1) : ℝ) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hpow
            linarith
          · have hpow : (2 ^ (k₂ + 1) : ℝ) ≤ (2 ^ k₁ : ℝ) := by
              exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
            have hdiv : Real.sqrt ρ / (2 ^ k₁ : ℝ) ≤ Real.sqrt ρ / (2 ^ (k₂ + 1) : ℝ) :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity) hpow
            linarith
        calc ∑ g ∈ Zρ.filter (fun g ↦ 1 ≤ g), w g * Real.log (Real.sqrt ρ / g)
            ≤ ∑ g ∈ (Finset.range K).biUnion shell, w g * Real.log (Real.sqrt ρ / g) :=
              Finset.sum_le_sum_of_subset_of_nonneg hcover (fun g hg _ ↦ by
                obtain ⟨k, _, hgk⟩ := Finset.mem_biUnion.mp hg
                have ⟨hg0, hgle, _⟩ := (hZρ g).mp (Finset.mem_filter.mp hgk).1
                exact mul_nonneg (hw_nn g) (Real.log_nonneg ((one_le_div hg0).mpr hgle)))
          _ = ∑ k ∈ Finset.range K, ∑ g ∈ shell k, w g * Real.log (Real.sqrt ρ / g) :=
              Finset.sum_biUnion hdisj
          _ ≤ ∑ k ∈ Finset.range K, (6 * A' * Real.log 2 * R) * (((k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              by_cases hk_ne : (shell k).Nonempty
              · obtain ⟨g₀, hg₀⟩ := hk_ne
                have ht1 : 1 ≤ Real.sqrt ρ / (2 ^ k : ℝ) := by
                  have h := (Finset.mem_filter.mp hg₀).2; linarith
                obtain ⟨Zk, hZk⟩ := exists_zero_finset hzf (by linarith : (0 : ℝ) < Real.sqrt ρ / (2 ^ k : ℝ))
                have hsub_Zk : shell k ⊆ Zk.filter (fun g ↦ 1 ≤ g) := by
                  intro g hg
                  obtain ⟨hgZ, hg1, _, hgle⟩ := Finset.mem_filter.mp hg
                  exact Finset.mem_filter.mpr ⟨(hZk g).mpr ⟨((hZρ g).mp hgZ).1, hgle, ((hZρ g).mp hgZ).2.2⟩, hg1⟩
                have hlog_bd : ∀ g ∈ shell k, Real.log (Real.sqrt ρ / g) ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
                  intro g hg
                  obtain ⟨hgZ, _, hglt, _⟩ := Finset.mem_filter.mp hg
                  have hg0 := ((hZρ g).mp hgZ).1
                  have hrat : Real.sqrt ρ / g ≤ (2 ^ (k + 1) : ℝ) := by
                    rw [div_le_iff₀ hg0]
                    have := (div_lt_iff₀ (show (0 : ℝ) < 2 ^ (k + 1) by positivity)).mp hglt
                    linarith
                  calc Real.log (Real.sqrt ρ / g) ≤ Real.log ((2 ^ (k + 1) : ℝ)) :=
                        Real.log_le_log (div_pos (Real.sqrt_pos.mpr hρ_pos) hg0) hrat
                    _ = ((k + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (k + 1)
                have hlog2_nn : 0 ≤ ((k + 1 : ℕ) : ℝ) * Real.log 2 :=
                  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))
                calc ∑ g ∈ shell k, w g * Real.log (Real.sqrt ρ / g)
                    ≤ ∑ g ∈ shell k, w g * (((k + 1 : ℕ) : ℝ) * Real.log 2) :=
                      Finset.sum_le_sum fun g hg ↦ mul_le_mul_of_nonneg_left (hlog_bd g hg) (hw_nn g)
                  _ ≤ ∑ g ∈ Zk.filter (fun g ↦ 1 ≤ g), w g * (((k + 1 : ℕ) : ℝ) * Real.log 2) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub_Zk (fun g _ _ ↦ mul_nonneg (hw_nn g) hlog2_nn)
                  _ = (∑ g ∈ Zk.filter (fun g ↦ 1 ≤ g), w g) * (((k + 1 : ℕ) : ℝ) * Real.log 2) :=
                      (Finset.sum_mul ..).symm
                  _ ≤ (2 * A' * (Real.sqrt ρ / (2 ^ k : ℝ))) * (((k + 1 : ℕ) : ℝ) * Real.log 2) :=
                      mul_le_mul_of_nonneg_right (hN_lin _ Zk ht1 hZk) hlog2_nn
                  _ ≤ (2 * A' * (3 * R / (2 ^ k : ℝ))) * (((k + 1 : ℕ) : ℝ) * Real.log 2) := by gcongr
                  _ = (6 * A' * Real.log 2 * R) * (((k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) := by ring
              · rw [Finset.not_nonempty_iff_eq_empty.mp hk_ne, Finset.sum_empty]
                have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity
          _ = (6 * A' * Real.log 2 * R) * ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) :=
              (Finset.mul_sum ..).symm
          _ ≤ (6 * A' * Real.log 2 * R) * S_dyad :=
              mul_le_mul_of_nonneg_left (hsum_k.sum_le_tsum (Finset.range K) (fun k _ ↦ by positivity))
                (by have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num); positivity)
          _ = 6 * A' * Real.log 2 * S_dyad * R := by ring
      linarith
    linarith
  let K₁ : ℝ := 2 * C_lo + C_up + 1 + 12 * A' * Real.log 2 * S_dyad
  let K₂ : ℝ := 2 * N_small
  let K₃ : ℝ := Real.log ‖F_half 0‖ + 2 * L_small
  let R : ℝ := max 10 (Real.exp (5 * (|K₁| + |K₂| + |K₃| + 10)))
  have hR10 : 10 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hlogR_ge : 5 * (|K₁| + |K₂| + |K₃| + 10) ≤ Real.log R := by
    rw [← Real.log_exp (5 * (|K₁| + |K₂| + |K₃| + 10))]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hhc := hcontra R hR10
  have hlog3R_le : Real.log (3 * R) ≤ R := by
    have h1 : Real.log (3 * R) = Real.log 3 + Real.log R := Real.log_mul (by norm_num) hR_pos.ne'
    have h2 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have h4 : Real.log R ≤ R / 2 := by
      have := Real.log_le_sub_one_of_pos (show 0 < R / 2 by positivity)
      rw [Real.log_div hR_pos.ne' (by norm_num)] at this
      linarith [Real.log_two_lt_d9]
    linarith
  have hK₂_nn : 0 ≤ K₂ := by dsimp [K₂, N_small]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun g _ ↦ hw_nn g)
  have hK₁_le : K₁ * R ≤ |K₁| * R := mul_le_mul_of_nonneg_right (le_abs_self K₁) hR_pos.le
  have hK₂_le : K₂ * Real.log (3 * R) ≤ |K₂| * R :=
    (mul_le_mul_of_nonneg_left hlog3R_le hK₂_nn).trans (mul_le_mul_of_nonneg_right (le_abs_self K₂) hR_pos.le)
  have hK₃_le : K₃ ≤ |K₃| * R := (le_abs_self K₃).trans (le_mul_of_one_le_right (abs_nonneg K₃) (by linarith))
  nlinarith

end GoldbachChebyshevModFour
