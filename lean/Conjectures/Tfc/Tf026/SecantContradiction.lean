import Conjectures.Tfc.Tf026.LimitStates

/-!
# Wave 2B for TF026: Normalized secant contradiction and uniform large-q sector uniqueness

Sections 6 and 7 of the TF026 proof:
- Joint continuity and asymptotic limits of `reactFDeriv` in both the finite-`q` and
  infinite-`q` regimes (`reactFDeriv_tendsto_finite`, `reactFDeriv_tendsto_top_lt_one`,
  `reactFDeriv_tendsto_top_gt_one`);
- Normalized secant compactness in `X_σ` (`secant_compactness`);
- Finite-`q` contradiction via `TfcTf000.NewtonKernelIntegral.ground_integral_kernel_eq_zero`
  (`no_distinct_centered_finite_q`);
- Infinite-`q` contradiction via `TF026.HardCap.contact_sphere` and `TF026.HardCap.kernel_zero`
  (`no_distinct_centered_infinite_q`);
- Uniform large-`q` sector uniqueness (`sector_large_q_uniqueness`).
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TF026

open TfcTf000

/-! ### Section 1: Joint continuity and limits of `reactFDeriv` -/

private lemma mul_rpow_tendsto_zero_of_lt_one {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun j => f j * θ ^ (f j)) atTop (𝓝 0) := by
  set c : ℝ := -Real.log θ
  have hc : 0 < c := neg_pos.mpr (Real.log_neg hθ0 hθ1)
  have hbound : Tendsto (fun j => 4 / (c ^ (2 : ℕ) * f j)) atTop (𝓝 0) := by
    have hden : Tendsto (fun j => c ^ (2 : ℕ) * f j) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (sq_pos_of_pos hc)).mpr hf
    exact tendsto_const_nhds.div_atTop hden
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [hf.eventually_gt_atTop (0 : ℝ)] with j hj
    exact mul_nonneg hj.le (Real.rpow_nonneg hθ0.le _)
  · filter_upwards [hf.eventually_gt_atTop (0 : ℝ)] with j hj
    have hct : 0 < c * f j := mul_pos hc hj
    have hexp_half : c * f j / 2 < Real.exp (c * f j / 2) := by
      have h1 := Real.add_one_le_exp (c * f j / 2)
      linarith
    have hsq : (c * f j / 2) ^ (2 : ℕ) ≤ Real.exp (c * f j) := by
      have h1 : (c * f j / 2) ^ (2 : ℕ) ≤ (Real.exp (c * f j / 2)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hexp_half.le 2
      have h2 : (Real.exp (c * f j / 2)) ^ (2 : ℕ) = Real.exp (c * f j) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      rwa [h2] at h1
    have hθ_eq : θ ^ (f j) = (Real.exp (c * f j))⁻¹ := by
      rw [Real.rpow_def_of_pos hθ0, ← Real.exp_neg]
      congr 1
      dsimp only [c]
      ring
    rw [hθ_eq, ← div_eq_mul_inv]
    calc
      f j / Real.exp (c * f j) ≤ f j / (c * f j / 2) ^ (2 : ℕ) :=
        div_le_div_of_nonneg_left hj.le (by positivity) hsq
      _ = 4 / (c ^ (2 : ℕ) * f j) := by
        field_simp [hc.ne', hj.ne']
        ring

theorem reactFDeriv_tendsto_finite {p q₀ v₀ : ℝ} {q_seq v_seq : ℕ → ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hq₀ : 2 * p ≤ q₀)
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_lim : Tendsto q_seq atTop (𝓝 q₀))
    (hv_nn : ∀ j, 0 ≤ v_seq j)
    (hv_lim : Tendsto v_seq atTop (𝓝 v₀)) :
    Tendsto (fun j => reactFDeriv p (q_seq j) (v_seq j)) atTop (𝓝 (reactFDeriv p q₀ v₀)) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp2
  have hpq₀ : p < q₀ := by linarith
  have hK1 : 0 < p / (2 - p) - 1 := by
    rw [sub_pos, one_lt_div ha]
    linarith
  have hv₀_nn : 0 ≤ v₀ := ge_of_tendsto hv_lim (Eventually.of_forall hv_nn)
  rcases hv₀_nn.eq_or_lt with rfl | hv₀_pos
  · have hzero : reactFDeriv p q₀ 0 = 0 := by simp [reactFDeriv]
    rw [hzero]
    have hbd_tend : Tendsto (fun j => (p / (2 - p)) * (v_seq j) ^ (p / (2 - p) - 1))
        atTop (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hK1.le).tendsto (0 : ℝ)
      rw [Real.zero_rpow hK1.ne'] at hc
      simpa only [Function.comp_apply, mul_zero] using (hc.comp hv_lim).const_mul (p / (2 - p))
    exact squeeze_zero (fun j => (reactFDeriv_le hp1 hp2 (hq_ge j) (hv_nn j)).1)
      (fun j => (reactFDeriv_le hp1 hp2 (hq_ge j) (hv_nn j)).2) hbd_tend
  · set s₀ : ℝ := invG p q₀ v₀
    have hs₀_pos : 0 < s₀ := invG_pos hp2 hpq₀ hv₀_pos
    have hg_lim : Tendsto (fun j => invG p (q_seq j) (v_seq j)) atTop (𝓝 s₀) :=
      invG_tendsto_finite hp1 hp2 hq₀ hq_ge hq_lim hv_nn hv_lim
    have hnum : Tendsto (fun j => p * (invG p (q_seq j) (v_seq j)) ^ (2 * p - 2))
        atTop (𝓝 (p * s₀ ^ (2 * p - 2))) :=
      (hg_lim.rpow_const (Or.inl hs₀_pos.ne')).const_mul p
    have hpow_q : Tendsto (fun j => (invG p (q_seq j) (v_seq j)) ^ (q_seq j - 2))
        atTop (𝓝 (s₀ ^ (q₀ - 2))) :=
      hg_lim.rpow (hq_lim.sub tendsto_const_nhds) (Or.inl hs₀_pos.ne')
    have hden : Tendsto (fun j => (2 - p) + (q_seq j - p) * (invG p (q_seq j) (v_seq j)) ^ (q_seq j - 2))
        atTop (𝓝 ((2 - p) + (q₀ - p) * s₀ ^ (q₀ - 2))) :=
      tendsto_const_nhds.add ((hq_lim.sub tendsto_const_nhds).mul hpow_q)
    have hden_pos : 0 < (2 - p) + (q₀ - p) * s₀ ^ (q₀ - 2) := by
      have hqp₀ : 0 < q₀ - p := sub_pos.mpr hpq₀
      positivity
    have hquot := hnum.div hden hden_pos.ne'
    have hval : reactFDeriv p q₀ v₀ =
        p * s₀ ^ (2 * p - 2) / ((2 - p) + (q₀ - p) * s₀ ^ (q₀ - 2)) := by
      simp [reactFDeriv, not_le.mpr hv₀_pos, s₀]
    rw [hval]
    refine hquot.congr' ?_
    filter_upwards [hv_lim.eventually (Ioi_mem_nhds hv₀_pos)] with j hj
    simp [reactFDeriv, not_le.mpr hj]

theorem reactFDeriv_tendsto_top_lt_one {p v₀ : ℝ} {q_seq v_seq : ℕ → ℝ}
    (hp1 : 1 < p) (hp2 : p < 2)
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_top : Tendsto q_seq atTop atTop)
    (hv_nn : ∀ j, 0 ≤ v_seq j)
    (hv_lim : Tendsto v_seq atTop (𝓝 v₀))
    (hv₀_lt1 : v₀ < 1) :
    Tendsto (fun j => reactFDeriv p (q_seq j) (v_seq j))
      atTop (𝓝 ((p / (2 - p)) * v₀ ^ (p / (2 - p) - 1))) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp2
  have hK1 : 0 < p / (2 - p) - 1 := by
    rw [sub_pos, one_lt_div ha]
    linarith
  have hv₀_nn : 0 ≤ v₀ := ge_of_tendsto hv_lim (Eventually.of_forall hv_nn)
  rcases hv₀_nn.eq_or_lt with rfl | hv₀_pos
  · rw [Real.zero_rpow hK1.ne', mul_zero]
    have hbd_tend : Tendsto (fun j => (p / (2 - p)) * (v_seq j) ^ (p / (2 - p) - 1))
        atTop (𝓝 0) := by
      have hc := (Real.continuous_rpow_const hK1.le).tendsto (0 : ℝ)
      rw [Real.zero_rpow hK1.ne'] at hc
      simpa only [Function.comp_apply, mul_zero] using (hc.comp hv_lim).const_mul (p / (2 - p))
    exact squeeze_zero (fun j => (reactFDeriv_le hp1 hp2 (hq_ge j) (hv_nn j)).1)
      (fun j => (reactFDeriv_le hp1 hp2 (hq_ge j) (hv_nn j)).2) hbd_tend
  · set s₀ : ℝ := v₀ ^ (1 / (2 - p))
    have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos hv₀_pos _
    have hs₀_lt1 : s₀ < 1 := Real.rpow_lt_one hv₀_pos.le hv₀_lt1 (one_div_pos.mpr ha)
    have hg_lim : Tendsto (fun j => invG p (q_seq j) (v_seq j)) atTop (𝓝 s₀) := by
      have h1 := invG_tendsto_top hp1 hp2 hq_ge hq_top hv_nn hv_lim
      rwa [min_eq_left hs₀_lt1.le] at h1
    set θ : ℝ := (s₀ + 1) / 2
    have hθ0 : 0 < θ := by dsimp only [θ]; linarith
    have hs₀_lt_θ : s₀ < θ := by dsimp only [θ]; linarith
    have hθ_lt1 : θ < 1 := by dsimp only [θ]; linarith
    have hqp_top : Tendsto (fun j => q_seq j - p) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-p) hq_top
    have hterm_zero : Tendsto (fun j => (q_seq j - p) * (invG p (q_seq j) (v_seq j)) ^ (q_seq j - 2))
        atTop (𝓝 0) := by
      have hdom : Tendsto (fun j => θ ^ (p - 2) * ((q_seq j - p) * θ ^ (q_seq j - p)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using (mul_rpow_tendsto_zero_of_lt_one hθ0 hθ_lt1 hqp_top).const_mul (θ ^ (p - 2))
      refine squeeze_zero' ?_ ?_ hdom
      · refine Eventually.of_forall fun j => ?_
        have hpq : p < q_seq j := by linarith [hq_ge j]
        exact mul_nonneg (sub_pos.mpr hpq).le (Real.rpow_nonneg (invG_nonneg hp2 hpq (v_seq j)) _)
      · filter_upwards [hg_lim.eventually (Iio_mem_nhds hs₀_lt_θ)] with j hj
        have hpq : p < q_seq j := by linarith [hq_ge j]
        have hq2_nn : 0 ≤ q_seq j - 2 := by linarith [hq_ge j]
        have hpow_le : (invG p (q_seq j) (v_seq j)) ^ (q_seq j - 2) ≤ θ ^ (q_seq j - 2) :=
          Real.rpow_le_rpow (invG_nonneg hp2 hpq (v_seq j)) hj.le hq2_nn
        have hθ_split : θ ^ (q_seq j - 2) = θ ^ (p - 2) * θ ^ (q_seq j - p) := by
          rw [← Real.rpow_add hθ0]
          congr 1
          ring
        calc
          (q_seq j - p) * (invG p (q_seq j) (v_seq j)) ^ (q_seq j - 2)
              ≤ (q_seq j - p) * θ ^ (q_seq j - 2) :=
                mul_le_mul_of_nonneg_left hpow_le (sub_pos.mpr hpq).le
          _ = θ ^ (p - 2) * ((q_seq j - p) * θ ^ (q_seq j - p)) := by
                rw [hθ_split]; ring
    have hnum : Tendsto (fun j => p * (invG p (q_seq j) (v_seq j)) ^ (2 * p - 2))
        atTop (𝓝 (p * s₀ ^ (2 * p - 2))) :=
      (hg_lim.rpow_const (Or.inl hs₀_pos.ne')).const_mul p
    have hden : Tendsto (fun j => (2 - p) + (q_seq j - p) * (invG p (q_seq j) (v_seq j)) ^ (q_seq j - 2))
        atTop (𝓝 (2 - p)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := 2 - p)).add hterm_zero
    have hquot := hnum.div hden ha.ne'
    have hval : p * s₀ ^ (2 * p - 2) / (2 - p) = (p / (2 - p)) * v₀ ^ (p / (2 - p) - 1) := by
      dsimp only [s₀]
      have hexp : 1 / (2 - p) * (2 * p - 2) = p / (2 - p) - 1 := by
        field_simp [ha.ne']
        ring
      rw [← Real.rpow_mul hv₀_pos.le, hexp, div_mul_eq_mul_div]
    rw [← hval]
    refine hquot.congr' ?_
    filter_upwards [hv_lim.eventually (Ioi_mem_nhds hv₀_pos)] with j hj
    simp [reactFDeriv, not_le.mpr hj]

theorem reactFDeriv_tendsto_top_gt_one {p v₀ : ℝ} {q_seq v_seq : ℕ → ℝ}
    (hp1 : 1 < p) (hp2 : p < 2)
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_top : Tendsto q_seq atTop atTop)
    (hv_nn : ∀ j, 0 ≤ v_seq j)
    (hv_lim : Tendsto v_seq atTop (𝓝 v₀))
    (hv₀_gt1 : 1 < v₀) :
    Tendsto (fun j => reactFDeriv p (q_seq j) (v_seq j)) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp2
  have hv₀_pos : 0 < v₀ := zero_lt_one.trans hv₀_gt1
  have hg_lim : Tendsto (fun j => invG p (q_seq j) (v_seq j)) atTop (𝓝 1) := by
    have h1 := invG_tendsto_top hp1 hp2 hq_ge hq_top hv_nn hv_lim
    have hge1 : 1 ≤ v₀ ^ (1 / (2 - p)) := Real.one_le_rpow hv₀_gt1.le (one_div_pos.mpr ha).le
    rwa [min_eq_right hge1] at h1
  have hga_lim : Tendsto (fun j => (invG p (q_seq j) (v_seq j)) ^ (2 - p)) atTop (𝓝 1) := by
    simpa only [Real.one_rpow] using hg_lim.rpow_const (p := 2 - p) (Or.inl one_ne_zero)
  have hdiff_lim : Tendsto (fun j => v_seq j - (invG p (q_seq j) (v_seq j)) ^ (2 - p))
      atTop (𝓝 (v₀ - 1)) := hv_lim.sub hga_lim
  set c₁ : ℝ := ((v₀ - 1) / 2) / (2 : ℝ) ^ (2 - p)
  have hc₁ : 0 < c₁ := by
    dsimp only [c₁]
    have : 0 < v₀ - 1 := sub_pos.mpr hv₀_gt1
    positivity
  have hqp_top : Tendsto (fun j => q_seq j - p) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-p) hq_top
  have hdom : Tendsto (fun j => (p * (2 : ℝ) ^ (2 * p - 2)) / (c₁ * (q_seq j - p)))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_const_mul_atTop_of_pos hc₁).mpr hqp_top)
  refine squeeze_zero' ?_ ?_ hdom
  · exact Eventually.of_forall fun j => reactFDeriv_nonneg hp0 hp2 (by linarith [hq_ge j]) (v_seq j)
  · filter_upwards [hv_lim.eventually (Ioi_mem_nhds hv₀_pos),
      hg_lim.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
      hdiff_lim.eventually (Ioi_mem_nhds (half_lt_self (sub_pos.mpr hv₀_gt1)))] with j hjv hjg hjd
    have hpq : p < q_seq j := by linarith [hq_ge j]
    set g : ℝ := invG p (q_seq j) (v_seq j)
    have hg_pos : 0 < g := invG_pos hp2 hpq hjv
    have hfwd : g ^ (2 - p) + g ^ (q_seq j - p) = v_seq j := fwd_invG hp2 hpq hjv.le
    have hg_qp : (v₀ - 1) / 2 < g ^ (q_seq j - p) := by linarith
    have hg_a_le : g ^ (2 - p) ≤ (2 : ℝ) ^ (2 - p) :=
      Real.rpow_le_rpow hg_pos.le hjg.le ha.le
    have hg_q2 : c₁ ≤ g ^ (q_seq j - 2) := by
      have hsplit : g ^ (q_seq j - 2) = g ^ (q_seq j - p) / g ^ (2 - p) := by
        rw [← Real.rpow_sub hg_pos]
        congr 1
        ring
      rw [hsplit]
      exact div_le_div₀ (by linarith) hg_qp.le (Real.rpow_pos_of_pos hg_pos _) hg_a_le
    have hqp_pos : 0 < q_seq j - p := sub_pos.mpr hpq
    have hden_ge : c₁ * (q_seq j - p) ≤ (2 - p) + (q_seq j - p) * g ^ (q_seq j - 2) := by
      have h1 : c₁ * (q_seq j - p) ≤ (q_seq j - p) * g ^ (q_seq j - 2) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hg_q2 hqp_pos.le
      linarith
    have hnum_le : p * g ^ (2 * p - 2) ≤ p * (2 : ℝ) ^ (2 * p - 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hg_pos.le hjg.le (by linarith)) hp0.le
    simp only [reactFDeriv, not_le.mpr hjv, ↓reduceIte]
    change p * g ^ (2 * p - 2) / ((2 - p) + (q_seq j - p) * g ^ (q_seq j - 2)) ≤
      p * (2 : ℝ) ^ (2 * p - 2) / (c₁ * (q_seq j - p))
    exact div_le_div₀ (by positivity) hnum_le (mul_pos hc₁ hqp_pos) hden_ge

/-! ### Section 2: Normalized secant compactness (Section 6) -/

private lemma secant_compactness {N : ℕ} {p α₀ σ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2)
    (hσ0 : 0 < σ) (hσm : σ < (N : ℝ) - 2)
    (hβ : (N : ℝ) + 2 < σ * (p / (2 - p)))
    {α_seq q_seq : ℕ → ℝ}
    (hα_mem : ∀ j, α₀ ≤ α_seq j ∧ α_seq j ≤ 2)
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    {u_seq w_seq : ℕ → Profile N}
    (hu_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (u_seq j))
    (hu_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (u_seq j))
    (hw_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (w_seq j))
    (hw_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (w_seq j))
    (hne : ∀ j, ¬ (u_seq j =ᵐ[lebesgue N] w_seq j)) :
    let V_seq : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)
    let W_seq : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (w_seq j)
    let d_seq : ℕ → ℝ := fun j => ⨆ x : Space N, (1 + ‖x‖) ^ σ * |V_seq j x - W_seq j x|
    let h_seq : ℕ → Space N → ℝ := fun j x => (V_seq j x - W_seq j x) / d_seq j
    let A_seq : ℕ → Space N → ℝ := fun j x =>
      ∫ t in (0 : ℝ)..1, reactFDeriv p (q_seq j) (W_seq j x + t * (V_seq j x - W_seq j x))
    ∃ (M_V C_A C_h : ℝ) (ψ : ℕ → ℕ) (h : Space N → ℝ),
      0 < M_V ∧ 0 ≤ C_A ∧ 0 < C_h ∧
      StrictMono ψ ∧
      Continuous h ∧
      (∀ x y : Space N, ‖x‖ = ‖y‖ → h x = h y) ∧
      (∀ x : Space N, |h x| ≤ C_h * decay ((N : ℝ) - 2) x) ∧
      (∃ x₀ : Space N, h x₀ ≠ 0) ∧
      (∀ j x, 0 < V_seq j x ∧ V_seq j x ≤ M_V) ∧
      (∀ j x, 0 < W_seq j x ∧ W_seq j x ≤ M_V) ∧
      (∀ j, AEStronglyMeasurable (fun y => A_seq j y * h_seq j y) (lebesgue N)) ∧
      (∀ j y, |A_seq j y * h_seq j y| ≤ C_A * decay (σ * (p / (2 - p))) y) ∧
      (∀ j x, h_seq j x =
        TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (fun y => A_seq j y * h_seq j y) x) ∧
      (∀ x : Space N, Tendsto (fun j => h_seq (ψ j) x) atTop (𝓝 (h x))) := by
  dsimp only
  have hN1 : 1 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hp1 : 1 < p := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  have hp0 : 0 < p := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp_hi
  have hpq : ∀ j, p < q_seq j := fun j => by linarith [hq_ge j]
  let K : ℝ := p / (2 - p)
  have hK_gt1 : 1 < K := (one_lt_div ha).mpr (by linarith)
  have hK_pos : 0 < K := zero_lt_one.trans hK_gt1
  have hK1_pos : 0 < K - 1 := sub_pos.mpr hK_gt1
  let β : ℝ := σ * K
  have hβ_gtN : (N : ℝ) < β := by dsimp only [β, K]; linarith
  obtain ⟨M_V, _, _, C_V, C_ρ, _, hMV_pos, _, _, hCV_pos, hCρ_pos, _, henv⟩ :=
    uniform_ground_envelopes hN hp_lo hp_hi hα₀ hα₀2 hσ0 hσm
  let V_seq : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (u_seq j)
  let W_seq : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq j, p, q_seq j⟩ (w_seq j)
  let d_seq : ℕ → ℝ := fun j => ⨆ x : Space N, (1 + ‖x‖) ^ σ * |V_seq j x - W_seq j x|
  let h_seq : ℕ → Space N → ℝ := fun j x => (V_seq j x - W_seq j x) / d_seq j
  let A_seq : ℕ → Space N → ℝ := fun j x =>
    ∫ t in (0 : ℝ)..1, reactFDeriv p (q_seq j) (W_seq j x + t * (V_seq j x - W_seq j x))
  have hEu := fun j => henv (α_seq j) (q_seq j) (hα_mem j).1 (hα_mem j).2 (hq_ge j)
    (u_seq j) (hu_gs j) (hu_rad j)
  have hEw := fun j => henv (α_seq j) (q_seq j) (hα_mem j).1 (hα_mem j).2 (hq_ge j)
    (w_seq j) (hw_gs j) (hw_rad j)
  have hVW_ne : ∀ j, ∃ x : Space N, V_seq j x ≠ W_seq j x := by
    intro j
    by_contra hall
    push Not at hall
    apply hne j
    filter_upwards [(hEu j).2.2.2.2.2.1, (hEw j).2.2.2.2.2.1] with x hxu hxw
    rw [hxu, hxw]
    exact congrArg (invG p (q_seq j)) (hall x)
  have hbdd_d : ∀ j, BddAbove (Set.range fun x : Space N => (1 + ‖x‖) ^ σ * |V_seq j x - W_seq j x|) := by
    intro j
    refine ⟨2 * C_V, fun _ ⟨x, hx⟩ => ?_⟩
    rw [← hx]
    dsimp only
    have hV_le : V_seq j x ≤ C_V * decay σ x := (hEu j).2.2.2.2.2.2.2.2.1 x
    have hW_le : W_seq j x ≤ C_V * decay σ x := (hEw j).2.2.2.2.2.2.2.2.1 x
    have hV_pos : 0 < V_seq j x := ((hEu j).2.2.1 x).1
    have hW_pos : 0 < W_seq j x := ((hEw j).2.2.1 x).1
    have hdiff : |V_seq j x - W_seq j x| ≤ 2 * C_V * decay σ x := by
      calc
        |V_seq j x - W_seq j x| ≤ |V_seq j x| + |W_seq j x| := abs_sub _ _
        _ = V_seq j x + W_seq j x := by rw [abs_of_pos hV_pos, abs_of_pos hW_pos]
        _ ≤ C_V * decay σ x + C_V * decay σ x := by exact add_le_add hV_le hW_le
        _ = 2 * C_V * decay σ x := by ring
    have h1x : (0 : ℝ) < 1 + ‖x‖ := bracket_pos x
    calc
      (1 + ‖x‖) ^ σ * |V_seq j x - W_seq j x|
          ≤ (1 + ‖x‖) ^ σ * (2 * C_V * decay σ x) :=
            mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg h1x.le σ)
      _ = 2 * C_V * ((1 + ‖x‖) ^ σ * (1 + ‖x‖) ^ (-σ)) := by unfold decay; ring
      _ = 2 * C_V := by rw [← Real.rpow_add h1x, add_neg_cancel, Real.rpow_zero, mul_one]
  have hd_pos : ∀ j, 0 < d_seq j := by
    intro j
    obtain ⟨x₀, hx₀⟩ := hVW_ne j
    have hpt_pos : 0 < (1 + ‖x₀‖) ^ σ * |V_seq j x₀ - W_seq j x₀| :=
      mul_pos (Real.rpow_pos_of_pos (bracket_pos x₀) σ) (abs_pos.mpr (sub_ne_zero.mpr hx₀))
    exact hpt_pos.trans_le (le_ciSup (hbdd_d j) x₀)
  have hh_norm_le : ∀ j x, (1 + ‖x‖) ^ σ * |h_seq j x| ≤ 1 := by
    intro j x
    dsimp only [h_seq]
    rw [abs_div, abs_of_pos (hd_pos j), mul_div_assoc', div_le_one (hd_pos j)]
    exact le_ciSup (hbdd_d j) x
  have hh_sup_eq1 : ∀ j, (⨆ x : Space N, (1 + ‖x‖) ^ σ * |h_seq j x|) = 1 := by
    intro j
    have hbdd_h : BddAbove (Set.range fun x : Space N => (1 + ‖x‖) ^ σ * |h_seq j x|) :=
      ⟨1, fun _ ⟨x, hx⟩ => hx ▸ hh_norm_le j x⟩
    apply le_antisymm
    · exact ciSup_le (hh_norm_le j)
    · have hd_le : d_seq j ≤ d_seq j * (⨆ x : Space N, (1 + ‖x‖) ^ σ * |h_seq j x|) := by
        refine ciSup_le fun x => ?_
        have h1 : (1 + ‖x‖) ^ σ * |V_seq j x - W_seq j x| =
            d_seq j * ((1 + ‖x‖) ^ σ * |h_seq j x|) := by
          dsimp only [h_seq]
          rw [abs_div, abs_of_pos (hd_pos j)]
          field_simp [(hd_pos j).ne']
        rw [h1]
        exact mul_le_mul_of_nonneg_left (le_ciSup hbdd_h x) (hd_pos j).le
      have hpos := hd_pos j
      nlinarith
  have hh_decay : ∀ j x, |h_seq j x| ≤ decay σ x := by
    intro j x
    have h1x : (0 : ℝ) < 1 + ‖x‖ := bracket_pos x
    have hmul := mul_le_mul_of_nonneg_left (hh_norm_le j x) (decay_nonneg σ x)
    unfold decay at hmul ⊢
    rw [← mul_assoc, ← Real.rpow_add h1x, neg_add_cancel, Real.rpow_zero, one_mul, mul_one] at hmul
    exact hmul
  -- Rewrite A_j * h_j as (reactF(V_j) - reactF(W_j)) / d_j
  have hAh_eq : ∀ j x, A_seq j x * h_seq j x =
      (reactF p (q_seq j) (V_seq j x) - reactF p (q_seq j) (W_seq j x)) / d_seq j := by
    intro j x
    have hftc := reactF_sub_eq_integral hp1 hp_hi (hq_ge j) (W_seq j x) (V_seq j x)
    dsimp only [A_seq, h_seq]
    rw [hftc, mul_div_assoc]
  have hf_meas : ∀ j, AEStronglyMeasurable (fun y => A_seq j y * h_seq j y) (lebesgue N) := by
    intro j
    have hcont : Continuous (fun y =>
        (reactF p (q_seq j) (V_seq j y) - reactF p (q_seq j) (W_seq j y)) / d_seq j) :=
      (((reactF_continuous hp0 hp_hi (hpq j)).comp (hEu j).1).sub
        ((reactF_continuous hp0 hp_hi (hpq j)).comp (hEw j).1)).div_const (d_seq j)
    refine hcont.aestronglyMeasurable.congr (Eventually.of_forall fun y => (hAh_eq j y).symm)
  have hf_rad : ∀ j x y, ‖x‖ = ‖y‖ → A_seq j x * h_seq j x = A_seq j y * h_seq j y := by
    intro j x y hxy
    rw [hAh_eq j x, hAh_eq j y]
    dsimp only [V_seq, W_seq]
    rw [(hEu j).2.1 x y hxy, (hEw j).2.1 x y hxy]
  -- Uniform bound on A_j and A_j * h_j
  let C_A : ℝ := K * C_V ^ (K - 1)
  have hCA_nn : 0 ≤ C_A := by dsimp only [C_A]; positivity
  have hf_bd : ∀ j y, |A_seq j y * h_seq j y| ≤ C_A * decay β y := by
    intro j y
    have hV_pos : 0 < V_seq j y := ((hEu j).2.2.1 y).1
    have hW_pos : 0 < W_seq j y := ((hEw j).2.2.1 y).1
    have hV_env : V_seq j y ≤ C_V * decay σ y := (hEu j).2.2.2.2.2.2.2.2.1 y
    have hW_env : W_seq j y ≤ C_V * decay σ y := (hEw j).2.2.2.2.2.2.2.2.1 y
    have hseg_bounds : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        0 ≤ W_seq j y + t * (V_seq j y - W_seq j y) ∧
        W_seq j y + t * (V_seq j y - W_seq j y) ≤ C_V * decay σ y := by
      intro t ht
      have heq : W_seq j y + t * (V_seq j y - W_seq j y) = (1 - t) * W_seq j y + t * V_seq j y := by ring
      rw [heq]
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      refine ⟨by exact add_nonneg (mul_nonneg h1t hW_pos.le) (mul_nonneg ht.1 hV_pos.le), ?_⟩
      calc
        (1 - t) * W_seq j y + t * V_seq j y
            ≤ (1 - t) * (C_V * decay σ y) + t * (C_V * decay σ y) := by
              exact add_le_add (mul_le_mul_of_nonneg_left hW_env h1t)
                (mul_le_mul_of_nonneg_left hV_env ht.1)
        _ = C_V * decay σ y := by ring
    have hcont_t : Continuous (fun t : ℝ =>
        reactFDeriv p (q_seq j) (W_seq j y + t * (V_seq j y - W_seq j y))) :=
      (reactFDeriv_continuous hp1 hp_hi (hq_ge j)).comp (by fun_prop)
    have hA_nn : 0 ≤ A_seq j y := by
      dsimp only [A_seq]
      exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
        (reactFDeriv_le hp1 hp_hi (hq_ge j) (hseg_bounds t ht).1).1
    have hA_le : A_seq j y ≤ C_A * decay (σ * (K - 1)) y := by
      have hconst : C_A * decay (σ * (K - 1)) y = K * (C_V * decay σ y) ^ (K - 1) := by
        dsimp only [C_A]
        rw [Real.mul_rpow hCV_pos.le (decay_nonneg σ y)]
        have hdec : (decay σ y) ^ (K - 1) = decay (σ * (K - 1)) y := by
          unfold decay
          rw [← Real.rpow_mul (show (0 : ℝ) ≤ 1 + ‖y‖ from (bracket_pos y).le)]
          congr 1; ring
        rw [hdec, mul_assoc]
      rw [hconst]
      dsimp only [A_seq]
      calc
        (∫ t in (0 : ℝ)..1, reactFDeriv p (q_seq j) (W_seq j y + t * (V_seq j y - W_seq j y)))
            ≤ ∫ _t in (0 : ℝ)..1, K * (C_V * decay σ y) ^ (K - 1) := by
              refine intervalIntegral.integral_mono_on zero_le_one (hcont_t.intervalIntegrable 0 1)
                intervalIntegrable_const fun t ht => ?_
              have h1 := (reactFDeriv_le hp1 hp_hi (hq_ge j) (hseg_bounds t ht).1).2
              exact h1.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (hseg_bounds t ht).1 (hseg_bounds t ht).2 hK1_pos.le) hK_pos.le)
        _ = K * (C_V * decay σ y) ^ (K - 1) := by simp
    rw [abs_mul, abs_of_nonneg hA_nn]
    calc
      A_seq j y * |h_seq j y| ≤ (C_A * decay (σ * (K - 1)) y) * decay σ y :=
        mul_le_mul hA_le (hh_decay j y) (abs_nonneg _) (mul_nonneg hCA_nn (decay_nonneg _ y))
      _ = C_A * decay β y := by
        rw [mul_assoc]
        congr 1
        unfold decay
        rw [← Real.rpow_add (show (0 : ℝ) < 1 + ‖y‖ from bracket_pos y)]
        congr 1
        dsimp only [β]
        ring
  -- Linearized integral equation h_j = I_{α_j} * (A_j h_j)
  have hh_eq_dp : ∀ j x, h_seq j x =
      TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (fun y => A_seq j y * h_seq j y) x := by
    intro j x
    have hα_pos : 0 < α_seq j := hα₀.trans_le (hα_mem j).1
    have hα_ltN : α_seq j < (N : ℝ) := (hα_mem j).2.trans_lt hN2
    have hV_eq : V_seq j x = TfcTf000.SmallSetInteraction.densityPotential N (α_seq j)
        (fun y => reactF p (q_seq j) (V_seq j y)) x := (hEu j).2.2.2.2.2.2.2.1 x
    have hW_eq : W_seq j x = TfcTf000.SmallSetInteraction.densityPotential N (α_seq j)
        (fun y => reactF p (q_seq j) (W_seq j y)) x := (hEw j).2.2.2.2.2.2.2.1 x
    have hint_V : Integrable (fun y : Space N =>
        rieszKernel N (α_seq j) (x - y) * reactF p (q_seq j) (V_seq j y)) (lebesgue N) :=
      rieszKernel_integrable_mul_decay hN1 hα_pos hα_ltN hβ_gtN hCρ_pos.le
        ((reactF_continuous hp0 hp_hi (hpq j)).comp (hEu j).1).aestronglyMeasurable
        (fun y => by
          dsimp only [Function.comp_apply]
          rw [abs_of_nonneg ((hEu j).2.2.2.2.1 y).1.le]
          exact (hEu j).2.2.2.2.2.2.2.2.2.1 y) x
    have hint_W : Integrable (fun y : Space N =>
        rieszKernel N (α_seq j) (x - y) * reactF p (q_seq j) (W_seq j y)) (lebesgue N) :=
      rieszKernel_integrable_mul_decay hN1 hα_pos hα_ltN hβ_gtN hCρ_pos.le
        ((reactF_continuous hp0 hp_hi (hpq j)).comp (hEw j).1).aestronglyMeasurable
        (fun y => by
          dsimp only [Function.comp_apply]
          rw [abs_of_nonneg ((hEw j).2.2.2.2.1 y).1.le]
          exact (hEw j).2.2.2.2.2.2.2.2.2.1 y) x
    change (V_seq j x - W_seq j x) / d_seq j =
      TfcTf000.SmallSetInteraction.densityPotential N (α_seq j) (fun y => A_seq j y * h_seq j y) x
    rw [hV_eq, hW_eq]
    unfold TfcTf000.SmallSetInteraction.densityPotential
    rw [← integral_sub hint_V hint_W, ← integral_div]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hAh_eq j y]
    ring
  -- Compactness in X_σ via riesz_weighted_compactness
  obtain ⟨C_h, ψ, h, hCh_pos, hψ_mono, hh_cont, hh_rad, _, _, _, hh_bd, _, hX_ev, _, hpt_tend⟩ :=
    riesz_weighted_compactness hN hα₀ hα₀2 hσ0 hσm hβ_gtN hCA_nn
      α_seq hα_mem (fun j y => A_seq j y * h_seq j y) hf_meas hf_rad hf_bd
  have hpt_tend' : ∀ x : Space N, Tendsto (fun j => h_seq (ψ j) x) atTop (𝓝 (h x)) := fun x =>
    (hpt_tend x).congr fun j => (hh_eq_dp (ψ j) x).symm
  have hh_nz : ∃ x₀ : Space N, h x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨j, hj⟩ := (hX_ev (1 / 2) (by norm_num)).exists
    have hsup_le : (⨆ x : Space N, (1 + ‖x‖) ^ σ * |h_seq (ψ j) x|) ≤ 1 / 2 := by
      refine ciSup_le fun x => ?_
      have hx := hj x
      dsimp only at hx
      rw [← hh_eq_dp (ψ j) x, hall x, sub_zero] at hx
      exact hx.le
    rw [hh_sup_eq1 (ψ j)] at hsup_le
    linarith
  exact ⟨M_V, C_A, C_h, ψ, h, hMV_pos, hCA_nn, hCh_pos, hψ_mono, hh_cont, hh_rad, hh_bd, hh_nz,
    fun j => (hEu j).2.2.1, fun j => (hEw j).2.2.1, hf_meas, hf_bd, hh_eq_dp, hpt_tend'⟩

/-! ### Section 3: Finite-q secant contradiction -/

theorem no_distinct_centered_finite_q {N : ℕ} {p α₀ σ q₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2)
    (hσ0 : 0 < σ) (hσm : σ < (N : ℝ) - 2)
    (hβ : (N : ℝ) + 2 < σ * (p / (2 - p)))
    (hq₀ : 2 * p ≤ q₀)
    {α_seq q_seq : ℕ → ℝ}
    (hα_mem : ∀ j, α₀ ≤ α_seq j ∧ α_seq j ≤ 2)
    (hα_lim : Tendsto α_seq atTop (𝓝 2))
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_lim : Tendsto q_seq atTop (𝓝 q₀))
    {u_seq w_seq : ℕ → Profile N}
    (hu_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (u_seq j))
    (hu_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (u_seq j))
    (hw_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (w_seq j))
    (hw_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (w_seq j))
    (hne : ∀ j, ¬ (u_seq j =ᵐ[lebesgue N] w_seq j)) : False := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp1 : 1 < p := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  have hp0 : 0 < p := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp_hi
  have hpq₀ : p < q₀ := by linarith
  let K : ℝ := p / (2 - p)
  have hK_gt1 : 1 < K := (one_lt_div ha).mpr (by linarith)
  have hK_pos : 0 < K := zero_lt_one.trans hK_gt1
  have hK1_pos : 0 < K - 1 := sub_pos.mpr hK_gt1
  -- Step 1: Common Newton ground-state limit along φ₁
  obtain ⟨φ₁, u₀, hφ₁, hu₀_gs, ⟨wu₀⟩, _, hV₀_pos, _, _, _, hptu₁, hptw₁⟩ :=
    finite_q_pair_limit hN hp_lo hp_hi hα₀ hα₀2 hσ0 hσm hβ hq₀
      hα_mem hα_lim hq_ge hq_lim hu_gs hu_rad hw_gs hw_rad
  let V₀ : Space N → ℝ := potential ⟨N, 2, p, q₀⟩ u₀
  -- Step 2: Secant compactness along further subsequence ψ
  obtain ⟨M_V, C_A, C_h, ψ, h, hMV_pos, hCA_nn, hCh_pos, hψ, hh_cont, hh_rad, hh_bd, hh_nz,
      hV_bd, hW_bd, hf_meas, hf_bd, hh_eq_dp, hh_pt⟩ :=
    secant_compactness hN hp_lo hp_hi hα₀ hα₀2 hσ0 hσm hβ
      (α_seq := fun j => α_seq (φ₁ j)) (q_seq := fun j => q_seq (φ₁ j))
      (fun j => hα_mem (φ₁ j)) (fun j => hq_ge (φ₁ j))
      (u_seq := fun j => u_seq (φ₁ j)) (w_seq := fun j => w_seq (φ₁ j))
      (fun j => hu_gs (φ₁ j)) (fun j => hu_rad (φ₁ j))
      (fun j => hw_gs (φ₁ j)) (fun j => hw_rad (φ₁ j))
      (fun j => hne (φ₁ j))
  let φ : ℕ → ℕ := φ₁ ∘ ψ
  have hαφ_lim : Tendsto (fun j => α_seq (φ j)) atTop (𝓝 2) :=
    (hα_lim.comp hφ₁.tendsto_atTop).comp hψ.tendsto_atTop
  have hqφ_lim : Tendsto (fun j => q_seq (φ j)) atTop (𝓝 q₀) :=
    (hq_lim.comp hφ₁.tendsto_atTop).comp hψ.tendsto_atTop
  let V_sub : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq (φ j), p, q_seq (φ j)⟩ (u_seq (φ j))
  let W_sub : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq (φ j), p, q_seq (φ j)⟩ (w_seq (φ j))
  let d_sub : ℕ → ℝ := fun j =>
    ⨆ x : Space N, (1 + ‖x‖) ^ σ * |V_sub j x - W_sub j x|
  let h_sub : ℕ → Space N → ℝ := fun j x => (V_sub j x - W_sub j x) / d_sub j
  let A_sub : ℕ → Space N → ℝ := fun j x =>
    ∫ t in (0 : ℝ)..1, reactFDeriv p (q_seq (φ j)) (W_sub j x + t * (V_sub j x - W_sub j x))
  have hV_pt : ∀ x : Space N, Tendsto (fun j => V_sub j x) atTop (𝓝 (V₀ x)) := fun x =>
    (hptu₁ x).comp hψ.tendsto_atTop
  have hW_pt : ∀ x : Space N, Tendsto (fun j => W_sub j x) atTop (𝓝 (V₀ x)) := fun x =>
    (hptw₁ x).comp hψ.tendsto_atTop
  -- Step 3: Pointwise limit of A_sub j y → reactFDeriv p q₀ (V₀ y) via DCT on (0, 1]
  have hA_pt : ∀ y : Space N, Tendsto (fun j => A_sub j y) atTop (𝓝 (reactFDeriv p q₀ (V₀ y))) := by
    intro y
    have hA_eq_set : ∀ j, A_sub j y =
        ∫ t in Set.Ioc (0 : ℝ) 1, reactFDeriv p (q_seq (φ j)) (W_sub j y + t * (V_sub j y - W_sub j y)) :=
      fun j => intervalIntegral.integral_of_le zero_le_one
    have hlim_eq_set : reactFDeriv p q₀ (V₀ y) =
        ∫ _t in Set.Ioc (0 : ℝ) 1, reactFDeriv p q₀ (V₀ y) := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    simp_rw [hA_eq_set]
    rw [hlim_eq_set]
    refine tendsto_integral_of_dominated_convergence (fun _ => K * M_V ^ (K - 1))
      (fun j => ((reactFDeriv_continuous hp1 hp_hi (hq_ge (φ j))).comp (by fun_prop)).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hconv_eq : W_sub j y + t * (V_sub j y - W_sub j y) =
          (1 - t) * W_sub j y + t * V_sub j y := by ring
      have hV_j := hV_bd (ψ j) y
      have hW_j := hW_bd (ψ j) y
      have hseg_nn : 0 ≤ W_sub j y + t * (V_sub j y - W_sub j y) := by
        rw [hconv_eq]
        exact add_nonneg (mul_nonneg h1t hW_j.1.le) (mul_nonneg ht.1.le hV_j.1.le)
      have hseg_le : W_sub j y + t * (V_sub j y - W_sub j y) ≤ M_V := by
        rw [hconv_eq]
        calc
          (1 - t) * W_sub j y + t * V_sub j y ≤ (1 - t) * M_V + t * M_V := by
            exact add_le_add (mul_le_mul_of_nonneg_left hW_j.2 h1t)
              (mul_le_mul_of_nonneg_left hV_j.2 ht.1.le)
          _ = M_V := by ring
      have hle := reactFDeriv_le hp1 hp_hi (hq_ge (φ j)) hseg_nn
      rw [Real.norm_eq_abs, abs_of_nonneg hle.1]
      exact hle.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hseg_nn hseg_le hK1_pos.le) hK_pos.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hseg_nn : ∀ j, 0 ≤ W_sub j y + t * (V_sub j y - W_sub j y) := fun j => by
        have hconv_eq : W_sub j y + t * (V_sub j y - W_sub j y) =
            (1 - t) * W_sub j y + t * V_sub j y := by ring
        rw [hconv_eq]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hW_bd (ψ j) y).1.le)
          (mul_nonneg ht.1.le (hV_bd (ψ j) y).1.le)
      have hseg_lim : Tendsto (fun j => W_sub j y + t * (V_sub j y - W_sub j y)) atTop (𝓝 (V₀ y)) := by
        simpa only [sub_self, mul_zero, add_zero] using
          (hW_pt y).add (((hV_pt y).sub (hW_pt y)).const_mul t)
      exact reactFDeriv_tendsto_finite hp1 hp_hi hq₀ (fun j => hq_ge (φ j)) hqφ_lim hseg_nn hseg_lim
  -- Step 4: Pass integral equation to the Newton limit
  have hβ_gtN : (N : ℝ) < σ * (p / (2 - p)) := by linarith
  have hh_lim_eq : ∀ x : Space N, h x =
      TfcTf000.SmallSetInteraction.densityPotential N 2
        (fun y => reactFDeriv p q₀ (V₀ y) * h y) x := by
    intro x
    have hpass := riesz_potential_pass hN hα₀ hα₀2 hβ_gtN hCA_nn
      (fun j => hα_mem (φ j)) hαφ_lim
      (f_seq := fun j y => A_sub j y * h_sub j y)
      (fun j => hf_meas (ψ j)) (fun j => hf_bd (ψ j))
      (Eventually.of_forall fun y => (hA_pt y).mul (hh_pt y)) x
    have hpass' : Tendsto (fun j => h_sub j x) atTop
        (𝓝 (TfcTf000.SmallSetInteraction.densityPotential N 2
          (fun y => reactFDeriv p q₀ (V₀ y) * h y) x)) :=
      hpass.congr fun j => (hh_eq_dp (ψ j) x).symm
    exact tendsto_nhds_unique (hh_pt x) hpass'
  -- Step 5: Identify reactFDeriv with deriv (sourceReaction ⟨N, 2, p, q₀⟩) and apply kernel exclusion
  let params₀ : Parameters := ⟨N, 2, p, q₀⟩
  have hderiv_eq : ∀ y : Space N,
      reactFDeriv p q₀ (V₀ y) = deriv (TfcTf000.NewtonReaction.sourceReaction params₀) (V₀ y) := by
    intro y
    have hpos_y : 0 < V₀ y := hV₀_pos y
    have hev : reactF p q₀ =ᶠ[𝓝 (V₀ y)] TfcTf000.NewtonReaction.sourceReaction params₀ := by
      filter_upwards [Ioi_mem_nhds hpos_y] with v hv
      exact reactF_eq_sourceReaction (params := params₀) hu₀_gs.isAdmissible hp_hi (mem_Ioi.mp hv).le
    exact ((reactF_hasDerivAt hp0 hp_hi hpq₀ hpos_y).congr_of_eventuallyEq hev.symm).deriv.symm
  let e₁ : Space N := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let Z : ℝ → ℝ := fun r => h (r • e₁)
  have hZ_eq : ∀ x : Space N, Z ‖x‖ = h x := fun x =>
    hh_rad (‖x‖ • e₁) x (by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg x), he₁, mul_one])
  have hZ_var : TfcTf000.NewtonKernelSpaces.WeightedContinuousVariation σ Z := by
    refine ⟨(hh_cont.comp (continuous_id.smul continuous_const)).continuousOn, C_h, hCh_pos.le, ?_⟩
    intro r hr
    have hnorm : ‖r • e₁‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr, he₁, mul_one]
    have h1 := (hh_bd (r • e₁)).trans
      (mul_le_mul_of_nonneg_left (decay_antitone_exp hσm.le (r • e₁)) hCh_pos.le)
    unfold decay at h1
    rw [hnorm] at h1
    have h1r : (0 : ℝ) < 1 + r := by linarith
    calc
      (1 + r) ^ σ * |Z r| ≤ (1 + r) ^ σ * (C_h * (1 + r) ^ (-σ)) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg h1r.le σ)
      _ = C_h * ((1 + r) ^ σ * (1 + r) ^ (-σ)) := by ring
      _ = C_h := by rw [← Real.rpow_add h1r, add_neg_cancel, Real.rpow_zero, mul_one]
  have hgamma : (N : ℝ) < σ + ((N : ℝ) - 2) * (TfcTf000.NewtonSourceAsymptotics.sourceDensityExponent params₀ - 1) := by
    have h1 : σ * (K - 1) < ((N : ℝ) - 2) * (K - 1) := mul_lt_mul_of_pos_right hσm hK1_pos
    have h2 : σ + σ * (K - 1) = σ * K := by ring
    change (N : ℝ) < σ + ((N : ℝ) - 2) * (K - 1)
    linarith
  have hIntegral : ∀ x : Space N, Z ‖x‖ =
      TfcTf000.SmallSetInteraction.densityPotential N 2
        (TfcTf000.NewtonKernelDensity.signedSpatialDensity params₀ u₀ Z) x := by
    intro x
    rw [hZ_eq x, hh_lim_eq x]
    congr 1
    funext y
    unfold TfcTf000.NewtonKernelDensity.signedSpatialDensity
    rw [← hderiv_eq y, hZ_eq y]
  have hzero := TfcTf000.NewtonKernelIntegral.ground_integral_kernel_eq_zero (params := params₀)
    hu₀_gs hN rfl wu₀ hp_hi hσ0 hσm hgamma hZ_var hIntegral
  obtain ⟨x₀, hx₀⟩ := hh_nz
  have hx₀_zero : Z ‖x₀‖ = 0 := congrFun hzero x₀
  rw [hZ_eq x₀] at hx₀_zero
  exact hx₀ hx₀_zero

/-! ### Section 4: Infinite-q secant contradiction -/

theorem no_distinct_centered_infinite_q {N : ℕ} {p α₀ σ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2)
    (hσ0 : 0 < σ) (hσm : σ < (N : ℝ) - 2)
    (hβ : (N : ℝ) + 2 < σ * (p / (2 - p)))
    {α_seq q_seq : ℕ → ℝ}
    (hα_mem : ∀ j, α₀ ≤ α_seq j ∧ α_seq j ≤ 2)
    (hα_lim : Tendsto α_seq atTop (𝓝 2))
    (hq_ge : ∀ j, 2 * p ≤ q_seq j)
    (hq_top : Tendsto q_seq atTop atTop)
    {u_seq w_seq : ℕ → Profile N}
    (hu_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (u_seq j))
    (hu_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (u_seq j))
    (hw_gs : ∀ j, IsGroundState ⟨N, α_seq j, p, q_seq j⟩ (w_seq j))
    (hw_rad : ∀ j, TfcTf000.RadialBoundary.WeakRadialWitness (w_seq j))
    (hne : ∀ j, ¬ (u_seq j =ᵐ[lebesgue N] w_seq j)) : False := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hp1 : 1 < p := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp_hi
  let K : ℝ := p / (2 - p)
  have hK_gt1 : 1 < K := (one_lt_div ha).mpr (by linarith)
  have hK_pos : 0 < K := zero_lt_one.trans hK_gt1
  have hK1_pos : 0 < K - 1 := sub_pos.mpr hK_gt1
  -- Step 1: Common hard-cap field limit along φ₁
  obtain ⟨φ₁, V_star, hφ₁, hfield, _, _, hptu₁, hptw₁⟩ :=
    infinite_q_pair_limit hN hp_lo hp_hi hα₀ hα₀2 hσ0 hσm hβ
      hα_mem hα_lim hq_ge hq_top hu_gs hu_rad hw_gs hw_rad
  -- Step 2: Secant compactness along further subsequence ψ
  obtain ⟨M_V, C_A, C_h, ψ, h, hMV_pos, hCA_nn, hCh_pos, hψ, hh_cont, hh_rad, hh_bd, hh_nz,
      hV_bd, hW_bd, hf_meas, hf_bd, hh_eq_dp, hh_pt⟩ :=
    secant_compactness hN hp_lo hp_hi hα₀ hα₀2 hσ0 hσm hβ
      (α_seq := fun j => α_seq (φ₁ j)) (q_seq := fun j => q_seq (φ₁ j))
      (fun j => hα_mem (φ₁ j)) (fun j => hq_ge (φ₁ j))
      (u_seq := fun j => u_seq (φ₁ j)) (w_seq := fun j => w_seq (φ₁ j))
      (fun j => hu_gs (φ₁ j)) (fun j => hu_rad (φ₁ j))
      (fun j => hw_gs (φ₁ j)) (fun j => hw_rad (φ₁ j))
      (fun j => hne (φ₁ j))
  let φ : ℕ → ℕ := φ₁ ∘ ψ
  have hαφ_lim : Tendsto (fun j => α_seq (φ j)) atTop (𝓝 2) :=
    (hα_lim.comp hφ₁.tendsto_atTop).comp hψ.tendsto_atTop
  have hqφ_top : Tendsto (fun j => q_seq (φ j)) atTop atTop :=
    (hq_top.comp hφ₁.tendsto_atTop).comp hψ.tendsto_atTop
  let V_sub : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq (φ j), p, q_seq (φ j)⟩ (u_seq (φ j))
  let W_sub : ℕ → Space N → ℝ := fun j => potential ⟨N, α_seq (φ j), p, q_seq (φ j)⟩ (w_seq (φ j))
  let d_sub : ℕ → ℝ := fun j =>
    ⨆ x : Space N, (1 + ‖x‖) ^ σ * |V_sub j x - W_sub j x|
  let h_sub : ℕ → Space N → ℝ := fun j x => (V_sub j x - W_sub j x) / d_sub j
  let A_sub : ℕ → Space N → ℝ := fun j x =>
    ∫ t in (0 : ℝ)..1, reactFDeriv p (q_seq (φ j)) (W_sub j x + t * (V_sub j x - W_sub j x))
  have hV_pt : ∀ x : Space N, Tendsto (fun j => V_sub j x) atTop (𝓝 (V_star x)) := fun x =>
    (hptu₁ x).comp hψ.tendsto_atTop
  have hW_pt : ∀ x : Space N, Tendsto (fun j => W_sub j x) atTop (𝓝 (V_star x)) := fun x =>
    (hptw₁ x).comp hψ.tendsto_atTop
  -- Step 3: Contact sphere has Lebesgue measure zero
  obtain ⟨R_star, hR_pos, hR_iff⟩ := TF026.HardCap.contact_sphere hN hp_lo hp_hi hfield
  have hae_ne1 : ∀ᵐ y : Space N ∂lebesgue N, V_star y ≠ 1 := by
    have hnot : ∀ᵐ y : Space N ∂lebesgue N, y ∉ Metric.sphere (0 : Space N) R_star := by
      unfold lebesgue
      apply ae_iff.mpr
      simpa only [not_not, Set.ofPred_mem_eq] using
        Measure.addHaar_sphere_of_ne_zero (volume : Measure (Space N)) (0 : Space N) hR_pos.ne'
    filter_upwards [hnot] with y hy
    intro h1
    have hnorm : ‖y‖ = R_star := (hR_iff y).1.mpr h1
    exact hy (by simpa only [Metric.mem_sphere, dist_zero_right] using hnorm)
  -- Step 4: Almost everywhere convergence A_sub j y → A_star y
  let A_star : Space N → ℝ := fun y =>
    if V_star y < 1 then (p / (2 - p)) * (V_star y) ^ (p / (2 - p) - 1) else 0
  have hA_ae : ∀ᵐ y : Space N ∂lebesgue N, Tendsto (fun j => A_sub j y) atTop (𝓝 (A_star y)) := by
    filter_upwards [hae_ne1] with y hy_ne1
    have hA_eq_set : ∀ j, A_sub j y =
        ∫ t in Set.Ioc (0 : ℝ) 1, reactFDeriv p (q_seq (φ j)) (W_sub j y + t * (V_sub j y - W_sub j y)) :=
      fun j => intervalIntegral.integral_of_le zero_le_one
    have hlim_eq_set : A_star y = ∫ _t in Set.Ioc (0 : ℝ) 1, A_star y := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc, sub_zero,
        ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
    simp_rw [hA_eq_set]
    rw [hlim_eq_set]
    refine tendsto_integral_of_dominated_convergence (fun _ => K * M_V ^ (K - 1))
      (fun j => ((reactFDeriv_continuous hp1 hp_hi (hq_ge (φ j))).comp (by fun_prop)).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro j
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have hconv_eq : W_sub j y + t * (V_sub j y - W_sub j y) =
          (1 - t) * W_sub j y + t * V_sub j y := by ring
      have hV_j := hV_bd (ψ j) y
      have hW_j := hW_bd (ψ j) y
      have hseg_nn : 0 ≤ W_sub j y + t * (V_sub j y - W_sub j y) := by
        rw [hconv_eq]
        exact add_nonneg (mul_nonneg h1t hW_j.1.le) (mul_nonneg ht.1.le hV_j.1.le)
      have hseg_le : W_sub j y + t * (V_sub j y - W_sub j y) ≤ M_V := by
        rw [hconv_eq]
        calc
          (1 - t) * W_sub j y + t * V_sub j y ≤ (1 - t) * M_V + t * M_V := by
            exact add_le_add (mul_le_mul_of_nonneg_left hW_j.2 h1t)
              (mul_le_mul_of_nonneg_left hV_j.2 ht.1.le)
          _ = M_V := by ring
      have hle := reactFDeriv_le hp1 hp_hi (hq_ge (φ j)) hseg_nn
      rw [Real.norm_eq_abs, abs_of_nonneg hle.1]
      exact hle.2.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hseg_nn hseg_le hK1_pos.le) hK_pos.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hseg_nn : ∀ j, 0 ≤ W_sub j y + t * (V_sub j y - W_sub j y) := fun j => by
        have hconv_eq : W_sub j y + t * (V_sub j y - W_sub j y) =
            (1 - t) * W_sub j y + t * V_sub j y := by ring
        rw [hconv_eq]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hW_bd (ψ j) y).1.le)
          (mul_nonneg ht.1.le (hV_bd (ψ j) y).1.le)
      have hseg_lim : Tendsto (fun j => W_sub j y + t * (V_sub j y - W_sub j y)) atTop (𝓝 (V_star y)) := by
        simpa only [sub_self, mul_zero, add_zero] using
          (hW_pt y).add (((hV_pt y).sub (hW_pt y)).const_mul t)
      rcases lt_or_gt_of_ne hy_ne1 with hlt | hgt
      · simp only [A_star, hlt, ↓reduceIte]
        exact reactFDeriv_tendsto_top_lt_one hp1 hp_hi (fun j => hq_ge (φ j)) hqφ_top hseg_nn hseg_lim hlt
      · simp only [A_star, not_lt.mpr hgt.le, ↓reduceIte]
        exact reactFDeriv_tendsto_top_gt_one hp1 hp_hi (fun j => hq_ge (φ j)) hqφ_top hseg_nn hseg_lim hgt
  -- Step 5: Pass integral equation to the hard-cap linearized equation
  have hβ_gtN : (N : ℝ) < σ * (p / (2 - p)) := by linarith
  have hh_lim_eq : ∀ x : Space N, h x =
      ∫ y : Space N, rieszKernel N 2 (x - y) * A_star y * h y := by
    intro x
    have hf_ae : ∀ᵐ y : Space N ∂lebesgue N,
        Tendsto (fun j => A_sub j y * h_sub j y) atTop (𝓝 (A_star y * h y)) := by
      filter_upwards [hA_ae] with y hy
      exact hy.mul (hh_pt y)
    have hpass := riesz_potential_pass hN hα₀ hα₀2 hβ_gtN hCA_nn
      (fun j => hα_mem (φ j)) hαφ_lim
      (f_seq := fun j y => A_sub j y * h_sub j y)
      (fun j => hf_meas (ψ j)) (fun j => hf_bd (ψ j)) hf_ae x
    have hpass' : Tendsto (fun j => h_sub j x) atTop
        (𝓝 (TfcTf000.SmallSetInteraction.densityPotential N 2 (fun y => A_star y * h y) x)) :=
      hpass.congr fun j => (hh_eq_dp (ψ j) x).symm
    have heq := tendsto_nhds_unique (hh_pt x) hpass'
    unfold TfcTf000.SmallSetInteraction.densityPotential lebesgue at heq
    rw [heq]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    ring
  -- Step 6: Convert decay bound to (1 + ‖x‖^2)^((N-2)/2) and apply HardCap.kernel_zero
  have hb : ∃ b : ℝ, ∀ x : Space N, (1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) * |h x| ≤ b := by
    refine ⟨C_h, fun x => ?_⟩
    have hm_nn : 0 ≤ (N : ℝ) - 2 := by linarith
    have h1 : |h x| ≤ C_h * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(((N : ℝ) - 2) / 2)) :=
      (hh_bd x).trans (mul_le_mul_of_nonneg_left (decay_le_sq_bracket hm_nn x) hCh_pos.le)
    have hsq_pos : 0 < 1 + ‖x‖ ^ (2 : ℕ) := by positivity
    calc
      (1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) * |h x|
          ≤ (1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) * (C_h * (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) - 2) / 2))) :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hsq_pos.le _)
      _ = C_h * ((1 + ‖x‖ ^ 2) ^ (((N : ℝ) - 2) / 2) * (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) - 2) / 2))) := by
            ring
      _ = C_h := by rw [← Real.rpow_add hsq_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hzero := TF026.HardCap.kernel_zero hN hp_lo hp_hi hfield hh_cont hh_rad hb hh_lim_eq
  obtain ⟨x₀, hx₀⟩ := hh_nz
  exact hx₀ (congrFun hzero x₀)

/-! ### Section 5: Uniform large-q sector uniqueness (Section 7) -/

private lemma exists_strictMono_tendsto_atTop {f : ℕ → ℝ}
    (hf : ∀ M : ℝ, ∃ n : ℕ, M < f n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (f ∘ φ) atTop atTop := by
  have hfin_bdd : ∀ k : ℕ, ∃ B : ℝ, ∀ j ≤ k, f j ≤ B := by
    intro k
    induction k with
    | zero => exact ⟨f 0, fun j hj => by rw [Nat.le_zero.mp hj]⟩
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max B (f (k + 1)), fun j hj => ?_⟩
      rcases Nat.le_succ_iff.mp hj with hle | rfl
      · exact (hB j hle).trans (le_max_left _ _)
      · exact le_max_right _ _
  have hstep : ∀ (k : ℕ) (M : ℝ), ∃ n : ℕ, k < n ∧ M < f n := by
    intro k M
    obtain ⟨B, hB⟩ := hfin_bdd k
    obtain ⟨n, hn⟩ := hf (max M B)
    refine ⟨n, ?_, (le_max_left M B).trans_lt hn⟩
    by_contra hle
    have hle' : n ≤ k := Nat.le_of_not_lt hle
    have : f n ≤ max M B := (hB n hle').trans (le_max_right M B)
    linarith
  let φ : ℕ → ℕ := Nat.rec (Classical.choose (hf 0))
    (fun k prev => Classical.choose (hstep prev ((k + 1 : ℕ) : ℝ)))
  have hφ_lt : ∀ k : ℕ, φ k < φ (k + 1) := fun k =>
    (Classical.choose_spec (hstep (φ k) ((k + 1 : ℕ) : ℝ))).1
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ hφ_lt
  have hφ_gt : ∀ k : ℕ, (k : ℝ) < f (φ k) := by
    intro k
    cases k with
    | zero =>
      rw [Nat.cast_zero]
      exact Classical.choose_spec (hf 0)
    | succ k => exact (Classical.choose_spec (hstep (φ k) ((k + 1 : ℕ) : ℝ))).2
  refine ⟨φ, hφ_mono, ?_⟩
  exact tendsto_atTop_mono (fun k => (hφ_gt k).le) tendsto_natCast_atTop_atTop

theorem sector_large_q_uniqueness {N : ℕ} {p : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2) :
    ∃ d : ℝ, 0 < d ∧ d < 2 ∧
      ∀ α q : ℝ, 2 - d < α → α < 2 → 2 * p < q →
        ∀ u v : Profile N,
          IsGroundState ⟨N, α, p, q⟩ u → IsGroundState ⟨N, α, p, q⟩ v →
          ∃ a : Space N, u =ᵐ[lebesgue N] fun x => v (x - a) := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hp1 : 1 < p := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  have hp0 : 0 < p := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp_hi
  -- Choose fixed exponent σ ∈ ((N + 2) * (2 - p) / p, N - 2)
  have hσ_lo_lt : ((N : ℝ) + 2) * (2 - p) / p < (N : ℝ) - 2 := by
    rw [div_lt_iff₀ hp0]
    have hNp : 2 < (p - 1) * (N : ℝ) := by
      have h1 : 2 / (N : ℝ) < p - 1 := by linarith
      exact (div_lt_iff₀ hNr).mp h1
    nlinarith
  let σ : ℝ := (((N : ℝ) + 2) * (2 - p) / p + ((N : ℝ) - 2)) / 2
  have hσ_gt_lo : ((N : ℝ) + 2) * (2 - p) / p < σ := by dsimp only [σ]; linarith
  have hσm : σ < (N : ℝ) - 2 := by dsimp only [σ]; linarith
  have hσ0 : 0 < σ := lt_trans (by positivity) hσ_gt_lo
  have hβ : (N : ℝ) + 2 < σ * (p / (2 - p)) := by
    have h1 := mul_lt_mul_of_pos_right hσ_gt_lo (div_pos hp0 ha)
    have h2 : ((N : ℝ) + 2) * (2 - p) / p * (p / (2 - p)) = (N : ℝ) + 2 := by
      field_simp [hp0.ne', ha.ne']
    rwa [h2] at h1
  -- Proof by contradiction
  by_contra hno
  push Not at hno
  have hseq_exists : ∀ n : ℕ, ∃ α q : ℝ, ∃ u v : Profile N,
      2 - 1 / ((n : ℝ) + 2) < α ∧ α < 2 ∧ 2 * p < q ∧
      IsGroundState ⟨N, α, p, q⟩ u ∧ IsGroundState ⟨N, α, p, q⟩ v ∧
      ¬ TranslationEquivalent u v := by
    intro n
    have hd_pos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    have hd_lt2 : 1 / ((n : ℝ) + 2) < 2 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨α, q, hα_lo, hα_hi, hq, u, v, hu, hv, hnt⟩ := hno (1 / ((n : ℝ) + 2)) hd_pos hd_lt2
    exact ⟨α, q, u, v, hα_lo, hα_hi, hq, hu, hv, fun ⟨a, ha⟩ => hnt a ha⟩
  choose α_seq q_seq u_raw v_raw hα_lo hα_hi hq_gt hu_raw hv_raw hnt_raw using hseq_exists
  -- Center each ground state up to translation to obtain WeakRadialWitnesses
  have hcenter_u : ∀ n : ℕ, ∃ u : Profile N, IsGroundState ⟨N, α_seq n, p, q_seq n⟩ u ∧
      TranslationEquivalent (u_raw n) u ∧
      Nonempty (TfcTf000.RadialBoundary.WeakRadialWitness u) := fun n =>
    TfcTf000.OriginalSymmetry.original_ground_has_translated_weakRadialWitness (hu_raw n)
  have hcenter_v : ∀ n : ℕ, ∃ v : Profile N, IsGroundState ⟨N, α_seq n, p, q_seq n⟩ v ∧
      TranslationEquivalent (v_raw n) v ∧
      Nonempty (TfcTf000.RadialBoundary.WeakRadialWitness v) := fun n =>
    TfcTf000.OriginalSymmetry.original_ground_has_translated_weakRadialWitness (hv_raw n)
  choose u_seq hu_gs htu_eq hu_rad_ne using hcenter_u
  choose v_seq hv_gs htv_eq hv_rad_ne using hcenter_v
  let hu_rad : ∀ n : ℕ, TfcTf000.RadialBoundary.WeakRadialWitness (u_seq n) :=
    fun n => Classical.choice (hu_rad_ne n)
  let hv_rad : ∀ n : ℕ, TfcTf000.RadialBoundary.WeakRadialWitness (v_seq n) :=
    fun n => Classical.choice (hv_rad_ne n)
  have hne_ae : ∀ n : ℕ, ¬ (u_seq n =ᵐ[lebesgue N] v_seq n) := by
    intro n hae
    have htr : TranslationEquivalent (u_seq n) (v_seq n) := by
      refine ⟨(0 : Space N), ?_⟩
      rw [TfcTf000.translate_zero]
      exact hae
    exact hnt_raw n ((htu_eq n).trans (htr.trans (htv_eq n).symm))
  have hα_mem : ∀ n : ℕ, (1 : ℝ) ≤ α_seq n ∧ α_seq n ≤ 2 := by
    intro n
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 := by
      rw [div_le_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨by linarith [hα_lo n], (hα_hi n).le⟩
  have hα_lim : Tendsto α_seq atTop (𝓝 2) := by
    have hlo_lim : Tendsto (fun n : ℕ => 2 - 1 / ((n : ℝ) + 2)) atTop (𝓝 2) := by
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
      simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds
      (fun n => (hα_lo n).le) (fun n => (hα_hi n).le)
  -- Dichotomy on q_seq: bounded vs unbounded
  by_cases hbdd : ∃ M : ℝ, ∀ n : ℕ, q_seq n ≤ M
  · obtain ⟨M, hM⟩ := hbdd
    obtain ⟨q₀, hq₀_mem, φ, hφ_mono, hqφ_lim⟩ :=
      (isCompact_Icc (a := 2 * p) (b := M)).tendsto_subseq (fun n => ⟨(hq_gt n).le, hM n⟩)
    exact no_distinct_centered_finite_q hN hp_lo hp_hi zero_lt_one one_lt_two
      hσ0 hσm hβ hq₀_mem.1
      (fun j => hα_mem (φ j)) (hα_lim.comp hφ_mono.tendsto_atTop)
      (fun j => (hq_gt (φ j)).le) hqφ_lim
      (fun j => hu_gs (φ j)) (fun j => hu_rad (φ j))
      (fun j => hv_gs (φ j)) (fun j => hv_rad (φ j))
      (fun j => hne_ae (φ j))
  · push Not at hbdd
    obtain ⟨φ, hφ_mono, hqφ_top⟩ := exists_strictMono_tendsto_atTop hbdd
    exact no_distinct_centered_infinite_q hN hp_lo hp_hi zero_lt_one one_lt_two
      hσ0 hσm hβ
      (fun j => hα_mem (φ j)) (hα_lim.comp hφ_mono.tendsto_atTop)
      (fun j => (hq_gt (φ j)).le) hqφ_top
      (fun j => hu_gs (φ j)) (fun j => hu_rad (φ j))
      (fun j => hv_gs (φ j)) (fun j => hv_rad (φ j))
      (fun j => hne_ae (φ j))

end TF026

end
